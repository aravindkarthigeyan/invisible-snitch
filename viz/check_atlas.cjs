/*
 * Run with node check_atlas.cjs. No dependencies or network are needed.
 * Exercise the five models embedded in atlas.html, before any drawing code.
 * Numerical checks detect regressions. The proof lives under formal/coq.
 */
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const assert = require('node:assert/strict');
const html = fs.readFileSync(path.join(__dirname, 'atlas.html'), 'utf8');
const match = /<script>\s*('use strict';[\s\S]*?)\/\/ Draw in logical pixels/.exec(html);
assert(match, 'Cannot locate the atlas model section');
const {makeSweep, spiral, opening, getKick, foldState, finish, deadline} =
  vm.runInNewContext(match[1]+'\n({makeSweep, spiral, opening, getKick, foldState, finish, deadline})',
    {}, {filename: 'atlas.html', timeout: 2000});

const distance = ([x,y],[u,w]) => Math.hypot(x-u,y-w);
function near(a,b,tol,tag) {
  const error = typeof a === 'number' ? Math.abs(a-b) : distance(a,b);
  assert(error <= tol, tag+' error '+error+' for '+a+' vs '+b);
}
function velocity(point,t,h) {
  const a=point(t-h), b=point(t+h);
  return [(b[0]-a[0])/(2*h),(b[1]-a[1])/(2*h)];
}
function outward(point,hunter,t,v,h=1e-4) {
  const [x,y]=point(t), [a,b]=hunter(t), r=Math.hypot(x-a,y-b);
  assert(r>0,'Contact before scheduled time');
  return distance(velocity(point,t,h),[v*(x-a)/r, v*(y-b)/r]);
}

// Independent integration of a world or relative position. Stop each
// step sequence at a velocity break and never cross a collision.
function integrate(initial,total,rate,steps=4096) {
  const dt=total/steps;
  let z=initial;
  const plus=(a,b,scale)=>a.map((x,i)=>x+scale*b[i]);
  for(let i=0;i<steps;i++) {
    const t=i*dt;
    const a=rate(t,z), b=rate(t+dt/2,plus(z,a,dt/2));
    const c=rate(t+dt/2,plus(z,b,dt/2)), d=rate(t+dt,plus(z,c,dt));
    z=z.map((x,j)=>x+(a[j]+2*b[j]+2*c[j]+d[j])*dt/6);
  }
  return z;
}
function runRight(initial,duration,v) {
  return integrate(initial,duration,(t,[x,y])=>{
    const r=Math.hypot(x-t,y);
    return [v*(x-t)/r,v*y/r];
  });
}

// DOP853 reference positions for the circular pursuer at t=0. The
// independent integration used relative tolerance 3e-14 on the offset.
{
  const s=spiral(), fine=makeSweep({step:1/4096});
  assert(s.v===.5 && s.first===.5 && s.T===9);
  const references=[
    [.5, .244274022356969, .04101572337024228],
    [2.3,.6990405339480676,.6307429417218614],
    [6, .3303439965564778,.742858416344389],
    [9, .4751429238443842,.7384241390838187]
  ];
  for(const [b,x,y] of references) near(s.target(0,b),[x,y],1e-10,'Spiral start');
  let residual=0, deviation=0;
  for(let j=0;j<=80;j++) {
    const b=s.first+(s.T-s.first)*j/80, at=t=>s.target(t,b);
    near(at(b),s.hunter(b),0,'Scheduled contact');
    assert.equal(at(b+1e-6),null);
    for(let i=1;i<=300;i++) {
      const t=(b-2e-5)*i/300;
      near(s.hunter(t),[Math.sin(t),1-Math.cos(t)],1e-14,'Circular route');
      near(s.gap(t,b),distance(at(t),s.hunter(t)),1e-13,'Gap');
      residual=Math.max(residual,outward(at,s.hunter,t,.5,1e-5));
      deviation=Math.max(deviation,distance(at(t),fine.target(t,b)));
    }
  }
  assert(residual<2e-8 && deviation<2e-10);
  console.log('Spiral sweep passed. Maximum velocity error',residual);
}

// The only struck point in the first run is (1,0). The two endpoints
// after the wait are distinct one-sided limits, not physical survivors.
{
  let residual=0;
  for(const v of [.1,.25,.5,.7,.8,.9,.95]) {
    const s=opening(v), hit=1/(1-v), T=hit+1/v;
    near(s.hit,hit,1e-13,'Circle contact time');
    near(s.T,T,1e-13,'Wait duration');
    near(s.point(hit,0),s.hunter(hit),1e-13,'Circle contact');
    near(s.hunter(T),[hit,0],1e-13,'Stationary pursuer');
    for(const t of [0,.5*hit,.999*hit]) {
      near(s.point(t,0),[1+v*t,0],1e-13,'Axial trajectory');
      assert(s.point(t,0)[0]>s.hunter(t)[0]);
    }
    for(const a of [.18,.72,Math.PI/2,2.4,Math.PI,5.1,6.12]) {
      const initial=[Math.cos(a),Math.sin(a)], at=t=>s.point(t,a);
      near(at(0),initial,2e-9,'Initial unit circle');
      const [x,y]=runRight(initial,hit,v), r=Math.hypot(x-hit,y);
      near(at(hit),[x,y],2e-8,'Straight run');
      near(at(T),[x+(x-hit)/r,y+y/r],2e-8,'Radial waiting');
      for(const t of [.2*hit,.73*hit,.98*hit,hit+.5/v]) {
        residual=Math.max(residual,outward(at,s.hunter,t,v,1e-3));
      }
    }
    for(const u of [0,.3,1]) {
      const t=hit+u/v, edge=s.front(t);
      const half=u*Math.sqrt(1-v*v);
      near(edge[0],[hit-v*u,half],1e-13,'Upper limit');
      near(edge.at(-1),[hit-v*u,-half],1e-13,'Lower limit');
      near(s.halfGap(t),half,1e-13,'Half gap');
    }
  }
  assert(residual<1e-5,'Opening velocity error '+residual);
  console.log('Opening passed. Maximum velocity error',residual);
}

// Simulate the center and a target under the three physical runs.
function independent(sim,x,y,q) {
  const {R,L,K}=sim;
  const advance=(z,t,Hx,Hy) => integrate(z,t,(_, [a,b]) => {
    const r=Math.hypot(a,b);
    return [.5*a/r-Hx,.5*b/r-Hy];
  });
  const duration1=q<1 ? sim.frame(q).time/R : 2*Math.log(L);
  const p=advance([1+x/R,y/R],duration1,.5,0);
  if(q<1) return [R*(p[0]-1),R*p[1]];
  const turn=z=>advance(z,4*Math.min(1,q-1),.75,-Math.sqrt(7)/4);
  const [a,b]=turn([1,0]), [c,d]=turn(p), r=Math.hypot(a,b);
  const u=R*((c-a)*a+(d-b)*b)/r, w=R*((d-b)*a-(c-a)*b)/r;
  if(q<=2) return [u,w];
  const end=Math.log(1+(q-2)*(K-1));
  return integrate([u,w],end,(t,[X,Y])=>{
    const range=R*r*Math.exp(3*t), full=range+X, rho=Math.hypot(full,Y);
    return [-range*Y*Y/(rho*(rho+full)),range*Y/rho];
  });
}

let previous=Infinity, worstRK=0;
for(const R of [100,1000,10000,100000,1000000]) {
  const sim=getKick(R), first=sim.frame(0), last=sim.frame(3);
  let maxError=0;
  for(let i=-10;i<=10;i++) for(let j=-10;j<=10;j++) {
    const x=i/10, y=j/10;
    near(first.point(x,y),[x,y],1e-12,"initial");
    near(last.point(x,y),last.balanced(x,y),1e-12,"output frame");
    const ideal=[y,-x+.5*y*y];
    near(sim.ideal(x,y),ideal,1e-14,"ideal kick");
    maxError=Math.max(maxError,distance(last.point(x,y),ideal));
  }
  assert(maxError<previous && maxError<1.2/Math.sqrt(R));
  previous=maxError;
  console.log("R="+R+"  maximum error on 441 labels "+maxError.toPrecision(6));
  for(const [x,y] of [[-.8,1],[1,-1],[.32,0],[0,0]]) {
    for(const q of [1,2]) {
      const before=sim.frame(q-1e-10), at=sim.frame(q);
      near(before.point(x,y),at.point(x,y),1e-7,"join");
      near(before.balanced(x,y),at.balanced(x,y),1e-7,"balanced join");
      near(before.world(x,y),at.world(x,y),1e-7*R,"world join");
    }
    for(const q of [.72,1,1.35,1.9,2,2.52,3]){
      const f=sim.frame(q);
      const computed=f.raw(x,y);
      const check=independent(sim,x,y,q);
      const error=distance(computed,check)/f.scale;
      worstRK=Math.max(worstRK,error);
      assert(error<2e-6,"RK4 difference "+error+" at R="+R+" q="+q);
    }
  }
  let lastTime=-1;
  for(let i=0;i<=300;i++) {
    const f=sim.frame(i/100);
    assert(f.time>lastTime);
    lastTime=f.time;
    near(f.point(0,0),[0,0],1e-9,"center");
    if(i%100===0) continue;
    const a=sim.frame(i/100-1e-6), b=sim.frame(i/100+1e-6);
    const dt=b.time-a.time;
    assert(Math.abs(distance(a.hunter,b.hunter)/dt-(f.leg===0 ? .5 : 1))<1e-6);
    assert(Math.abs(distance(a.world(.8,-.9),b.world(.8,-.9))/dt-.5)<1e-6);
  }
}
console.log("Maximum normalized RK4 difference",worstRK);

// Test order and disjointness in the ideal plane, independently of
// physical speed. Compare the margin with the analytic endpoint value.
{
  const a=foldState(0), b=foldState(1), w=Math.exp(-1.6);
  assert(a.margin<0 && !a.ordered && b.margin>0 && b.ordered);
  const width=1.1*Math.sin(2.4*Math.PI*w)+.06*Math.sin(4.8*Math.PI*w)+.6*3.8*w;
  near(b.end,w,1e-14,'Contraction factor');
  near(b.margin,1.53+.6*.62-width,1e-12,'Vertical margin');
  assert.equal(b.lines.length,3);
  const flat=foldState(1,0);
  assert(!flat.ordered && flat.margin>0, 'Separated heights can still contain a fold');
  assert(foldState(1,.9).ordered && foldState(1,.9).margin>0);
  for(const line of b.lines) {
    for(let j=1;j<line.length;j++) assert(line[j][1]>line[j-1][1]);
  }
  for(let i=0;i<2;i++) near(b.bounds[i][0]-b.bounds[i+1][1],b.margin,1e-12,'Fold separation');
  console.log('Shortening passed. Final projection gap',b.margin);
}

// Curved.example_half from the Coq development. Evaluate the rational
// initial arc directly and integrate to the bend without using shape().
{
  let residual=0, previousTime=0;
  const H=finish.hunter;
  near(finish.T,79/31,0,'Exact deadline');
  near(finish.first,1+2*64/213,1e-13,'Earliest contact');
  for(let j=0;j<=40;j++) {
    const k=.25+.25*j/40, A=3*k/(3-2*k-k**4), b=1+2*A;
    const initial=[A*(1/k-k**3)/2,A*k], at=t=>finish.point(t,k);
    assert(b>previousTime);
    previousTime=b;
    near(at(0),initial,1e-9,'Rational arc');
    near(runRight(initial,1,.5),[1,A],1e-10,'Bend by integration');
    near(at(1),[1,A],1e-13,'Bend');
    near(deadline(k),b,1e-13,'Interception time');
    near(at(b),H(b),1e-13,'Exact contact');
    near(finish.front(b)[0],H(b),1e-9,'Leading label');
    for(const t of [.1,.6,.95,1+.4*A,b-1e-3]) {
      residual=Math.max(residual,outward(at,H,t,.5));
      near(distance(velocity(H,t,1e-4),[0,0]),1,1e-10,'Pursuer speed');
    }
  }
  near(previousTime,finish.T,1e-13,'Last contact');
  assert(residual<2e-6,'Finish velocity error '+residual);
  console.log('Two-leg capture passed. Maximum velocity error',residual);
}
console.log('All five atlas models passed.');
