//! Round 23. Fixed point interval arithmetic, dyadic scale 2^36.
//! rustc --edition=2021 -O -C overflow-checks=yes turn23.rs -o turn23
//! Run the result. Only integers are used. No external crates.
use std::ops::{Add, Sub, Mul, Neg, Div};
use std::cmp::{min, max};

const D:i64=1<<36;
#[derive(Clone,Copy,Debug)]
struct I(i64,i64);
fn k(a:i64)->I { I(D*a,D*a) }
fn fit(a:i128)->i64 { assert!(a>=i64::MIN as i128 && a<=i64::MAX as i128); a as i64 }
fn floor(a:i128,b:i128)->i64 { fit(a.div_euclid(b)) }
fn ceil(a:i128,b:i128)->i64 { -floor(-a,b) }
fn rat(a:i64,b:i64)->I {
    assert!(b>0);
    let x=(a as i128)*(D as i128);
    I(floor(x,b as i128),ceil(x,b as i128))
}
impl Add for I {
    type Output=I;
    fn add(self,b:I)->I { I(self.0+b.0,self.1+b.1) }
}
impl Neg for I {
    type Output=I;
    fn neg(self)->I { I(-self.1,-self.0) }
}
impl Sub for I {
    type Output=I;
    fn sub(self,b:I)->I { self+(-b) }
}
impl Mul for I {
    type Output=I;
    fn mul(self,b:I)->I {
        let a=self.0 as i128;
        let d=self.1 as i128;
        let x=b.0 as i128;
        let z=b.1 as i128;
        let l=min(min(a*x,a*z),min(d*x,d*z));
        let h=max(max(a*x,a*z),max(d*x,d*z));
        I(fit(l>>36),fit(-((-h)>>36)))
    }
}
impl Div for I {
    type Output=I;
    fn div(self,b:I)->I {
        assert!(b.0>0);
        let r=I(floor(1<<72,b.1 as i128),ceil(1<<72,b.0 as i128));
        self*r
    }
}
impl I {
    fn sq(self)->I {
        let z=self*self;
        I(max(0,z.0),z.1)
    }
    fn root(self)->I {
        // Used only on quantities known independently to be nonnegative.
        assert!(self.1>=0);
        let f=|a:i64| fit(((max(0,a) as i128)<<36).isqrt());
        I(f(self.0),f(self.1)+1)
    }
    fn lo(self)->I { I(self.0,self.0) }
    fn hi(self)->I { I(self.1,self.1) }
    fn mid(self)->i64 { (self.0+self.1)/2 }
    fn cap(self,a:i64,b:i64)->I {
        let r=I(max(a,self.0),min(b,self.1));
        assert!(r.0<=r.1);
        r
    }
}
// 2 times arctan(y sin(beta)/(1-y q)) divided by sin(beta).
// Its integral representation is increasing in q and y.
// Halving the angle twice before using an alternating series.
fn corner(q:I,y:I)->I {
    let b=y/(k(1)-y*q);
    let w=b.sq()*(k(1)-q.sq());
    let a=k(1)+(k(1)+w).root();
    let u=w/a.sq();
    let c=k(1)+(k(1)+u).root();
    let z=u/c.sq();
    assert!(z.0>=0 && z.1<D/4);
    let mut r=rat(1,21);
    for j in (0..10).rev() { r=rat(1,2*j+1)-z*r }
    // Upper sum through degree 10, lower sum through degree 9.
    let z5=z.sq().sq()*z;
    I(r.0-(z5.sq()*rat(1,21)).1,r.1)*k(8)*b/(a*c)
}
fn poly(q:I,s:I,a:i64,b:i64,c:i64,d:i64)->(I,I) {
    let f=(k(a)+q*(k(b)+q*(k(c)+q*k(d))))*rat(1,100);
    let df=(k(b)+q*(k(2*c)+q*k(3*d)))*rat(1,100);
    (f,k(2)*q*f-s.sq()*df)
}
fn coords(sign:i64,x:I)->(I,I) {
    let pair=|a:I| {
        let d=k(1)+a.sq();
        ((k(1)-a.sq())/d,k(2)*a/d)
    };
    let (u,v)=pair(x.lo());
    let (w,z)=pair(x.hi());
    (k(sign)*I(w.0,u.1).cap(0,D),I(v.0,z.1).cap(0,D))
}
fn test(sign:i64,x:I,y:I,r:I)->bool {
    let (q,s)=coords(sign,x);
    let (t0,t)=coords(1,y);
    // t0 = sqrt(1-t^2), t=D_pair/(r_i+r_j)
    if (t*(q+rat(2,7))).0>D { return true }
    if (k(1)-y*q).0<D/8 { return false }
    let mh=I(corner(q.lo(),y.lo()).0,corner(q.hi(),y.hi()).1);
    let (f,u)=poly(q,s,61,25,54,38);
    let (g,w)=poly(q,s,41,15,50,0);
    let m=(k(1)+q*t).cap(0,2*D);
    let j=(k(1)-q*t).cap(0,2*D);
    if j.0==0 { return false }
    let h=(m*j).root().cap(0,D);
    let p=q*s;
    let c=if h.0>0 { (p/h).cap(-D,D) } else if sign>0 { I(0,D) } else { I(-D,0) };
    let al=m*(f-g);
    let cross=(m/j).root()*t0*(f-g);
    let base=g-w*mh-k(5)/(k(1)-p)-r;
    for n in [0,1,2] {
        let rf=if n==1 { f } else { f*rat(3,5) };
        let (a,b,cost)=if n==0 {
            (base,k(0),m*s.sq()*f.sq()*rat(1,2))
        } else {
            let l=rat(59,50)*u;
            (base+rf*s*l*rat(1,2),j*l.sq()*rat(1,4),m*s.sq()*rf.sq()*rat(1,4))
        };
        let left=k(5)+g*t0*p-a*p-cost-b*(k(1)+c.sq());
        let right=a*h+k(2)*b*c;
        if left.0<=0 || left.sq().0 < (al.sq()+right.sq()+k(2)*cross*right).1 {
            return false
        }
    }
    true
}
fn check(sign:i64,x:I,y:I,r:I,depth:u32)->u64 {
    if test(sign,x,y,r) { return 1 }
    assert!(depth>0,"unresolved {} {:?} {:?} {:?}",sign,x,y,r);
    if x.1-x.0>=y.1-y.0 {
        let a=x.mid();
        check(sign,I(x.0,a),y,r,depth-1)+check(sign,I(a,x.1),y,r,depth-1)
    } else {
        let a=y.mid();
        check(sign,x,I(y.0,a),r,depth-1)+check(sign,x,I(a,y.1),r,depth-1)
    }
}
// Extra initial boundary term when starting from a last antipodal event.
fn antipode() {
    let mut acc=k(0);
    let mut least=i64::MAX;
    for ix in 0..8192 {
        let (sign,z)=if ix<4096 {(1,ix)} else {(-1,12287-ix)};
        let x=(z%4096) as i64;
        let (q,s)=coords(sign,I(x*(D/4096),(x+1)*(D/4096)));
        let r=rat(R[z/16],1000);
        let diff=r*s.sq()*rat(1,2048)/(k(1)+I(x*(D/4096),(x+1)*(D/4096)).sq());
        if q.0<=rat(72,100).1 {
            let partial=acc+I(0,D)*diff;
            let (f,_)=poly(q,s,61,25,54,38);
            let (g,_)=poly(q,s,41,15,50,0);
            let shift=if sign>0 { rat(3,2)+q } else { s };
            let lhs=partial+s.sq()*(g*shift-rat(51,100)*f);
            least=min(least,lhs.0);
        }
        acc=acc+diff;
    }
    println!("Antipodal lower bound {least} / {D}.");
    assert!(least>rat(74,100).1);
}
fn main() {
    antipode();
    let mut count=0;
    let mut total=k(0);
    for i in 0..512 {
        let sign=if i<256 {1} else {-1};
        let a=(i%256) as i64;
        let x=I(a*(D/256),(a+1)*(D/256));
        let r=rat(R[i],1000);
        count+=check(sign,x,I(0,D),r,37);
        // Integral of J(beta) d beta by x=tan(beta/2) or cot(beta/2)
        for z in 0..16 {
            let w=I(x.0+z*(D/4096),x.0+(z+1)*(D/4096));
            let (_,s)=coords(sign,w);
            total=total+r*s.sq()*rat(1,2048)/(k(1)+w.sq());
        }
    }
    println!("{count} interval boxes verified. Integral in [{},{}] / {D}.",total.0,total.1);
    assert!(total.0>rat(74,100).1);
}

const R:[i64;512]=[
    -2649, -2644, -2576, -2506, -2434, -2361, -2286, -2209, -2131, -2051, -1970, -1888, -1804, -1720, -1635, -1549,
    -1462, -1374, -1286, -1198, -1109, -1020, -931, -841, -752, -663, -574, -486, -397, -310, -223, -136,
    -50, 35, 119, 202, 285, 366, 446, 525, 603, 679, 754, 828, 900, 971, 1041, 1109,
    1175, 1240, 1303, 1364, 1424, 1482, 1539, 1594, 1647, 1698, 1748, 1796, 1842, 1886, 1929, 1970,
    2009, 2046, 2052, 2046, 2040, 2033, 2026, 2019, 2011, 2003, 1994, 1986, 1977, 1967, 1958, 1947,
    1937, 1927, 1916, 1904, 1893, 1881, 1869, 1857, 1845, 1832, 1819, 1806, 1793, 1779, 1765, 1751,
    1737, 1723, 1708, 1694, 1679, 1664, 1649, 1634, 1619, 1604, 1589, 1573, 1558, 1543, 1527, 1512,
    1497, 1481, 1466, 1451, 1435, 1420, 1405, 1390, 1374, 1359, 1344, 1329, 1315, 1300, 1285, 1270,
    1256, 1242, 1227, 1213, 1199, 1185, 1172, 1158, 1144, 1131, 1118, 1105, 1092, 1079, 1066, 1054,
    1041, 1029, 1017, 1005, 993, 982, 970, 959, 947, 936, 925, 914, 904, 893, 883, 873,
    863, 853, 843, 833, 823, 814, 804, 795, 786, 777, 769, 760, 751, 743, 735, 727,
    719, 711, 703, 696, 688, 681, 674, 667, 660, 653, 646, 640, 633, 627, 620, 614,
    606, 598, 589, 581, 574, 566, 559, 553, 546, 540, 534, 528, 523, 518, 513, 508,
    503, 499, 494, 490, 486, 482, 479, 475, 472, 469, 466, 463, 460, 457, 455, 452,
    450, 447, 445, 443, 441, 439, 437, 435, 434, 431, 429, 426, 422, 418, 414, 411,
    407, 403, 400, 396, 393, 390, 386, 383, 380, 376, 373, 370, 367, 364, 361, 356,
    79, 74, 65, 56, 47, 38, 29, 20, 11, 2, -7, -16, -24, -33, -41, -50,
    -58, -66, -75, -83, -91, -99, -107, -114, -122, -130, -137, -145, -152, -159, -166, -174,
    -180, -187, -194, -201, -207, -214, -220, -226, -232, -238, -243, -249, -254, -260, -265, -270,
    -275, -279, -284, -288, -292, -296, -300, -304, -307, -310, -314, -316, -319, -322, -324, -326,
    -328, -330, -332, -333, -334, -335, -336, -336, -337, -337, -337, -337, -337, -337, -336, -336,
    -335, -334, -333, -331, -330, -328, -326, -324, -322, -320, -317, -314, -311, -308, -305, -302,
    -298, -294, -291, -287, -282, -278, -274, -269, -265, -260, -255, -251, -246, -241, -235, -230,
    -225, -220, -214, -209, -203, -197, -192, -186, -180, -175, -169, -163, -157, -151, -145, -139,
    -133, -128, -122, -116, -110, -104, -98, -92, -86, -80, -75, -69, -63, -57, -52, -46,
    -40, -35, -29, -24, -18, -13, -7, -2, 3, 8, 14, 19, 24, 29, 34, 39,
    44, 49, 53, 58, 63, 67, 72, 76, 81, 85, 90, 94, 98, 103, 107, 111,
    115, 119, 123, 127, 131, 135, 138, 142, 146, 149, 153, 157, 160, 164, 167, 171,
    174, 177, 181, 184, 187, 190, 194, 197, 200, 203, 206, 209, 212, 215, 218, 221,
    224, 227, 230, 233, 236, 239, 242, 244, 247, 250, 253, 256, 258, 261, 264, 267,
    269, 272, 275, 278, 280, 283, 286, 289, 291, 294, 297, 299, 302, 305, 308, 310,
    313, 316, 319, 321, 324, 327, 330, 333, 335, 338, 341, 344, 347, 350, 352, 350,
];
