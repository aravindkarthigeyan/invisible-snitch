(** At a crossing strictly before the end of a run, one signed chart
    covers both sides. The value on the axis is auxiliary. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export BackChart BackRoot BackWait BackParam LocalArc.
Local Open Scope R_scope.

Lemma back_component Q (h:back_regular Q) :
  exists d,0<d /\ forall l r,l<=1/2<=r -> l<r -> r-l<d ->
    0<l /\ r<1 /\ RegularParam l r Q /\ IsArc l r Q /\
    Component (arc_image Q l r) /\ ~arc_image Q l r origin.
Proof.
  destruct h as (smooth & nz & v & pos & vel).
  destruct (proj2 (proj1 (smooth 1%nat))) as [u [der _]].
  apply (local_arc Q (1/2) (u (1/2)) v smooth); [lra| |nra|apply nz;lra].
  split;[apply der;lra|exact vel].
Qed.

Definition earlier_axial p T r :=
  ((1+normalized p)*r-(1-(normalized p)^2)*T)/(1-normalized p).

Lemma back_axis_formula p (hp:(2<=p)%nat) T r (hr:0<r)
    (G K:R->R) t (hz:G t=0) (hk:0<K t)
    (eq:(1-normalized p)*K t^(2*p-1+1)+2*remainingB p r 0 T*K t=
       (1+normalized p)*(G t)^2) :
    back_point p G K t=(earlier_axial p T r,0) /\
    back_wait p G K t=(earlier_axial p T r-1,0).
Proof.
  assert (len:length r 0=r).
  { unfold length,length2. replace (r*r+0*0) with (r^2) by ring.
    rewrite sqrt_pow2; lra. }
  unfold remainingB,straightB in eq. rewrite len,hz,pow_add,pow_1 in eq.
  assert (e:-(K t^(2*p-1))/2=earlier_axial p T r).
  { pose proof (normalized_range _ hp).
    apply Rmult_eq_reg_r with (K t*(1-normalized p));[|nra].
    unfold earlier_axial. field_simplify_eq; nra. }
  rewrite (back_point_axis _ _ _ _ hz),(back_wait_axis _ _ _ _ hz hk),e. auto.
Qed.

Definition BackCompletion p (C:Family) T r :=
  exists (P:Path) a delta (q:R->R) (F Q:Path),
    0<a<1 /\ 0<delta /\ P a=(r,0) /\ q (1/2)=a /\
    (forall n,Corder n q) /\ back_regular F /\ back_regular Q /\
    F (1/2)=(earlier_axial p T r,0) /\ Q (1/2)=(earlier_axial p T r-1,0) /\
    (forall t,0<t<1 -> t<>1/2 ->
      C (P (q t)) /\ Y P (q t)<>0 /\
      F t=runEnd p T (P (q t)) /\ Q t=endAfter p T (P (q t)) /\
      postWait p T C (Q t)) /\
    (forall x,Rabs(x-a)<delta -> x<>a -> exists t,0<t<1 /\ t<>1/2 /\ q t=x).

Theorem smooth_earlier p (hp:(2<=p)%nat) C (good:GoodFamily 0 C)
    r (hr:0<r) (hit:C (r,0)) T (late:cutTime p r<T) : BackCompletion p C T r.
Proof.
  destruct (back_param C good r hr hit p hp T late)
    as (P & a & e & delta & q & ha & he & hd & axis & mid & _ & _ & sm & data & cov).
  set (x:=fun t=>X P (q t)). set (y:=fun t=>Y P (q t)).
  assert (hx:forall n,Corder n x) by (intro n;exact (proj1 (proj2 (sm n)))).
  assert (hy:forall n,Corder n y) by (intro n;exact (proj2 (proj2 (sm n)))).
  assert (px:forall t,0<t<1 -> 0<x t)
    by (intros t ht;exact (proj1 (proj2 (proj2 (data t ht))))).
  destruct (back_G_smooth p hp e he x y hx hy px
    (fun t ht=>proj1 (proj2 (proj2 (proj2 (data t ht))))))
    as (G & sg & zero & (d & pd & gd) & physical).
  set (b:=fun t=>remainingB p (x t) (y t) T).
  assert (sb:forall n,Corder n b).
  { intro n. unfold b,remainingB,straightB. apply corder_minus; [|apply corder_const].
    apply corder_plus; [apply hx|]. apply corder_mult; [apply corder_const|].
    apply corder_length;auto. }
  assert (neg:forall t,0<t<1 -> b t<0)
    by (intros t ht;exact (proj2 (proj2 (proj2 (proj2 (data t ht)))))).
  set (v:=normalized p). set (n:=(2*p-1)%nat).
  assert (hn:(1<=n)%nat) by (unfold n;lia).
  assert (pv:0<v<1) by (apply normalized_range;exact hp).
  assert (pc:0<1-v) by lra.
  set (K:=fun t=>backRoot n v (1-v) (b t) (G t)).
  assert (sk:forall j,Corder j K) by
    exact (backRoot_smooth n v (1-v) b G hn (proj1 pv) pc neg sb sg).
  assert (pk:forall t,0<t<1 -> 0<K t).
  { intros t ht. apply backRoot_pos; [exact hn|lra|exact pc|apply neg;exact ht]. }
  assert (root:forall t,0<t<1 ->
    (1-v)*K t^(n+1)+2*b t*K t=(1+v)*(G t)^2).
  { intros t ht. exact (backRoot_eq _ _ _ _ _ hn (proj1 pv) pc (neg t ht)). }
  destruct (back_wait_regular p hp G K sg sk pk zero d pd gd) as [rf rq].
  pose proof (root (1/2) ltac:(lra)) as eq.
  unfold b,x,y,X,Y in eq. rewrite mid,axis in eq. cbn [fst snd] in eq.
  destruct (back_axis_formula p hp T r hr G K (1/2) zero (pk (1/2) ltac:(lra)) eq)
    as [af aq].
  exists P,a,delta,q,(back_point p G K),(back_wait p G K).
  split; [exact ha|]. split; [exact hd|]. split; [exact axis|]. split; [exact mid|].
  split; [intro j;exact (proj1 (sm j))|]. split; [exact rf|]. split; [exact rq|].
  split; [exact af|]. split; [exact aq|]. split; [|exact cov].
  intros t ht ne. destruct (physical t ht ne) as [nz get].
  pose proof (proj1 (proj2 (data t ht))) as mem.
  assert (ef:back_point p G K t=runEnd p T (P (q t))).
  { pose proof (root _ ht) as er. rewrite get in er.
    rewrite (surjective_pairing (P (q t))).
    change (backPoint p (G t) (K t)=runEnd p T (x t,y t)).
    rewrite get. symmetry. exact (back_chart _ hp _ _ _ _ nz (pk _ ht) er). }
  assert (eqw:back_wait p G K t=endAfter p T (P (q t))).
  { unfold back_wait,endAfter. now rewrite ef. }
  split; [exact mem|]. split; [exact nz|]. split; [exact ef|]. split; [exact eqw|].
  pose proof (cutTime_pos _ hp _ hr).
  apply (proj2 (postWait_iff _ hp T ltac:(lra) C _)).
  exists (P (q t)). split; [exact mem|]. split; [intros [h _];exact (nz h)|exact eqw].
Qed.
