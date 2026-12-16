(** The two charts at the opening share the same clock on the whole
    physical subarc. Only the orientations and the signs are opposite. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export LoopCompression EndpointChart.
Local Open Scope R_scope.

Definition slowedLoop p (P:Path) : Path := fun t=>P (loopClock p t).

Lemma slowed_smooth p (hp:(2<=p)%nat) P
    (reg:RegularParam (1/4) (3/4) P) n :
    Corder n (X (slowedLoop p P)) /\ Corder n (Y (slowedLoop p P)).
Proof.
  exact (conj (corder_comp n (X P) _ (proj1 (proj1 reg n))
                   (loopClock_order p hp n) (loopClock_range p hp))
              (corder_comp n (Y P) _ (proj2 (proj1 reg n))
                   (loopClock_order p hp n) (loopClock_range p hp))).
Qed.

Lemma slowed_velocity p (hp:(2<=p)%nat) P t u v (ht:0<t<1)
    (vel:Velocity P (loopClock p t) u v) :
    Velocity (slowedLoop p P) t (u*loopRate p t) (v*loopRate p t).
Proof.
  pose proof (loopClock_D p hp _ ht) as dt.
  exact (conj (derivable_pt_lim_comp _ _ _ _ _ dt (proj1 vel))
              (derivable_pt_lim_comp _ _ _ _ _ dt (proj2 vel))).
Qed.

Lemma slowed_regular p (hp:(2<=p)%nat) P
    (reg:RegularParam (1/4) (3/4) P) t (ht:1/4<t<3/4) :
    exists u v, Velocity (slowedLoop p P) t u v /\ 0<u*u+v*v.
Proof.
  pose proof (loopClock_mapped p hp t ht).
  destruct (proj2 reg (loopClock p t) ltac:(lra)) as (u & v & vel & nz).
  pose proof (slowed_velocity p hp P t u v ltac:(lra) vel) as d.
  eexists _,_. split; [exact d|].
  replace (u*loopRate p t*(u*loopRate p t)+v*loopRate p t*(v*loopRate p t))
    with ((u*u+v*v)*loopRate p t^2) by ring.
  apply Rmult_lt_0_compat; [exact nz|apply pow_lt,loopRate_pos;assumption].
Qed.

Definition seam_chart p P d a j s :=
    exists (Q:Path) b, 0<b /\
      Q a=cut_end (normalized p) (s*j) /\
      (exists u v,Velocity Q a u v /\ 0<u*u+v*v) /\
      (forall t,0<j*(t-a)<b -> Q t=endAfter p (cutTime p d) (slowedLoop p P t)) /\
      (forall t,Rabs (t-a)<b -> forall n,exists w,0<w /\ path_extension n Q t w).

Lemma opening_chart p (hp:(2<=p)%nat) P d a j s w
    (reg:RegularParam (1/4) (3/4) P)
    (side:(a=1/4 /\ j=1) \/ (a=3/4 /\ j= -1))
    (hd:0<d) (axis:P a=(d,0)) (hs:s*s=1) (orient:0<s*w)
    (dy:derivable_pt_lim (Y P) a w) : seam_chart p P d a j s.
Proof.
  assert (ha:0<a<1 /\ 1/4<=a<=3/4 /\ j*j=1) by
     (destruct side as [[-> ->]|[-> ->]];repeat split;lra).
  assert (mid:loopClock p a=a /\ loopRate p a=0).
  { destruct (loopClock_ends p hp),(loopRate_flat p hp).
    destruct side as [[-> _]|[-> _]];auto. }
  assert (xz:X (slowedLoop p P) a=d) by
    (unfold X,slowedLoop;now rewrite (proj1 mid),axis).
  assert (yz:Y (slowedLoop p P) a=0) by
    (unfold Y,slowedLoop;now rewrite (proj1 mid),axis).
  assert (flat:Velocity (slowedLoop p P) a 0 0).
  { destruct (proj2 reg (loopClock p a) ltac:(lra)) as (u & v & vel & _).
    pose proof (slowed_velocity p hp P a u v (proj1 ha) vel) as h.
    rewrite (proj2 mid),!Rmult_0_r in h. exact h. }
  destruct (divide_interior (Y P) a (fun n=>proj2 (proj1 reg n)) (proj1 ha))
    as (g & smooth & eq & der).
  assert (w0:g a=w) by exact (uniqueness_limite _ _ _ _ der dy).
  set (h:=fun t=> (j/2)/loopDen p t*g (loopClock p t)).
  assert (ch:forall n,Corder n h).
  { intro n. unfold h. apply corder_mult.
    - apply corder_div; [apply corder_const|apply loopDen_order|].
      intros t ht. pose proof (loopDen_pos p hp t ht). lra.
    - exact (corder_comp n g _ (smooth n) (loopClock_order p hp n) (loopClock_range p hp)). }
  assert (ph:0<s*j*h a).
  { unfold h. rewrite (proj1 mid),w0.
    pose proof (loopDen_pos p hp _ (proj1 ha)).
    replace (s*j*(j/2/loopDen p a*w)) with (j*j*(s*w)/(2*loopDen p a)) by (field;lra).
    rewrite (proj2 (proj2 ha)),Rmult_1_l. apply Rdiv_lt_0_compat;lra. }
  assert (fact:forall t,0<t<1 -> Y (slowedLoop p P) t=(j*(t-a))^p*h t).
  { intros t ht. specialize (eq _ (loopClock_range p hp t ht)).
    assert (ya:Y P a=0) by (unfold Y;now rewrite axis).
    rewrite ya,Rminus_0_r in eq.
    change (Y P (loopClock p t)=(j*(t-a))^p*h t). rewrite eq.
    assert (id:loopClock p t-a=(j*(t-a))^p*((j/2)/loopDen p t)).
    { pose proof (loopDen_pos p hp t ht). unfold loopClock.
      destruct side as [[-> ->]|[-> ->]].
      - rewrite Rmult_1_l. field;lra.
      - replace (-1*(t-3/4)) with (3/4-t) by ring.
        field_simplify_eq;[unfold loopDen;ring|lra]. }
    rewrite id. unfold h. ring. }
  pose proof (proj2 (proj2 ha)) as hj.
  assert (sj:s*j*(s*j)=1) by (replace (s*j*(s*j)) with (s*s*(j*j)) by ring; nra).
  pose proof (endpoint_chart p hp (slowedLoop p P) _ (proj1 ha) _ _ sj hj (slowed_smooth p hp _ reg)
    ltac:(lra) yz flat h ch ph fact) as chart.
  rewrite xz in chart. exact chart.
Qed.

Lemma period_covers P l r (hl:0<l) (lr:l<r) (hr:r<1) (loop:IsLoop l r P) t (ht:0<t<1) :
    exists x,l<=x<=r /\ P t=P x.
Proof.
  set (h:=r-l). assert (ph:0<h) by (unfold h;lra).
  destruct (archimed_cor1 h ph) as (N & large & pos).
  assert (big:1<INR N*h).
  { pose proof (lt_0_INR _ pos). replace 1 with (INR N*/INR N) by (field;lra).
    apply Rmult_lt_compat_l;assumption. }
  assert (left:forall k u,0<u<1 -> l-INR k*h<=u<=r+INR k*h ->
      exists x,l<=x<=r /\ P u=P x).
  { induction k as [|k ih]; intros u hu bound.
    - change (l-0*h<=u<=r+0*h) in bound. exists u. split;[lra|reflexivity].
    - rewrite S_INR in bound. pose proof (pos_INR k). destruct (Rlt_dec u l) as [low|ge].
      + destruct (ih (u+h) ltac:(unfold h in *;nra) ltac:(unfold h in *;nra))
          as (x & hx & eq).
        exists x. split;[exact hx|]. rewrite <-eq. symmetry. apply (proj2 loop);unfold h in *;lra.
      + destruct (Rlt_dec r u) as [high|le].
        * destruct (ih (u-h) ltac:(unfold h in *;nra) ltac:(unfold h in *;nra))
            as (x & hx & eq).
          exists x. split;[exact hx|]. rewrite <-eq.
          replace u with (u-h+(r-l)) at 1 by (unfold h;ring).
          apply (proj2 loop);unfold h in *;lra.
        * exists u. split;[lra|reflexivity]. }
  apply (left N t ht). lra.
Qed.
