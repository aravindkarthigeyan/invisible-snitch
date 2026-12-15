(** Explicit Taylor bounds for the offset field, curves.tex (3).
    The input box is max(|x|,|y|) <= M <= r/2. We first estimate
    the dimensionless residual for u=x/r, v=y/r. The physical error
    is r times this residual. The two factors of r cancel when
    differentiating with respect to the offset. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export FrameDef.
From Snitch Require Import Model Geometry Joint.
Local Open Scope R_scope.

Definition frameRX beta r x y := frameX beta r x y - (beta*y-y^2/(2*r)).
Definition frameRY beta r x y := frameY beta r x y - (-beta*x+y-x*y/r).

Definition unitD u v := range (1+u) v.
Definition errX u v := (1+u)/unitD u v-1+v^2/2.
Definition errY u v := v/unitD u v-v+u*v.

(** The residual derivative is symmetric. *)
Definition errXX u v := v^2 / unitD u v^3.
Definition errXY u v := v*(1-(1+u)/unitD u v^3).
Definition errYY u v := 1/unitD u v-1+u - v^2 / unitD u v^3.

Lemma unitD_sq u v : unitD u v^2 = (1+u)^2 + v^2.
Proof. exact (range_sq (1+u) v). Qed.

Lemma unitD_low u v : 1+u <= unitD u v.
Proof.
  pose proof (unitD_sq u v). assert (0<=unitD u v) by apply sqrt_pos.
  pose proof (pow2_ge_0 v). nra.
Qed.

Lemma frame_abs_le_inv x m (h:Rabs x<=m) : -m<=x<=m.
Proof. unfold Rabs in h. destruct Rcase_abs; lra. Qed.

Lemma unitD_gap u v m (hm:0<=m<=1/2) (hu:Rabs u<=m) (hv:Rabs v<=m) :
    1/2<=unitD u v /\ 0<=unitD u v-(1+u)<=m^2 /\ Rabs(unitD u v-1)<=2*m.
Proof.
  pose proof (unitD_low u v) as hl.
  apply frame_abs_le_inv in hu. apply frame_abs_le_inv in hv.
  assert (h1:1/2<=unitD u v) by lra.
  assert (hs:(unitD u v-(1+u))*(unitD u v+(1+u))=v^2).
  { pose proof (unitD_sq u v). nra. }
  assert (h2:unitD u v-(1+u)<=m^2).
  { pose proof (Rmult_le_compat_l (unitD u v-(1+u)) 1 (unitD u v+(1+u)) ltac:(lra) ltac:(lra)).
    nra. }
  split; [exact h1|]. split; [lra|apply Rabs_le; nra].
Qed.

Lemma frame_abs_mult a b A B (ha:Rabs a<=A) (hb:Rabs b<=B) :
    Rabs (a*b)<=A*B.
Proof.
  rewrite Rabs_mult. apply Rmult_le_compat; [apply Rabs_pos|apply Rabs_pos|exact ha|exact hb].
Qed.
Lemma frame_abs_add a b A B (ha:Rabs a<=A) (hb:Rabs b<=B) :
    Rabs (a+b)<=A+B.
Proof. eapply Rle_trans; [apply Rabs_triang|lra]. Qed.
Lemma frame_abs_sub a b A B (ha:Rabs a<=A) (hb:Rabs b<=B) :
    Rabs (a-b)<=A+B.
Proof. unfold Rminus. apply frame_abs_add; [exact ha|now rewrite Rabs_Ropp]. Qed.

Lemma frame_inv_small u v m (hm:0<=m<=1/2) (hu:Rabs u<=m) (hv:Rabs v<=m) :
    0</unitD u v<=2 /\ Rabs (1- /unitD u v)<=4*m.
Proof.
  destruct (unitD_gap _ _ _ hm hu hv) as [hd [_ gap]].
  set (d:=unitD u v) in *.
  assert (h:0</d<=2).
  { split; [apply Rinv_0_lt_compat;lra|].
    apply Rmult_le_reg_r with d; [lra|]. rewrite Rinv_l by lra. lra. }
  split; [exact h|].
  replace (1- /d) with ((d-1)* /d) by (field;lra).
  replace (4*m) with ((2*m)*2) by ring.
  apply frame_abs_mult; [exact gap|rewrite Rabs_right by lra;lra].
Qed.

Lemma frame_inv_quad u v m (hm:0<=m<=1/2) (hu:Rabs u<=m) (hv:Rabs v<=m) :
    Rabs (1/unitD u v-1+u)<=6*m^2.
Proof.
  destruct (unitD_gap _ _ _ hm hu hv) as [hd [hdelta _]].
  destruct (frame_inv_small _ _ _ hm hu hv) as [hi hl].
  set (d:=unitD u v) in *.
  replace (1/d-1+u) with (u*(1- /d) - (d-(1+u))* /d) by (field;lra).
  replace (6*m^2) with (m*(4*m)+m^2*2) by ring.
  apply frame_abs_sub; apply frame_abs_mult; try assumption;
     rewrite Rabs_right by lra; lra.
Qed.

Lemma frame_cubic u v m (hm:0<=m<=1/2) (hu:Rabs u<=m) (hv:Rabs v<=m) :
    Rabs (errX u v)<=6*m^3 /\ Rabs (errY u v)<=6*m^3.
Proof.
  destruct (unitD_gap _ _ _ hm hu hv) as [hd [hdelta hl]].
  destruct (frame_inv_small _ _ _ hm hu hv) as [hi he].
  pose proof (frame_inv_quad _ _ _ hm hu hv) as hq.
  pose proof (frame_abs_le_inv _ _ hu) as hu'.
  pose proof (frame_abs_le_inv _ _ hv) as hv'.
  pose proof (unitD_sq u v) as sq.
  unfold errX,errY. set (d:=unitD u v) in *.
  split.
  - assert (h:(1+u)/d-1= -v^2/(d*(d+(1+u)))).
    { replace (v^2) with (d^2-(1+u)^2) by lra. field; lra. }
    rewrite h.
    replace (-v^2/(d*(d+(1+u)))+v^2/2)
      with (v^2*((d-1)+u+2*(1- /d))/(2*(d+(1+u)))) by (field;lra).
    assert (bound:Rabs ((d-1)+u+2*(1- /d))<=12*m).
    { apply frame_abs_le_inv in hl. apply frame_abs_le_inv in he. apply Rabs_le; lra. }
    assert (b:Rabs (v^2)<=m^2) by (rewrite Rabs_pos_eq by apply pow2_ge_0;nra).
    pose proof (frame_abs_mult _ _ _ _ b bound) as hh.
    unfold Rdiv. rewrite Rabs_mult,Rabs_inv,Rabs_pos_eq with (x:=2*(d+(1+u))) by lra.
    apply Rmult_le_reg_r with (2*(d+(1+u))); [lra|].
    rewrite Rmult_assoc, Rinv_l by lra. rewrite Rmult_1_r.
    assert (0<=6*m^3) by (apply Rmult_le_pos; [lra|apply pow_le;lra]).
    pose proof (Rmult_le_compat_l (6*m^3) 2 (2*(d+(1+u))) H ltac:(lra)).
    nra.
  - replace (v/d-v+u*v) with (v*(1/d-1+u)) by (unfold Rdiv;ring).
    replace (6*m^3) with (m*(6*m^2)) by ring.
    apply frame_abs_mult; assumption.
Qed.

Lemma frame_jacobian u v m (hm:0<=m<=1/2) (hu:Rabs u<=m) (hv:Rabs v<=m) :
    Rabs (errXX u v)<=16*m^2 /\ Rabs (errXY u v)<=16*m^2 /\
    Rabs (errYY u v)<=16*m^2.
Proof.
  destruct (unitD_gap _ _ _ hm hu hv) as [hd [hdelta hl]].
  destruct (frame_inv_small _ _ _ hm hu hv) as [hi he].
  pose proof (frame_inv_quad _ _ _ hm hu hv) as hq.
  pose proof (frame_abs_le_inv _ _ hv) as hv'.
  unfold errXX,errXY,errYY. set (d:=unitD u v) in *.
  assert (h3:Rabs (/ (d^3))<=8).
  { replace (/ (d^3)) with ((/d)^3) by (field;lra).
    rewrite Rabs_pos_eq by (apply pow_le;lra).
    replace 8 with ((2:R)^3) by ring. apply pow_incr. lra. }
  assert (hxx:Rabs(v^2/d^3)<=m^2*8).
  { apply frame_abs_mult; [rewrite Rabs_pos_eq by apply pow2_ge_0;nra|exact h3]. }
  split; [nra|]. split.
  - replace (16*m^2) with (m*(16*m)) by ring. apply frame_abs_mult; [exact hv|].
    replace (1-(1+u)/d^3) with ((1- /d)*(1+ /d)+(d-(1+u))*/(d^3))
      by (field;lra).
    eapply Rle_trans with (4*m*3+m^2*8); [|nra].
    apply frame_abs_add; apply frame_abs_mult; try assumption;
      rewrite Rabs_pos_eq by lra; lra.
  - eapply Rle_trans; [exact (frame_abs_sub _ _ _ _ hq hxx)|nra].
Qed.

(** A derivative along any differentiable offset curve computes the
    action of the error matrix on its tangent. *)
Lemma frame_unit_deriv (u v:R->R) t du dv
    (hu:derivable_pt_lim u t du) (hv:derivable_pt_lim v t dv)
    (hl:0<unitD (u t) (v t)) :
  derivable_pt_lim (fun s=>errX (u s) (v s)) t
    (errXX (u t) (v t)*du+errXY (u t) (v t)*dv) /\
  derivable_pt_lim (fun s=>errY (u s) (v s)) t
    (errXY (u t) (v t)*du+errYY (u t) (v t)*dv).
Proof.
  assert (ha:derivable_pt_lim (fun s=>1+u s) t du).
  { pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const 1 t) hu).
    rewrite Rplus_0_l in H. exact H. }
  pose proof (range_D (fun s=>1+u s) v t du dv hl ha hv) as hd.
  pose proof (derivable_pt_lim_div _ _ _ _ _ ha hd (Rgt_not_eq _ _ hl)) as dx.
  pose proof (derivable_pt_lim_div _ _ _ _ _ hv hd (Rgt_not_eq _ _ hl)) as dy.
  pose proof (unitD_sq (u t) (v t)) as E.
  fold (unitD (u t) (v t)) in dx,dy.
  set (d:=unitD (u t) (v t)) in *.
  assert (ax:derivable_pt_lim (fun s=>(1+u s)/unitD (u s) (v s)) t
       ((v t^2*du-(1+u t)*v t*dv)/d^3)).
  { replace ((v t^2*du-(1+u t)*v t*dv)/d^3)
      with ((du*d-((1+u t)*du+v t*dv)/d*(1+u t))/(d*d)).
    - exact dx.
    - replace (v t^2) with (d^2-(1+u t)^2) by lra. field; lra. }
  assert (ay:derivable_pt_lim (fun s=>v s/unitD (u s) (v s)) t
       (dv/d-((1+u t)*du+v t*dv)*v t/d^3)).
  { replace (dv/d-((1+u t)*du+v t*dv)*v t/d^3)
      with ((dv*d-((1+u t)*du+v t*dv)/d*v t)/(d*d)) by (field;lra).
    exact dy. }
  split.
  - pose proof (derivable_pt_lim_comp _ _ _ _ _ hv (derivable_pt_lim_pow (v t) 2)) as h2.
    pose proof (derivable_pt_lim_plus _ _ _ _ _
      (derivable_pt_lim_minus _ _ _ _ _ ax (derivable_pt_lim_const 1 t))
      (derivable_pt_lim_div_scal _ _ _ 2 h2)) as H.
    unfold errXX,errXY. fold d.
    replace (v t^2/d^3*du+v t*(1-(1+u t)/d^3)*dv)
      with ((v t^2*du-(1+u t)*v t*dv)/d^3-0+
              INR 2*v t^(Nat.pred 2)*dv/2) by (simpl; field; lra). exact H.
  - pose proof (derivable_pt_lim_plus _ _ _ _ _
     (derivable_pt_lim_minus _ _ _ _ _ ay hv)
     (derivable_pt_lim_mult _ _ _ _ _ hu hv)) as H.
    unfold errXY,errYY. fold d.
    replace (v t*(1-(1+u t)/d^3)*du+(1/d-1+u t-v t^2/d^3)*dv)
      with (dv/d-((1+u t)*du+v t*dv)*v t/d^3 - dv + (du*v t+u t*dv))
      by (field;lra). exact H.
Qed.

Lemma frame_rescale beta r x y (hr:0<r) (hu:0<1+x/r) :
    frameRX beta r x y=r*errX (x/r) (y/r) /\
    frameRY beta r x y=r*errY (x/r) (y/r).
Proof.
  pose proof (unitD_low (x/r) (y/r)) as hd.
  pose proof (unitD_sq (x/r) (y/r)) as E.
  unfold frameRX,frameRY,frameX,frameY,errX,errY.
  change (frameD r x y) with (unitD (x/r) (y/r)).
  set (d:=unitD (x/r) (y/r)) in *.
  assert (pos:0<r+x).
  { replace (r+x) with (r*(1+x/r)) by (field;lra). now apply Rmult_lt_0_compat. }
  assert (A:(1+x/r)/d-1= -(y/r)^2/(d*(d+(1+x/r)))).
  { replace ((y/r)^2) with (d^2-(1+x/r)^2) by lra. field; nra. }
  split; [rewrite A|]; field; nra.
Qed.

Lemma frame_unit_box r x y M (hr:0<r) (hm:M<=r/2)
    (hx:Rabs x<=M) (hy:Rabs y<=M) :
    0<=M/r<=1/2 /\ Rabs(x/r)<=M/r /\ Rabs(y/r)<=M/r.
Proof.
  pose proof (Rabs_pos x).
  assert (hi:0</r) by now apply Rinv_0_lt_compat.
  split.
  - split; [unfold Rdiv;nra|].
    apply Rmult_le_reg_r with r; [exact hr|].
    replace (M/r*r) with M by (field;lra). lra.
  - unfold Rdiv. rewrite !Rabs_mult,Rabs_pos_eq with (x:=/r) by lra.
    split; apply Rmult_le_compat_r; lra.
Qed.

Theorem frame_value_bounds beta r x y M (hr:0<r) (hm:M<=r/2)
    (hx:Rabs x<=M) (hy:Rabs y<=M) :
    Rabs (frameRX beta r x y)<=6*M^3/r^2 /\
    Rabs (frameRY beta r x y)<=6*M^3/r^2.
Proof.
  destruct (frame_unit_box _ _ _ _ hr hm hx hy) as [h [hu hv]].
  destruct (frame_cubic _ _ _ h hu hv) as [bx byy].
  pose proof (frame_abs_le_inv _ _ hu).
  destruct (frame_rescale beta r x y hr ltac:(lra)) as [ex ey].
  rewrite ex,ey,!Rabs_mult,Rabs_pos_eq with (x:=r) by lra.
  replace (6*M^3/r^2) with (r*(6*(M/r)^3)) by (field;lra).
  split; apply Rmult_le_compat_l; [lra|exact bx|lra|exact byy].
Qed.

(** The derivative formulas hold everywhere in the open half-plane
    1+x/r>0, even along curves that may leave the smaller box. *)
Theorem frame_derivative beta r (x y:R->R) t dx dy
    (hr:0<r) (hx:derivable_pt_lim x t dx) (hy:derivable_pt_lim y t dy)
    (hl:0<1+x t/r) :
  let u:=x t/r in let v:=y t/r in
    derivable_pt_lim (fun s=>frameRX beta r (x s) (y s)) t
      (errXX u v*dx+errXY u v*dy) /\
    derivable_pt_lim (fun s=>frameRY beta r (x s) (y s)) t
      (errXY u v*dx+errYY u v*dy).
Proof.
  cbv zeta.
  pose proof (derivable_pt_lim_div_scal _ _ _ r hx) as du.
  pose proof (derivable_pt_lim_div_scal _ _ _ r hy) as dv.
  pose proof (unitD_low (x t/r) (y t/r)).
  destruct (frame_unit_deriv _ _ _ _ _ du dv ltac:(lra)) as [ex ey].
  pose proof (cont_d _ _ _ du) as cx.
  destruct (cx _ hl) as [d [hd h]].
  assert (local:forall s,t-d<s<t+d -> 0<1+x s/r).
  { intros s hs. destruct (Req_dec t s) as [<-|ne]; [exact hl|].
    specialize (h s ltac:(split; [split;[exact I|congruence]|];
      change (Rabs(s-t)<d); apply Rabs_def1;lra)).
    change (Rabs(x s/r-x t/r)<1+x t/r) in h. apply Rabs_def2 in h. lra. }
  pose proof (derivable_pt_lim_scal _ r _ _ ex) as rx.
  pose proof (derivable_pt_lim_scal _ r _ _ ey) as ry.
  assert (alg:forall a b:R,r*(a*(dx/r)+b*(dy/r))=a*dx+b*dy) by (intros;field;lra).
  rewrite alg in rx,ry. split.
  - refine (derivable_pt_lim_locally_ext _ _ t (t-d) (t+d) _ ltac:(lra) _ rx).
    intros s hs. symmetry. exact (proj1 (frame_rescale _ _ _ _ hr (local s hs))).
  - refine (derivable_pt_lim_locally_ext _ _ t (t-d) (t+d) _ ltac:(lra) _ ry).
    intros s hs. symmetry. exact (proj2 (frame_rescale _ _ _ _ hr (local s hs))).
Qed.

Theorem frame_derivative_bounds beta r (x y:R->R) t dx dy M
    (hr:0<r) (hm:M<=r/2) (bx:Rabs(x t)<=M) (byy:Rabs(y t)<=M)
    (hx:derivable_pt_lim x t dx) (hy:derivable_pt_lim y t dy) :
  exists ex ey, derivable_pt_lim (fun s=>frameRX beta r (x s) (y s)) t ex /\
    derivable_pt_lim (fun s=>frameRY beta r (x s) (y s)) t ey /\
    Rabs ex<=16*M^2/r^2*(Rabs dx+Rabs dy) /\
    Rabs ey<=16*M^2/r^2*(Rabs dx+Rabs dy).
Proof.
  destruct (frame_unit_box _ _ _ _ hr hm bx byy) as [h [hu hv]].
  pose proof (frame_abs_le_inv _ _ hu).
  destruct (frame_derivative beta r _ _ _ _ _ hr hx hy ltac:(lra)) as [ex ey].
  destruct (frame_jacobian _ _ _ h hu hv) as [a [b c]].
  eexists _,_. split; [exact ex|]. split; [exact ey|].
  replace (16*M^2/r^2) with (16*(M/r)^2) by (field;lra).
  rewrite Rmult_plus_distr_l. split; apply frame_abs_add; apply frame_abs_mult;
    try apply Rle_refl; assumption.
Qed.

(** Joint continuity of all three entries of the physical error
    matrix on the same open half-plane. *)
Lemma frame_joint_pow n f (hf:JC f) : JC (fun x y=>f x y^n).
Proof.
  apply (jc_comp f (fun z=>z^n) hf).
  intros x y. apply derivable_continuous_pt. eexists. apply derivable_pt_lim_pow.
Qed.

Lemma frame_joint_sub f g x y (hf:joint_cont f x y) (hg:joint_cont g x y) :
    joint_cont (fun a b=>f a b-g a b) x y.
Proof.
  refine (jc_at_add _ _ x y hf (jc_at_comp _ Ropp _ _ hg _)).
  exact (continuity_pt_opp id _ (derivable_continuous_pt _ _ (derivable_pt_id _))).
Qed.

Lemma frame_joint_div f g x y (hf:joint_cont f x y) (hg:joint_cont g x y)
    (hn:g x y<>0) : joint_cont (fun a b=>f a b/g a b) x y.
Proof.
  refine (jc_at_mul _ _ x y hf (jc_at_comp _ Rinv _ _ hg _)).
  exact (continuity_pt_inv id _ (derivable_continuous_pt _ _ (derivable_pt_id _)) hn).
Qed.

Theorem frame_derivative_cont r x y (hr:0<r) (hl:0<1+x/r) :
    joint_cont (fun a b=>errXX (a/r) (b/r)) x y /\
    joint_cont (fun a b=>errXY (a/r) (b/r)) x y /\
    joint_cont (fun a b=>errYY (a/r) (b/r)) x y.
Proof.
  assert (u:JC (fun a (_:R)=>a/r)) by (apply jc_div;[apply jc_x|apply jc_const|intros;lra]).
  assert (v:JC (fun (_:R) b=>b/r)) by (apply jc_div;[apply jc_a|apply jc_const|intros;lra]).
  pose proof (jc_add _ _ (jc_const 1) u) as a.
  assert (d:JC (fun x y=>unitD (x/r) (y/r))).
  { refine (jc_sqrt _ (jc_add _ _ (frame_joint_pow 2 _ a) (frame_joint_pow 2 _ v)) _).
    intros z w. apply Rplus_le_le_0_compat; apply pow2_ge_0. }
  assert (pos:unitD (x/r) (y/r)<>0) by (pose proof (unitD_low (x/r) (y/r));lra).
  pose proof (frame_joint_div _ _ _ _ (frame_joint_pow 2 _ v x y)
      (frame_joint_pow 3 _ d x y) (pow_nonzero _ _ pos)) as xx.
  split; [exact xx|]. split.
  - exact (jc_at_mul _ _ _ _ (v x y) (frame_joint_sub _ _ _ _ (jc_const 1 x y)
       (frame_joint_div _ _ _ _ (a x y) (frame_joint_pow 3 _ d x y) (pow_nonzero _ _ pos)))).
  - exact (frame_joint_sub _ _ _ _ (jc_at_add _ _ _ _
        (frame_joint_sub _ _ _ _ (frame_joint_div _ _ _ _ (jc_const 1 x y) (d x y) pos)
          (jc_const 1 x y)) (u x y)) xx).
Qed.
