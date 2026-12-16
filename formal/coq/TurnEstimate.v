(** Uniform convergence in value and one derivative, before the
    axial stretch. An intermediate estimate on L*E is essential
    to the transverse derivative of the second output. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export TurnJacobian.
Local Open Scope R_scope.
Section Estimate.
Context {p:nat} (W:StraightTurn p) (M:R) (pm:1<=M).
Local Notation sum := (tl_add M _ _ _ _).
Local Notation prod := (tl_mul M _ _ _ _).
Local Notation sc := (tl_const M).
Local Notation z := (tl_zoom M _).
Let A := z (tA_cont W).
Let U := z (tU_cont W).
Let Ax := z (tAx_cont W).
Let Ay := z (tAy_cont W).
Let Ux := z (tUx_cont W).
Let D := tl_fun M _ _ _ (tD_cont W) U.
Let E := tl_fun M _ _ _ (tE_cont W) U.
Let dD := tl_fun M _ _ _ (tdD_cont W) U.
Let dE := tl_fun M _ _ _ (tdE_cont W) U.

Lemma turnV_limit : turn_lim M (turnV W) 0.
Proof.
  pose proof (tl_bound M _ (fun _ _ x _=>x) M (tl_aspect M) (fun _ _ _ _ h _=>h)) as bx.
  assert (sq:forall y,Rabs y<=M -> Rabs (y^2)<=M*M).
  { intros y h. rewrite <-RPow_abs. simpl. rewrite Rmult_1_r.
    apply Rmult_le_compat;try apply Rabs_pos;assumption. }
  pose proof (tl_bound M _ (fun _ _ _ y=>y^2) (M*M) (tl_cubic M)
    (fun _ _ _ _ _ h=>sq _ h)) as byy.
  pose proof (sum (prod bx (z (tUyx_cont W))) (prod byy (z (tUyy_cont W)))) as lim.
  rewrite !Rmult_0_l,Rplus_0_l in lim. exact lim.
Qed.

Lemma zero_zoom r l : lowX r l 0 0=0 /\ lowY r l 0 0=0.
Proof. unfold lowX,lowY. split;ring. Qed.

Lemma turnZ_limit : turn_lim M (turnZ W) 0.
Proof.
  pose proof (prod (prod (tl_aspect M) dE) Ux) as hx.
  pose proof (prod (prod (tl_aspect M) dE) turnV_limit) as hy.
  rewrite !Rmult_0_l in hx,hy.
  assert (zero:forall r l,0<r -> 0<l -> turnZ W r l 0 0=0).
  { intros r l _ _. unfold turnZ,zoom. destruct (zero_zoom r l) as [a b].
    rewrite a,b,tzero. ring. }
  intros e pe.
  eapply near_imp;[exact (turn_values M pm _ (tbox_pos W) _ _ _ (z_jac W) zero _ _ hx hy e pe)|].
  intros r l x y _ _ _ _ h. cbv beta in h. now rewrite !Rmult_0_l,Rplus_0_l in h.
Qed.

Lemma turnX_limits : turn_lim M (xX W) 0 /\ turn_lim M (xY W) 1.
Proof.
  pose proof (tm_pos W).
  pose proof (prod (prod (sc (/tm W)) (tl_inv M))
    (sum (prod Ax D) (prod (prod A dD) Ux))) as hx.
  pose proof (prod (sc (/tm W))
    (sum (prod Ay D) (prod (prod (prod (tl_inv M) A) dD) turnV_limit))) as hy.
  rewrite Rmult_0_r,Rmult_0_l in hx.
  rewrite !Rmult_0_l,Rplus_0_r,tgain_m,Rinv_l in hy by lra.
  split;assumption.
Qed.

Lemma turnY_limits : turn_lim M (yX W) (-1) /\ turn_lim M (yY W) 0.
Proof.
  pose proof (tn_pos W).
  pose proof (prod (sc (/tn W)) (sum (prod Ax E) (prod (prod A dE) Ux))) as hx.
  pose proof (prod (sc (/tn W)) (sum (prod Ay turnZ_limit)
    (prod (prod A dE) turnV_limit))) as hy.
  rewrite tzero,Rmult_0_r,Rplus_0_l,tgain_n,Ropp_mult_distr_r_reverse,Rinv_l in hx by lra.
  rewrite !Rmult_0_r,Rplus_0_l,Rmult_0_r in hy.
  split;assumption.
Qed.
End Estimate.

Theorem turn_approx p (W:StraightTurn p) : TurnApprox W.
Proof.
  intros M pm e pe.
  assert (zx:forall r l,0<r -> 0<l -> turnX W r l 0 0=0).
  { intros r l _ _. unfold turnX,zoom. destruct (zero_zoom r l) as [a b].
    rewrite a,b,tcenter. ring. }
  assert (zy:forall r l,0<r -> 0<l -> turnY W r l 0 0=0).
  { intros r l _ _. unfold turnY,zoom. destruct (zero_zoom r l) as [a b].
    rewrite a,b,tzero. ring. }
  destruct (turnX_limits W M) as [xx xy].
  destruct (turnY_limits W M pm) as [yx yy].
  destruct (turn_on_arc M pm _ (tbox_pos W) _ _ _ (x_jac W) zx _ _ xx xy e pe)
    as (dx & px & bx).
  destruct (turn_on_arc M pm _ (tbox_pos W) _ _ _ (y_jac W) zy _ _ yx yy e pe)
    as (dy & py & byy).
  exists (Rmin dx dy). split;[now apply Rmin_pos|].
  intros r l h A sx sy. split.
  - exact (bx r l (scales_mono _ _ _ _ h (Rmin_l _ _)) _ _ (ay A) sx sy ltac:(intro;cbv beta;ring)).
  - exact (byy r l (scales_mono _ _ _ _ h (Rmin_r _ _)) _ _
       (fun u=> -ax A u) sx sy ltac:(intro;cbv beta;ring)).
Qed.
