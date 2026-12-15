(** The analytic step of the smooth-curve proof. No assumption here
    concerns the existence of a solution of a differential equation. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export Main Stack Initial Reconstruct.
From Snitch Require Import Model Curved Speed.
Local Open Scope R_scope.

(** A single smallness radius controls the nonlinear contraction and
    the physical velocity estimates. *)
Definition radius (n:nat) (K:R) := 1/(100*(K+INR n+1)).

Lemma radius_bounds n K (hk:1<=K) :
   0<radius n K<=1/2 /\ K*radius n K*radius n K<=1/100 /\
   (INR (S n)-1)*(radius n K)^2<=1/2.
Proof.
  pose proof (pos_INR n) as hn.
  assert (hp:0<radius n K) by (unfold radius; apply Rdiv_lt_0_compat; lra).
  assert (h:(K+INR n+1)*radius n K=1/100) by (unfold radius; field; lra).
  assert (hs:radius n K<=1/100) by nra.
  assert (hu:K*radius n K<=1/100) by nra.
  assert (hv:INR n*radius n K<=1/100) by nra.
  rewrite S_INR. pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ hp) hu).
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ hp) hv).
  repeat split; nra.
Qed.

(** A more general data class. On the two open sides of the anchor we
    need only a small transformed initial datum with bounded Lipschitz
    first derivative. The original graph is merely assumed continuous. *)
Definition TransformData (n:nat) (d:R) (f0:R->R) :=
  f0 0=0 /\ continuous_on_box 0 1 f0 /\
   exists i, Reg d (initField i) /\ weighted_transform 0 1 0 n f0 i.

Theorem transformed_data_control n (hn:(2<=S n)%nat) (cap:R) (hcap:0<cap) :
  exists d:R, 0<d /\ forall f0, TransformData n d f0 ->
    exists m K f q r M, 0<m<=cap /\ RegularGraph (INR (S n)) m K f0 f q r M /\
                       Transformed n f q r M.
Proof.
  destruct (stack_bounds n) as [K [hk hb]].
  set (m:=Rmin (radius n K) cap).
  destruct (radius_bounds n K hk) as [hRad [hs0 hs1]].
  assert (hm:0<m<=cap /\ m<=radius n K).
  { unfold m, Rmin. destruct Rle_dec; repeat split; lra. }
  assert (mm:0<m<=1) by lra.
  assert (msq:m^2<=(radius n K)^2) by nra.
  assert (hsm:K*m*m<=1/100).
  { pose proof (Rmult_le_compat_l K _ _ ltac:(lra) msq). nra. }
  assert (hs:(INR (S n)-1)*m^2<=1/2).
  { eapply Rle_trans; [|exact hs1]. apply Rmult_le_compat_l; [|exact msq].
    rewrite S_INR. pose proof (pos_INR n). lra. }
  exists (m/100). split; [lra|]. intros f0 [hz [h0 [i [hi hw]]]].
  destruct (pde_solution m i (speed_map n) (source_map n) K mm hsm (hb m mm) hi)
      as [h [hh [ht [hinit hpde]]]].
  pose proof (proj1 hh) as gx.
  pose proof (stack_tower (S n) h gx) as tower.
  assert (tim:GT (stack (S n) h O)) by (apply avgs_time; assumption).
  assert (bound:forall j,(j<=S n)%nat -> Reg m (stack (S n) h j)).
  { intros j _. apply avgs_reg. exact hh. }
  assert (diag_eq:forall a, stack (S n) h O a a=stack (S n) h 1%nat a a).
  { intro a. rewrite !stack_diag by exact (proj1 gx). reflexivity. }
  assert (hu:Reg (K*m*m) (coefU n (stack (S n) h))).
  { exact (proj1 (hb m mm h h 0 hh hh (Rle_refl 0) (close_self h))). }
  assert (top:(fun x=>stack (S n) h (S n) x 0)=i).
  { rewrite stack_end. apply functional_extensionality. exact hinit. }
  rewrite <- top in hw.
  destruct (rebuild n _ m (K*m*m) f0 hn tower tim bound diag_eq ltac:(split; [lra|exact hs])
    ltac:(apply Rmult_le_pos; [nra|lra]) hu hz h0 hw) as [f [r [graph [hr [hd hrcont]]]]].
  exists m, (K*m*m), f, (stack (S n) h 1%nat), r, (stack (S n) h O).
  split; [exact (proj1 hm)|]. split; [exact graph|]. exact (stack_recovery n h gx ht _ _ _ _ _ graph hr hd hrcont hpde).
Qed.

Theorem transformed_data_solve n (hn:(2<=S n)%nat) :
  exists d:R, 0<d /\ forall f0, TransformData n d f0 ->
    exists m K f q r M, RegularGraph (INR (S n)) m K f0 f q r M /\
                       Transformed n f q r M.
Proof.
  destruct (transformed_data_control n hn 1 Rlt_0_1) as [d [hd sol]].
  exists d. split; [exact hd|]. intros f0 hf.
  destruct (sol _ hf) as [m [K [f [q [r [M [_ data]]]]]]].
  now exists m,K,f,q,r,M.
Qed.

(** This is the original proposition in Main.v. *)
Theorem analysis_step : AnalysisStep.
Proof.
  intros n hn.
  destruct (transformed_data_solve n hn) as [d [hd solve]].
  destruct (initial_transform n) as [C [hC hinit]].
  assert (he:0<d/C) by (apply Rdiv_lt_0_compat; lra).
  exists (d/C). split; [exact he|].
  intros f0 hf. apply solve.
  destruct (hinit _ _ he hf) as [i [hi hw]].
  replace (C*(d/C)) with d in hi by (field;lra).
  destruct hf as [hz [hc hs]].
  split; [exact hz|]. split.
  - intros x hx. exact (proj1 (hc x hx)).
  - exists i. split; assumption.
Qed.

Theorem smooth_curves_of_geometry : GeometryStep -> SmoothCurves.
Proof. intro geom. exact (smooth_curves_of_two_lemmas geom analysis_step). Qed.
