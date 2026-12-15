(** Closing the coefficient estimates of equation (10). The parameter n
    is p-1. These bounds are uniform over both input towers, the anchor,
    and the radius 0 < m <= 1. The auxiliary entry beyond p never occurs. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export CoefficientEstimates CoefficientDerivative Scalars.
Local Open Scope R_scope.

Lemma coefficient_V p : controlled p O (exprOp eV).
Proof.
  exists 64. split; [lra|]. intros C D m e H E T.
  destruct (T O ltac:(lia)) as (FC & FD & L & _).
  assert (P : 0<=m<=1) by lra.
  rewrite pow_O, Rmult_1_r.
  split; [exact (reg_scalarV _ _ FC P)|].
  split; [exact (reg_scalarV _ _ FD P)|].
  eapply close_increase; [exact (close_scalarV _ _ _ _ FC FD P L)|].
  apply Rmult_le_compat_l; [lra|].
  apply Rmult_le_reg_r with m; [lra|].
  replace (e/m*m) with e by (field; lra). nra.
Qed.

Lemma coefficient_B p : controlled p 2 (exprOp eB).
Proof.
  exists 64. split; [lra|]. intros C D m e H E T.
  destruct (T O ltac:(lia)) as (FC & FD & L & _).
  assert (P : 0<=m<=1) by lra.
  split; [exact (reg_scalarB _ _ _ FC FC P)|].
  split; [exact (reg_scalarB _ _ _ FD FD P)|].
  replace (64*m^2*(e/m)) with (64*m*e) by (field; lra).
  exact (close_scalarB _ _ _ _ _ _ FC FD FC FD P L L).
Qed.

Theorem coefficient_Bjet p i :
   (i<=p)%nat -> good p 2 (jetAt Bop i).
Proof. apply Bjet_est; [apply coefficient_V|apply coefficient_B]. Qed.

Theorem coefficient_bounds n :
  exists K, 1<=K /\ forall (C D:nat->Field) (m e:R), 0<m<=1 -> 0<=e ->
   (forall j, (j<=S n)%nat -> Reg m (C j) /\ Reg m (D j) /\
     Close e (C j) (D j) /\ (forall a, C j a a = C O a a) /\
                             (forall a, D j a a = D O a a)) ->
   Reg (K*m*m) (coefU n C) /\ Reg (K*m*m*m) (coefG n C) /\
   Close (K*m*e) (coefU n C) (coefU n D) /\
   Close (K*m*m*e) (coefG n C) (coefG n D).
Proof.
  exact (combine_estimates n (coefficient_V _) (coefficient_B _)).
Qed.
