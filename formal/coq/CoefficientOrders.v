(** Grade n k t means that t only reads jets through order n and has
    a bound of order m^k as the input radius m tends to zero. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export CoefficientSyntax.
Local Open Scope R_scope.

Inductive Grade (n:nat) : nat -> eTerm -> Prop :=
| gr_const c : Grade n O (eC c)
| gr_zero k : Grade n k (eC 0)
| gr_V : Grade n O eV
| gr_B : Grade n 2 eB
| gr_M i : (i<=n)%nat -> Grade n 1 (eM i)
| gr_add k u v : Grade n k u -> Grade n k v -> Grade n k (ePlus u v)
| gr_mul i j u v : Grade n i u -> Grade n j v -> Grade n (i+j) (eTimes u v)
| gr_down i j u : (j<=i)%nat -> Grade n i u -> Grade n j u.

Lemma grade_extend n k u : Grade n k u -> Grade (S n) k u.
Proof.
  intro G. induction G.
  - apply gr_const.
  - apply gr_zero.
  - apply gr_V.
  - apply gr_B.
  - apply gr_M; lia.
  - apply gr_add; assumption.
  - apply gr_mul; assumption.
  - eapply gr_down; eassumption.
Qed.

Lemma grade_deriv n k u : Grade n k u -> Grade (S n) k (derivE u).
Proof.
  intro G. induction G; cbn [derivE].
  - apply gr_zero.
  - apply gr_zero.
  - eapply (gr_down _ 2); [lia|]. apply (gr_mul _ 1 1); [|apply gr_M; lia].
    apply (gr_mul _ 0 1); [|apply gr_M; lia].
    apply (gr_mul _ 0 0); [apply gr_const|]. apply (gr_mul _ 0 0); apply gr_V.
  - apply (gr_mul _ 1 1); [|apply gr_M; lia].
    apply (gr_mul _ 0 1); [|apply gr_M; lia].
    apply (gr_mul _ 0 0); [|apply gr_V]. apply gr_add; [apply gr_const|].
    apply (gr_mul _ 0 0); [apply gr_const|]. apply (gr_down _ 2); [lia|apply gr_B].
  - apply gr_M; lia.
  - apply gr_add; assumption.
  - apply gr_add; apply gr_mul; try assumption; apply grade_extend; assumption.
  - eapply gr_down; eassumption.
Qed.

Lemma Bterm_grade i : Grade i 2 (Bterm i).
Proof. induction i; [apply gr_B|apply grade_deriv; assumption]. Qed.

Lemma evalE_deriv_anchor a (M:jetData) n k u :
  Grade n k u -> (forall i, (0<i<=S n)%nat -> M i a = 0) ->
  evalE a M (derivE u) a = 0.
Proof.
  intros G Z. induction G; cbn [derivE evalE].
  - reflexivity.
  - reflexivity.
  - rewrite (Z 1%nat ltac:(lia)). ring.
  - rewrite (Z 1%nat ltac:(lia)). ring.
  - apply Z; lia.
  - rewrite IHG1, IHG2; ring.
  - rewrite IHG1, IHG2; ring.
  - assumption.
Qed.

Theorem Bjet_anchor a (M:jetData) i :
  (forall k, (0<k<=i)%nat -> M k a = 0) -> Bjet a M i a = 0.
Proof.
  intro H. destruct i as [|i].
  - rewrite Bjet_base. assert (P : 0 < sqrt (1+M O a * M O a)).
    { apply sqrt_lt_R0; nra. }
    field. lra.
  - exact (evalE_deriv_anchor a M i _ _ (Bterm_grade i) H).
Qed.
