(** The formal coefficient jets equal genuine Euler derivatives. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export CoefficientOrders.
From Snitch Require Import Transform.
Local Open Scope R_scope.

From Snitch Require Export Algebra.

Lemma scalarV_D (f:R->R) (a x d:R) (hn:x<>a) (hd:derivable_pt_lim f x (d/(x-a))) :
  derivable_pt_lim (fun t=>scalarV (f t)) x ((-2*scalarV (f x)^2*f x*d)/(x-a)).
Proof.
  pose proof (derivable_pt_lim_mult _ _ _ _ _ hd hd) as G.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const 1 x) G) as W.
  assert (Z : 0 < 1+f x*f x) by nra.
  pose proof (derivable_pt_lim_div _ _ _ _ _ (derivable_pt_lim_const 1 x) W
    (Rgt_not_eq _ _ Z)) as P.
  unfold plus_fct, fct_cte, mult_fct, Rsqr in P.
  match type of P with
  | derivable_pt_lim _ _ ?v =>
    replace ((-2*scalarV (f x)^2*f x*d)/(x-a)) with v
      by (unfold scalarV; field; split; lra)
  end. exact P.
Qed.

Lemma scalarB_D (f:R->R) (c a x d:R) (hn:x<>a) (hd:derivable_pt_lim f x (d/(x-a))) :
  derivable_pt_lim (fun t=>scalarB c (f t)) x
    (((1-scalarB c (f x))*scalarV (f x)*f x*d)/(x-a)).
Proof.
  pose proof (derivable_pt_lim_mult _ _ _ _ _ hd hd) as G.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const 1 x) G) as W.
  assert (Z : 0 < 1+f x*f x) by nra.
  assert (S0 : 0 < sqrt (1+f x*f x)) by (apply sqrt_lt_R0; exact Z).
  pose proof (derivable_pt_lim_comp _ _ _ _ _ W (derivable_pt_lim_sqrt _ Z)) as E.
  pose proof (derivable_pt_lim_div _ _ _ _ _
    (derivable_pt_lim_const (sqrt (1+c*c)) x) E (Rgt_not_eq _ _ S0)) as U.
  pose proof (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_const 1 x) U) as P.
  unfold comp, plus_fct, fct_cte, mult_fct, Rsqr in P.
  assert (V : scalarV (f x) = 1/(sqrt (1+f x*f x)*sqrt (1+f x*f x))).
  { rewrite sqrt_def by lra. reflexivity. }
  match type of P with
  | derivable_pt_lim _ _ ?v =>
    replace (((1-scalarB c (f x))*scalarV (f x)*f x*d)/(x-a)) with v
      by (rewrite V; unfold scalarB; field; split; lra)
  end. exact P.
Qed.

Lemma evalE_derivative lo hi a p M n k t x :
  ejet lo hi a p M -> Grade n k t -> (n<p)%nat -> off_diagonal lo hi a x ->
  derivable_pt_lim (evalE a M t) x (evalE a M (derivE t) x/(x-a)).
Proof.
  intros J G T X. pose proof (proj2 X) as N.
  induction G.
  - cbn [evalE derivE]. rewrite Rdiv_0_l. apply derivable_pt_lim_const.
  - cbn [evalE derivE]. rewrite Rdiv_0_l. apply derivable_pt_lim_const.
  - pose proof (scalarV_D (M O) a x _ N (J O x ltac:(lia) X)) as D.
    match type of D with
    | derivable_pt_lim _ _ ?v => replace (evalE a M (derivE eV) x/(x-a)) with v
                                  by (cbn [evalE derivE]; unfold scalarV, Rdiv; ring)
    end. exact D.
  - pose proof (scalarB_D (M O) (M O a) a x _ N (J O x ltac:(lia) X)) as D.
    match type of D with
    | derivable_pt_lim _ _ ?v => replace (evalE a M (derivE eB) x/(x-a)) with v
                                  by (cbn [evalE derivE]; unfold scalarB, scalarV, Rdiv; ring)
    end. exact D.
  - exact (J i x ltac:(lia) X).
  - pose proof (derivable_pt_lim_plus _ _ _ _ _ IHG1 IHG2) as D.
    cbn [evalE derivE]. rewrite Rdiv_plus_distr. exact D.
  - pose proof (derivable_pt_lim_mult _ _ _ _ _ IHG1 IHG2) as D.
    match type of D with
    | derivable_pt_lim _ _ ?z =>
      replace (evalE a M (derivE (eTimes u v)) x/(x-a)) with z
        by (cbn [evalE derivE]; unfold Rdiv; ring)
    end. exact D.
  - exact IHG.
Qed.

Theorem Bjet_ejet lo hi a p M :
  ejet lo hi a p M -> ejet lo hi a p (Bjet a M).
Proof.
  intros J i x I X.
  exact (evalE_derivative lo hi a p M i 2 (Bterm i) x J (Bterm_grade i) I X).
Qed.
