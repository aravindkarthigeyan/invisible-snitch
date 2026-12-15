(** A regular nonlinear family of rational curves.
    The interval 0 < k < 1 contains the compact parameter interval
    [1/4,1/2] used for the example. *)
From Coq Require Import Reals Psatz Field.
Local Open Scope R_scope.

Definition shape (p:nat) (k:R) := ((2*INR p-1)/k - k^(2*p-1))/(2*INR p).
Definition side (p:nat) (k:R) := (1-((INR p-1)/INR p)^2)/(shape p k-shape p 1).
Definition arcX (p:nat) (k:R) := side p k*(1/k-k^(2*p-1))/2.
Definition arcY (p:nat) (k:R) := side p k*k^(p-1).

Lemma numerator_pos p (hp : (2 <= p)%nat) :
  0 < 1-((INR p-1)/INR p)^2.
Proof.
  pose proof (lt_1_INR p hp).
  assert (E : (INR p-1)/INR p*INR p = INR p-1) by (field; lra).
  assert (A : 0 < (INR p-1)/INR p) by (apply Rdiv_lt_0_compat; lra).
  assert (B : (INR p-1)/INR p < 1) by (apply Rmult_lt_reg_r with (INR p); lra).
  nra.
Qed.

Lemma shape_gap p k (hp : (2 <= p)%nat) (hk : 0 < k < 1) :
  0 < shape p k - shape p 1.
Proof.
  pose proof (lt_1_INR p hp).
  pose proof (pow_incr k 1 (2*p-1) ltac:(lra)) as hk1. rewrite pow1 in hk1.
  pose proof (Rinv_lt_contravar k 1 ltac:(lra) (proj2 hk)) as hi.
  unfold shape, Rdiv. rewrite pow1.
  replace (((2 * INR p - 1) * / k - k ^ (2*p - 1)) * / (2 * INR p) -
      ((2 * INR p - 1) * / 1 - 1) * / (2 * INR p)) with
      (((2*INR p - 1) * /k - k^(2*p-1) - ((2*INR p-1) * /1 - 1))/(2*INR p))
      by (unfold Rdiv; ring).
  apply Rdiv_lt_0_compat; nra.
Qed.

Theorem side_pos p k (hp : (2 <= p)%nat) (hk : 0 < k < 1) :
  0 < side p k.
Proof.
  apply Rdiv_lt_0_compat; [now apply numerator_pos|now apply shape_gap].
Qed.

Definition dShape (p : nat) (k : R) :=
  ((0*k-1*(2*INR p-1))/Rsqr k -
    INR (2*p-1) * k^(Nat.pred (2*p-1)))/(2*INR p).

Theorem shape_D p k (hk : 0 < k) :
  derivable_pt_lim (shape p) k (dShape p k).
Proof.
  exact (derivable_pt_lim_div_scal _ _ _ (2*INR p)
      (derivable_pt_lim_minus _ _ _ _ _
         (derivable_pt_lim_div _ _ _ _ _ (derivable_pt_lim_const (2*INR p-1) k)
            (derivable_pt_lim_id k) ltac:(unfold id; lra))
         (derivable_pt_lim_pow k (2*p-1)))).
Qed.

Lemma dShape_neg p k (hp : (2 <= p)%nat) (hk : 0 < k) :
  dShape p k < 0.
Proof.
  pose proof (lt_1_INR p hp).
  assert (V : 0 < INR (2*p-1) * k^(Nat.pred (2*p-1))).
  { apply Rmult_lt_0_compat; [apply lt_0_INR; lia|now apply pow_lt]. }
  assert (E : 0 < (1*(2*INR p-1)-0*k)/Rsqr k).
  { apply Rdiv_lt_0_compat; unfold Rsqr; nra. }
  unfold dShape, Rdiv in *. pose proof (Rinv_0_lt_compat (2*INR p) ltac:(lra)).
  apply Rmult_lt_reg_r with (2*INR p); [lra|].
  rewrite Rmult_assoc, Rinv_l by lra. nra.
Qed.

Definition dSide (p : nat) k :=
  (0*(shape p k-shape p 1) - (dShape p k-0)*(1-((INR p-1)/INR p)^2)) /
      Rsqr (shape p k-shape p 1).

Theorem side_D p k (hp : (2 <= p)%nat) (hk : 0 < k < 1) :
  derivable_pt_lim (side p) k (dSide p k).
Proof.
  exact (derivable_pt_lim_div _ _ _ _ _
    (derivable_pt_lim_const (1-((INR p-1)/INR p)^2) k)
    (derivable_pt_lim_minus _ _ _ _ _ (shape_D p k (proj1 hk))
       (derivable_pt_lim_const (shape p 1) k))
    (Rgt_not_eq _ _ (shape_gap _ _ hp hk))).
Qed.

Lemma dSide_pos p k (hp : (2 <= p)%nat) (hk : 0 < k < 1) :
  0 < dSide p k.
Proof.
  pose proof (shape_gap _ _ hp hk).
  pose proof (numerator_pos p hp).
  pose proof (dShape_neg p k hp (proj1 hk)).
  apply Rdiv_lt_0_compat; [nra|unfold Rsqr; apply Rmult_lt_0_compat; assumption].
Qed.

Definition dArcY (p : nat) k :=
  dSide p k * k^(p-1) + side p k * (INR (p-1) * k^(Nat.pred (p-1))).

Theorem arcY_D p k (hp : (2 <= p)%nat) (hk : 0 < k < 1) :
  derivable_pt_lim (arcY p) k (dArcY p k) /\ 0 < dArcY p k.
Proof.
  split.
  - exact (derivable_pt_lim_mult _ _ _ _ _ (side_D _ _ hp hk)
       (derivable_pt_lim_pow k (p-1))).
  - unfold dArcY. apply Rplus_lt_0_compat.
    + apply Rmult_lt_0_compat; [now apply dSide_pos|apply pow_lt; lra].
    + apply Rmult_lt_0_compat; [now apply side_pos|].
      apply Rmult_lt_0_compat; [apply lt_0_INR; lia|apply pow_lt; lra].
Qed.

Theorem arcY_strict p k l (hp : (2 <= p)%nat) (hk : 0 < k) (hl : l < 1)
    (hkl : k < l) : arcY p k < arcY p l.
Proof.
  destruct (MVT_cor2 (arcY p) (dArcY p) _ _ hkl
     (fun x hx => proj1 (arcY_D p x hp ltac:(lra)))) as [x [hx bounds]].
  pose proof (proj2 (arcY_D p x hp ltac:(lra))). nra.
Qed.

Theorem arc_inj p k l (hp : (2 <= p)%nat) (hk : 0 < k < 1) (hl : 0 < l < 1)
    (eq : (arcX p k,arcY p k) = (arcX p l,arcY p l)) : k = l.
Proof.
  inversion eq. destruct (Rtotal_order k l) as [L|[E|L]]; [|assumption|].
  - pose proof (arcY_strict _ _ _ hp (proj1 hk) (proj2 hl) L). lra.
  - pose proof (arcY_strict _ _ _ hp (proj1 hl) (proj2 hk) L). lra.
Qed.

Definition arc_area (p:nat) (k l m:R) :=
   (arcX p l-arcX p k)*(arcY p m-arcY p k) -
   (arcY p l-arcY p k)*(arcX p m-arcX p k).

(** Signed double area of the triangle formed by these three points. *)
Theorem p2_area :
    arc_area 2 (1/4) (1/3) (1/2) = 380/103447.
Proof.
  unfold arc_area, arcX, arcY, side, shape.
  cbn. field; lra.
Qed.

Theorem p2_noncollinear :
  exists k l m, 1/4 <= k < l /\ l < m <= 1/2 /\ arc_area 2 k l m <> 0.
Proof.
  exists (1/4), (1/3), (1/2). rewrite p2_area. repeat split; lra.
Qed.

(** Rational expressions generated by the coordinate and constants,
    with all divisors nonzero on the open unit interval. *)
Inductive RationalOn : (R -> R) -> Prop :=
| rat_id : RationalOn (fun t => t)
| rat_const : forall c, RationalOn (fun _ => c)
| rat_plus : forall f g, RationalOn f -> RationalOn g ->
      RationalOn (fun t => f t + g t)
| rat_minus : forall f g, RationalOn f -> RationalOn g ->
      RationalOn (fun t => f t - g t)
| rat_times : forall f g, RationalOn f -> RationalOn g ->
      RationalOn (fun t => f t * g t)
| rat_over : forall f g, RationalOn f -> RationalOn g ->
      (forall t, 0 < t < 1 -> g t <> 0) ->
      RationalOn (fun t => f t / g t).

Lemma rat_power n : RationalOn (fun t => t^n).
Proof.
  induction n; [exact (rat_const 1)|].
  exact (rat_times _ _ rat_id IHn).
Qed.

Theorem rational_derivative f (r : RationalOn f) :
  exists df, RationalOn df /\ forall t, 0 < t < 1 -> derivable_pt_lim f t (df t).
Proof.
  induction r as [|c|f g _ [u [U d]] _ [v [V e]]|
    f g _ [u [U d]] _ [v [V e]]|f g F [u [U d]] G [v [V e]]|
    f g F [u [U d]] G [v [V e]] N].
  - exists (fun _ => 1). split; [apply rat_const|intros; apply derivable_pt_lim_id].
  - exists (fun _ => 0). split; [apply rat_const|intros; apply derivable_pt_lim_const].
  - exists (fun t => u t + v t). split; [now apply rat_plus|].
    intros t ht. exact (derivable_pt_lim_plus _ _ _ _ _ (d t ht) (e t ht)).
  - exists (fun t => u t - v t). split; [now apply rat_minus|].
    intros t ht. exact (derivable_pt_lim_minus _ _ _ _ _ (d t ht) (e t ht)).
  - exists (fun t => u t * g t + f t * v t). split.
    + apply rat_plus; now apply rat_times.
    + intros t ht. exact (derivable_pt_lim_mult _ _ _ _ _ (d t ht) (e t ht)).
  - exists (fun t => (u t * g t - v t * f t)/(g t * g t)). split.
    + apply rat_over.
      * apply rat_minus; now apply rat_times.
      * now apply rat_times.
      * intros t ht. apply Rmult_integral_contrapositive_currified; now apply N.
    + intros t ht. exact (derivable_pt_lim_div _ _ _ _ _ (d t ht) (e t ht) (N t ht)).
Qed.

Fixpoint Corder (n:nat) (f : R -> R) : Prop :=
  (forall t, 0 < t < 1 -> continuity_pt f t) /\
  match n with
  | O => True
  | S m => exists g, (forall t, 0 < t < 1 -> derivable_pt_lim f t (g t)) /\ Corder m g
  end.

Lemma rational_smooth n f (r : RationalOn f) : Corder n f.
Proof.
  revert f r. induction n; intros f r;
    destruct (rational_derivative f r) as [g [G D]]; split.
  - intros t ht. apply derivable_continuous_pt. exists (g t). now apply D.
  - exact I.
  - intros t ht. apply derivable_continuous_pt. exists (g t). now apply D.
  - exists g. split; [exact D|now apply IHn].
Qed.

Lemma shape_rational p (hp : (2 <= p)%nat) : RationalOn (shape p).
Proof.
  pose proof (lt_1_INR p hp).
  unfold shape. apply rat_over.
  - apply rat_minus; [|apply rat_power].
    apply rat_over; [apply rat_const|apply rat_id|intros; lra].
  - apply rat_const.
  - intros; lra.
Qed.

Lemma side_rational p (hp : (2 <= p)%nat) : RationalOn (side p).
Proof.
  unfold side. apply rat_over; [apply rat_const| |].
  - apply rat_minus; [now apply shape_rational|apply rat_const].
  - intros t ht. pose proof (shape_gap p t hp ht). lra.
Qed.

Theorem arc_smooth p (hp : (2 <= p)%nat) :
    forall n, Corder n (arcX p) /\ Corder n (arcY p).
Proof.
  intro n. split; apply rational_smooth.
  - unfold arcX. apply rat_over; [|apply rat_const|intros; lra].
    apply rat_times; [now apply side_rational|].
    apply rat_minus; [|apply rat_power].
    apply rat_over; [apply rat_const|apply rat_id|intros; lra].
  - unfold arcY. apply rat_times; [now apply side_rational|apply rat_power].
Qed.
