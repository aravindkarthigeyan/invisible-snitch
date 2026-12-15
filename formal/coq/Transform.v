(** Exact inversion of the weighted differential transform.
    Manuscript, lines 508--517 and 623--628. Work with p = S n.
    The coefficient 1/p! is irrelevant to a homogeneous equation.

    We do not assume a representation by polynomials. Dilation about a
    cancels the highest derivative, giving an induction in n. This avoids
    any use of derivatives of order p at the diagonal itself. *)

From Coq Require Import Reals Psatz.
Open Scope R_scope.

Definition shrink (a t x : R) := a + t*(x-a).

Lemma shrink_id a t : shrink a t a = a.
Proof. unfold shrink. ring. Qed.

Lemma shrink_derivative a t x : derivable_pt_lim (shrink a t) x t.
Proof.
  replace t with (0 + t * (1 - 0)) at 2 by ring.
  apply (derivable_pt_lim_plus (fct_cte a)
          (mult_real_fct t (id - fct_cte a)%F)).
  - apply derivable_pt_lim_const.
  - apply derivable_pt_lim_scal. apply derivable_pt_lim_minus.
    + apply derivable_pt_lim_id.
    + apply derivable_pt_lim_const.
Qed.

(** If the value on a punctured segment is constant, continuity
    determines it at either endpoint. *)
Lemma shrink_limit (f : R -> R) x y value :
  continuity_pt f x ->
  (forall t, 0 < t < 1 -> f (shrink x t y) = value) ->
  f x = value.
Proof.
  intros Hc H.
  destruct (Req_dec y x) as [->|Hy].
  - specialize (H (1/2) ltac:(lra)). now rewrite shrink_id in H.
  - destruct (Req_dec (f x) value) as [Heq|Hne]; [exact Heq|].
    pose proof (Rabs_pos_lt (value - f x) ltac:(lra)) as Hp.
    destruct (Hc _ Hp) as [d [Hd Hf]].
    set (r := Rabs (y-x)).
    assert (Hr : 0 < r) by (unfold r; apply Rabs_pos_lt; lra).
    set (t := Rmin (1/2) (d/(2*r))).
    assert (Ht : 0 < t < 1).
    { split.
      - apply Rmin_pos. lra. apply Rdiv_lt_0_compat; lra.
      - unfold t. pose proof (Rmin_l (1/2) (d/(2*r))). lra. }
    assert (Htd : t*r < d).
    { pose proof (Rmult_le_compat_r r _ _ ltac:(lra) (Rmin_r (1/2) (d/(2*r)))) as Hle.
      replace (d / (2*r) * r) with (d/2) in Hle by (field; lra).
      unfold t. lra. }
    specialize (Hf (shrink x t y)).
    assert (Hclose : Rabs (f (shrink x t y) - f x) < Rabs (value - f x)).
    { apply Hf. split.
      - split. exact I. unfold shrink. destruct (Rdichotomy _ _ Hy); nra.
      - change (Rabs (shrink x t y - x) < d).
        replace (shrink x t y - x) with (t*(y-x)) by (unfold shrink; ring).
        rewrite Rabs_mult, (Rabs_pos_eq t ltac:(lra)). exact Htd. }
    rewrite (H t Ht) in Hclose. lra.
Qed.

Section Kernel.
Variables lo hi a : R.
Hypothesis anchor : lo <= a <= hi.

Definition off_diagonal (x : R) : Prop := lo < x < hi /\ x <> a.

Lemma shrink_inside x t :
  lo <= x <= hi -> x <> a -> 0 < t < 1 ->
  off_diagonal (shrink a t x).
Proof.
  unfold off_diagonal, shrink.
  intros Hx Hne Ht. destruct (Rdichotomy _ _ Hne); split; nra.
Qed.

Lemma constant_on_ray (f : R -> R) x t :
  (forall u, off_diagonal u -> derivable_pt_lim f u 0) ->
  off_diagonal x -> 0 < t < 1 ->
  f (shrink a t x) = f x.
Proof.
  intros Hf [Hx Hne] Ht.
  destruct (Rdichotomy _ _ Hne) as [Hlt | Hgt].
  - destruct (MVT_cor2 f (fun _ => 0) x (shrink a t x)
             ltac:(unfold shrink; nra)) as [z [H _]].
    + intros. apply Hf. unfold off_diagonal. unfold shrink in *. split; nra.
    + lra.
  - destruct (MVT_cor2 f (fun _ => 0) (shrink a t x) x
             ltac:(unfold shrink; nra)) as [z [H _]].
    + intros. apply Hf. unfold off_diagonal. unfold shrink in *. split; nra.
    + lra.
Qed.

(** J 0 is a function and J i is its i-th derivative on the two
    open intervals. No derivative at a, lo or hi is required. *)
Definition has_jet (k : nat) (J : nat -> R -> R) : Prop :=
  forall (i : nat) x, (i < k)%nat -> off_diagonal x ->
    derivable_pt_lim (J i) x (J (S i) x).

Definition difference (J : nat -> R -> R) (n : nat) t (i : nat) x :=
  t^i * J i (shrink a t x) - t^n * J i x.

Lemma difference_jet (J : nat -> R -> R) (n : nat) t :
  0 < t < 1 -> has_jet n J -> has_jet n (difference J n t).
Proof.
  intros Ht HJ i x Hi Hx.
  unfold difference.
  replace (t ^ S i * J (S i) (shrink a t x))
    with (t ^ i * (J (S i) (shrink a t x) * t)) by (simpl; ring).
  apply (derivable_pt_lim_minus
           (mult_real_fct (t ^ i) (comp (J i) (shrink a t))%F)
           (mult_real_fct (t ^ n) (J i))).
  - apply derivable_pt_lim_scal.
    apply derivable_pt_lim_comp.
    + apply shrink_derivative.
    + apply HJ. exact Hi. apply shrink_inside.
      * unfold off_diagonal in Hx. lra.
      * exact (proj2 Hx).
      * exact Ht.
  - apply derivable_pt_lim_scal, HJ; assumption.
Qed.

(** If J_(n+1) = 0, then J_n is constant on each side.
    The rescaled difference thus has vanishing derivative of order n. *)
Lemma difference_top (J : nat -> R -> R) (n : nat) t x :
  0 < t < 1 -> has_jet (S n) J ->
  (forall y, off_diagonal y -> J (S n) y = 0) ->
  off_diagonal x -> difference J n t n x = 0.
Proof.
  intros Ht HJ Hz Hx.
  assert (Hconst : J n (shrink a t x) = J n x).
  { apply constant_on_ray; try assumption.
    intros u Hu. rewrite <- (Hz u Hu). apply HJ; [lia | assumption]. }
  unfold difference. rewrite Hconst. ring.
Qed.

(** A technical corollary for extending constant-on-ray values to
    the anchor. *)
Lemma vanish_from_shrink (E : R -> R) x :
  continuity_pt E a -> E a = 0 ->
  (forall t, 0 < t < 1 -> E (shrink a t x) = E x) ->
  E x = 0.
Proof.
  intros Hc Ha H. rewrite <- (shrink_limit E a x (E x) Hc H).
  exact Ha.
Qed.

Lemma weighted_jet_zero (n : nat) (J : nat -> R -> R) (E : R -> R) :
  continuity_pt E a -> E a = 0 ->
  has_jet (S n) J ->
  (forall y, off_diagonal y -> J (S n) y = 0) ->
  (forall y, off_diagonal y -> J O y = (y-a)^n * E y) ->
  forall x, off_diagonal x -> E x = 0.
Proof.
  revert J E.
  induction n as [| n IH]; intros J E Hc Ha HJ Hz H0 x Hx;
    apply (vanish_from_shrink _ _ Hc Ha); intros t Ht.
  - assert (Heq : J O (shrink a t x) = J O x).
    { apply constant_on_ray; try assumption.
      intros u Hu. rewrite <- (Hz u Hu). apply HJ; [lia|assumption]. }
    assert (Hs : off_diagonal (shrink a t x)).
    { apply shrink_inside; unfold off_diagonal in *; tauto || lra. }
    rewrite (H0 _ Hs), (H0 _ Hx) in Heq. simpl in Heq. lra.
  - set (F := fun y => t ^ (S n) * ((y-a) * (E (shrink a t y) - E y))).
    assert (HFC : continuity_pt F a).
    { apply (continuity_pt_scal
        ((id - fct_cte a) * (comp E (shrink a t) - E))%F).
      apply continuity_pt_mult.
      - apply continuity_pt_minus.
        + apply derivable_continuous_pt, derivable_pt_id.
        + apply continuity_pt_const. intros y z. reflexivity.
      - apply continuity_pt_minus.
        + apply continuity_pt_comp.
          * apply derivable_continuous_pt. exists t. apply shrink_derivative.
          * rewrite shrink_id. exact Hc.
        + exact Hc. }
    assert (HFa : F a = 0) by (unfold F; ring).
    assert (HD : has_jet (S n) (difference J (S n) t)).
    { apply difference_jet. exact Ht. intros i y Hi Hy. apply HJ; [lia|assumption]. }
    assert (HZ : forall y, off_diagonal y -> difference J (S n) t (S n) y = 0).
    { intros y Hy. apply difference_top; assumption. }
    assert (H0F : forall y, off_diagonal y ->
      difference J (S n) t O y = (y-a)^n * F y).
    { intros y Hy.
      assert (Hs : off_diagonal (shrink a t y)).
      { apply shrink_inside; unfold off_diagonal in *; tauto || lra. }
      unfold difference, F. rewrite (H0 _ Hs), (H0 _ Hy).
      replace (shrink a t y - a) with (t * (y-a)) by (unfold shrink; ring).
      rewrite Rpow_mult_distr. simpl. ring. }
    pose proof (IH _ _ HFC HFa HD HZ H0F x Hx) as HF.
    unfold F in HF.
    destruct (Rmult_integral _ _ HF) as [Ht0|Hrest].
    + exfalso. exact (pow_nonzero t (S n) ltac:(lra) Ht0).
    + destruct (Rmult_integral _ _ Hrest) as [Hxa|Heq].
      * unfold off_diagonal in Hx. lra.
      * lra.
Qed.


(** The graph and its derivatives are represented as real functions.
    The transform is a relation: h = (d/dz)^(n+1)[(z-a)^n F] / (n+1)!.
    All derivative witnesses are ordinary real derivatives. *)
Definition weighted_transform (n : nat) (F h : R -> R) : Prop :=
  exists J : nat -> R -> R,
    has_jet (S n) J /\
    (forall x, off_diagonal x -> J O x = (x-a)^n * F x) /\
    (forall x, off_diagonal x -> J (S n) x = INR (fact (S n)) * h x).

Definition continuous_on_box (f : R -> R) : Prop :=
  forall x, lo <= x <= hi -> continuity_pt f x.

Theorem weighted_kernel (n : nat) (E : R -> R) :
  continuous_on_box E -> E a = 0 ->
  weighted_transform n E (fun _ => 0) ->
  forall x, lo <= x <= hi -> E x = 0.
Proof.
  intros Hc Ha [J [HJ [H0 Htop]]] x Hx.
  destruct (Req_dec x a) as [->|Hne]; [assumption|].
  apply (shrink_limit E x a 0 (Hc x Hx)).
  intros t Ht.
  apply (weighted_jet_zero n J E (Hc a anchor) Ha HJ).
  - intros y Hy. rewrite Htop by assumption. ring.
  - exact H0.
  - replace (shrink x t a) with (shrink a (1-t) x) by (unfold shrink; ring).
    apply shrink_inside; try assumption; lra.
Qed.

(** Equality of transforms and one diagonal value determine the whole
    graph. In particular this recovers the initial condition at a = 0. *)
Theorem weighted_injective (n : nat) (F G h k : R -> R) :
  continuous_on_box F -> continuous_on_box G -> F a = G a ->
  weighted_transform n F h -> weighted_transform n G k ->
  (forall x, off_diagonal x -> h x = k x) ->
  forall x, lo <= x <= hi -> F x = G x.
Proof.
  intros HF HG Ha [J [HJ [J0 Jn]]] [K [HK [K0 Kn]]] Heq.
  assert (H : weighted_transform n (F-G)%F (fun _ => 0)).
  { exists (fun (i : nat) => (J i - K i)%F).
    split.
    - intros i x Hi Hx. apply derivable_pt_lim_minus.
      + apply HJ; assumption.
      + apply HK; assumption.
    - unfold minus_fct. split; intros y Hy.
      + rewrite (J0 y Hy), (K0 y Hy). ring.
      + rewrite (Jn y Hy), (Kn y Hy), (Heq y Hy). ring. }
  assert (Hc : continuous_on_box (F-G)%F).
  { intros y Hy. apply continuity_pt_minus; [apply HF|apply HG]; exact Hy. }
  assert (Ha0 : (F-G)%F a = 0) by (unfold minus_fct; lra).
  intros x Hx. pose proof (weighted_kernel _ _ Hc Ha0 H _ Hx).
  unfold minus_fct in *. lra.
Qed.


Lemma derivative_off (F G : R -> R) x d :
  off_diagonal x ->
  (forall y, off_diagonal y -> F y = G y) ->
  derivable_pt_lim F x d -> derivable_pt_lim G x d.
Proof.
  intros [Hx Hne] Heq HD.
  destruct (Rdichotomy _ _ Hne).
  - apply (derivable_pt_lim_locally_ext F G x lo a d); try lra; try assumption.
    intros y Hy. apply Heq. unfold off_diagonal. lra.
  - apply (derivable_pt_lim_locally_ext F G x a hi d); try lra; try assumption.
    intros y Hy. apply Heq. unfold off_diagonal. lra.
Qed.

Lemma shift_weight_derivative (n : nat) x :
  derivable_pt_lim (fun y => (y-a)^n) x (INR n * (x-a)^(Nat.pred n)).
Proof.
  replace (INR n * (x-a)^Nat.pred n)
    with (INR n * (x-a)^Nat.pred n * (1-0)) by ring.
  apply (derivable_pt_lim_comp (id - fct_cte a)%F (fun z => z^n)).
  - apply derivable_pt_lim_minus.
    + apply derivable_pt_lim_id.
    + apply derivable_pt_lim_const.
  - apply derivable_pt_lim_pow.
Qed.

(** Product rule for W = (z-a)^n (f-g) and M = (f-g)/(z-a).
    It yields W' = (z-a)^n (Q + (n+1) M), where Q = f' - M. *)
Lemma shift_weight_first (n : nat) (f : R -> R) g x q M :
  derivable_pt_lim f x q -> f x - g = (x-a)*M ->
  derivable_pt_lim (fun y => (y-a)^n * (f y-g)) x
    ((x-a)^n * ((q-M)+INR (S n)*M)).
Proof.
  intros Hd HM.
  replace ((x-a)^n * ((q-M)+INR (S n)*M)) with
    (INR n * (x-a)^(Nat.pred n) * (f x-g) + (x-a)^n * (q-0)).
  - apply (derivable_pt_lim_mult (fun y => (y-a)^n) (f - fct_cte g)%F).
    + apply shift_weight_derivative.
    + apply derivable_pt_lim_minus; [exact Hd | apply derivable_pt_lim_const].
  - rewrite HM, S_INR. destruct n.
    + simpl. ring.
    + change (INR (S n) * (x-a)^n * ((x-a)*M) +
         ((x-a)*(x-a)^n) * (q-0)
       = ((x-a)*(x-a)^n) * (q-M+(INR (S n)+1)*M)).
      ring.
Qed.

Definition jet_shift (n : nat) (J : nat -> R -> R) (hz : R -> R)
    (i : nat) (x : R) : R :=
  if Nat.eq_dec i (S n) then INR (fact (S n))*hz x else J (S i) x.

Lemma jet_shift_lower n J hz (i : nat) :
  (i < S n)%nat -> jet_shift n J hz i = J (S i).
Proof.
  intros Hi. unfold jet_shift. destruct (Nat.eq_dec i (S n)); [lia|reflexivity].
Qed.

Lemma jet_shift_top n J hz x :
  jet_shift n J hz (S n) x = INR (fact (S n))*hz x.
Proof.
  unfold jet_shift. destruct (Nat.eq_dec (S n) (S n)); [reflexivity | lia].
Qed.

Lemma differentiate_jet (n : nat) J h hz :
  has_jet (S n) J ->
  (forall y, off_diagonal y -> J (S n) y = INR (fact (S n)) * h y) ->
  (forall y, off_diagonal y -> derivable_pt_lim h y (hz y)) ->
  has_jet (S n) (jet_shift n J hz).
Proof.
  intros HJ Htop Hhz i x Hi Hx.
  rewrite jet_shift_lower by exact Hi.
  destruct (Nat.eq_dec i n) as [->|Hne].
  - rewrite jet_shift_top.
    apply (derivative_off (mult_real_fct (INR (fact (S n))) h)); [assumption| |].
    + intros y Hy. symmetry. apply Htop. assumption.
    + apply derivable_pt_lim_scal. apply Hhz. assumption.
  - rewrite jet_shift_lower by lia. apply HJ; [lia|assumption].
Qed.

(** Manuscript lines 528--529. The partial derivative hz is required
    only in the open intervals. The transform of M is called DM. *)
Theorem transform_Q (n : nat) (f q M h hz DM : R -> R) g :
  weighted_transform n (fun y => f y - g) h ->
  weighted_transform n M DM ->
  (forall y, off_diagonal y -> derivable_pt_lim h y (hz y)) ->
  (forall y, off_diagonal y -> derivable_pt_lim f y (q y)) ->
  (forall y, off_diagonal y -> f y-g = (y-a)*M y) ->
  weighted_transform n (fun y => q y-M y) (fun y => hz y - INR (S n) * DM y).
Proof.
  intros [J [HJ [J0 Jn]]] [K [HK [K0 Kn]]] Hhz Hq HM.
  pose proof (differentiate_jet n J h hz HJ Jn Hhz) as Hshift.
  exists (fun i => (jet_shift n J hz i - mult_real_fct (INR (S n)) (K i))%F).
  split.
  - intros i x Hi Hx. apply derivable_pt_lim_minus.
    + apply Hshift; assumption.
    + apply derivable_pt_lim_scal. apply HK; assumption.
  - unfold minus_fct, mult_real_fct. split; intros x Hx.
    + rewrite jet_shift_lower by lia. rewrite (K0 x Hx).
      assert (HJ1 : J 1%nat x =
        (x-a)^n * ((q x - M x)+INR (S n)*M x)).
      { apply (uniqueness_limite (J O) x).
        - apply HJ; [lia|assumption].
        - apply (derivative_off (fun y => (y-a)^n * (f y-g))).
          + assumption.
          + intros y Hy. symmetry. apply J0. assumption.
          + apply shift_weight_first; [apply Hq|apply HM]; assumption. }
      rewrite HJ1. ring.
    + rewrite jet_shift_top, (Kn x Hx). ring.
Qed.


Lemma weighted_unique (n : nat) F h k :
  weighted_transform n F h -> weighted_transform n F k ->
  forall x, off_diagonal x -> h x = k x.
Proof.
  intros [J [HJ [J0 Jn]]] [K [HK [K0 Kn]]].
  assert (Heq : forall i, (i <= S n)%nat ->
                  forall x, off_diagonal x -> J i x = K i x).
  { induction i as [|i IH]; intros Hi x Hx.
    - rewrite (J0 x Hx), (K0 x Hx). reflexivity.
    - apply (uniqueness_limite (K i) x).
      + apply (derivative_off (J i)); [exact Hx | apply IH; lia|apply HJ; [lia|assumption]].
      + apply HK; [lia|assumption]. }
  intros x Hx. specialize (Heq (S n) ltac:(lia) x Hx).
  rewrite (Jn x Hx), (Kn x Hx) in Heq.
  eapply Rmult_eq_reg_l; [exact Heq | apply INR_fact_neq_0].
Qed.

Lemma weighted_scale (n : nat) F h c :
  weighted_transform n F h ->
  weighted_transform n (fun x => c * F x) (fun x => c * h x).
Proof.
  intros [J [HJ [J0 Jn]]].
  exists (fun i => mult_real_fct c (J i)). split.
  - intros i x Hi Hx. apply derivable_pt_lim_scal, HJ; assumption.
  - unfold mult_real_fct. split; intros x Hx.
    + rewrite (J0 x Hx). ring.
    + rewrite (Jn x Hx). ring.
Qed.

Lemma weighted_add (n : nat) F G h k :
  weighted_transform n F h -> weighted_transform n G k ->
  weighted_transform n (fun x => F x + G x) (fun x => h x + k x).
Proof.
  intros [J [HJ [J0 Jn]]] [K [HK [K0 Kn]]].
  exists (fun i => (J i + K i)%F). split.
  - intros i x Hi Hx. apply derivable_pt_lim_plus; [apply HJ|apply HK]; assumption.
  - unfold plus_fct. split; intros x Hx.
    + rewrite (J0 x Hx), (K0 x Hx). ring.
    + rewrite (Jn x Hx), (Kn x Hx). ring.
Qed.

Fixpoint falling (n i : nat) : R :=
  match i with
  | O => 1
  | S j => falling n j * INR (n-j)
  end.

Lemma weighted_const (n : nat) c :
  weighted_transform n (fun _ => c) (fun _ => 0).
Proof.
  exists (fun i y => (c*falling n i)*(y-a)^(n-i)). split.
  - intros i x Hi Hx.
    change (derivable_pt_lim (mult_real_fct (c*falling n i) (fun y => (y-a)^(n-i))) x
      (c * (falling n i * INR (n-i)) * (x-a)^(n-S i))).
    replace (c * (falling n i * INR (n-i)) * (x-a)^(n-S i)) with
      (c * falling n i * (INR (n-i) * (x-a)^Nat.pred (n-i)))
      by (replace (n-S i)%nat with (Nat.pred (n-i)) by lia; ring).
    apply derivable_pt_lim_scal. apply shift_weight_derivative.
  - split; intros x Hx.
    + rewrite Nat.sub_0_r. simpl. ring.
    + cbn [falling]. rewrite Nat.sub_diag. cbn [INR]. ring.
Qed.


(** Reconstruction at a fixed clock value a, corresponding to lines
    614--628. Here fa and ha are partial derivatives at fixed z.
    Hmixed is the mixed-derivative identity for W_a in lines 617--622.
    Hf, Hmixed and the transform witnesses for M and BQ still need to
    be supplied by the construction of the integral solution.
    The equation for h is needed only away from the diagonal. *)
Theorem recover_graph_equation
    (n : nat) (f q fa M B h ha hz DM DQ DBQ : R -> R) (g gp : R)
    (Hf : weighted_transform n (fun y => f y - g) h)
    (Hmixed : weighted_transform n
      (fun y => fa y - INR n * M y - gp) ha)
    (HM : weighted_transform n M DM)
    (HQ : weighted_transform n (fun y => q y-M y) DQ)
    (HBQ : weighted_transform n (fun y => B y * (q y-M y)) DBQ)
    (Hhz : forall y, off_diagonal y -> derivable_pt_lim h y (hz y))
    (Hq : forall y, off_diagonal y -> derivable_pt_lim f y (q y))
    (Hsec : forall y, off_diagonal y -> f y-g = (y-a)*M y)
    (Hdiag : q a = M a)
    (Hgp : gp = INR (S n) * q a)
    (Hchain : gp = fa a + q a)
    (Hcfa : continuous_on_box fa)
    (HcM : continuous_on_box M)
    (HcB : continuous_on_box B)
    (Hcq : continuous_on_box q)
    (Htransport : forall y, off_diagonal y ->
      ha y - INR n * B y * hz y =
      INR n * ((DBQ y - B y * DQ y) - INR (S n) * B y * DM y)) :
  forall y, lo <= y <= hi ->
    fa y = INR n * M y + INR n * B y * (q y - M y).
Proof.
  pose proof (transform_Q n f q M h hz DM g Hf HM Hhz Hq Hsec) as HQ'.
  pose proof (weighted_unique n _ _ _ HQ HQ') as HDQ.
  pose proof (weighted_add n _ _ _ _ Hmixed (weighted_const n gp)) as Hleft.
  pose proof (weighted_scale n _ _ (INR n) HBQ) as Hright.
  assert (Heq : forall y, off_diagonal y -> ha y + 0 = INR n * DBQ y).
  { intros y Hy. specialize (Htransport y Hy).
    rewrite (HDQ y Hy) in Htransport. lra || nra. }
  assert (HcL : continuous_on_box
    (fun y => fa y - INR n * M y - gp + gp)).
  { intros y Hy.
    apply (continuity_pt_plus
      (fa - mult_real_fct (INR n) M - fct_cte gp)%F (fct_cte gp)).
    - apply continuity_pt_minus.
      + apply continuity_pt_minus; [apply Hcfa | apply continuity_pt_scal, HcM]; assumption.
      + apply continuity_pt_const. intros b c. reflexivity.
    - apply continuity_pt_const. intros b c. reflexivity. }
  assert (HcR : continuous_on_box
    (fun y => INR n * (B y * (q y-M y)))).
  { intros y Hy. apply (continuity_pt_scal (B * (q-M))%F).
    apply continuity_pt_mult.
    - apply HcB. assumption.
    - apply continuity_pt_minus; [apply Hcq|apply HcM]; assumption. }
  assert (Heqa : fa a - INR n * M a - gp + gp = INR n * (B a * (q a-M a))).
  { rewrite S_INR in Hgp. rewrite <- Hdiag. nra. }
  intros y Hy.
  pose proof (weighted_injective n _ _ _ _ HcL HcR Heqa Hleft Hright Heq y Hy).
  nra.
Qed.

(** The same inversion recovers the actual initial graph, including both
    endpoints, from its prescribed transform and value at the anchor. *)
Theorem recover_initial_graph (n : nat) (f f0 h0 : R -> R) :
  continuous_on_box f -> continuous_on_box f0 -> f a = f0 a ->
  weighted_transform n f h0 -> weighted_transform n f0 h0 ->
  forall x, lo <= x <= hi -> f x = f0 x.
Proof.
  intros Hf Hg Ha HF HG.
  exact (weighted_injective n f f0 h0 h0 Hf Hg Ha HF HG (fun _ _ => eq_refl)).
Qed.

End Kernel.
