(** Calculus of Euler jets and the transform used in the graph PDE.
    The tower input need only have the stated derivative on each open
    side. The anchor is excluded throughout these differentiations. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export Transform EulerTower.
Open Scope R_scope.

Definition TowerEq (p:nat) (C:nat->Field) : Prop :=
  forall j, (j<p)%nat -> forall x a, x<>a ->
    derivable_pt_lim (fun y=>C j y a) x
      (INR (S j)*(C (S j) x a - C j x a)/(x-a)).

Lemma tower_eq_of_tower p C (ht:Tower p C) : TowerEq p C.
Proof.
  destruct ht as [hg he]. intros j hj x a hne.
  rewrite <- (he j hj x a).
  replace ((x-a)*Dx (C j) x a/(x-a)) with (Dx (C j) x a) by (field; lra).
  exact (proj1 (proj2 (hg j ltac:(lia))) x a).
Qed.

Lemma extendTower_eq p C j (hj:(j<=p)%nat) :
  extendTower p C j = C j.
Proof.
  unfold extendTower. destruct (Nat.eq_dec j (S p)); [lia|reflexivity].
Qed.

Lemma extended_tower_eq p C (ht:Tower p C) : TowerEq (S p) (extendTower p C).
Proof.
  intros j hj x a hne. rewrite (extendTower_eq p C j ltac:(lia)).
  destruct (Nat.eq_dec j p) as [->|H].
  - unfold extendTower. destruct (Nat.eq_dec (S p) (S p)); [|lia].
    replace (INR (S p) * (C p x a + (x-a)*Dx (C p) x a/INR (S p) - C p x a)/(x-a))
      with (Dx (C p) x a) by (field; pose proof (lt_0_INR (S p) ltac:(lia)); lra).
    exact (proj1 (proj2 (proj1 ht p ltac:(lia))) x a).
  - rewrite (extendTower_eq p C (S j) ltac:(lia)).
    apply (tower_eq_of_tower p C ht); [lia|exact hne].
Qed.

Lemma extended_jet_eq p C j i (hij:(j+i<=p)%nat) x a :
  towerJ (extendTower p C) j i x a = towerJ C j i x a.
Proof.
  revert j hij. induction i as [|i IH]; intros j hij; cbn [towerJ].
  - rewrite extendTower_eq by lia. reflexivity.
  - rewrite !IH by lia. reflexivity.
Qed.

Lemma tower_derivative p C (ht:TowerEq p C) j i (hij:(j+i<p)%nat) x a
    (hne:x<>a) :
  derivable_pt_lim (fun y => towerJ C j i y a) x
     (towerJ C j (S i) x a / (x-a)).
Proof.
  revert j hij. induction i as [|i IH]; intros j hij.
  - apply (ht j ltac:(lia) x a hne).
  - change (derivable_pt_lim
      (mult_real_fct (INR (S j))
        (minus_fct (fun y=>towerJ C (S j) i y a) (fun y=>towerJ C j i y a))) x
      (INR (S j)*(towerJ C (S j) (S i) x a-towerJ C j (S i) x a)/(x-a))).
    replace (INR (S j)*(towerJ C (S j) (S i) x a-towerJ C j (S i) x a)/(x-a))
      with (INR (S j)*(towerJ C (S j) (S i) x a/(x-a)-towerJ C j (S i) x a/(x-a)))
      by (unfold Rdiv; ring).
    apply derivable_pt_lim_scal, derivable_pt_lim_minus; apply IH; lia.
Qed.

Lemma tower_ejet lo hi a p C (ht:TowerEq p C) j k (hjk:(j+k<=p)%nat) :
  ejet lo hi a k (towerArray C j a).
Proof.
  intros i x hi' hx. exact (tower_derivative p C ht j i ltac:(lia) x a (proj2 hx)).
Qed.

Definition dropJ (m:nat) (J:nat->R->R) (i:nat) := J (i+m)%nat.

Lemma dropJ_step (i:nat) (J:nat->R->R) :
  shiftJ (dropJ i J) = dropJ (S i) J.
Proof.
  apply functional_extensionality. intro j.
  unfold shiftJ,dropJ. replace (j+S i)%nat with (S j+i)%nat by lia. reflexivity.
Qed.

Lemma tower_raised_general C a k i x :
  raisedE k (dropJ i (towerArray C O a)) x =
  INR (fact k) * towerJ C k i x a.
Proof.
  revert i. induction k as [|k IH]; intro i.
  - change (towerJ C 0 i x a = 1 * towerJ C 0 i x a). ring.
  - cbn [raisedE]. rewrite dropJ_step, !IH.
    change (INR (fact k) * (INR (S k)*(towerJ C (S k) i x a-towerJ C k i x a)) +
      INR (S k)*(INR (fact k)*towerJ C k i x a) =
      INR (S k * fact k)*towerJ C (S k) i x a).
    rewrite mult_INR. ring.
Qed.

Lemma tower_raised C a k x :
  raisedE k (towerArray C O a) x = INR (fact k)*C k x a.
Proof.
  pose proof (tower_raised_general C a k O x) as h.
  replace (dropJ O (towerArray C O a)) with (towerArray C O a) in h.
  - exact h.
  - apply functional_extensionality. intro i. unfold dropJ. now rewrite Nat.add_0_r.
Qed.

(** Prepend one derivative to an ordinary derivative chain, using
    explicit representative functions on the whole real line. *)
Definition prependJ (F:R->R) (J:nat->R->R) (i:nat) : R->R :=
  match i with O => F | S j => J j end.

Lemma prepend_jet lo hi a k F J
    (hF:forall x, off_diagonal lo hi a x -> derivable_pt_lim F x (J O x))
    (hJ:has_jet lo hi a k J) :
  has_jet lo hi a (S k) (prependJ F J).
Proof.
  intros [|i] x hi' hx.
  - apply hF. assumption.
  - apply hJ; [lia|assumption].
Qed.

Definition plusE (J:nat->R->R) (b:R) (i:nat) (x:R) :=
  J (S i) x + b * J i x.

Lemma plusE_jet lo hi a k J b (hj : ejet lo hi a (S k) J) :
  ejet lo hi a k (plusE J b).
Proof.
  intros i x h hx. unfold plusE.
  replace ((J (S (S i)) x + b*J (S i) x)/(x-a)) with
    (J (S (S i)) x / (x-a)+b*(J (S i) x / (x-a))) by (unfold Rdiv; ring).
  exact (derivable_pt_lim_plus _ _ _ _ _ (hj (S i) x ltac:(lia) hx)
    (derivable_pt_lim_scal _ b _ _ (hj i x ltac:(lia) hx))).
Qed.

Lemma raised_plusE k J b x :
  raisedE k (plusE J b) x = raisedE k (shiftJ J) x + b*raisedE k J x.
Proof.
  revert J. induction k as [|k IH]; intros J.
  - reflexivity.
  - cbn [raisedE].
    change (shiftJ (plusE J b)) with (plusE (shiftJ J) b).
    rewrite !IH. ring.
Qed.

(** Differentiating w^k F k times gives (A+1)...(A+k) F. Keeping the
    bottom and top functions exact avoids assumptions at the anchor. *)
Theorem raised_to_ordinary lo hi a k J (hj:ejet lo hi a k J) :
  exists K:nat->R->R, has_jet lo hi a k K /\
    (forall x, K O x = (x-a)^k * J O x) /\
    (forall x, K k x = raisedE k J x).
Proof.
  revert J hj. induction k as [|k IH]; intros J hj.
  - exists J. split.
    + intros i x hi'. lia.
    + split; intro x; cbn [pow raisedE]; ring.
  - destruct (IH _ (plusE_jet lo hi a k J (INR (S k)) hj))
        as [K [hK [h0 hk]]].
    exists (prependJ (fun x=>(x-a)^(S k)*J O x) K). split.
    + apply prepend_jet; [|exact hK].
      intros x hx. rewrite h0. unfold plusE.
      pose proof (derivable_pt_lim_mult _ _ _ _ _
        (shift_weight_derivative a (S k) x) (hj O x ltac:(lia) hx)) as h.
      change (derivable_pt_lim (fun y=>(y-a)^(S k)*J O y) x
        ((INR (S k)*(x-a)^k)*J O x+(x-a)^(S k)*(J 1%nat x/(x-a)))) in h.
      replace ((x-a)^k*(J 1%nat x+INR (S k)*J O x))
        with ((INR (S k)*(x-a)^k)*J O x+(x-a)^(S k)*(J 1%nat x/(x-a))).
      * exact h.
      * cbn [pow]. field. unfold off_diagonal in hx. lra.
    + split; intro x.
      * reflexivity.
      * change (K k x = raisedE (S k) J x). rewrite hk, raised_plusE. reflexivity.
Qed.

(** In (9), C_0 is the average M and C_p is h. Consequently
    D_a ((x-a) M) = h. This also applies with h_a as input, even if
    h_a has no spatial derivative. *)
Theorem tower_weighted (lo hi a:R) (n:nat) (C:nat->Field)
    (ht:TowerEq (S n) C) :
  weighted_transform lo hi a n (fun x=>(x-a)*C O x a) (fun x=>C (S n) x a).
Proof.
  pose proof (tower_ejet lo hi a (S n) C ht O (S n) ltac:(lia)) as hj.
  destruct (raised_to_ordinary _ _ _ _ _ hj) as [K [hK [h0 hk]]].
  exists K. split; [exact hK|]. split; intros x hx.
  - rewrite h0. change ((x-a)*(x-a)^n*C O x a = (x-a)^n*((x-a)*C O x a)).
    ring.
  - rewrite hk. apply tower_raised.
Qed.
