(** Euler transforms and product formula for the graph transport source. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export EulerAlgebra.
Open Scope R_scope.

Lemma shift_ejet lo hi a k J (hj:ejet lo hi a (S k) J) :
  ejet lo hi a k (shiftJ J).
Proof. intros i x hi' hx. apply hj; [lia|assumption]. Qed.

Lemma smaller_ejet lo hi a k j J (hj:ejet lo hi a k J) (hle:(j<=k)%nat) :
  ejet lo hi a j J.
Proof. intros i x hi' hx. apply hj; [lia|assumption]. Qed.

Lemma subtract_ejet lo hi a k J K (hj:ejet lo hi a k J) (hk:ejet lo hi a k K) :
  ejet lo hi a k (fun i y=>J i y-K i y).
Proof.
  intros i x hi' hx.
  replace ((J (S i) x - K (S i) x)/(x-a)) with
    (J (S i) x/(x-a) - K (S i) x/(x-a)) by (unfold Rdiv; ring).
  exact (derivable_pt_lim_minus _ _ _ _ _ (hj i x hi' hx) (hk i x hi' hx)).
Qed.

Lemma raised_derivative lo hi a k J (hj:ejet lo hi a (S k) J) x
    (hx:off_diagonal lo hi a x) :
  derivable_pt_lim (raisedE k J) x (raisedE k (shiftJ J) x / (x-a)).
Proof.
  revert J hj. induction k as [|k IH]; intros J hj.
  - exact (hj O x ltac:(lia) hx).
  - pose proof (IH (shiftJ J) (shift_ejet _ _ _ _ _ hj)) as H1.
    pose proof (IH J (smaller_ejet lo hi a _ (S k) J hj ltac:(lia))) as H2.
    cbn [raisedE].
    replace ((raisedE k (shiftJ (shiftJ J)) x +
              INR (S k)*raisedE k (shiftJ J) x) / (x-a)) with
      (raisedE k (shiftJ (shiftJ J)) x / (x-a) +
       INR (S k)*(raisedE k (shiftJ J) x / (x-a))) by (unfold Rdiv; ring).
    exact (derivable_pt_lim_plus _ _ _ _ _ H1 (derivable_pt_lim_scal _ (INR (S k)) _ _ H2)).
Qed.

Definition appendJ (k:nat) (J:nat->R->R) (F:R->R) (i:nat) : R->R :=
  if Nat.eq_dec i (S k) then F else J i.

Lemma append_lower k J F i (hle:(i<=k)%nat) :
  appendJ k J F i = J i.
Proof. unfold appendJ. destruct (Nat.eq_dec i (S k)); [lia|reflexivity]. Qed.

Lemma append_top k J F : appendJ k J F (S k) = F.
Proof. unfold appendJ. destruct (Nat.eq_dec (S k) (S k)); [reflexivity|lia]. Qed.

Lemma append_jet lo hi a k J F
    (hJ:has_jet lo hi a k J)
    (hF:forall x, off_diagonal lo hi a x -> derivable_pt_lim (J k) x (F x)) :
  has_jet lo hi a (S k) (appendJ k J F).
Proof.
  intros i x hi' hx. rewrite append_lower by lia.
  destruct (Nat.eq_dec i k) as [->|hne].
  - rewrite append_top. apply hF; assumption.
  - rewrite append_lower by lia. apply hJ; [lia|assumption].
Qed.

(** D_n = A(A+1)...(A+n) / ((n+1)! (x-a)). *)
Definition transformE (n:nat) (a:R) (J:nat->R->R) (x:R) :=
  polyE (S n) J x / (INR (fact (S n)) * (x-a)).

Theorem ejet_weighted lo hi a n J (hj:ejet lo hi a (S n) J) :
  weighted_transform lo hi a n (J O) (transformE n a J).
Proof.
  destruct (raised_to_ordinary lo hi a n J (smaller_ejet lo hi a _ n J hj ltac:(lia)))
    as [K [hK [h0 hk]]].
  exists (appendJ n K (fun x=>polyE (S n) J x/(x-a))). split.
  - apply append_jet; [exact hK|].
    intros x hx. rewrite polyE_succ.
    apply (derivable_pt_lim_ext (raisedE n J)).
    + intro y. symmetry. apply hk.
    + exact (raised_derivative lo hi a n J hj x hx).
  - split; intros x hx.
    + rewrite append_lower by lia. apply h0.
    + rewrite append_top. unfold transformE. field.
      pose proof (INR_fact_neq_0 (S n)). unfold off_diagonal in hx. tauto || lra.
Qed.

(** The iterated Euler product rule. *)
Fixpoint mulJ (B Q:nat->R->R) (i:nat) (x:R) : R :=
  match i with
  | O => B O x * Q O x
  | S j => mulJ B (shiftJ Q) j x + mulJ (shiftJ B) Q j x
  end.

Lemma product_ejet lo hi a k B Q (hb:ejet lo hi a k B) (hq:ejet lo hi a k Q) :
  ejet lo hi a k (mulJ B Q).
Proof.
  revert B Q hb hq. induction k as [|k IH]; intros B Q hb hq [|i] x hi' hx; try lia.
  - cbn [mulJ]. unfold shiftJ.
    replace ((B O x*Q 1%nat x+B 1%nat x*Q O x)/(x-a)) with
      (B 1%nat x/(x-a)*Q O x + B O x*(Q 1%nat x/(x-a))) by (unfold Rdiv; ring).
    exact (derivable_pt_lim_mult _ _ _ _ _
      (hb O x ltac:(lia) hx) (hq O x ltac:(lia) hx)).
  - pose proof (IH B (shiftJ Q) (smaller_ejet lo hi a _ k _ hb ltac:(lia))
      (shift_ejet _ _ _ _ _ hq) i x ltac:(lia) hx) as H1.
    pose proof (IH (shiftJ B) Q (shift_ejet _ _ _ _ _ hb)
      (smaller_ejet lo hi a _ k _ hq ltac:(lia)) i x ltac:(lia) hx) as H2.
    change (derivable_pt_lim (plus_fct (mulJ B (shiftJ Q) i) (mulJ (shiftJ B) Q i)) x
      ((mulJ B (shiftJ Q) (S i) x + mulJ (shiftJ B) Q (S i) x)/(x-a))).
    replace ((mulJ B (shiftJ Q) (S i) x + mulJ (shiftJ B) Q (S i) x)/(x-a)) with
      (mulJ B (shiftJ Q) (S i) x/(x-a) + mulJ (shiftJ B) Q (S i) x/(x-a))
      by (unfold Rdiv; ring).
    exact (derivable_pt_lim_plus _ _ _ _ _ H1 H2).
Qed.

Lemma polyE_plus k J K x :
  polyE k (fun i y=>J i y + K i y) x = polyE k J x + polyE k K x.
Proof.
  revert J K. induction k as [|k IH]; intros J K.
  - reflexivity.
  - cbn [polyE].
    change (shiftJ (fun i y=>J i y + K i y))
      with (fun i y=>shiftJ J i y + shiftJ K i y).
    rewrite (IH (shiftJ J) (shiftJ K)), (IH J K). ring.
Qed.

Lemma polyE_mul k B Q x : polyE k (mulJ B Q) x = prodE k B Q x.
Proof.
  revert B Q. induction k as [|k IH]; intros B Q.
  - reflexivity.
  - cbn [polyE prodE].
    change (shiftJ (mulJ B Q)) with
      (fun i y=>mulJ B (shiftJ Q) i y + mulJ (shiftJ B) Q i y).
    rewrite (polyE_plus k (mulJ B (shiftJ Q)) (mulJ (shiftJ B) Q)), !IH. ring.
Qed.

Theorem commE_identity k B Q x :
  commE k B Q x = prodE k B Q x - B O x * polyE k Q x.
Proof.
  revert B Q. induction k as [|k IH]; intros B Q.
  - cbn [commE prodE polyE]. ring.
  - cbn [commE prodE polyE]. rewrite !IH. ring.
Qed.

(** The commutator uses only the first k entries of Q in a transform of
    order k. In particular an extension of the tower at p+1 cannot
    change the source. *)
Lemma prodE_congr k B Q Q' x
    (he:forall i, (i<=k)%nat -> Q i x = Q' i x) :
  prodE k B Q x = prodE k B Q' x.
Proof.
  revert B Q Q' he. induction k as [|k IH]; intros B Q Q' he.
  - cbn [prodE]. rewrite he by lia. reflexivity.
  - cbn [prodE].
    rewrite (IH B (shiftJ Q) (shiftJ Q') ltac:(intros i hi; apply he; lia)).
    rewrite (IH B Q Q' ltac:(intros i hi; apply he; lia)).
    rewrite (IH (shiftJ B) Q Q' ltac:(intros i hi; apply he; lia)).
    reflexivity.
Qed.

Lemma commE_congr k B Q Q' x
    (he:forall i, (i<k)%nat -> Q i x = Q' i x) :
  commE k B Q x = commE k B Q' x.
Proof.
  revert B Q Q' he. induction k as [|k IH]; intros B Q Q' he.
  - reflexivity.
  - cbn [commE].
    rewrite (IH B (shiftJ Q) (shiftJ Q') ltac:(intros i hi; apply he; lia)).
    rewrite (IH B Q Q' ltac:(intros i hi; apply he; lia)).
    rewrite (prodE_congr k (shiftJ B) Q Q' x ltac:(intros i hi; apply he; lia)).
    reflexivity.
Qed.

Theorem source_identity n a B Q M x :
  srcE n a B Q M x =
  INR n * ((transformE n a (mulJ B Q) x - B O x*transformE n a Q x)
    - INR (S n) * B O x * transformE n a M x).
Proof.
  unfold srcE, transformE. rewrite commE_identity, polyE_mul.
  unfold Rdiv. ring.
Qed.

Definition Qarray (p:nat) (C:nat->Field) (a:R) (i:nat) (x:R) :=
  towerJ (extendTower p C) 1 i x a - towerJ C O i x a.

Lemma Qarray_ejet lo hi a p C (ht:Tower p C) :
  ejet lo hi a p (Qarray p C a).
Proof.
  exact (subtract_ejet lo hi a p
    (towerArray (extendTower p C) 1%nat a) (towerArray C O a)
    (tower_ejet _ _ _ _ _ (extended_tower_eq p C ht) 1%nat p ltac:(lia))
    (tower_ejet _ _ _ _ _ (tower_eq_of_tower p C ht) O p ltac:(lia))).
Qed.

Lemma Qarray_low p C a i x (hi:(i<p)%nat) :
  Qarray p C a i x = towerJ C 1%nat i x a - towerJ C O i x a.
Proof. unfold Qarray. rewrite extended_jet_eq by lia. reflexivity. Qed.

Lemma Qarray_base n C a x :
  Qarray (S n) C a O x = C 1%nat x a - C O x a.
Proof. apply Qarray_low. lia. Qed.

Theorem source_tower_identity n a B C x :
  srcE n a B (fun i y=>towerJ C 1%nat i y a - towerJ C O i y a)
      (towerArray C O a) x =
  INR n * ((transformE n a (mulJ B (Qarray (S n) C a)) x -
             B O x*transformE n a (Qarray (S n) C a) x)
          - INR (S n) * B O x * transformE n a (towerArray C O a) x).
Proof.
  rewrite <- source_identity. unfold srcE.
  rewrite (commE_congr (S n) B (Qarray (S n) C a)
    (fun i y=>towerJ C 1%nat i y a - towerJ C O i y a) x
    (fun i hi => Qarray_low _ _ _ _ _ hi)).
  reflexivity.
Qed.
