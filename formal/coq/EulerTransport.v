(** Instantiate the transport theorem with actual Euler derivatives.
    C is a tower of normalized averages. Its entries 0, 1 and p are
    M, q and h respectively. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export EulerProduct CoefficientSyntax CoefficientDerivative Bridge Sweep.
Open Scope R_scope.

Lemma weighted_ext lo hi a n F G h k
    (hw:weighted_transform lo hi a n F h)
    (hf:forall x, off_diagonal lo hi a x -> F x=G x)
    (hh:forall x, off_diagonal lo hi a x -> h x=k x) :
  weighted_transform lo hi a n G k.
Proof.
  destruct hw as [J [hj [h0 ht]]]. exists J. split; [exact hj|].
  split; intros x hx.
  - rewrite <- (hf x hx). apply h0. exact hx.
  - rewrite <- (hh x hx). apply ht. exact hx.
Qed.

(** Time differentiation of the moving integral gives the same weighted
    primitive of h_a, plus a constant. Constants map to zero. *)
Lemma mixed_from_tower lo hi a n (D:nat->Field) (hD:TowerEq (S n) D)
    (G k:R->R) (c:R)
    (he:forall x, off_diagonal lo hi a x -> G x = c + (x-a)*D O x a)
    (hk:forall x, off_diagonal lo hi a x -> D (S n) x a = k x) :
  weighted_transform lo hi a n G k.
Proof.
  pose proof (weighted_add lo hi a n _ _ _ _
    (weighted_const lo hi a n c) (tower_weighted lo hi a n D hD)) as h.
  apply (weighted_ext _ _ _ _ _ _ _ _ h).
  - intros x hx. symmetry. apply he; assumption.
  - intros x hx. rewrite Rplus_0_l. apply hk; assumption.
Qed.

Definition towerDM (n:nat) (C:nat->Field) (x a:R) :=
  transformE n a (towerArray C O a) x.

Definition towerDQ (n:nat) (C:nat->Field) (x a:R) :=
  transformE n a (Qarray (S n) C a) x.

Definition towerDBQ (n:nat) (C:nat->Field) (x a:R) :=
  transformE n a (mulJ (Bjet a (towerArray C O a)) (Qarray (S n) C a)) x.

Lemma tower_B (C:nat->Field) a
    (hdiag:C O a a = C 1%nat a a) x :
  Bjet a (towerArray C O a) O x = graph_B (C 1%nat) (C O) x a.
Proof.
  rewrite Bjet_base. unfold graph_B, towerArray. cbn [towerJ].
  rewrite hdiag. reflexivity.
Qed.

Lemma tower_source n C x a (hdiag:C O a a = C 1%nat a a) :
  coefG n C x a =
   INR n*((towerDBQ n C x a - graph_B (C 1%nat) (C O) x a * towerDQ n C x a) -
     INR (S n)*graph_B (C 1%nat) (C O) x a*towerDM n C x a).
Proof.
  unfold coefG. rewrite source_tower_identity, (tower_B C a hdiag x).
  reflexivity.
Qed.

(** No Euler derivative witnesses are required from the caller. *)
Theorem tower_transport_slice (n:nat) (C:nat->Field) (f r:Field) (a:R)
    (ht:Tower (S n) C)
    (hh:GT (C (S n)))
    (hdiag:C O a a = C 1%nat a a)
    (htrace:derivable_pt_lim (diag f) a (INR (S n)*C 1%nat a a))
    (hrc:continuous_on_box 0 2 (slice r a))
    (hf:forall x, off_diagonal 0 2 a x -> f x a-f a a=(x-a)*C O x a)
    (hmix:weighted_transform 0 2 a n
      (fun x=>r x a-INR n*C O x a-INR (S n)*C 1%nat a a)
      (slice (Dt (C (S n))) a))
    (he:forall x, off_diagonal 0 2 a x ->
      Dt (C (S n)) x a + coefU n C x a * Dx (C (S n)) x a = coefG n C x a) :
  TransportSlice n f (C 1%nat) r (C O) (C (S n)) (Dx (C (S n))) (Dt (C (S n)))
      (towerDM n C) (towerDQ n C) (towerDBQ n C) a.
Proof.
  pose proof (tower_eq_of_tower _ _ ht) as ht'.
  pose proof (tower_ejet 0 2 a _ _ ht' O (S n) ltac:(lia)) as hM.
  pose proof (Qarray_ejet 0 2 a _ _ ht) as hQ.
  pose proof (Bjet_ejet _ _ _ _ _ hM) as hB.
  constructor.
  - exact htrace.
  - exact hrc.
  - intros x _. apply slice_continuous. exact (proj1 (proj1 ht O ltac:(lia)) x a).
  - apply (weighted_ext _ _ _ _ _ _ _ _ (tower_weighted 0 2 a n C ht')).
    + intros x hx. symmetry. exact (hf x hx).
    + intros x _. reflexivity.
  - exact hmix.
  - exact (ejet_weighted _ _ _ n _ hM).
  - apply (weighted_ext _ _ _ _ _ _ _ _ (ejet_weighted _ _ _ n _ hQ)).
    + intros x _. apply Qarray_base.
    + intros x _. reflexivity.
  - apply (weighted_ext _ _ _ _ _ _ _ _ (ejet_weighted _ _ _ n _
      (product_ejet _ _ _ _ _ _ hB hQ))).
    + intros x _. cbn [mulJ]. rewrite (tower_B C a hdiag), Qarray_base. reflexivity.
    + intros x _. reflexivity.
  - intros x _. exact (proj1 (proj2 (proj1 ht (S n) ltac:(lia))) x a).
  - intros x _. exact (proj1 hh x a).
  - intros x hx. specialize (he x hx).
    rewrite (tower_source n C x a hdiag) in he.
    unfold coefU in he. rewrite (tower_B C a hdiag) in he.
    rewrite <- he. ring.
Qed.

Theorem transformed_from_tower (n:nat) (C:nat->Field) (f r:Field)
    (ht:Tower (S n) C)
    (hh:GT (C (S n)))
    (hdiag:forall a, window a -> C O a a = C 1%nat a a)
    (htrace:forall a, window a -> derivable_pt_lim (diag f) a (INR (S n)*C 1%nat a a))
    (hrc:forall a, window a -> continuous_on_box 0 2 (slice r a))
    (hf:forall x a, off_diagonal 0 2 a x -> window a -> f x a-f a a=(x-a)*C O x a)
    (hmix:forall a, window a -> weighted_transform 0 2 a n
      (fun x=>r x a-INR n*C O x a-INR (S n)*C 1%nat a a)
      (slice (Dt (C (S n))) a))
    (he:forall x a, off_diagonal 0 2 a x -> window a ->
      Dt (C (S n)) x a + coefU n C x a * Dx (C (S n)) x a = coefG n C x a) :
  Transformed n f (C 1%nat) r (C O).
Proof.
  exists (C (S n)), (Dx (C (S n))), (Dt (C (S n))),
    (towerDM n C), (towerDQ n C), (towerDBQ n C).
  intros a ha. exact (tower_transport_slice n C f r a ht hh (hdiag a ha)
    (htrace a ha) (hrc a ha) (fun x hx=>hf x a hx ha) (hmix a ha)
    (fun x hx=>he x a hx ha)).
Qed.
