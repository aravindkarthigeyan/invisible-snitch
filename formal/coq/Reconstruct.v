(** Reconstruction of the moving graph from the bottom of an Euler tower.
    The time trace is a primitive of p times the diagonal slope.
    No time derivative of a spatial derivative is used here. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Import AnalysisBase Algebra Transform EulerTransport.
Local Open Scope R_scope.

Lemma build_trace (p:R) (M:Field) (hc:JC M) :
    exists g, g 0=0 /\ forall a, window a -> derivable_pt_lim g a (p*M a a).
Proof.
  set (V := fun t=>p*M t t).
  assert (c : forall t, 0<=t<=3/2 -> continuity_pt V t).
  { intros t _. exact (continuity_pt_scal _ p t (diag_cont _ t (hc t t))). }
  pose (h := ltac:(lra) : 0<=3/2).
  pose (G := @primitive V 0 (3/2) h (@FTC_P1 V 0 (3/2) h c)).
  exists (fun t=>G t - G 0). split; [ring|].
  intros t ht. pose proof (@RiemannInt_P28 V 0 (3/2) t h c ht) as D.
  fold G in D. pose proof (derivable_pt_lim_minus _ _ _ _ _ D
      (derivable_pt_lim_const (G 0) t)) as L. rewrite Rminus_0_r in L.
  exact L.
Qed.

Definition built_graph (M:Field) (g:R->R) : Field :=
   fun x a=>g a + (x-a)*M x a.

Definition built_time (p:R) (M:Field) : Field :=
   fun x a=>p*M a a - M x a + (x-a)*Dt M x a.

Lemma built_diag M g : diag (built_graph M g) = g.
Proof. apply functional_extensionality. intro a. unfold diag, built_graph. ring. Qed.

Lemma built_spatial n C g (ht:Tower (S n) C) :
    HasX (built_graph (C O) g) (C 1%nat).
Proof.
  intros x a. pose proof (proj1 (proj2 (proj1 ht O ltac:(lia))) x a) as D.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const (g a) x)
    (derivable_pt_lim_mult _ _ _ _ _
      (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_id x)
          (derivable_pt_lim_const a x)) D)) as L.
  pose proof (proj2 ht O ltac:(lia) x a) as E.
  change ((x-a)*Dx (C O) x a=1*(C 1%nat x a-C O x a)) in E.
  unfold minus_fct, id, fct_cte in L.
  replace (0+((1-0)*C O x a+(x-a)*Dx (C O) x a)) with (C 1%nat x a) in L by lra.
  exact L.
Qed.

Lemma built_temporal p M g (ht:GT M)
    (dg:forall a, window a -> derivable_pt_lim g a (p*M a a)) :
    forall x a, window a -> derivable_pt_lim (built_graph M g x) a (built_time p M x a).
Proof.
  intros x a ha. pose proof (derivable_pt_lim_plus _ _ _ _ _ (dg a ha)
    (derivable_pt_lim_mult _ _ _ _ _
      (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_const x a)
          (derivable_pt_lim_id a)) (proj1 ht x a))) as L.
  unfold minus_fct, id, fct_cte in L.
  replace (built_time p M x a) with
    (p*M a a+((0-1)*M x a+(x-a)*Dt M x a)) by (unfold built_time; ring).
  exact L.
Qed.

Lemma built_initial n C g f0 (ht:Tower (S n) C) (hg:g 0=0)
    (hz:f0 0=0) (hc0:continuous_on_box 0 1 f0)
    (hi:weighted_transform 0 1 0 n f0 (fun x=>C (S n) x 0)) :
    forall x, 0<=x<=1 -> built_graph (C O) g x 0 = f0 x.
Proof.
  apply (recover_initial_graph 0 1 0 ltac:(lra) n
    (fun x=>built_graph (C O) g x 0) f0 (fun x=>C (S n) x 0)).
  - intros x _. apply derivable_continuous_pt.
    exists (C 1%nat x 0). exact (built_spatial n C g ht x 0).
  - exact hc0.
  - unfold built_graph. rewrite hz,hg. ring.
  - apply (weighted_ext _ _ _ _ _ _ _ _
       (tower_weighted 0 1 0 n C (tower_eq_of_tower _ _ ht))).
    + intros x _. unfold built_graph. rewrite hg. ring.
    + intros; reflexivity.
  - exact hi.
Qed.

Lemma built_field n C (hdiag : forall a, C O a a = C 1%nat a a) :
    field_u (INR (S n)) (C 1%nat) (C O) = coefU n C.
Proof.
  apply functional_extensionality. intro x.
  apply functional_extensionality. intro a.
  unfold field_u, drift, coefU. rewrite (tower_B _ _ (hdiag a) x).
  unfold graph_B. rewrite S_INR. ring.
Qed.

Theorem rebuild (n:nat) (C:nat->Field) (m K:R) (f0:R->R)
    (hn:(2<=S n)%nat) (ht:Tower (S n) C) (htime:GT (C O))
    (hc:forall j,(j<=S n)%nat->Reg m (C j))
    (hdiag:forall a,C O a a=C 1%nat a a)
    (hsize:0<=m<=1/2 /\ (INR (S n)-1)*m^2<=1/2)
    (hk:0<=K) (hu:Reg K (coefU n C))
    (hz:f0 0=0) (hc0:continuous_on_box 0 1 f0)
    (hi:weighted_transform 0 1 0 n f0 (fun x=> C (S n) x 0)) :
    exists f r, RegularGraph (INR (S n)) m K f0 f (C 1%nat) r (C O) /\
      (forall x a,r x a=INR (S n)*C O a a - C O x a +(x-a)*Dt(C O) x a) /\
      (forall a,window a -> derivable_pt_lim (diag f) a (INR(S n)*C 1%nat a a)) /\
      (forall a, window a -> continuous_on_box 0 2 (slice r a)).
Proof.
  pose proof (proj1 (proj1 ht O ltac:(lia))) as hm.
  destruct (build_trace (INR (S n)) (C O) hm) as [g [hg D]].
  exists (built_graph (C O) g), (built_time (INR (S n)) (C O)).
  split.
  - constructor.
    + exact hz.
    + exact (built_initial n C g f0 ht hg hz hc0 hi).
    + exact (built_spatial n C g ht).
    + exact (built_temporal _ _ _ htime D).
    + intros x a _. exact (proj1 (proj1 ht 1%nat ltac:(lia)) x a).
    + intros x a _ _. unfold built_graph. ring.
    + intros a _. apply hdiag.
    + exact hsize.
    + exact (proj1 (proj2 (hc O ltac:(lia)))).
    + exact hk.
    + intros z a dz. rewrite (built_field n C hdiag).
      exact (jc_path _ z id _ (proj1 (proj1 hu)) dz
         (derivable_continuous_pt _ _ (derivable_pt_id a))).
    + rewrite (built_field n C hdiag). exact (reg_lip _ _ hu).
  - split; [intros; reflexivity|]. split.
    + intros a ha. rewrite built_diag, <- (hdiag a). apply D, ha.
    + intros a _ x _. apply slice_continuous.
      exact (jc_add _ _
        (jc_sub _ _ (jc_scale _ _ (jc_diag _ hm)) hm)
        (jc_mul _ _ (jc_sub _ _ jc_x jc_a) (proj2 htime)) x a).
Qed.
