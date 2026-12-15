(** Estimates for characteristics on the full clock interval. *)
From Coq Require Import Reals Ranalysis5 Psatz.
From Snitch Require Import SweepCore Chain Flow.
Open Scope R_scope.

Definition EvolField := R -> R -> R.
Definition path_deriv (f df:R->R) :=
    forall a, window a -> derivable_pt_lim f a (df a).
Definition char_path (u:EvolField) (X:R->R) :=
    path_deriv X (fun a => u (X a) a).

Lemma ev_abs_zero x : Rabs x <= 0 -> x = 0.
Proof. intro H. destruct (Req_dec x 0); [assumption|]. pose proof (Rabs_pos_lt _ H0). lra. Qed.

Lemma ev_abs_sandwich x B : Rabs x <= B -> -B <= x <= B.
Proof.
  intros. pose proof (Rle_abs x). pose proof (Rle_abs (-x)) as hn.
  rewrite Rabs_Ropp in hn. lra.
Qed.

Lemma ev_minus_abs x y : Rabs (x-y) <= Rabs x + Rabs y.
Proof. unfold Rminus. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. Qed.

Lemma ev_diff_abs x y z : Rabs (x-z) <= Rabs (x-y) + Rabs (y-z).
Proof. replace (x-z) with ((x-y)+(y-z)) by ring. apply Rabs_triang. Qed.

Lemma ev_MVT f df a b (D:path_deriv f df) (ha:window a) (hb:window b) :
    exists c, window c /\ f b-f a = df c*(b-a).
Proof.
  unfold window in *.
  destruct (Rtotal_order a b) as [lt|[eq|gt]].
  - destruct (MVT_cor2 f df a b lt (fun t ht => D t ltac:(unfold window;lra)))
      as [c [e range]]. exists c. split; [lra|exact e].
  - subst. exists b. split; [exact hb|ring].
  - destruct (MVT_cor2 f df b a gt (fun t ht => D t ltac:(unfold window;lra)))
      as [c [e range]]. exists c. split; [lra|nra].
Qed.

Lemma path_lip f df C (D:path_deriv f df)
    (B:forall t, window t -> Rabs (df t) <= C)
    a b (ha:window a) (hb:window b) :
    Rabs (f b-f a) <= C * Rabs (b-a).
Proof.
  destruct (ev_MVT f df a b D ha hb) as [c [hc eq]].
  rewrite eq, Rabs_mult. apply Rmult_le_compat_r; [apply Rabs_pos|auto].
Qed.

Lemma path_control f df C (D:path_deriv f df)
    (B:forall t, window t -> Rabs (df t) <= C)
    a b (ha:window a) (hb:window b) :
    Rabs (f b) <= Rabs (f a) + (3/2)*C.
Proof.
  pose proof (path_lip f df C D B a b ha hb).
  pose proof (Rabs_triang_inv (f b) (f a)).
  pose proof (B a ha). pose proof (Rabs_pos (df a)).
  assert (Rabs (b-a)<=3/2) by (apply Rabs_le; unfold window in *; lra).
  nra.
Qed.

Lemma path_minus f df g dg (F:path_deriv f df) (G:path_deriv g dg) :
    path_deriv (fun a => f a-g a) (fun a => df a-dg a).
Proof. intros a ha. apply (derivable_pt_lim_minus f g); auto. Qed.

(** A length 3/2 interval and a velocity Lipschitz constant at most 1/4
    give this elementary substitute for Gronwall. Either endpoint can
    serve as the anchor, or indeed any intermediate time. *)
Lemma path_absorb f df B M
    (D:path_deriv f df) (Bp:0<=B)
    (Bd:forall t, window t -> Rabs (df t) <= M)
    (H:forall t, window t -> Rabs (df t) <= 1/4 * Rabs (f t) + B)
    a b (ha:window a) (hb:window b) :
    Rabs (f b) <= 2*Rabs (f a) + 3*B.
Proof.
  set (S:=fun x:R=>exists t, window t /\ x=Rabs (f t)).
  assert (bd: bound S).
  { exists (Rabs (f a)+(3/2)*M). intros x [t [ht ->]].
    exact (path_control f df M D Bd a t ha ht). }
  destruct (completeness S bd ltac:(exists (Rabs (f a)),a;auto)) as [L [top least]].
  assert (top' : forall t, window t -> Rabs (f t) <= L).
  { intros t ht. apply top. exists t. auto. }
  assert (ineq : L <= Rabs (f a)+(3/2)*(1/4*L+B)).
  { apply least. intros x [t [ht ->]].
    apply (path_control f df _ D); [|exact ha|exact ht].
    intros u hu. pose proof (top' u hu). specialize (H u hu). lra. }
  pose proof (top' b hb). pose proof (Rabs_pos (f a)). lra.
Qed.

Lemma ev_spatial_lip (f d:R->R) (C:R)
    (D:forall x, derivable_pt_lim f x (d x))
    (B:forall x, Rabs (d x)<=C)
    (x y:R) : Rabs (f y-f x)<=C*Rabs (y-x).
Proof.
  destruct (graph_secant_mvt (fun u _=>f u) (fun u _=>d u) x y 0 D)
    as [c [_ h]].
  pose proof (graph_secant_eq (fun u _=>f u) (fun u _=>d u) x y 0) as eq.
  rewrite <-eq,h,Rabs_mult. apply Rmult_le_compat_r; [apply Rabs_pos|apply B].
Qed.

Lemma ev_taylor (f d:R->R) (C:R)
    (D:forall x, derivable_pt_lim f x (d x))
    (B:forall x y, Rabs (d y-d x)<=C*Rabs (y-x))
    (Cp:0<=C) (x y:R) : Rabs (f y-f x - d x*(y-x))<=C*Rabs (y-x)^2.
Proof.
  destruct (graph_secant_mvt (fun u _=>f u) (fun u _=>d u) x y 0 D)
    as [c [hc h]].
  pose proof (graph_secant_eq (fun u _=>f u) (fun u _=>d u) x y 0) as eq.
  rewrite <-eq,h,<-Rmult_minus_distr_r,Rabs_mult.
  replace (C*Rabs (y-x)^2) with (C*Rabs (y-x)*Rabs (y-x)) by ring.
  apply Rmult_le_compat_r; [apply Rabs_pos|].
  eapply Rle_trans; [apply B|]. apply Rmult_le_compat_l; assumption.
Qed.

Lemma ev_taylor_diff (f:R->R) (x d C:R) (Cp:0<C)
    (T:forall y, Rabs (f y-f x-d*(y-x))<=C*Rabs (y-x)^2) :
    derivable_pt_lim f x d.
Proof.
  intros e ep. exists (mkposreal (e/C) (Rdiv_lt_0_compat _ _ ep Cp)).
  intros h ne hs. simpl in hs.
  specialize (T (x+h)). replace (x+h-x) with h in T by ring.
  apply Rmult_lt_reg_r with (r:=Rabs h); [apply Rabs_pos_lt; assumption|].
  rewrite <- Rabs_mult.
  replace (((f (x+h)-f x)/h-d)*h) with (f (x+h)-f x-d*h) by (field;assumption).
  eapply Rle_lt_trans; [exact T|].
  apply Rmult_lt_compat_l with (r:=C) in hs; [|exact Cp].
  replace (C*(e/C)) with e in hs by (field;lra).
  pose proof (Rabs_pos_lt h ne). nra.
Qed.
