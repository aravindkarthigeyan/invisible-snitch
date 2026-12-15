(** The contraction and limit passage in curves.tex, lines 589--612.

    The coefficients below are abstract operators on real fields on the
    closed space-time rectangle. The successive linear solves and their
    characteristic estimates are hypotheses. The proof constructs the
    limiting field by real completeness and recovers both actual partial
    derivatives on the interior, with continuous extensions to the boundary.
    It uses no completeness assumption on a function space. *)

From Coq Require Import Reals Ranalysis5 Psatz.
Open Scope R_scope.

Definition Field := R -> R -> R.
Definition box (z a : R) := -1 <= z <= 3 /\ 0 <= a <= 3/2.
Definition near (f g : Field) (e : R) :=
  forall z a, box z a -> Rabs (f z a - g z a) <= e.
Definition bounded (f : Field) (e : R) :=
  forall z a, box z a -> Rabs (f z a) <= e.
Definition uniform (F : nat -> Field) (f : Field) :=
  forall e:R, 0 < e -> exists N:nat,
    forall n:nat, (N <= n)%nat -> near (F n) f e.
Definition joint (f : Field) :=
  forall z a, box z a -> forall e:R, 0 < e ->
   exists r:R, 0 < r /\ forall y b, box y b ->
     Rabs (y-z) < r -> Rabs (b-a) < r -> Rabs (f y b - f z a) < e.

Lemma box_dec z a : {box z a} + {~ box z a}.
Proof.
  unfold box. destruct (Rle_dec (-1) z), (Rle_dec z 3),
                    (Rle_dec 0 a), (Rle_dec a (3/2)); tauto.
Qed.

Lemma tri x y z : Rabs (x-z) <= Rabs (x-y) + Rabs (y-z).
Proof.
  replace (x-z) with ((x-y)+(y-z)) by ring. apply Rabs_triang.
Qed.

(** Finite telescoping bound that also retains the terminal tail. *)
Lemma telescope (s:nat -> R) (K r:R)
  (factor : 0 <= r < 1)
  (delta : forall n, Rabs (s (S n) - s n) <= K*r^n) :
  forall n m, (n <= m)%nat ->
   (1-r)*Rabs (s m - s n) <= K*r^n - K*r^m.
Proof.
  intros n m le. induction le.
  - replace (s n-s n) with 0 by ring. rewrite Rabs_R0. lra.
  - pose proof (tri (s (S m)) (s m) (s n)) as tr.
    pose proof (delta m) as step.
    assert (tmp : (1-r)*Rabs (s (S m) - s n) <=
                 (1-r)*(K*r^m + Rabs (s m - s n))).
    { apply Rmult_le_compat_l; lra. }
    simpl pow. nra.
Qed.

Lemma tail_small K r e (Kpos : 0 < K) (factor : 0 <= r < 1)
    (epos : 0 < e) :
  exists N:nat, forall n, (n >= N)%nat -> K*r^n < (1-r)*e.
Proof.
  assert (hr : Rabs r < 1) by (rewrite Rabs_pos_eq; lra).
  destruct (pow_lt_1_zero _ hr ((1-r)*e/K)) as [N H].
  { apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat|]; lra. }
  exists N. intros n hn. specialize (H n hn).
  rewrite Rabs_pos_eq in H by (apply pow_le; lra).
  apply Rmult_lt_compat_l with (r:=K) in H; [|assumption].
  replace (K*((1-r)*e/K)) with ((1-r)*e) in H by (field; lra).
  exact H.
Qed.

Lemma cauchy_steps (s:nat -> R) (K r:R)
  (Kpos : 0 < K) (factor : 0 <= r < 1)
  (delta : forall n, Rabs (s (S n) - s n) <= K*r^n) :
  Cauchy_crit s.
Proof.
  intros e ep. destruct (tail_small K r e Kpos factor ep) as [N H].
  assert (span : forall n m, (n >= N)%nat -> (n <= m)%nat ->
      Rabs (s m - s n) < e).
  { intros n m hn hm.
    apply Rmult_lt_reg_l with (r:=1-r); [lra|].
    pose proof (H n hn).
    pose proof (telescope s K r factor delta n m hm).
    assert (0 <= K*r^m) by
      (apply Rmult_le_pos; [lra|apply pow_le; lra]).
    lra. }
  exists N. intros n m hn hm. unfold Rdist.
  destruct (Nat.le_ge_cases m n).
  - apply span; auto.
  - rewrite Rabs_minus_sym. apply span; auto.
Qed.

Lemma limit_tail (s:nat -> R) (K r L:R)
  (Kpos : 0 < K) (factor : 0 <= r < 1)
  (delta : forall n, Rabs (s (S n) - s n) <= K*r^n)
  (conv : Un_cv s L) :
  forall n, (1-r)*Rabs (s n - L) <= K*r^n.
Proof.
  intro n. apply Rnot_lt_le; intro bad.
  set (e := ((1-r)*Rabs (s n - L)-K*r^n)/(1-r)).
  assert (ep : e > 0) by (unfold e; apply Rdiv_lt_0_compat; lra).
  destruct (conv e ep) as [N H]. set (m := (n+N)%nat).
  specialize (H m ltac:(unfold m; lia)). unfold Rdist in H.
  assert (small : (1-r)*Rabs (s m-L) < (1-r)*e)
    by (apply Rmult_lt_compat_l; lra).
  unfold e in small.
  replace ((1-r)*(((1-r)*Rabs (s n-L)-K*r^n)/(1-r)))
    with ((1-r)*Rabs (s n-L)-K*r^n) in small by (field; lra).
  pose proof (telescope s K r factor delta n m ltac:(unfold m; lia)) as tel.
  assert (0 <= K*r^m) by (apply Rmult_le_pos; [lra|apply pow_le; lra]).
  pose proof (tri (s n) (s m) L) as tr.
  rewrite (Rabs_minus_sym (s n) (s m)) in tr.
  apply Rmult_le_compat_l with (r:=1-r) in tr; [nra|lra].
Qed.

Theorem uniform_geometric_limit (F:nat -> Field) (K r:R)
  (Kpos : 0 < K) (factor : 0 <= r < 1)
  (delta : forall n, near (F (S n)) (F n) (K*r^n)) :
  exists f:Field, uniform F f /\
    forall n z a, box z a -> (1-r)*Rabs (F n z a - f z a) <= K*r^n.
Proof.
  assert (ok : forall z a, box z a ->
             Cauchy_crit (fun n => F n z a)).
  { intros z a ba. apply (cauchy_steps _ K r Kpos factor).
    intro n. apply delta, ba. }
  set (f := fun z a => match box_dec z a with
     | left H => proj1_sig (R_complete _ (ok z a H))
     | right _ => 0 end).
  assert (tail : forall n z a, box z a ->
      (1-r)*Rabs (F n z a - f z a) <= K*r^n).
  { intros n z a ba. apply (limit_tail (fun k => F k z a) K r _ Kpos factor).
    - intro k. apply delta, ba.
    - unfold f. destruct (box_dec z a) as [h|h]; [|contradiction].
      exact (proj2_sig (R_complete _ (ok z a h))). }
  exists f. split; [|exact tail].
  intros e ep. destruct (tail_small K r e Kpos factor ep) as [N H].
  exists N. intros n ind z a ba.
  apply Rmult_le_reg_l with (r:=1-r); [lra|].
  specialize (H n ind). specialize (tail n z a ba). lra.
Qed.

Lemma uniform_joint F f (conv : uniform F f) (smooth : forall n, joint (F n)) :
  joint f.
Proof.
  intros z a za e ep.
  destruct (conv (e/3) ltac:(lra)) as [N H].
  specialize (H N (Nat.le_refl N)).
  destruct (smooth N z a za (e/3) ltac:(lra)) as [r [rp inner]].
  exists r. split; [exact rp|].
  intros y b yb yz ba. specialize (inner y b yb yz ba).
  pose proof (H z a za). pose proof (H y b yb).
  pose proof (tri (f y b) (F N y b) (f z a)) as left.
  pose proof (tri (F N y b) (F N z a) (f z a)).
  rewrite (Rabs_minus_sym (f y b) (F N y b)) in left. lra.
Qed.

Lemma uniform_bound F f m (conv : uniform F f)
    (bound : forall n, bounded (F n) m) : bounded f m.
Proof.
  intros z a za. apply Rnot_lt_le. intro bad.
  destruct (conv ((Rabs (f z a)-m)/2) ltac:(lra)) as [N H].
  specialize (H N (Nat.le_refl N) z a za). specialize (bound N z a za).
  rewrite Rabs_minus_sym in H.
  pose proof (Rabs_triang (f z a - F N z a) (F N z a)) as tr.
  replace (f z a - F N z a + F N z a) with (f z a) in tr by ring. lra.
Qed.

Lemma uniform_shift F f (conv : uniform F f) :
    uniform (fun n => F (S n)) f.
Proof.
  intros e ep. destruct (conv e ep) as [N H].
  exists N. intros n hn. apply H. lia.
Qed.

Lemma uniform_initial F f i (conv : uniform F f)
    (start : forall n z, -1 <= z <= 3 -> F n z 0 = i z) :
    forall z, -1 <= z <= 3 -> f z 0 = i z.
Proof.
  intros z hz. destruct (Req_dec (f z 0) (i z)) as [yes|bad]; [assumption|].
  assert (dif : 0 < Rabs (i z - f z 0)) by (apply Rabs_pos_lt; lra).
  destruct (conv (Rabs (i z - f z 0)/2) ltac:(lra)) as [N H].
  specialize (H N (Nat.le_refl N) z 0 ltac:(unfold box; lra)).
  rewrite start in H by assumption. lra.
Qed.

(** Restriction to a line in the rectangle. *)
Definition nonexpanding (p:R->R) :=
  forall x y, Rabs (p x-p y) <= Rabs (x-y).

Lemma along_line (F D:nat -> Field) (f d:Field)
    (cf : uniform F f) (cd : uniform D d) (jd : joint d)
    (P Q:R->R) (lp : nonexpanding P) (lq : nonexpanding Q)
    (c:R) (r:posreal)
    (inside : forall x, Boule c r x -> box (P x) (Q x))
    (diff : forall n x, Boule c r x ->
       derivable_pt_lim (fun u => F n (P u) (Q u)) x (D n (P x) (Q x))) :
    forall x, Boule c r x ->
       derivable_pt_lim (fun u => f (P u) (Q u)) x (d (P x) (Q x)).
Proof.
  assert (restriction : forall H g, uniform H g ->
      CVU (fun n u => H n (P u) (Q u)) (fun u => g (P u) (Q u)) c r).
  { intros H g cv e ep. destruct (cv (e/2) ltac:(lra)) as [N h].
    exists N. intros n y le byy. rewrite Rabs_minus_sym.
    specialize (h n le (P y) (Q y) (inside y byy)). lra. }
  intros x bx.
  apply (derivable_pt_lim_CVU (fun n u => F n (P u) (Q u))
    (fun n u => D n (P u) (Q u)) _ (fun u => d (P u) (Q u)) _ c r bx).
  - intros y n byy. exact (diff n y byy).
  - exact (CVU_cv _ _ _ _ (restriction F f cf)).
  - exact (restriction D d cd).
  - intros y byy e ep.
    destruct (jd _ _ (inside y byy) e ep) as [t [tp small]].
    unfold Boule in byy. exists (Rmin t (r-Rabs (y-c))).
    split; [apply Rmin_pos; lra|].
    intros u [_ h]. change (Rabs (u-y) < Rmin t (r-Rabs (y-c))) in h.
    pose proof (Rmin_l t (r-Rabs (y-c))).
    pose proof (Rmin_r t (r-Rabs (y-c))).
    apply small.
    + apply inside. unfold Boule. pose proof (tri u y c). lra.
    + apply Rle_lt_trans with (Rabs (u-y)); [apply lp|lra].
    + apply Rle_lt_trans with (Rabs (u-y)); [apply lq|lra].
Qed.

Lemma line_id : nonexpanding (fun u => u).
Proof. intros x y. apply Rle_refl. Qed.
Lemma line_const c : nonexpanding (fun _ => c).
Proof. intros x y. replace (c-c) with 0 by ring. rewrite Rabs_R0. apply Rabs_pos. Qed.

Definition spatial (h d : Field) :=
    forall z a, -1 < z < 3 -> 0 <= a <= 3/2 ->
      derivable_pt_lim (fun u => h u a) z (d z a).
Definition temporal (h d : Field) :=
    forall z a, -1 <= z <= 3 -> 0 < a < 3/2 ->
      derivable_pt_lim (fun u => h z u) a (d z a).

Lemma spatial_limit F D f d
    (cf : uniform F f) (cd : uniform D d) (jd : joint d)
    (diff : forall n, spatial (F n) (D n)) : spatial f d.
Proof.
  intros z a hz ha.
  set (r := mkposreal 2 ltac:(lra)).
  apply (along_line F D f d cf cd jd _ _ line_id (line_const a) 1 r).
  - intros x bx. unfold Boule, r in bx. simpl in bx.
    apply Rabs_def2 in bx. unfold box. lra.
  - intros n x bx. unfold Boule, r in bx. simpl in bx.
    apply Rabs_def2 in bx. apply diff; lra.
  - unfold Boule, r. simpl. apply Rabs_def1; lra.
Qed.

Lemma temporal_limit F D f d
    (cf : uniform F f) (cd : uniform D d) (jd : joint d)
    (diff : forall n, temporal (F n) (D n)) : temporal f d.
Proof.
  intros z a hz ha.
  set (r := mkposreal (3/4) ltac:(lra)).
  apply (along_line F D f d cf cd jd _ _ (line_const z) line_id (3/4) r).
  - intros x bx. unfold Boule, r in bx. simpl in bx.
    apply Rabs_def2 in bx. unfold box. lra.
  - intros n x bx. unfold Boule, r in bx. simpl in bx.
    apply Rabs_def2 in bx. apply diff; lra.
  - unfold Boule, r. simpl. apply Rabs_def1; lra.
Qed.

(** The hypotheses here are estimates on the C^1 ball. They can depend on
    the cutoff. U is the signed transport velocity, G the source. Neither
    operator is required to be local in space or Lipschitz in C^0. *)
Definition regular (m:R) (f d:Field) :=
  joint f /\ joint d /\ spatial f d /\ bounded f m /\ bounded d m.

Definition pair_near f d g k e := near f g e /\ near d k e.
Definition coefficient_bounds (m L:R) (U G : Field -> Field) :=
  (forall f d, regular m f d -> bounded (U f) L) /\
  (forall f d g k e, regular m f d -> regular m g k ->
    0 < e -> pair_near f d g k e ->
    near (U f) (U g) (L*e) /\ near (G f) (G g) (L*e)).

Definition rhs (U G : Field -> Field) (f d:Field) : Field :=
  fun z a => G f z a - U f z a * d z a.

Lemma frozen_rhs_estimate (m L e:R) (U G:Field -> Field)
   (mp : 0 < m) (lp : 0 < L) (ep : 0 < e)
   (op : coefficient_bounds m L U G)
   (f d g k k':Field) (rf : regular m f d) (rg : regular m g k)
   (diff : pair_near f d g k e) (diff' : near k' d e) :
   near (rhs U G g k') (rhs U G f d) ((L+L+m*L)*e).
Proof.
  destruct op as [b lip]. specialize (b g k rg).
  destruct (lip f d g k e rf rg ep diff) as [du dg]. clear lip.
  destruct rf as [_ [_ [_ [_ bd]]]].
  intros z a za. unfold rhs.
  specialize (du z a za). specialize (dg z a za).
  specialize (b z a za). specialize (bd z a za).
  specialize (diff' z a za).
  replace (G g z a - U g z a * k' z a - (G f z a - U f z a * d z a))
    with ((G g z a - G f z a) +
       ((d z a-k' z a)*U g z a + d z a*(U f z a-U g z a))) by ring.
  rewrite Rabs_minus_sym in dg. rewrite Rabs_minus_sym in diff'.
  replace ((L+L+m*L)*e) with (L*e + (e*L + m*(L*e))) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  apply Rplus_le_compat; [exact dg|].
  eapply Rle_trans; [apply Rabs_triang|].
  rewrite !Rabs_mult. apply Rplus_le_compat;
    apply Rmult_le_compat; try apply Rabs_pos; assumption.
Qed.

Lemma frozen_rhs_limit (m L:R) (U G:Field -> Field)
   (mp : 0 < m) (lp : 0 < L) (op : coefficient_bounds m L U G)
   (F D:nat -> Field) (f d:Field)
   (rn : forall n, regular m (F n) (D n)) (rf : regular m f d)
   (cf : uniform F f) (cd : uniform D d) :
   uniform (fun n => rhs U G (F n) (D (S n))) (rhs U G f d).
Proof.
  intros eps positive.
  set (e := eps / (L+L+m*L)).
  assert (ep : 0 < e) by (unfold e; apply Rdiv_lt_0_compat; nra).
  destruct (cf e ep) as [N h]. destruct (cd e ep) as [M j].
  exists (N+M)%nat. intros n le.
  replace eps with ((L+L+m*L)*e) by (unfold e; field; nra).
  apply (frozen_rhs_estimate m L e U G mp lp ep op f d (F n) (D n)
    (D (S n)) rf (rn n)).
  - split; intros z a za; rewrite Rabs_minus_sym.
    + apply h; [lia|assumption].
    + apply j; [lia|assumption].
  - apply j; lia.
Qed.

Definition contracts (F D:nat -> Field) (r:R) :=
  forall n e, 0 <= e ->
    pair_near (F (S n)) (D (S n)) (F n) (D n) e ->
    pair_near (F (S (S n))) (D (S (S n))) (F (S n)) (D (S n)) (r*e).

Lemma near_of_bounds m f g (bf : bounded f m) (bg : bounded g m) :
  near f g (2*m).
Proof.
  intros z a za. specialize (bf z a za). specialize (bg z a za).
  unfold Rminus. eapply Rle_trans; [apply Rabs_triang|].
  rewrite Rabs_Ropp. lra.
Qed.

Lemma contracted_increments F D m r
    (mp : 0 < m) (factor : 0 <= r < 1)
    (rn : forall n, regular m (F n) (D n)) (step : contracts F D r) :
    forall n, pair_near (F (S n)) (D (S n)) (F n) (D n) (2*m*r^n).
Proof.
  intro n. induction n.
  - replace (2*m*r^0) with (2*m) by (simpl; ring).
    destruct (rn 0%nat) as [_ [_ [_ [b0 c0]]]].
    destruct (rn 1%nat) as [_ [_ [_ [b1 c1]]]].
    split; apply near_of_bounds; assumption.
  - replace (2*m*r^S n) with (r*(2*m*r^n)) by (simpl; ring).
    apply step; [|exact IHn].
    apply Rmult_le_pos; [lra|apply pow_le; lra].
Qed.

Definition rate (F:nat -> Field) (f:Field) (m r:R) :=
  forall n z a, box z a -> (1-r)*Rabs (F n z a - f z a) <= 2*m*r^n.

(** Limit of the full frozen-coefficient iteration. The functions F and D
    are the iterates and their spatial derivatives. The output includes a
    solution of h_a + U(h) h_z = G(h), the initial condition, uniform
    convergence of all three fields and quantitative error rates. *)
Theorem picard_transport_limit
    (F D:nat -> Field) (i:R->R) (U G:Field -> Field) (m L r:R)
    (mp : 0 < m) (lp : 0 < L) (factor : 0 <= r < 1)
    (op : coefficient_bounds m L U G)
    (rn : forall n, regular m (F n) (D n))
    (start : forall n z, -1 <= z <= 3 -> F n z 0 = i z)
    (jt : forall n, joint (rhs U G (F n) (D (S n))))
    (solve : forall n, temporal (F (S n)) (rhs U G (F n) (D (S n))))
    (step : contracts F D r) :
    exists h d : Field,
      regular m h d /\
      (forall z, -1 <= z <= 3 -> h z 0 = i z) /\
      joint (rhs U G h d) /\ temporal h (rhs U G h d) /\
      uniform F h /\ uniform D d /\
      uniform (fun n => rhs U G (F n) (D (S n))) (rhs U G h d) /\
      rate F h m r /\ rate D d m r.
Proof.
  pose proof (contracted_increments F D m r mp factor rn step) as inc.
  destruct (uniform_geometric_limit F (2*m) r ltac:(lra) factor
    (fun n => proj1 (inc n))) as [h [ch th]].
  destruct (uniform_geometric_limit D (2*m) r ltac:(lra) factor
    (fun n => proj2 (inc n))) as [d [cd td]].
  assert (rh : regular m h d).
  { assert (jd : joint d) by
      (apply (uniform_joint D d cd); intro n; exact (proj1 (proj2 (rn n)))).
    unfold regular. split.
    - apply (uniform_joint F h ch). intro n. exact (proj1 (rn n)).
    - split; [exact jd|]. split.
      + apply (spatial_limit F D h d ch cd jd).
        intro n. exact (proj1 (proj2 (proj2 (rn n)))).
      + split.
        * apply (uniform_bound F h m ch).
          intro n. exact (proj1 (proj2 (proj2 (proj2 (rn n))))).
        * apply (uniform_bound D d m cd).
          intro n. exact (proj2 (proj2 (proj2 (proj2 (rn n))))). }
  pose proof (frozen_rhs_limit m L U G mp lp op F D h d rn rh ch cd) as ct.
  pose proof (uniform_joint _ _ ct jt) as jc.
  pose proof (temporal_limit _ _ _ _ (uniform_shift F h ch) ct jc solve) as eq.
  exists h, d. split; [exact rh|]. split.
  - apply (uniform_initial F h i ch start).
  - split; [exact jc|]. split; [exact eq|]. split; [exact ch|].
    split; [exact cd|]. split; [exact ct|]. split; assumption.
Qed.
