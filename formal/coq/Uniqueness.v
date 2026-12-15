(** Uniqueness at contact. A trajectory that stays away from the pursuer
    cannot start at the same point as one caught during that interval.
    The proof uses one positive minimum (only for the avoiding trajectory)
    and an exponentially weighted squared distance. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Import Model Geometry.
Local Open Scope R_scope.

Definition gap (S H : Path) (t : R) :=
  range (X S t-X H t) (Y S t-Y H t).

Lemma positive_gap S H t (ne : S t <> H t) : 0 < gap S H t.
Proof.
  apply sqrt_lt_R0. unfold norm2, X, Y.
  destruct (S t) as [a b], (H t) as [c d]. simpl fst. simpl snd.
  destruct (Req_dec a c), (Req_dec b d); try congruence; nra.
Qed.

Lemma model_target v H S t (ne : S t <> H t) (o : Outward v H S t) :
  targetAt v (X H) (Y H) (X S) (Y S) t.
Proof.
  unfold targetAt. cbv zeta. split; [exact (positive_gap _ _ _ ne)|].
  unfold Outward, Velocity in o. cbv zeta in o.
  assert (L : forall x y, length x y = range x y).
  { intros. unfold length, length2, range, norm2. f_equal. ring. }
  rewrite !L in o. unfold Rdiv in o |- *. rewrite !Rmult_assoc in o. exact o.
Qed.

Lemma continuity_pt_ext (f g:R -> R) t (e:forall u, f u=g u)
    (h : continuity_pt f t) : continuity_pt g t.
Proof. now rewrite (functional_extensionality f g e) in h. Qed.

Lemma gap_cont S H t (s : ContinuousAt S t) (h : ContinuousAt H t) :
  continuity_pt (gap S H) t.
Proof.
  pose proof (continuity_pt_minus _ _ _ (proj1 s) (proj1 h)) as A.
  pose proof (continuity_pt_minus _ _ _ (proj2 s) (proj2 h)) as B.
  assert (N : continuity_pt (distSq (X S) (Y S) (X H) (Y H)) t).
  { unfold distSq, norm2. eapply continuity_pt_ext.
    2: exact (continuity_pt_plus _ _ _
      (continuity_pt_mult _ _ _ A A) (continuity_pt_mult _ _ _ B B)).
    intro u. unfold plus_fct, mult_fct, minus_fct. ring. }
  apply (continuity_pt_comp _ sqrt _ N).
  apply continuity_pt_sqrt. unfold distSq, norm2. apply Rplus_le_le_0_compat; apply pow2_ge_0.
Qed.

Definition clamp (T t : R) := Rmax 0 (Rmin T t).
Definition extendH (T : R) (H : Path) : Path := fun t => H (clamp T t).

Lemma extend_same T H t (ht : 0 <= t <= T) : extendH T H t = H t.
Proof.
  unfold extendH, clamp. rewrite Rmin_right, Rmax_right by lra. reflexivity.
Qed.

Lemma extend_sq T H (ha : Admissible H T) s t :
  sqdist (extendH T H s) (extendH T H t) <= (s-t)^2.
Proof.
  destruct ha as [_ [ht lip]].
  assert (C : forall x, 0 <= clamp T x <= T).
  { intros. unfold clamp, Rmin, Rmax. repeat destruct Rle_dec; lra. }
  assert (D : (clamp T s - clamp T t)^2 <= (s-t)^2).
  { assert (U : forall x y:R, -Rabs y <= x <= Rabs y -> x^2 <= y^2).
    { intros x y. unfold Rabs. destruct Rcase_abs; intros E; nra. }
    apply U. unfold clamp, Rmin, Rmax, Rabs. repeat destruct Rle_dec; destruct Rcase_abs; lra. }
  unfold extendH.
  destruct (Rle_dec (clamp T t) (clamp T s)) as [E|E].
  - exact (Rle_trans _ _ _ (lip _ _ (proj1 (C t)) E (proj2 (C s))) D).
  - specialize (lip (clamp T s) (clamp T t) (proj1 (C s))
       ltac:(lra) (proj2 (C t))).
    unfold sqdist, length2 in *. nra.
Qed.

Lemma sq_cont (f : R -> R) (B : forall x y, (f x-f y)^2 <= (x-y)^2) t :
  continuity_pt f t.
Proof.
  unfold continuity_pt, continue_in, limit1_in, limit_in.
  intros e E. exists e. split; [exact E|].
  intros y [_ hy]. simpl in *. unfold Rdist in *.
  specialize (B y t). unfold Rabs in *. repeat destruct Rcase_abs; nra.
Qed.

Lemma extend_cont T H (ha : Admissible H T) t :
  ContinuousAt (extendH T H) t.
Proof.
  split; apply sq_cont; intros x y; pose proof (extend_sq _ _ ha x y) as L;
      unfold sqdist, length2 in L; unfold X, Y;
      generalize L; generalize (fst (extendH T H x) - fst (extendH T H y));
      generalize (snd (extendH T H x) - snd (extendH T H y)); intros; nra.
Qed.

Lemma gap_min (H S : Path) T b
  (ha : Admissible H T) (hb : 0 <= b <= T)
  (c : forall t, 0 <= t <= b -> ContinuousAt S t)
  (ne : forall t, 0 <= t <= b -> S t <> H t) :
  exists m, 0 < m /\ forall t, 0 <= t <= b -> m <= gap S H t.
Proof.
  destruct (continuity_ab_min (gap S (extendH T H)) 0 b (proj1 hb)
    (fun t ht => gap_cont _ _ _ (c t ht) (extend_cont _ _ ha t))) as [s [M hs]].
  exists (gap S H s). split; [now apply positive_gap, ne|].
  intros t ht. specialize (M t ht).
  unfold gap, X, Y in *. rewrite !extend_same in M by lra. exact M.
Qed.

Lemma chord_bound r s a b c d (A : norm2 a b = 1) (B : norm2 c d = 1) :
   (r+s)^2 * (1-(a*c+b*d)) <= 2 * norm2 (r*a-s*c) (r*b-s*d).
Proof.
  assert (L : 0 <= 1+(a*c+b*d)).
  { pose proof (dot_bound a b (-c) (-d) A
        ltac:(unfold norm2 in *; nra)). lra. }
  assert (E : 2*norm2 (r*a-s*c) (r*b-s*d) -
              (r+s)^2 * (1-(a*c+b*d)) =
              (r-s)^2 * (1+(a*c+b*d))).
  { replace (norm2 (r*a-s*c) (r*b-s*d)) with
      (r^2 * norm2 a b + s^2 * norm2 c d - 2*r*s*(a*c+b*d))
      by (unfold norm2; ring).
    rewrite A, B. ring. }
  pose proof (Rmult_le_pos _ _ (pow2_ge_0 (r-s)) L). lra.
Qed.

Lemma rate_bound V hx hy x y u v t m
    (hV : 0 <= V) (hm : 0 < m)
    (hr : 0 < range (x t-hx t) (y t-hy t))
    (hs : m <= range (u t-hx t) (v t-hy t)) :
  sepRate V hx hy x y u v t <= 4*V/m * distSq x y u v t.
Proof.
  unfold sepRate, distSq. cbv zeta.
  set (r := range (x t-hx t) (y t-hy t)) in *.
  set (s := range (u t-hx t) (v t-hy t)) in *.
  assert (hs' : 0 < s) by lra.
  destruct (normalize _ _ _ hr (range_sq _ _)) as [Ex [Ey Nx]].
  destruct (normalize _ _ _ hs' (range_sq _ _)) as [Eu [Ev Nu]].
  set (a := (x t-hx t)/r) in *. set (b := (y t-hy t)/r) in *.
  set (c := (u t-hx t)/s) in *. set (d := (v t-hy t)/s) in *.
  replace (x t-u t) with (r*a-s*c) by lra.
  replace (y t-v t) with (r*b-s*d) by lra.
  pose proof (chord_bound r s _ _ _ _ Nx Nu) as K.
  pose proof (dot_bound a b c d Nx ltac:(lra)) as L.
  set (P := 1-(a*c+b*d)) in *.
  set (Q := norm2 (r*a-s*c) (r*b-s*d)) in *.
  apply Rmult_le_reg_r with m; [exact hm|].
  replace (4*V/m*Q*m) with (4*V*Q) by (field; lra).
  pose proof (Rmult_le_compat_r _ _ _ L
    (ltac:(nra) : m*(r+s) <= (r+s)^2)) as R.
  pose proof (Rmult_le_compat_l _ _ _ hV (Rle_trans _ _ _ R K)). nra.
Qed.

Lemma weighted_gronwall (f df : R -> R) (b k : R)
    (hb : 0 <= b) (z : f 0 = 0)
    (c : forall t, 0 <= t <= b -> continuity_pt f t)
    (D : forall t, 0 < t < b -> derivable_pt_lim f t (df t) /\ df t <= k*f t) :
  f b <= 0.
Proof.
  destruct hb as [hb| <-]; [|lra].
  set (w := fun t => exp (-k*t)).
  assert (dw : forall t, derivable_pt_lim w t (w t*(-k))).
  { intro t. pose proof (derivable_pt_lim_scal id (-k) t 1
       (derivable_pt_lim_id t)) as d. rewrite Rmult_1_r in d.
    exact (derivable_pt_lim_comp _ _ _ _ _ d (derivable_pt_lim_exp _)). }
  destruct (interval_slope (w*f)%F (fun t => (w t*(-k))*f t + w t*df t)
    _ _ hb (fun t ht => continuity_pt_mult _ _ _ (cont_d _ _ _ (dw t)) (c t ht))
    (fun t ht => derivable_pt_lim_mult _ _ _ _ _ (dw t) (proj1 (D t ht))))
      as [t [ht E]].
  unfold mult_fct in E. rewrite z in E.
  assert (W : forall s, 0 < w s) by (intro; apply exp_pos).
  assert (A : w t * (-k) * f t + w t * df t <= 0)
      by (pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ (W t))
         (proj2 (D t ht))); nra).
  apply Rmult_le_reg_l with (w b); [apply W|]. nra.
Qed.

Lemma sq_cont_paths S U t (s : ContinuousAt S t) (u : ContinuousAt U t) :
  continuity_pt (distSq (X S) (Y S) (X U) (Y U)) t.
Proof.
  pose proof (continuity_pt_minus _ _ _ (proj1 s) (proj1 u)) as A.
  pose proof (continuity_pt_minus _ _ _ (proj2 s) (proj2 u)) as B.
  unfold distSq, norm2. eapply continuity_pt_ext.
  2: exact (continuity_pt_plus _ _ _
      (continuity_pt_mult _ _ _ A A) (continuity_pt_mult _ _ _ B B)).
  intro z. unfold plus_fct, mult_fct, minus_fct. ring.
Qed.

(** The second path is assumed alive through b. The first may make
    contact at b. The lemma applies to any shorter interval as well. *)
Theorem agree_until v H S U T b
    (hv : 0 <= v) (ha : Admissible H T) (hb : 0 <= b <= T) (hi : S 0 = U 0)
    (cs : forall t, 0 <= t <= b -> ContinuousAt S t)
    (cu : forall t, 0 <= t <= b -> ContinuousAt U t)
    (ns : forall t, 0 <= t < b -> S t <> H t)
    (nu : forall t, 0 <= t <= b -> U t <> H t)
    (os : forall t, 0 < t < b -> Outward v H S t)
    (ou : forall t, 0 < t < b -> Outward v H U t) :
  S b = U b.
Proof.
  destruct (gap_min H U T b ha hb cu nu) as [m [hm M]].
  set (F := distSq (X S) (Y S) (X U) (Y U)).
  set (D := sepRate v (X H) (Y H) (X S) (Y S) (X U) (Y U)).
  assert (Z : F 0 = 0) by (unfold F, distSq, norm2, X, Y; rewrite hi; ring).
  assert (C : forall t, 0 <= t <= b -> continuity_pt F t)
    by (intros t ht; exact (sq_cont_paths _ _ _ (cs t ht) (cu t ht))).
  assert (L : F b <= 0).
  { apply (weighted_gronwall F D b (4*v/m) (proj1 hb) Z C).
    intros t ht.
    pose proof (model_target _ _ _ _ (ns t ltac:(lra)) (os t ht)) as A.
    pose proof (model_target _ _ _ _ (nu t ltac:(lra)) (ou t ht)) as B.
    split.
    - exact (proj1 (separation_D _ _ _ _ _ _ _ _ hv A B)).
    - exact (rate_bound _ _ _ _ _ _ _ _ _ hv hm (proj1 A) (M t ltac:(lra))). }
  unfold F, distSq, norm2, X, Y in L.
  destruct (S b) as [p q], (U b) as [r s]. simpl fst in L. simpl snd in L.
  pose proof (pow2_ge_0 (p-r)). pose proof (pow2_ge_0 (q-s)).
  f_equal; nra.
Qed.

Theorem cannot_avoid_hit v H S U x T b
    (hv : 0 <= v) (ha : Admissible H T) (hb : b <= T)
    (hit : FirstHit v H S x b) (init : U 0 = x)
    (cu : forall t, 0 <= t <= b -> ContinuousAt U t)
    (ou : forall t, 0 < t < b -> Outward v H U t) :
  ~ (forall t, 0 <= t <= b -> U t <> H t).
Proof.
  intros nu. destruct hit as [i [b0 [cs [ns [os hf]]]]].
  pose proof (agree_until v H S U T b hv ha ltac:(lra) ltac:(congruence)
    cs cu ns nu os ou) as E.
  apply (nu b ltac:(lra)). congruence.
Qed.

Theorem unique_hit_time v H S U x T b c
    (hv : 0 <= v) (ha : Admissible H T) (hb : b <= T) (hc : c <= T)
    (s : FirstHit v H S x b) (u : FirstHit v H U x c) :
  b = c.
Proof.
  destruct (Rtotal_order b c) as [L|[E|L]]; [|exact E|].
  - destruct u as [i [_ [cu [nu [ou _]]]]].
    exfalso. exact (cannot_avoid_hit _ _ _ _ _ _ _ hv ha hb s i
       (fun t ht => cu t ltac:(lra)) (fun t ht => ou t ltac:(lra))
       (fun t ht => nu t ltac:(lra))).
  - destruct s as [i [_ [cs [ns [os _]]]]].
    exfalso. exact (cannot_avoid_hit _ _ _ _ _ _ _ hv ha hc u i
       (fun t ht => cs t ltac:(lra)) (fun t ht => os t ltac:(lra))
       (fun t ht => ns t ltac:(lra))).
Qed.

