(** Speed reduction for arbitrary families. The last section proves a
    necessary time bound and the exact deadline of a horizontal segment. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model Geometry Metric Uniqueness.
Local Open Scope R_scope.

(** The least admissible integer is the ceiling of 1/(1-v). The
    minus sign handles the case of an integral quotient exactly, as
    the library's [up] is the *strict* upper integer. *)
Lemma choose_integer_speed (v:R) (hv:0 < v < 1) :
    exists n:nat, (2 <= n)%nat /\
        INR n - 1 < 1/(1-v) <= INR n /\
        v <= (INR n - 1)/INR n < 1.
Proof.
  set (q := 1/(1-v)).
  assert (hq : (1-v)*q=1) by (unfold q; field; lra).
  assert (hq' : 1 < q).
  { apply (Rmult_lt_reg_l (1-v)); lra. }
  set (k := (1 - up (-q))%Z).
  assert (hc : IZR k - 1 < q <= IZR k).
  { pose proof (archimed (-q)). unfold k. rewrite minus_IZR. lra. }
  assert (hk : (0 <= k)%Z) by (apply le_IZR; lra).
  exists (Z.to_nat k).
  assert (he : INR (Z.to_nat k) = IZR k) by (rewrite INR_IZR_INZ, Z2Nat.id; auto).
  split.
  - change (1 < Z.to_nat k)%nat. apply INR_lt. rewrite he. simpl. lra.
  - rewrite he. split; [exact hc|].
    assert (heq : (IZR k - 1)/ IZR k * IZR k = IZR k - 1) by (field; lra).
    split.
    + apply (Rmult_le_reg_r (IZR k)); [lra|].
      pose proof (Rmult_le_compat_l (1-v) q (IZR k) ltac:(lra) (proj2 hc)).
      lra.
    + apply (Rmult_lt_reg_r (IZR k)); lra.
Qed.

Definition retime (k:R) (F:Path) : Path := fun t => F (k*t).

Lemma retime_continuous (k:R) (F:Path) (t:R)
    (hc : ContinuousAt F (k*t)) : ContinuousAt (retime k F) t.
Proof.
  assert (hc' : continuity_pt (fun s => k*s) t).
  { apply derivable_continuous_pt. exists (k*1).
    exact (derivable_pt_lim_scal id k t 1 (derivable_pt_lim_id _)). }
  split.
  - exact (continuity_pt_comp (fun s => k*s) (X F) t hc' (proj1 hc)).
  - exact (continuity_pt_comp (fun s => k*s) (Y F) t hc' (proj2 hc)).
Qed.

Lemma retime_velocity (k:R) (F:Path) (t dx dy:R)
    (hv : Velocity F (k*t) dx dy) :
    Velocity (retime k F) t (dx*k) (dy*k).
Proof.
  assert (hd : derivable_pt_lim (fun s => k*s) t k).
  { pose proof (derivable_pt_lim_scal id k t 1 (derivable_pt_lim_id t)) as h.
    now rewrite Rmult_1_r in h. }
  split.
  - exact (derivable_pt_lim_comp _ (X F) _ _ _ hd (proj1 hv)).
  - exact (derivable_pt_lim_comp _ (Y F) _ _ _ hd (proj2 hv)).
Qed.

Lemma retime_cancel (k T:R) (hk:0 < k) : k*(T/k) = T.
Proof. field; lra. Qed.

Lemma retime_admissible (k:R) (H:Path) (T:R)
    (hk : 0 < k <= 1) (hH : Admissible H T) :
    Admissible (retime k H) (T/k).
Proof.
  destruct hH as [h0 [ht hl]].
  pose proof (retime_cancel k T (proj1 hk)) as hcancel.
  unfold retime. split; [now rewrite Rmult_0_r|].
  split; [nra|].
  intros s t hs hst ht'.
  specialize (hl (k*s) (k*t) ltac:(nra) ltac:(nra) ltac:(nra)).
  apply Rle_trans with ((k*t - k*s)^2); [exact hl |].
  assert (0 <= k*t - k*s <= t-s) by nra. nra.
Qed.

Theorem retime_hit (k V:R) (H S:Path) (x:Point) (b:R)
    (hk : 0 < k) (hit : FirstHit V H S x b) :
    FirstHit (V*k) (retime k H) (retime k S) x (b/k).
Proof.
  destruct hit as [hi [hb [hc [hn [ho hf]]]]].
  pose proof (retime_cancel k b hk) as hcancel.
  split; [unfold retime; now rewrite Rmult_0_r |].
  split; [nra|].
  split; [intros t ht; apply retime_continuous, hc; nra|].
  split; [intros t ht; apply hn; nra|].
  split; [|unfold retime; now rewrite hcancel].
  intros t ht. specialize (ho (k*t) ltac:(nra)).
  unfold Outward in ho |- *. cbv zeta in ho |- *.
  pose proof (retime_velocity k S t _ _ ho) as hv.
  assert (hscale: forall a r:R, V*k*a/r = V*a/r*k) by (intros; unfold Rdiv; ring).
  rewrite !hscale. exact hv.
Qed.

Theorem retime_win (C:Family) (k V T:R)
    (hk : 0 < k <= 1) (h : WinsWithin V C T) :
    WinsWithin (V*k) C (T/k).
Proof.
  destruct h as [H [ha hc]]. exists (retime k H).
  split; [exact (retime_admissible k H T hk ha)|].
  intros x hx. destruct (hc x hx) as [S [b [hb hh]]].
  exists (retime k S), (b/k). split.
  - apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra|exact hb].
  - exact (retime_hit k V H S x b (proj1 hk) hh).
Qed.

Theorem slowdown (C:Family) (v V:R) (hv:0<v<=V) (h:Wins V C) : Wins v C.
Proof.
  destruct h as [T h].
  exists (T/(v/V)).
  pose proof (retime_cancel V v ltac:(lra)) as he.
  rewrite <- he at 1. apply retime_win; [|exact h].
  split; nra.
Qed.

Theorem speed_reduction (C:Family) (v:R) (hv:0<v<1)
    (hn:forall n:nat, 1 < INR n -> Wins ((INR n - 1) / INR n) C) :
    Wins v C.
Proof.
  destruct (choose_integer_speed v hv) as [n [hn2 [_ hs]]].
  exact (slowdown C v ((INR n - 1)/INR n) ltac:(lra) (hn n (lt_1_INR n hn2))).
Qed.

(** A complete family with no remaining geometric hypotheses. *)
Definition unit_segment : Family := Graph (fun _ => 0).
Definition run_right : Path := fun t => (t,0).
Definition flee_right (v z:R) : Path := fun t => (z + v*t,0).

Lemma flee_velocity (v z t:R) : Velocity (flee_right v z) t v 0.
Proof.
  split.
  - pose proof (derivable_pt_lim_plus _ _ _ _ _
      (derivable_pt_lim_const z t)
      (derivable_pt_lim_scal id v t _ (derivable_pt_lim_id t))) as h.
    rewrite Rmult_1_r, Rplus_0_l in h. exact h.
  - exact (derivable_pt_lim_const 0 t).
Qed.

Lemma segment_hit (v z:R) (hv:v<1) (hz:0<=z) :
    FirstHit v run_right (flee_right v z) (z,0) (z/(1-v)).
Proof.
  pose proof (retime_cancel (1-v) z ltac:(lra)) as he.
  assert (hp : forall t, t < z/(1-v) -> 0 < z + v*t - t)
      by (intros t ht; nra).
  split; [unfold flee_right; f_equal; ring|].
  split; [nra|].
  split.
  - intros t _. destruct (flee_velocity v z t) as [hx hy].
    split; [exact (cont_d _ _ _ hx)|exact (cont_d _ _ _ hy)].
  - split.
    + intros t ht h. specialize (hp t (proj2 ht)).
      unfold flee_right, run_right in h. inversion h. lra.
    + split.
      * intros t ht. specialize (hp t (proj2 ht)).
        unfold Outward. cbv zeta.
        change (Velocity (flee_right v z) t
            (v*(z+v*t-t)/length (z+v*t-t) (0-0))
            (v*(0-0)/length (z+v*t-t) (0-0))).
        assert (h : length (z+v*t-t) (0-0) = z+v*t-t).
        { unfold length, length2. replace ((z+v*t-t)*(z+v*t-t)+(0-0)*(0-0))
            with (Rsqr (z+v*t-t)) by (unfold Rsqr; ring).
          apply sqrt_Rsqr. lra. }
        rewrite h.
        replace (v*(z+v*t-t)/(z+v*t-t)) with v by (field; lra).
        replace (v*(0-0)/(z+v*t-t)) with 0 by (field; lra).
        apply flee_velocity.
      * unfold flee_right, run_right. f_equal. nra.
Qed.

(** Range cannot close faster than 1-v, including for Lipschitz
    pursuers with corners. We project on the instantaneous bearing.
    The pursuer's displacement contributes at most the elapsed time,
    whereas the target projection has derivative v at that instant. *)

Lemma range_right_step (v T b s eps:R) (H S:Path)
    (ha : Admissible H T) (ht : b <= T) (hs : 0 < s < b)
    (he : 0 < eps) (hne : S s <> H s) (ho : Outward v H S s) :
    exists u, s < u < b /\
        gap S H s + (v-1-eps)*(u-s) < gap S H u.
Proof.
  destruct (model_target v H S s hne ho) as [hp [h1 h2]].
  set (x := X S s - X H s) in *.
  set (y := Y S s - Y H s) in *.
  set (r := range x y) in *.
  destruct (normalize x y r hp (range_sq x y)) as [ex [ey en]].
  set (a := x/r) in *. set (c := y/r) in *.
  unfold norm2 in en.
  set (f := fun t => a * X S t + c * Y S t).
  assert (df : derivable_pt_lim f s v).
  { pose proof (derivable_pt_lim_plus _ _ _ _ _
      (derivable_pt_lim_scal _ a _ _ h1)
      (derivable_pt_lim_scal _ c _ _ h2)) as d.
    replace (a*(v*a)+c*(v*c)) with v in d by
      (replace (a*(v*a)+c*(v*c)) with (v*(a^2+c^2)) by ring;
       rewrite en; ring). exact d. }
  destruct (df eps he) as [[delta hdelta] hd].
  set (h := Rmin (b-s) delta / 2).
  assert (hsize : 0 < h /\ h < b-s /\ h < delta)
    by (unfold h, Rmin; destruct Rle_dec; lra).
  specialize (hd h ltac:(lra) ltac:(simpl; rewrite Rabs_right; lra)).
  set (u := s+h) in *.
  pose proof (Rabs_def2 _ _ hd) as hdiff.
  assert (hincr : (v-eps)*(u-s) < f u - f s).
  { replace (u-s) with h by (unfold u; ring).
    apply Rmult_lt_reg_r with (/h).
    - apply Rinv_0_lt_compat. lra.
    - replace ((v-eps)*h*/h) with (v-eps) by (field; lra).
      unfold Rdiv in hdiff. lra. }
  assert (hu : s < u < b) by (unfold u; lra).
  exists u. split; [exact hu|].
  pose proof (proj2 (proj2 ha) s u ltac:(lra) ltac:(lra) ltac:(lra)) as hl.
  change (length2 (X H u-X H s) (Y H u-Y H s) <= (u-s)^2) in hl.
  assert (hl' : length (X H u-X H s) (Y H u-Y H s) <= u-s).
  { unfold length. pose proof (sqrt_def (length2 (X H u-X H s) (Y H u-Y H s))
      ltac:(unfold length2; apply Rplus_le_le_0_compat; apply Rle_0_sqr)).
    nra. }
  pose proof (proj2 (projection_le (X H u-X H s) (Y H u-Y H s) a c
                          ltac:(lra))) as hproj.
  pose proof (proj2 (projection_le (X S u-X H u) (Y S u-Y H u) a c
                          ltac:(lra))) as hproj'.
  assert (el : length (X S u-X H u) (Y S u-Y H u) = gap S H u).
  { unfold length, length2, gap, range, norm2. f_equal. ring. }
  rewrite el in hproj'.
  assert (hstart : a*(X S s-X H s)+c*(Y S s-Y H s) = gap S H s).
  { change (a*x+c*y = r). rewrite ex, ey.
    replace (a*(r*a)+c*(r*c)) with (r*(a^2+c^2)) by ring.
    rewrite en. ring. }
  unfold f in hincr. nra.
Qed.

(** A continuous scalar function with a strictly increasing right step
    at every interior point reaches at least its initial value. *)
Lemma right_step_comparison (F:R->R) (b:R) (hb:0 < b)
    (hc : forall t, 0 <= t <= b -> continuity_pt F t)
    (hs : forall s, 0 < s < b -> exists u, s < u < b /\ F s < F u) :
    F 0 <= F b.
Proof.
  assert (hu : forall t, 0 < t <= b -> F t <= F b).
  { intros t ht.
    destruct (continuity_ab_maj F t b (proj2 ht)
      (fun s h => hc s ltac:(lra))) as [s [hm hts]].
    destruct (Rlt_dec s b) as [hsb | hsb].
    - destruct (hs s ltac:(lra)) as [u [h h']].
      specialize (hm u ltac:(lra)). lra.
    - specialize (hm t ltac:(lra)).
      replace s with b in hm by lra. exact hm. }
  destruct (Rle_dec (F 0) (F b)) as [H|H]; [exact H|].
  specialize (hc 0 ltac:(lra)).
  unfold continuity_pt, continue_in, limit1_in, limit_in in hc.
  destruct (hc (F 0-F b) ltac:(lra)) as [d [hd hl]].
  set (q:= Rmin b d / 2).
  assert (hq : 0 < q <= b /\ q < d)
      by (unfold q, Rmin; destruct Rle_dec; lra).
  specialize (hu q (proj1 hq)).
  specialize (hl q). simpl in hl. unfold Rdist in hl.
  specialize (hl ltac:(unfold D_x,no_cond; rewrite Rminus_0_r, Rabs_right;
      repeat split; try lra)).
  destruct (Rabs_def2 _ _ hl). lra.
Qed.

Theorem necessary_time (v T b:R) (H S:Path) (x:Point)
    (ha : Admissible H T) (ht : b <= T) (hit : FirstHit v H S x b) :
    sqrt (sqdist x origin) <= (1-v)*b.
Proof.
  destruct hit as [hi [hb [hc [hn [ho he]]]]].
  assert (hi' : gap S H 0 = sqrt (sqdist x origin)).
  { unfold gap, X, Y, range, norm2, sqdist, length2.
    rewrite hi, (proj1 ha). f_equal. ring. }
  assert (he' : gap S H b = 0).
  { unfold gap, X, Y, range, norm2. rewrite he, !Rminus_diag.
    replace (0^2+0^2) with 0 by ring. apply sqrt_0. }
  destruct hb as [hb|heq]; [|subst b; lra].
  assert (hbound : forall eps, 0 < eps ->
      sqrt (sqdist x origin) <= (1-v+eps)*b).
  { intros eps hp.
    set (F := fun t => gap S (extendH T H) t + (1-v+eps)*t).
    assert (hf : forall t, 0 <= t <= b ->
                         F t = gap S H t + (1-v+eps)*t).
    { intros t h. unfold F, gap, X, Y. rewrite extend_same by lra. reflexivity. }
    assert (hfc : forall t, 0 <= t <= b -> continuity_pt F t).
    { intros t h. exact (continuity_pt_plus _ _ _
        (gap_cont _ _ _ (hc t h) (extend_cont _ _ ha t))
        (continuity_pt_scal id (1-v+eps) t
          (derivable_continuous_pt _ _ (derivable_pt_id t)))). }
    assert (hs : forall s, 0 < s < b -> exists u, s < u < b /\ F s < F u).
    { intros s h. destruct (range_right_step v T b s eps H S ha ht h hp
        (hn s ltac:(lra)) (ho s h)) as [u [hu heq]].
      exists u. split; [exact hu|]. rewrite !hf by lra. nra. }
    pose proof (right_step_comparison F b hb hfc hs) as h.
    rewrite !hf in h by lra. lra. }
  set (e := sqrt (sqdist x origin) - (1-v)*b).
  destruct (Rle_dec e 0) as [h|h]; [unfold e in h; lra|].
  pose proof (retime_cancel b (e/2) hb) as eq.
  specialize (hbound (e/2/b) ltac:(nra)).
  replace ((1-v+e/2/b)*b) with ((1-v)*b+e/2) in hbound by (field; lra).
  unfold e in hbound, h. lra.
Qed.

Corollary impossible_fast_target (v:R) (C:Family) (x:Point)
    (hv:1<=v) (hx:C x) (hne:x<>origin) : ~ Wins v C.
Proof.
  intros [T [H [ha hw]]]. destruct (hw x hx) as [S [b [ht hit]]].
  pose proof (necessary_time v T b H S x ha ht hit).
  pose proof (proj1 (proj2 hit)).
  assert (0 < sqrt (sqdist x origin)).
  { apply sqrt_lt_R0. destruct x as [a c]. unfold origin in hne.
    unfold sqdist, length2, origin. simpl.
    destruct (Req_dec a 0), (Req_dec c 0); try congruence; nra. }
  nra.
Qed.

Theorem unit_segment_sharp (v T:R) (hv:0<v<1) :
    WinsWithin v unit_segment T <-> 1/(1-v) <= T.
Proof.
  split.
  - intros [H [ha hw]].
    assert (hx : unit_segment (1,0)) by (exists 1; split; [lra|reflexivity]).
    destruct (hw (1,0) hx) as [S [b [ht hit]]].
    pose proof (necessary_time v T b H S (1,0) ha ht hit) as h.
    assert (he : sqdist (1,0) origin = 1)
      by (unfold sqdist, length2, origin; simpl; ring).
    rewrite he, sqrt_1 in h.
    apply Rmult_le_reg_l with (1-v); [lra|].
    rewrite retime_cancel by lra. nra.
  - intros ht. exists run_right. split.
    + split; [reflexivity|]. split.
      * pose proof (retime_cancel (1-v) 1 ltac:(lra)); nra.
      * intros s t _ _ _. unfold run_right, sqdist, length2; simpl; nra.
    + intros x [z [hz ->]]. exists (flee_right v z), (z/(1-v)). split.
      * apply Rle_trans with (1/(1-v)); [|assumption].
        apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat|]; lra.
      * apply segment_hit; lra.
Qed.

Corollary unit_segment_deadline (v:R) (hv:0<v<1) :
    WinsWithin v unit_segment (1/(1-v)).
Proof. apply (proj2 (unit_segment_sharp _ _ hv)), Rle_refl. Qed.

