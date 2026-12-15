(* Passing from the sweep parameter to physical time.  This result needs
   derivative bounds, with no continuity assumption on the derivative.
   The extension of the inverse is constant beyond each endpoint. *)
From Coq Require Import Reals Ranalysis5 Psatz.
Open Scope R_scope.

Lemma clock_increment (t d : R -> R) (p a b : R)
    (ht : forall x:R, 0 <= x <= 3/2 -> derivable_pt_lim t x (d x))
    (hb : forall x:R, 0 <= x <= 3/2 -> p <= d x <= 4*p/3)
    (ha : 0 <= a) (hab : a <= b) (hc : b <= 3/2) :
    p*(b-a) <= t b - t a <= 4*p/3*(b-a).
Proof.
  destruct (Req_dec a b) as [-> | h]; [split; nra|].
  destruct (MVT_cor2 t d a b ltac:(lra)
    (fun c Hc => ht c ltac:(lra))) as [x [He Hx]].
  specialize (hb x ltac:(lra)).
  split; nra.
Qed.

Lemma clock_clip_dist (T x y : R) (hx : 0 <= x <= T) :
  Rabs (Rmin (Rmax y 0) T - x) <= Rabs (y-x).
Proof.
  pose proof (Rle_abs (y-x)).
  pose proof (Rle_abs (-(y-x))) as Hopp.
  rewrite Rabs_Ropp in Hopp.
  apply Rabs_le.
  unfold Rmin, Rmax. repeat destruct Rle_dec; lra.
Qed.

Theorem inverse_clock (t d : R -> R) (p : R) (hp : 1 < p) (t0 : t 0 = 0)
    (ht : forall a:R, 0 <= a <= 3/2 -> derivable_pt_lim t a (d a))
    (hb : forall a:R, 0 <= a <= 3/2 -> p <= d a <= 4*p/3) :
    exists g:R -> R,
      (forall a:R, 0 <= a <= 3/2 -> g (t a) = a) /\
      (forall x:R, 0 <= x <= t (3/2) ->
        0 <= g x <= 3/2 /\ t (g x) = x /\ continuity_pt g x) /\
      (forall x:R, 0 < x < t (3/2) -> derivable_pt_lim g x (1 / d (g x))) /\
      (forall a b:R, 0 <= a -> a < b -> b <= 3/2 -> t a < t b) /\
      0 < t (3/2) <= 2*p.
Proof.
  assert (htend : 0 < t (3/2) <= 2*p).
  { pose proof (clock_increment t d p 0 (3/2) ht hb
      ltac:(lra) ltac:(lra) ltac:(lra)). lra. }
  assert (hinc : forall a b:R, 0 <= a -> a < b -> b <= 3/2 -> t a < t b).
  { intros a b ha hab hbl.
    pose proof (clock_increment t d p a b ht hb ha ltac:(lra) hbl).
    nra. }
  assert (hc : forall a, 0 <= a <= 3/2 -> continuity_pt t a).
  { intros a ha. apply derivable_continuous_pt. exists (d a). apply ht, ha. }
  pose (clip := fun x:R => Rmin (Rmax x 0) (t (3/2))).
  assert (hr : forall x:R, t 0 <= clip x <= t (3/2)).
  { intros x. unfold clip. rewrite t0. split.
    - apply Rmin_glb; [apply Rmax_r|lra].
    - apply Rmin_r. }
  assert (hfix : forall x:R, 0 <= x <= t (3/2) -> clip x = x).
  { intros x Hx. unfold clip. rewrite Rmax_left, Rmin_left; lra. }
  (* f_interv_is_interv returns a witness in Type, so the inverse is
     obtained without a separate choice principle. *)
  pose (pre := fun x => f_interv_is_interv t 0 (3/2) (clip x)
    ltac:(lra) (hr x) hc).
  pose (g := fun x => proj1_sig (pre x)).
  assert (hs : forall x:R, 0 <= g x <= 3/2 /\ t (g x) = clip x).
  { intro x. exact (proj2_sig (pre x)). }
  assert (hrt : forall x:R, 0 <= x <= t (3/2) -> t (g x) = x).
  { intros x Hx. rewrite (proj2 (hs x)). apply hfix, Hx. }
  assert (hlt : forall a:R, 0 <= a <= 3/2 -> g (t a) = a).
  { intros a Ha.
    pose proof (clock_increment t d p 0 a ht hb ltac:(lra) ltac:(lra) ltac:(lra)).
    pose proof (clock_increment t d p a (3/2) ht hb
      ltac:(lra) ltac:(lra) ltac:(lra)).
    assert (He : t (g (t a)) = t a) by (apply hrt; split; nra).
    pose proof (proj1 (hs (t a))).
    destruct (Rtotal_order (g (t a)) a) as [Hlt|[Heq|Hgt]].
    - pose proof (hinc (g (t a)) a ltac:(lra) Hlt ltac:(lra)). lra.
    - exact Heq.
    - pose proof (hinc a (g (t a)) ltac:(lra) Hgt ltac:(lra)). lra. }
  (* The lower slope bound implies a Lipschitz estimate. On the closed
     interval we can use constant 1 since p > 1. *)
  assert (hgcont : forall x:R, 0 <= x <= t (3/2) -> continuity_pt g x).
  { intros x Hx eps Heps. exists eps. split; [exact Heps|].
    intros y [_ Hy].
    change (Rabs (y-x) < eps) in Hy.
    change (Rabs (g y-g x) < eps).
    pose proof (clock_clip_dist (t (3/2)) x y Hx) as Hdist.
    change (Rabs (clip y - x) <= Rabs (y - x)) in Hdist.
    destruct (Rabs_def2 (clip y-x) eps ltac:(lra)) as [H1 H2].
    pose proof (hrt x Hx).
    pose proof (proj1 (hs x)).
    destruct (hs y) as [Hg Hyc].
    apply Rabs_def1.
    - destruct (Rle_dec (g y) (g x)) as [Hle|Hgt]; [lra|].
      pose proof (clock_increment t d p (g x) (g y) ht hb
        ltac:(lra) ltac:(lra) ltac:(lra)).
      nra.
    - destruct (Rle_dec (g x) (g y)) as [Hle|Hgt]; [lra|].
      pose proof (clock_increment t d p (g y) (g x) ht hb
        ltac:(lra) ltac:(lra) ltac:(lra)).
      nra. }
  exists g. split; [exact hlt|]. split.
  - intros x Hx. split; [exact (proj1 (hs x))|].
    split; [exact (hrt x Hx)|exact (hgcont x Hx)].
  - split; [|exact (conj hinc htend)].
    intros x Hx.
    assert (H0 : g 0 = 0) by (pose proof (hlt 0 ltac:(lra)); now rewrite t0 in H).
    assert (HE : g (t (3/2)) = 3/2) by (apply hlt; lra).
    assert (Htg : forall a:R, g 0 <= a <= g (t (3/2)) -> derivable_pt t a).
    { intros a Ha. exists (d a). apply ht. lra. }
    pose proof (proj1 (hs x)) as Hg.
    assert (Hg' : g 0 <= g x <= g (t (3/2))) by lra.
    assert (Hd : derive_pt t (g x) (Htg (g x) Hg') = d (g x)).
    { apply derive_pt_eq. apply ht, Hg. }
    rewrite <- Hd.
    apply (derivable_pt_lim_recip_interv t g 0 (t (3/2)) x Htg
      (hgcont x ltac:(lra)) ltac:(lra) Hx Hg').
    + exact hrt.
    + pose proof (hb (g x) Hg). lra.
Qed.
