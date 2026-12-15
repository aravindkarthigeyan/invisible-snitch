(** Exact first contact for the moving graph, manuscript lines 630–640.

    The bounds below apply to a whole characteristic, including the
    analytic extension beyond contact. No physical equation is imposed on
    a target after contact. *)

From Coq Require Import Reals Reals.Ranalysis5 Psatz.

Local Open Scope R_scope.

(** The library MVT takes a derivative witness in Type. An existential
    derivative in Prop suffices, since the derivative values form a
    nonempty singleton. Its supremum gives the required witness. *)
Lemma derivative_witness (f : R -> R) (x : R)
    (hex : exists d, derivable_pt_lim f x d) : derivable_pt f x.
Proof.
  assert (hu : forall u v, derivable_pt_lim f x u ->
                          derivable_pt_lim f x v -> u = v).
  { intros u v h1 h2.
    exact (derive_pt_eq_0 f x v (exist _ u h1) h2). }
  assert (hub : forall u, derivable_pt_lim f x u ->
                          is_upper_bound (derivable_pt_lim f x) u).
  { intros u h1 v h2. right. exact (hu v u h2 h1). }
  assert (hbound : bound (derivable_pt_lim f x)).
  { destruct hex as [u h]. exists u. exact (hub u h). }
  destruct (completeness (derivable_pt_lim f x) hbound hex) as [s hs].
  exists s. destruct hex as [u h].
  assert (s = u) as heq.
  { apply Rle_antisym.
    - exact (proj2 hs u (hub u h)).
    - exact (proj1 hs u h). }
  now rewrite heq.
Qed.

(** One-dimensional mean value estimate without endpoint derivatives. *)
Lemma slope_bounds (f : R -> R) (x y low high : R)
    (hxy : x <= y)
    (hc : forall a:R, x <= a <= y -> continuity_pt f a)
    (hd : forall a:R, x < a < y ->
       exists d:R, derivable_pt_lim f a d /\ low <= d <= high) :
    low*(y-x) <= f y - f x <= high*(y-x).
Proof.
  destruct hxy as [hxy|heq]; [|subst y; nra].
  assert (df : forall a:R, x < a < y -> derivable_pt f a).
  { intros a ha. apply derivative_witness.
    destruct (hd a ha) as [d [hd' _]]. now exists d. }
  assert (ci : forall a:R, x <= a <= y -> continuity_pt id a).
  { intros a _. apply derivable_continuous_pt, derivable_pt_id. }
  destruct (MVT f id x y df (fun c _ => derivable_pt_id c) hxy hc ci)
    as [a [ha hm]].
  destruct (hd a ha) as [d [hd' [hl hh]]].
  rewrite (derive_pt_eq_0 f a d _ hd'), derive_pt_id in hm.
  unfold id in hm. nra.
Qed.

(** The distance in parameter space falls by at least 3/4 per unit time.
    This estimate supplies both uniqueness and the sign before impact. *)
Lemma label_gap (z : R -> R)
    (hc : forall a:R, 0 <= a <= 3/2 -> continuity_pt z a)
    (hd : forall a:R, 0 < a < 3/2 ->
       exists d:R, derivable_pt_lim z a d /\ Rabs d <= 1/4)
    (x y:R) (hx : 0 <= x) (hxy : x <= y) (hy : y <= 3/2) :
    3/4*(y-x) <= (z x - x) - (z y - y) <= 5/4*(y-x).
Proof.
  assert (hs : -1/4*(y-x) <= z y - z x <= 1/4*(y-x)).
  { apply slope_bounds; [assumption| |].
    - intros a ha. apply hc. lra.
    - intros a ha. destruct (hd a ltac:(lra)) as [d [h1 h2]].
      exists d. split; [exact h1|].
      pose proof (Rle_abs d). pose proof (Rle_abs (-d)) as hr.
      rewrite Rabs_Ropp in hr. lra. }
  lra.
Qed.

Theorem label_contact (z : R -> R) (z0 : R)
    (init : z 0 = z0) (hz : 0 < z0 <= 1)
    (hc : forall a:R, 0 <= a <= 3/2 -> continuity_pt z a)
    (hd : forall a:R, 0 < a < 3/2 ->
       exists d:R, derivable_pt_lim z a d /\ Rabs d <= 1/4) :
    exists b:R, 0 < b <= 4/3 /\ z b = b /\
                forall a:R, 0 <= a < b -> a < z a.
Proof.
  assert (he : z (4/3) <= 4/3).
  { pose proof (label_gap z hc hd 0 (4/3) ltac:(lra) ltac:(lra) ltac:(lra)).
    lra. }
  assert (hroot : exists b:R, 0 <= b <= 4/3 /\ z b = b).
  { destruct he as [hlt | heq].
    - assert (hcont : forall a:R, 0 <= a <= 4/3 ->
         continuity_pt (id-z)%F a).
      { intros a ha. apply continuity_pt_minus.
        + apply derivable_continuous_pt, derivable_pt_id.
        + apply hc. lra. }
      destruct (IVT_interv (id-z)%F 0 (4/3) hcont ltac:(lra)
        ltac:(unfold minus_fct, id; lra)
        ltac:(unfold minus_fct, id; lra)) as [b [hb heq]].
      unfold minus_fct, id in heq. exists b. split; lra.
    - exists (4/3). split; lra. }
  destruct hroot as [b [[hb0 hb] hzb]].
  assert (hbpos : 0 < b).
  { destruct hb0 as [hpos | heq]; [assumption|subst b; lra]. }
  exists b. split; [lra|]. split; [exact hzb|].
  intros a ha. pose proof (label_gap z hc hd a b ltac:(lra)
      ltac:(lra) ltac:(lra)). lra.
Qed.

(** The physical clock has uniformly bounded positive derivative. *)
Theorem clock_bound (t : R -> R) (p b : R)
    (hp : 0 < p) (hb : 0 < b <= 4/3) (init : t 0 = 0)
    (hc : forall a:R, 0 <= a <= 3/2 -> continuity_pt t a)
    (hd : forall a:R, 0 < a < 3/2 ->
       exists d:R, derivable_pt_lim t a d /\ p <= d <= 4*p/3) :
    0 < t b <= 2*p.
Proof.
  pose proof (slope_bounds t 0 b p (4*p/3) ltac:(lra)
    (fun a ha => hc a ltac:(lra))
    (fun a ha => hd a ltac:(lra))) as ht.
  nra.
Qed.
