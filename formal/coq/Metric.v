(** A single derivative bound for the Euclidean norm gives the sharp
    chord bound. Applying a separate MVT to each coordinate could cost
    a factor sqrt 2. Instead project on the actual displacement. *)
From Coq Require Import Reals Psatz.
From Snitch Require Import Model Label.
Open Scope R_scope.

Lemma projection_le (x y u v : R) (hs : u^2 + v^2 <= 1) :
  - length x y <= x*u+y*v <= length x y.
Proof.
  unfold length, length2.
  pose proof (sqrt_pos (x*x+y*y)).
  pose proof (sqrt_def (x*x+y*y) ltac:(nra)).
  assert (hw : (x*u+y*v)^2 <= x*x+y*y).
  { replace ((x*u+y*v)^2) with
       ((x*x+y*y)*(u^2+v^2) - (x*v-y*u)^2) by ring.
    pose proof (Rmult_le_compat_l (x*x+y*y) _ _ ltac:(nra) hs).
    pose proof (Rle_0_sqr (x*v-y*u)); unfold Rsqr in *; nra. }
  split; nra.
Qed.

Theorem speed_to_chord (H : Path) (T:R)
    (h0 : H 0 = origin) (hT:0 <= T)
    (hc : forall a, 0 <= a <= T -> ContinuousAt H a)
    (hd : forall a, 0 < a < T -> exists u v, Velocity H a u v /\ u^2+v^2 <= 1) :
    Admissible H T.
Proof.
  split; [exact h0|]. split; [exact hT|].
  intros s t hs hst ht.
  set (x := X H t-X H s). set (y := Y H t-Y H s).
  set (f := fun a => x*X H a + y*Y H a).
  assert (hfc : forall a, s <= a <= t -> continuity_pt f a).
  { intros a ha. destruct (hc a ltac:(lra)) as [hx hy].
    exact (continuity_pt_plus _ _ _ (continuity_pt_scal _ x _ hx)
                                     (continuity_pt_scal _ y _ hy)). }
  assert (hfd : forall a, s < a < t -> exists d, derivable_pt_lim f a d /\
     -length x y <= d <= length x y).
  { intros a ha. destruct (hd a ltac:(lra)) as [u [v [[hu hv] hvv]]].
    exists (x*u+y*v). split; [| apply projection_le; assumption].
    exact (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_scal _ x _ _ hu)
        (derivable_pt_lim_scal _ y _ _ hv)). }
  pose proof (proj2 (slope_bounds f s t _ _ hst hfc hfd)) as he.
  replace (f t - f s) with (x*x+y*y) in he by (unfold f,x,y; ring).
  change (x*x+y*y <= (t-s)^2).
  unfold length, length2 in he.
  pose proof (sqrt_def (x*x+y*y) ltac:(nra)).
  pose proof (sqrt_pos (x*x+y*y)).
  assert (sqrt (x*x+y*y) <= t-s) by nra.
  nra.
Qed.
