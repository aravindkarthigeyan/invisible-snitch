(** An untouched loop keeps its original period and has no added points.
    Periodicity extends safety to the entire open parameter domain.
    Chord expansion then preserves both regularity and injectivity. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export SurgeryPieces.
From Snitch Require Import OpeningEnds.
Local Open Scope R_scope.

Theorem untouched_loop p (hp:(2<=p)%nat) T (ht:0<=T)
    A (loop:LoopTrace A) (safe:forall x,A x -> ~struck p T x) :
    LoopTrace (completedFront p T A).
Proof.
  destruct loop as (P & l & r & hl & lr & hr & reg & shape & trace).
  assert (live:forall t,0<t<1 -> ~struck p T (P t)).
  { intros t h. apply safe,trace. exact (period_covers _ _ _ hl lr hr shape t h). }
  set (Q:=fun t=>endAfter p T (P t)).
  pose proof (proj2 (ordinary_smooth p hp T ht P (proj1 reg) live)) as sm.
  assert (chords:forall x y,l<=x<=r -> l<=y<=r ->
      sqdist (P x) (P y)<=sqdist (Q x) (Q y)).
  { intros x y hx hy.
    exact (endAfter_expands p hp T ht _ _ (live x ltac:(lra)) (live y ltac:(lra))). }
  exists Q,l,r. split;[exact hl|]. split;[exact lr|]. split;[exact hr|].
  split;[exact (regular_by_expansion P Q _ _ hl lr hr reg sm chords)|]. split.
  - split.
    + intros x y hx hy eq. apply (proj1 shape x y hx hy).
      exact (expansion_equal P Q _ _ (chords x y ltac:(lra) ltac:(lra)) eq).
    + intros x hx hx'. unfold Q. now rewrite (proj2 shape x hx hx').
  - intro z. split.
    + intros (w & mem & [[_ eq]|(a & pa & -> & added)]).
      * destruct (proj1 (trace w) mem) as (t & rng & ->). now exists t.
      * exfalso. apply (safe _ mem), (axial_time p hp T a pa).
        destruct added as [[less _]|[same _]];lra.
    + intros (t & rng & ->). exists (P t). split.
      * apply trace. now exists t.
      * left. exact (conj (live t ltac:(lra)) eq_refl).
Qed.
