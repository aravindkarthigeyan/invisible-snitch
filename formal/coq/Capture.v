(** Exact capture for smooth arcs and loops, at every fixed speed
    strictly between zero and one. No geometric hypothesis beyond
    the input class is required. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export Shortening TurnEstimate StraightTurnProof
    TurnAssembly SwapBalancing SwapKicks Consequences.
Local Open Scope R_scope.

Theorem swap_motion p (hp:(2<=p)%nat) : SwapMotion p.
Proof.
  pose (W:=straight_turn p hp).
  exact (turn_stretch p hp W (turn_assembly p W (turn_approx p W))).
Qed.

Theorem long_reshaping : LongReshaping.
Proof.
  exact (physical_reshaping (swap_balancing swap_motion)
    (swap_kicks swap_motion) approximate_shortening).
Qed.

Theorem geometry_step : GeometryStep.
Proof. exact (geometry_of_long_reshaping long_reshaping). Qed.

Theorem smooth_curves : SmoothCurves.
Proof. exact (smooth_curves_of_long_reshaping long_reshaping). Qed.

(** One deadline and one path work simultaneously for all starting
    labels. First contact has a unique time for each label. *)
Theorem exact_capture (C:Family) (v:R) (family:FamilyOfCurves C) (speed:0<v<1) :
    exists T:R, ExactBy v C T.
Proof.
  destruct (smooth_curves C v family speed) as [T win].
  exists T. exact (exact_by v C T ltac:(lra) win).
Qed.
