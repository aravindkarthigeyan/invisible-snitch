(** Recover a bounded shape from offsets of sizes 1 and L.
    R is the range before the turn. The error thresholds control
    the three coefficients left by the anisotropic rescaling. *)
From Coq Require Import Reals List.
From Snitch Require Export TurnData Reshape AxialStretch.
Local Open Scope R_scope.

Definition turn_scales d R0 L :=
  0<R0 /\ 0<L /\ /L<d /\ L/R0<d /\ L^3/R0^2<d.

Definition TurnLaw p (W:StraightTurn p) :=
  forall M,1<=M -> forall e,0<e -> exists d,0<d /\
    forall R0 L,turn_scales d R0 L ->
    exists (F:FarArc->FarArc) H t,Admissible H t /\
    (forall x,0<=x<=t -> ContinuousAt H x) /\
    forall A j,(1<=j)%nat -> finite_norm j (ax A) -> finite_norm j (ay A) ->
    Small 1 M (ax A) -> Small 1 M (ay A) ->
    arc_close j e (image_arc quarter A) (F A) /\
    forall u,0<=u<=1 -> survives (normalized p) t H (R0+ax A u,L*ay A u)
      (similarity (tn W) (ta W) (tb W)
        (th W*R0/tn W+(tm W*L/tn W)*ax (F A) u,ay (F A) u)).

Definition SwapMotion p :=
  forall M,1<=M -> forall D e,0<e -> exists d,0<d /\
    forall R0 L,turn_scales d R0 L ->
    exists R1 s a b (F:FarArc->FarArc) H t,D<=R1 /\ 0<s /\ a*a+b*b=1 /\
    Admissible H t /\ (forall x,0<=x<=t -> ContinuousAt H x) /\
    forall A j,(1<=j)%nat -> finite_norm j (ax A) -> finite_norm j (ay A) ->
    Small 1 M (ax A) -> Small 1 M (ay A) ->
    arc_close j e (image_arc quarter A) (F A) /\
    forall u,0<=u<=1 -> survives (normalized p) t H (R0+ax A u,L*ay A u)
      (similarity s a b (R1+ax (F A) u,ay (F A) u)).
