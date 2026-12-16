From Coq Require Import Reals Psatz Field.
From Snitch Require Export TurnLimits.
Local Open Scope R_scope.
Section Scaled.
Context {p:nat} (W:StraightTurn p).
Definition turnX r l x y :=
  (r/(tm W*l))*(zoom (tA W) r l x y*tD W (zoom (tU W) r l x y)-th W).
Definition turnY r l x y :=
  (r/tn W)*(zoom (tA W) r l x y*tE W (zoom (tU W) r l x y)).
Definition turn_arc r l A : FarArc :=
  {|ax:=fun u=>turnX r l (ax A u) (ay A u);
    ay:=fun u=>turnY r l (ax A u) (ay A u)|}.

Definition TurnApprox :=
   forall M,1<=M -> forall e,0<e -> exists d,0<d /\
    forall r l,turn_scales d r l -> forall A,
    Small 1 M (ax A) -> Small 1 M (ay A) ->
    coord_close e (ay A) (ax (turn_arc r l A)) /\
    coord_close e (fun u=> -ax A u) (ay (turn_arc r l A)).
End Scaled.
