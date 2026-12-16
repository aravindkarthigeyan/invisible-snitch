(** One physical operation, with the same parameter on the input
    and output. The reference list is fixed before choosing tolerances. *)
From Coq Require Import Reals List Psatz.
From Snitch Require Export Tracking Shear.
Local Open Scope R_scope.

Definition image_arc (F:Map2) (A:FarArc) : FarArc :=
  {|ax:=fun u=>fst (F (ax A u) (ay A u));
    ay:=fun u=>snd (F (ax A u) (ay A u))|}.

Definition regular_data j (L:list FarArc) :=
  forall A,In A L -> finite_norm j (ax A) /\ finite_norm j (ay A).

Definition moves_label p R0 R1 s a b H t A B :=
  forall u,0<=u<=1 -> survives (normalized p) t H
    (R0+ax A u,ay A u) (similarity s a b (R1+ax B u,ay B u)).

Definition moves_list p R0 R1 L K :=
  exists s a b H t,0<s /\ a*a+b*b=1 /\ Admissible H t /\
    (forall x,0<=x<=t -> ContinuousAt H x) /\
    Forall2 (moves_label p R0 R1 s a b H t) L K.

Definition Realizes (F:Map2) :=
  forall p (hp:(2<=p)%nat) L,regular_data (p+3) L ->
    forall e D,0<e -> exists delta M,0<delta /\
    forall R0 B,M<=R0 -> Forall2 (arc_close (p+3) delta) L B ->
    exists R1 K,D<=R1 /\ Forall2 (arc_close (p+3) e) (map (image_arc F) L) K /\
      moves_list p R0 R1 B K.
