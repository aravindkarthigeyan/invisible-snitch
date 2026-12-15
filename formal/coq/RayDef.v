(** A rightward ray with slope t. Only forward crossings count. *)
From Coq Require Import Reals.
From Snitch Require Export Model Main.
Local Open Scope R_scope.

Definition OnRay (t:R) (z:Point) := 0<fst z /\ snd z=t*fst z.

Definition GoodDirection (C:Family) (t:R) :=
  exists (P:Path) (l r:R),
   0<l /\ l<r /\ r<1 /\ RegularParam l r P /\
   (IsArc l r P \/ IsLoop l r P) /\
   (forall z, C z <-> exists a, l<=a<=r /\ z=P a) /\
   ~OnRay t (P l) /\ ~OnRay t (P r) /\
   (forall a, l<=a<=r -> OnRay t (P a) ->
      exists dx dy, Velocity P a dx dy /\ dy-t*dx<>0).
