(** The signed invariant at a crossing and the coordinates in terms
    of the positive root K of P=K^(2p-1). See curves.tex, (1). *)
From Coq Require Import Reals.
From Snitch Require Export StraightRun.
Local Open Scope R_scope.

Definition backG (p:nat) (x y:R) :=
  signY y * Rpower (Rabs y) (1/INR (2*p-1)) *
    Rpower (length x y+x) (INR (p-1)/INR (2*p-1)).

Definition backPoint (p:nat) (G K:R) : Point :=
  ((G^2/K-K^(2*p-1))/2,G*K^(p-1)).
