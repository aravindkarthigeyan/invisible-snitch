(** Euler derivatives of iterated normalized averages. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export AnalysisBase Euler.
Open Scope R_scope.

Fixpoint towerJ (C:nat->Field) (j i:nat) (x a:R) : R :=
  match i with
  | O => C j x a
  | S k => INR (S j)*(towerJ C (S j) k x a - towerJ C j k x a)
  end.

Definition towerArray (C:nat->Field) (j:nat) (a:R) : nat -> R -> R :=
  fun i x => towerJ C j i x a.

Definition Tower (p:nat) (C:nat->Field) : Prop :=
  (forall j, (j<=p)%nat -> GX (C j)) /\
  (forall j, (j<p)%nat -> forall x a, (x-a)*Dx (C j) x a =
    INR (S j)*(C (S j) x a - C j x a)).

(** The auxiliary top entry is used only to differentiate Q once more
    away from the diagonal. None of the estimates uses this entry. *)
Definition extendTower (p:nat) (C:nat->Field) (j:nat) : Field :=
  if Nat.eq_dec j (S p) then
    fun x a => C p x a + (x-a)*Dx (C p) x a/INR (S p)
  else C j.
