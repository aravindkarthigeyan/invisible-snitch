(** A total integral for continuous functions on the real line. *)
From Coq Require Import Reals Psatz Field Classical_Prop.
From Snitch Require Export AnalysisBase.
Local Open Scope R_scope.

Definition int01 (g:R->R) : R.
Proof.
  destruct (ClassicalDedekindReals.sig_not_dec (continuity g)) as [h|h].
  - exact (RiemannInt (@RiemannInt_P6 g 0 1 Rlt_0_1 (fun t _ => NNPP _ h t))).
  - exact 0.
Defined.
Arguments int01 : simpl never.

(** The index is zero-based, so the mass-one density is (j+1) t^j. *)
Definition density (j:nat) (t:R) := INR (S j) * t^j.
Definition powerMean j (f:R -> R) := int01 (fun t => density j t * f t).
Definition traceF (f:Field) (x a t:R) := f (a+t*(x-a)) a.
Definition avg (j:nat) (f:Field) : Field := fun x a => powerMean j (traceF f x a).
Definition avgDx (j:nat) (fx:Field) : Field :=
  fun x a => INR (S j)/INR (S (S j))*avg (S j) fx x a.
Definition avgDa (j:nat) (fx fa:Field) : Field :=
  fun x a => avg j fa x a + avg j fx x a - avgDx j fx x a.
