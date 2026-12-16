(** All input to the polynomial shortening theorem is constructed
    from the disjoint regular embeddings themselves. *)
From Coq Require Import Reals List.
From Snitch Require Export Reshape ShortenExtension TensorDensity.
Local Open Scope R_scope.

Theorem approximate_shortening : ApproximateShortening.
Proof.
  intros L smooth. exact (extension_polynomials L smooth (smooth_shorten_extension L smooth)).
Qed.

Theorem finite_shortening L (smooth:SmoothList L) k T (pt:0<T) j e (pe:0<e) :
    exists W,Word W /\ forall A,In A L ->
      arc_close j e (short_arc (exp (-T)) (shear_arc k A)) (image_arc W (oriented k A)).
Proof. exact (ideal_shortening L smooth (approximate_shortening L smooth) k T pt j e pe). Qed.
