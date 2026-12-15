(** A radial graph on an angular interval, with the half-angle tangent
    parameterized by (h*x)^p. The label x=0 is at bearing zero. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export Model Curved.
Local Open Scope R_scope.

Definition stereo (t r:R) : Point :=
  (r*(1-t*t)/(1+t*t),r*(2*t)/(1+t*t)).
Definition cone (p:nat) (h:R) (f:R->R) : Family :=
  fun z=>exists x,0<=x<=1 /\ z=stereo ((h*x)^p) (f x).
Definition amp (p:nat) (h:R) (f:R->R) (x:R) := f x/(1+(h*x)^(2*p)).
Definition ratio (p:nat) (h:R) (f w:R->R) (x:R) :=
  ((1+normalized p)*w x - h^(2*p)*x^(2*p-1)*((1-normalized p)*f x+(1+normalized p)))/(2*h*f x).

Lemma stereo_length t r (hr:0<r) :
    length (fst (stereo t r)) (snd (stereo t r))=r.
Proof.
  unfold stereo,length,length2. cbn [fst snd].
  replace (r*(1-t*t)/(1+t*t)*(r*(1-t*t)/(1+t*t)) +
           r*(2*t)/(1+t*t)*(r*(2*t)/(1+t*t))) with (Rsqr r)
    by (unfold Rsqr; field;nra).
  apply sqrt_Rsqr. lra.
Qed.
