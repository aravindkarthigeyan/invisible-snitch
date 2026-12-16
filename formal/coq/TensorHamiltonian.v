(** Separable Hamiltonians. A finite sum of products of univariate
    functions is enough for axis-aligned graph charts and cutoffs. *)
From Coq Require Import Reals List Psatz FunctionalExtensionality.
From Snitch Require Export DivideInterior ShortenJets.
Local Open Scope R_scope.

Inductive Tensor : Field -> Prop :=
| tensor_product f g : wide_order 3 f -> wide_order 3 g ->
    Tensor (fun x y=>f x*g y)
| tensor_plus F G : Tensor F -> Tensor G -> Tensor (fun x y=>F x y+G x y).

Definition ShortenExtension L :=
  exists H,Tensor H /\ forall A,In A L -> forall u,0<=u<=1 ->
    partials H (ax A u) (ay A u) (-short_value (ay A) u) (short_value (ax A) u).

Lemma wide_drop n f (hf:wide_order (S n) f) : wide_order n f.
Proof.
  revert f hf. induction n as [|n ih];intros f [c [g [d s]]].
  - exact (conj c I).
  - split;[exact c|]. exists g. exact (conj d (ih g s)).
Qed.

Lemma wide_const n a : wide_order n (fun _=>a).
Proof.
  revert a. induction n; intro a; split.
  1,3: apply continuity_const;intro;intro;reflexivity.
  - exact I.
  - exists (fun _=>0). split;[intro;apply derivable_pt_lim_const|apply IHn].
Qed.

Lemma wide_id n : wide_order n id.
Proof.
  destruct n; split.
  1,3: intro x; exact (cont_d _ _ _ (derivable_pt_lim_id x)).
  - exact I.
  - exists (fun _=>1). split;[intro;apply derivable_pt_lim_id|apply wide_const].
Qed.

Lemma wide_plus n f g (hf:wide_order n f) (hg:wide_order n g) :
    wide_order n (fun x=>f x+g x).
Proof.
  revert f g hf hg. induction n as [|n ih]; intros f g hf hg;split.
  1,3: exact (continuity_plus _ _ (proj1 hf) (proj1 hg)).
  - exact I.
  - destruct (proj2 hf) as (u & du & su),(proj2 hg) as (v & dv & sv).
    exists (fun x=>u x+v x). split;[|exact (ih _ _ su sv)].
    intro x. exact (derivable_pt_lim_plus _ _ _ _ _ (du x) (dv x)).
Qed.

Lemma wide_mult n f g (hf:wide_order n f) (hg:wide_order n g) :
    wide_order n (fun x=>f x*g x).
Proof.
  revert f g hf hg. induction n as [|n ih]; intros f g hf hg;split.
  1,3: exact (continuity_mult _ _ (proj1 hf) (proj1 hg)).
  - exact I.
  - destruct (proj2 hf) as (u & du & su),(proj2 hg) as (v & dv & sv).
    exists (fun x=>u x*g x+f x*v x). split.
    + intro x. exact (derivable_pt_lim_mult _ _ _ _ _ (du x) (dv x)).
    + exact (wide_plus _ _ _ (ih _ _ su (wide_drop _ _ hg)) (ih _ _ (wide_drop _ _ hf) sv)).
Qed.

Lemma tensor_ext F G (h:Tensor F) (eq:forall x y,F x y=G x y) : Tensor G.
Proof.
  assert (F=G) by (apply functional_extensionality;intro;apply functional_extensionality;auto).
  congruence.
Qed.

Lemma tensor_x f (hf:wide_order 3 f) : Tensor (fun x _=>f x).
Proof.
  apply (tensor_ext _ _ (tensor_product _ _ hf (wide_const 3 1))). intros;ring.
Qed.

Lemma tensor_y f (hf:wide_order 3 f) : Tensor (fun _ y=>f y).
Proof.
  apply (tensor_ext _ _ (tensor_product _ _ (wide_const 3 1) hf)). intros;ring.
Qed.

Lemma tensor_const c : Tensor (fun _ _=>c).
Proof. apply tensor_x,wide_const. Qed.

Lemma tensor_mult F G (hf:Tensor F) (hg:Tensor G) : Tensor (fun x y=>F x y*G x y).
Proof.
  induction hf as [f g a b|H I h ih i ii].
  - induction hg as [u v c d|H I h ih i ii].
    + apply (tensor_ext _ _ (tensor_product _ _ (wide_mult _ _ _ a c)
       (wide_mult _ _ _ b d))). intros;ring.
    + apply (tensor_ext _ _ (tensor_plus _ _ ih ii)). intros;ring.
  - apply (tensor_ext _ _ (tensor_plus _ _ ih ii)). intros;ring.
Qed.

Lemma tensor_minus F G (hf:Tensor F) (hg:Tensor G) : Tensor (fun x y=>F x y-G x y).
Proof.
  apply (tensor_ext _ _ (tensor_plus _ _ hf (tensor_mult _ _ (tensor_const (-1)) hg))).
  intros;ring.
Qed.
