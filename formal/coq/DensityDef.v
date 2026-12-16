(** Uniform control of values and iterated ordinary derivatives on a
    closed interval. Derivatives at the two ends are two-sided. *)
From Coq Require Import Reals Psatz FunctionalExtensionality.
From Snitch Require Export AnalysisBase Shear.
Local Open Scope R_scope.

Fixpoint DBox (n:nat) (M B:R) (f:R->R) :=
  (forall x,Rabs x<=M -> continuity_pt f x /\ Rabs (f x)<=B) /\
  match n with
  | O => True
  | S j => (forall x,Rabs x<=M -> derivable_pt_lim f x (diff f x)) /\
           DBox j M B (diff f)
  end.

Fixpoint DClose (n:nat) (M e:R) (f g:R->R) :=
  (forall x,Rabs x<=M -> Rabs (f x-g x)<=e) /\
  match n with
  | O => True
  | S j => DClose j M e (diff f) (diff g)
  end.

Lemma poly_univariate_D g (p:Poly (fun _ x _=>g x)) x :
    derivable_pt_lim g x (diff g x).
Proof.
  destruct (poly_diff _ p) as (dx & dy & _ & _ & hd).
  pose proof (proj1 (hd 0 x 0)) as vel.
  rewrite (diff_eq g x _ vel). exact vel.
Qed.

Lemma poly_dx g (p:Poly (fun _ x _=>g x)) : Poly (fun _ x _=>diff g x).
Proof.
  destruct (poly_diff _ p) as (dx & dy & px & _ & hd).
  assert (eq:diff g=(fun x=>dx 0 x 0)).
  { apply functional_extensionality. intro x. exact (diff_eq _ _ _ (proj1 (hd 0 x 0))). }
  rewrite eq. exact (poly_subst _ px _ _ _ (pk 0) Shear.px (pk 0)).
Qed.

Lemma dbox_head n M B f (d:DBox n M B f) x (hx:Rabs x<=M) :
    continuity_pt f x /\ Rabs (f x)<=B.
Proof. destruct n; exact (proj1 d x hx). Qed.
Lemma dclose_head n M e f g (d:DClose n M e f g) x (hx:Rabs x<=M) :
    Rabs (f x-g x)<=e.
Proof. destruct n; exact (proj1 d x hx). Qed.
