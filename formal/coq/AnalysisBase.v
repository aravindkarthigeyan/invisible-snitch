From Coq Require Import Reals Psatz Classical_Prop.
From Snitch Require Export Iteration Chain SweepCore Label.
Open Scope R_scope.
Definition diff (f:R->R) (x:R) : R.
Proof.
  destruct (ClassicalDedekindReals.sig_not_dec (exists d, derivable_pt_lim f x d)) as [h|h].
  - exact (derive_pt f x (derivative_witness f x (NNPP _ h))).
  - exact 0.
Defined.
Arguments diff : simpl never.
Lemma diff_eq f x d (h:derivable_pt_lim f x d) : diff f x=d.
Proof.
  unfold diff. destruct (ClassicalDedekindReals.sig_not_dec _) as [H|H].
  - apply derive_pt_eq_0. exact h.
  - exfalso. apply H. now exists d.
Qed.

Definition Dx (f:Field) : Field := fun x a=>diff (fun y=>f y a) x.
Definition Dt (f:Field) : Field := fun x a=>diff (f x) a.
Definition JC (f:Field) := forall x a, joint_cont f x a.
Definition HasX (f g:Field) := forall x a, derivable_pt_lim (fun y=>f y a) x (g x a).
Definition HasT (f g:Field) := forall x a, derivable_pt_lim (f x) a (g x a).
Definition GX (f:Field) := JC f /\ HasX f (Dx f) /\ JC (Dx f).
Definition GT (f:Field) := HasT f (Dt f) /\ JC (Dt f).
Definition Sup (m:R) (f:Field) := forall x a, window a -> Rabs (f x a)<=m.
Definition Lip (m:R) (f:Field) := forall x y a, window a ->
  Rabs (f x a - f y a) <= m*Rabs(x-y).
Definition Close (e:R) (f g:Field) := forall x a, window a -> Rabs(f x a - g x a)<=e.
Definition Reg (m:R) (f:Field) :=
  GX f /\ Sup m f /\ Sup m (Dx f) /\ Lip m (Dx f).
Definition Vanish (f:Field) := forall a, f a a=0.
Definition initField (i:R->R) : Field := fun x _=>i x.
