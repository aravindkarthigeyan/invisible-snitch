(** A C^3 tensor cutoff. The fourth finite difference of the positive
    part to the fourth power has constant tails. Scaling it leaves an
    open collar of zeros around the boundary of the prescribed box. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export TensorHamiltonian.
From Snitch Require Import RadialGlue OffAxis.
Local Open Scope R_scope.

Lemma wide_positive_power j : wide_order j (RadialGlue.ppow j).
Proof.
  induction j;split;try apply ppow_cont;[exact I|].
  exists (fun x=>INR (S (S j))*RadialGlue.ppow j x).
  split;[apply ppow_deriv|exact (wide_scale _ _ _ IHj)].
Qed.

Definition cutoff_term (c t:R) (s:R) := c*RadialGlue.ppow 3 (t+1*s).
Definition cutoff_step s :=
  /24*(cutoff_term 1 0 s+cutoff_term (-4) (-1) s+
    cutoff_term 6 (-2) s+cutoff_term (-4) (-3) s+cutoff_term 1 (-4) s).

Lemma cutoff_smooth : wide_order 3 cutoff_step.
Proof.
  unfold cutoff_step. apply wide_scale. repeat apply wide_plus.
  all: unfold cutoff_term;apply wide_scale;apply wide_affine;apply wide_positive_power.
Qed.

Lemma cutoff_left s (hs:s<=0) : cutoff_step s=0.
Proof.
  unfold cutoff_step,cutoff_term. rewrite !ppow_zero by lra. ring.
Qed.

Lemma cutoff_right s (hs:4<=s) : cutoff_step s=1.
Proof.
  unfold cutoff_step,cutoff_term,RadialGlue.ppow. rewrite !Rmax_right by lra. field.
Qed.

Definition window_cut x d t :=
  cutoff_step ((12-(16/d)*x)+(16/d)*t)*cutoff_step ((12+(16/d)*x)+ -(16/d)*t).

Lemma window_smooth x d : wide_order 3 (window_cut x d).
Proof. unfold window_cut. apply wide_mult;apply wide_affine;apply cutoff_smooth. Qed.

Lemma window_one x d t (pd:0<d) (h:Rabs (t-x)<d/2) : window_cut x d t=1.
Proof.
  apply Rabs_def2 in h.
  assert (p:0<16/d) by (apply Rdiv_lt_0_compat;lra).
  assert (eq:16/d*d=16) by (field;lra).
  unfold window_cut. rewrite !cutoff_right by nra. ring.
Qed.

Lemma window_zero x d t (pd:0<d) (h:3*d/4<=Rabs (t-x)) : window_cut x d t=0.
Proof.
  assert (p:0<16/d) by (apply Rdiv_lt_0_compat;lra).
  assert (eq:16/d*d=16) by (field;lra).
  unfold window_cut. destruct (Rle_dec 0 (t-x)).
  - rewrite Rabs_right in h by lra.
    rewrite (cutoff_left ((12+(16/d)*x)+ -(16/d)*t)) by nra. ring.
  - rewrite Rabs_left in h by lra. rewrite cutoff_left by nra. ring.
Qed.

Lemma window_flat x d t (pd:0<d) (h:d<=Rabs (t-x)) :
   window_cut x d t=0 /\ derivable_pt_lim (window_cut x d) t 0.
Proof.
  split;[apply window_zero;lra|].
  apply (derivable_pt_lim_locally_ext (fct_cte 0) _ t (t-d/4) (t+d/4)).
  - lra.
  - intros s hs. symmetry. apply window_zero; [exact pd|].
    pose proof (Rabs_triang (t-s) (s-x)) as tri.
    replace (t-s+(s-x)) with (t-x) in tri by ring.
    assert (close:Rabs (t-s)<=d/4) by (apply Rabs_le;lra). lra.
  - apply derivable_pt_lim_const.
Qed.

Lemma tensor_cutoff x y d (pd:0<d) :
    exists H, Tensor H /\
      (forall a b,Rabs (a-x)<d/2 -> Rabs (b-y)<d/2 -> H a b=1) /\
      (forall a b,d<=Rabs (a-x) \/ d<=Rabs (b-y) -> H a b=0 /\ partials H a b 0 0).
Proof.
  exists (fun a b=>window_cut x d a*window_cut y d b).
  split;[apply tensor_product;apply window_smooth|]. split.
  - intros a b ha hb. rewrite (window_one x d a pd ha),(window_one y d b pd hb). ring.
  - intros a b [out|out].
    + destruct (window_flat _ _ _ pd out) as [zero flat]. rewrite zero.
      split;[ring|]. split.
      * pose proof (derivable_pt_lim_scal_right _ _ _ (window_cut y d b) flat) as vel.
        rewrite Rmult_0_l in vel. exact vel.
      * eapply derivable_pt_lim_ext;[|apply (derivable_pt_lim_const 0)].
        intro t. unfold fct_cte;rewrite zero;ring.
    + destruct (window_flat _ _ _ pd out) as [zero flat]. rewrite zero.
      split;[ring|]. split.
      * eapply derivable_pt_lim_ext;[|apply (derivable_pt_lim_const 0)].
        intro t. unfold fct_cte;rewrite zero;ring.
      * pose proof (derivable_pt_lim_scal _ (window_cut x d a) _ _ flat) as vel.
        rewrite Rmult_0_r in vel. exact vel.
Qed.
