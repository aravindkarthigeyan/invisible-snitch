(** Uniform estimates for one separable term. Constants depend on
    the original C^3 bounds and box size, independently of accuracy. *)
From Coq Require Import Reals List Psatz Field FunctionalExtensionality.
From Snitch Require Export TensorHamiltonian DensityDef.
Local Open Scope R_scope.

Lemma tensor_dbox_widen n M B C f (h:DBox n M B f) (le:B<=C) : DBox n M C f.
Proof.
  revert f h. induction n;intros f h;split.
  1,3: intros x hx;destruct (proj1 h x hx);split;[assumption|lra].
  - exact I.
  - destruct (proj2 h) as [d h']. split;[exact d|now apply IHn].
Qed.

Lemma tensor_abs z M (bound:Rabs z<=M) : -M<=z<=M.
Proof. pose proof (Rle_abs z). pose proof (Rle_abs (-z)) as q. rewrite Rabs_Ropp in q. lra. Qed.

Lemma wide_dbox n M (pm:0<M) f (h:wide_order n f) :
    exists B,1<=B /\ DBox n M B f.
Proof.
  revert f h. induction n as [|n ih];intros f h;
   assert (ct:forall x,-M<=x<=M -> continuity_pt f x)
     by (intros x hx;apply (wide_cont _ _ h));
   destruct (continuity_ab_maj f (-M) M ltac:(lra) ct) as [a [upper _]];
   destruct (continuity_ab_min f (-M) M ltac:(lra) ct) as [b [lower _]].
  - exists (Rmax 1 (Rmax (f a) (-f b))). split;[apply Rmax_l|]. split;[|exact I].
    intros x hx. split;[apply (wide_cont _ _ h)|].
    assert (inbox:-M<=x<=M) by (now apply tensor_abs).
    specialize (upper x inbox). specialize (lower x inbox).
    apply Rabs_le. unfold Rmax;repeat destruct Rle_dec;lra.
  - destruct (proj2 h) as (g & dg & hg).
    assert (eq:diff f=g) by (apply functional_extensionality;intro;apply diff_eq,dg).
    destruct (ih _ hg) as (B & pb & box).
    exists (Rmax B (Rmax (f a) (-f b))). split;[eapply Rle_trans;[exact pb|apply Rmax_l]|].
    split.
    + intros x hx. split;[apply (wide_cont _ _ h)|].
      assert (inbox:-M<=x<=M) by (now apply tensor_abs).
      specialize (upper x inbox). specialize (lower x inbox).
      apply Rabs_le. unfold Rmax;repeat destruct Rle_dec;lra.
    + rewrite eq. split;[intros;apply dg|exact (tensor_dbox_widen _ _ _ _ _ box (Rmax_l _ _))].
Qed.

Lemma dbox_slope n M B f (h:DBox (S n) M B f) a b
    (ha:Rabs a<=M) (hb:Rabs b<=M) :
    Rabs (f a-f b)<=B*Rabs (a-b).
Proof.
  assert (inside:forall x y,Rabs x<=M -> Rabs y<=M -> x<y ->
      Rabs (f y-f x)<=B*Rabs (y-x)).
  { intros x y hx hy lt. apply tensor_abs in hx,hy.
    destruct (MVT_cor2 f (diff f) x y lt (fun t ht=>proj1 (proj2 h) t
      ltac:(apply Rabs_le;lra))) as (t & eq & ht).
    rewrite eq,Rabs_mult. apply Rmult_le_compat_r;[apply Rabs_pos|].
    exact (proj2 (dbox_head _ _ _ _ (proj2 (proj2 h)) t ltac:(apply Rabs_le;lra))). }
  destruct (Rtotal_order a b) as [ab|[-> |ba]].
  - rewrite (Rabs_minus_sym (f a)),(Rabs_minus_sym a). exact (inside a b ha hb ab).
  - rewrite !Rminus_diag,Rabs_R0. lra.
  - exact (inside b a hb ha ba).
Qed.

Definition scalar_pair M K e (f g:JState->R) :=
  0<=K /\
  (forall z,state_bound M z -> Rabs (f z)<=K /\ Rabs (g z)<=K /\ Rabs (f z-g z)<=K*e) /\
  (forall z w d,state_bound M z -> state_bound M w ->
    state_near d z w -> Rabs (g z-g w)<=K*d).

Lemma scalar_univ M B K e f g n (p:1<=K) (pe:0<e) (b:B+e<=K)
    (sf:DBox (S n) M B f) (sg:DBox (S n) M (B+e) g)
    (h:DClose (S n) M e f g) i :
    scalar_pair M K e (fun z=>f (z i)) (fun z=>g (z i)).
Proof.
  split;[lra|]. split.
  - intros z hz. pose proof (proj2 (proj1 sf _ (hz i))).
    pose proof (proj2 (proj1 sg _ (hz i))). pose proof (proj1 h _ (hz i)). split;[lra|].
    split;[lra|nra].
  - intros z w d hz hw near.
    eapply Rle_trans;[exact (dbox_slope _ _ _ _ sg _ _ (hz i) (hw i))|].
    eapply Rle_trans;[apply Rmult_le_compat_r;[apply Rabs_pos|exact b]|].
    apply Rmult_le_compat_l;[lra|apply near].
Qed.

Lemma scalar_coord M K e (pm:M<=K) (p:1<=K) (pe:0<e) i :
    scalar_pair M K e (fun z=>z i) (fun z=>z i).
Proof.
  split;[lra|]. split.
  - intros z hz. specialize (hz i). rewrite Rminus_diag,Rabs_R0. repeat split;nra.
  - intros z w d _ _ near. specialize (near i). pose proof (Rabs_pos (z i-w i));nra.
Qed.

Lemma scalar_opp M K e f g (h:scalar_pair M K e f g) :
    scalar_pair M K e (fun z=> -f z) (fun z=> -g z).
Proof.
  destruct h as (p & box & lip). split;[exact p|]. split.
  - intros z hz. replace (-f z- -g z) with (-(f z-g z)) by ring.
    rewrite !Rabs_Ropp. exact (box z hz).
  - intros z w d hz hw near. replace (-g z- -g w) with (-(g z-g w)) by ring.
    rewrite Rabs_Ropp. exact (lip z w d hz hw near).
Qed.

Lemma scalar_plus M K L e f g a b (h:scalar_pair M K e f g) (i:scalar_pair M L e a b) :
    scalar_pair M (K+L) e (fun z=>f z+a z) (fun z=>g z+b z).
Proof.
  destruct h as (p & u & v), i as (q & r & s). split;[lra|]. split.
  - intros z hz. destruct (u z hz) as (x & y & d),(r z hz) as (X & Y & D).
    replace (f z+a z-(g z+b z)) with ((f z-g z)+(a z-b z)) by ring.
    repeat split;eapply Rle_trans;[apply Rabs_triang|nra|apply Rabs_triang|nra|
      apply Rabs_triang|nra].
  - intros z w d hz hw near. replace (g z+b z-(g w+b w)) with ((g z-g w)+(b z-b w)) by ring.
    eapply Rle_trans;[apply Rabs_triang|]. rewrite Rmult_plus_distr_r.
    exact (Rplus_le_compat _ _ _ _ (v z w d hz hw near) (s z w d hz hw near)).
Qed.

Lemma scalar_mult M K L e f g a b (h:scalar_pair M K e f g) (i:scalar_pair M L e a b) :
    scalar_pair M (2*K*L) e (fun z=>f z*a z) (fun z=>g z*b z).
Proof.
  destruct h as (p & u & v), i as (q & r & s). split;[nra|]. split.
  - intros z hz. destruct (u z hz) as (x & y & d),(r z hz) as (X & Y & D).
    split;[rewrite Rabs_mult;eapply Rle_trans with (K*L);[|nra];
      apply Rmult_le_compat;try apply Rabs_pos;assumption|].
    split;[rewrite Rabs_mult;eapply Rle_trans with (K*L);[|nra];
      apply Rmult_le_compat;try apply Rabs_pos;assumption|].
    replace (f z*a z-g z*b z) with ((f z-g z)*a z+g z*(a z-b z)) by ring.
    eapply Rle_trans;[apply Rabs_triang|]. rewrite !Rabs_mult.
    replace (2*K*L*e) with (K*e*L+K*(L*e)) by ring.
    apply Rplus_le_compat;apply Rmult_le_compat;try apply Rabs_pos;assumption.
  - intros z w d hz hw near.
    replace (g z*b z-g w*b w) with ((g z-g w)*b z+g w*(b z-b w)) by ring.
    eapply Rle_trans;[apply Rabs_triang|]. rewrite !Rabs_mult.
    replace (2*K*L*d) with (K*d*L+K*(L*d)) by ring.
    destruct (u w hw) as (_ & y & _),(r z hz) as (_ & Y & _).
    specialize (v z w d hz hw near). specialize (s z w d hz hw near).
    apply Rplus_le_compat;apply Rmult_le_compat;try apply Rabs_pos;assumption.
Qed.

Lemma scalar_widen M K L e f g (h:scalar_pair M K e f g) (le:K<=L) (pe:0<e) :
    scalar_pair M L e f g.
Proof.
  destruct h as (p & u & v). split;[lra|]. split.
  - intros z hz. specialize (u z hz). repeat split;nra.
  - intros z w d hz hw near. specialize (v z w d hz hw near).
    specialize (near JX). pose proof (Rabs_pos (z JX-w JX));nra.
Qed.
