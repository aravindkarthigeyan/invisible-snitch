(** Polynomial approximation with simultaneous control of *every*
    derivative through any fixed finite order. Apply Bernstein to the
    highest derivative, then take polynomial primitives matching at 0.
    Uniform errors descend by the mean-value theorem. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export Bernstein.
From Snitch Require Import HamDecomp.
Local Open Scope R_scope.

Lemma primitive_monomial (c:R) j :
  exists g,Poly (fun _ x _=>g x) /\
    forall x,derivable_pt_lim g x (c*x^j).
Proof.
  exists (fun x=>c/INR (S j)*x^(S j)). split.
  - apply pmul;[apply pk|apply ppow,px].
  - intro x. pose proof (derivable_pt_lim_scal _ (c/INR (S j)) _ _
         (derivable_pt_lim_pow x (S j))) as d.
    cbn [Nat.pred] in d.
    replace (c*x^j) with (c/INR (S j)*(INR (S j)*x^j))
      by (field;apply not_0_INR;lia). exact d.
Qed.

Lemma primitive_ridges L :
  exists g,Poly (fun _ x _=>g x) /\
    forall x,derivable_pt_lim g x (ham_sum L x 0).
Proof.
  induction L as [|[[c h] j] L [g [p d]]].
  - exists (fun _=>0). split;[apply pk|]. intro x;apply derivable_pt_lim_const.
  - destruct (primitive_monomial c (S j)) as (u & pu & du).
    exists (fun x=>u x+g x). split; [apply padd;assumption|]. intro x.
    cbn [ham_sum]. unfold ham. rewrite Rmult_0_r,Rplus_0_r.
    exact (derivable_pt_lim_plus _ _ _ _ _ (du x) (d x)).
Qed.

Lemma poly_primitive (f:R->R) (p:Poly (fun _ x _=>f x)) c :
    exists g,Poly (fun _ x _=>g x) /\ g 0=c /\ diff g=f.
Proof.
  destruct (polynomial_hamiltonian _ p 0) as (a & L & eq).
  destruct (primitive_ridges L) as (u & pu & du).
  exists (fun x=>a*x+u x+(c-u 0)). split.
  - apply padd;[apply padd;[apply pmul;[apply pk|apply px]|exact pu]|apply pk].
  - split;[ring|]. apply functional_extensionality. intro x. apply diff_eq.
    pose proof (derivable_pt_lim_scal id a x 1 (derivable_pt_lim_id x)) as da.
    rewrite Rmult_1_r in da.
    pose proof (derivable_pt_lim_plus _ _ _ _ _
      (derivable_pt_lim_plus _ _ _ _ _ da (du x)) (derivable_pt_lim_const (c-u 0) x)) as d.
    rewrite Rplus_0_r in d. specialize (eq x 0). cbn beta in eq. rewrite eq. exact d.
Qed.

Lemma derivative_error M d f g (pd:0<=d) (same:f 0=g 0)
    (df:forall x,Rabs x<=M -> derivable_pt_lim f x (diff f x))
    (dg:forall x,Rabs x<=M -> derivable_pt_lim g x (diff g x))
    (close:forall x,Rabs x<=M -> Rabs (diff f x-diff g x)<=d)
    x (hx:Rabs x<=M) :
    Rabs (f x-g x)<=d*M.
Proof.
  assert (vel:forall t,Rabs t<=M -> derivable_pt_lim (fun z=>f z-g z) t (diff f t-diff g t))
    by (intros t ht;exact (derivable_pt_lim_minus _ _ _ _ _ (df t ht) (dg t ht))).
  pose proof (Rle_abs x). pose proof (Rle_abs (-x)). rewrite Rabs_Ropp in H0.
  destruct (Rtotal_order x 0) as [lt|[->|gt]].
  - destruct (MVT_cor2 _ (fun t=>diff f t-diff g t) _ _ lt
      (fun t ht=>vel t ltac:(apply Rabs_le;lra))) as (t & eq & ht).
    specialize (close t ltac:(apply Rabs_le;lra)).
    replace (f x-g x) with ((diff f t-diff g t)*x) by nra.
    rewrite Rabs_mult. apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|assumption|assumption].
  - rewrite same,Rminus_diag,Rabs_R0. pose proof (Rabs_pos 0);nra.
  - destruct (MVT_cor2 _ (fun t=>diff f t-diff g t) _ _ gt
      (fun t ht=>vel t ltac:(apply Rabs_le;lra))) as (t & eq & ht).
    specialize (close t ltac:(apply Rabs_le;lra)).
    replace (f x-g x) with ((diff f t-diff g t)*x) by nra.
    rewrite Rabs_mult. apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|assumption|assumption].
Qed.

Lemma dclose_relax n M e r f g (b:DClose n M e f g) (le:e<=r) : DClose n M r f g.
Proof.
  revert f g b. induction n;intros f g b;split.
  - intros x hx. pose proof (proj1 b x hx);lra.
  - exact I.
  - intros x hx. pose proof (proj1 b x hx);lra.
  - apply IHn, b.
Qed.

Lemma dbox_perturb n M B e f g (d:DBox n M B f)
    (p:Poly (fun _ x _=>g x)) (b:DClose n M e f g) : DBox n M (B+e) g.
Proof.
  revert f g d p b.
  induction n;intros f g d p b;split.
  - intros x hx. split;[apply derivable_continuous_pt;exists (diff g x);now apply poly_univariate_D|].
    pose proof (proj2 (proj1 d _ hx)). pose proof (proj1 b _ hx).
    replace (g x) with (f x+ -(f x-g x)) by ring.
    eapply Rle_trans;[apply Rabs_triang|]. rewrite Rabs_Ropp;lra.
  - exact I.
  - intros x hx. split;[apply derivable_continuous_pt;exists (diff g x);now apply poly_univariate_D|].
    pose proof (proj2 (proj1 d _ hx)). pose proof (proj1 b _ hx).
    replace (g x) with (f x+ -(f x-g x)) by ring.
    eapply Rle_trans;[apply Rabs_triang|]. rewrite Rabs_Ropp;lra.
  - split;[intros;now apply poly_univariate_D|].
    exact (IHn _ _ (proj2 (proj2 d)) (poly_dx g p) (proj2 b)).
Qed.

Theorem dbox_approx n M B f (pm:0<M) (h:DBox n M B f) e (pe:0<e) :
    exists g,Poly (fun _ x _=>g x) /\ DBox n M (B+e) g /\ DClose n M e f g.
Proof.
  revert f h e pe. induction n;intros f h e pe.
  - destruct (bernstein_approximation M B f pm (proj1 h) e pe) as (g & p & b).
    assert (z:DClose O M e f g) by (split;[exact b|exact I]).
    exists g. exact (conj p (conj (dbox_perturb _ _ _ _ _ _ h p z) z)).
  - set (r:=e/(1+M)). assert (pr:0<r) by (apply Rdiv_lt_0_compat;lra).
    assert (eq:r*(1+M)=e) by (unfold r;field;lra).
    destruct (IHn _ (proj2 (proj2 h)) r pr) as (u & pu & _ & close).
    destruct (poly_primitive u pu (f 0)) as (g & p & center & d).
    rewrite <-d in close.
    assert (b:DClose (S n) M e f g).
    { split.
      - intros x hx. eapply Rle_trans.
        + exact (derivative_error M r f g (Rlt_le _ _ pr) (eq_sym center)
            (proj1 (proj2 h)) (fun y _=>poly_univariate_D g p y)
            (dclose_head _ _ _ _ _ close) x hx).
        + lra.
      - exact (dclose_relax n M r e _ _ close ltac:(nra)). }
    exists g. exact (conj p (conj (dbox_perturb _ _ _ _ _ _ h p b) b)).
Qed.
