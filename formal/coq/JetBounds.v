(** Uniform estimates on a derivative tower on the unit interval.
    Constants in composition depend only on the inner map's bound and
    the derivative order. This preserves a small outer factor. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export Main Initial Flatten.
Local Open Scope R_scope.

Lemma sm_nonneg j a f (hf:Small j a f) : 0<=a.
Proof.
  pose proof (proj2 (sm_head _ _ _ hf 0 ltac:(lra))).
  pose proof (Rabs_pos (f 0)). lra.
Qed.

Lemma sm_id j : Small j 1 id.
Proof.
  apply sm_intro.
  - intros x hx. split; [apply derivable_continuous_pt,derivable_pt_id|].
    unfold id. rewrite Rabs_right by lra. lra.
  - intros k hk. exists (fun _=>1). split.
    + intros x hx. exact (derivable_pt_lim_id x).
    + apply small_constant. rewrite Rabs_R1. lra.
Qed.

Lemma sm_diff j a b f g (hf:Small j a f) (hg:Small j b g) :
    Small j (a+b) (fun x=>f x-g x).
Proof.
  pose proof (sm_sum j _ _ _ _ hf (sm_scale j b (-1) g hg)) as h.
  assert (n:Rabs (-1)=1) by (rewrite Rabs_left; lra). rewrite n,Rmult_1_l in h.
  replace (fun x=>f x-g x) with (fun x=>f x+ -1*g x); [exact h|].
  apply functional_extensionality. intro x. ring.
Qed.

Lemma sm_prod_head j a b f g (hf:Small j a f) (hg:Small j b g) x
    (hx:0<=x<=1) : continuity_pt (fun z=>f z*g z) x /\ Rabs (f x*g x)<=2^j*a*b.
Proof.
  destruct (sm_head _ _ _ hf x hx) as [cf bf].
  destruct (sm_head _ _ _ hg x hx) as [cg bg].
  split; [exact (continuity_pt_mult _ _ _ cf cg)|].
  rewrite Rabs_mult. apply Rmult_le_compat; [apply Rabs_pos|apply Rabs_pos| |exact bg].
  pose proof (pow_incr 1 2 j ltac:(lra)) as h. rewrite pow1 in h.
  pose proof (Rabs_pos (f x)). nra.
Qed.

Lemma sm_prod j a b f g (hf:Small j a f) (hg:Small j b g) :
    Small j (2^j*a*b) (fun x=>f x*g x).
Proof.
  revert f g hf hg. induction j; intros f g hf hg; split.
  1,3: exact (sm_prod_head _ _ _ _ _ hf hg).
  - exact I.
  - destruct (proj2 hf) as [df [hd dfb]].
    destruct (proj2 hg) as [dg [gd dgb]].
    exists (fun x=>df x*g x + f x*dg x). split.
    + intros x hx. exact (derivable_pt_lim_mult _ _ _ _ _ (hd x hx) (gd x hx)).
    + replace (2^S j*a*b) with (2^j*a*b+2^j*a*b) by (simpl pow;ring).
      exact (sm_sum j _ _ _ _ (IHj _ _ dfb (sm_drop _ _ _ hg))
        (IHj _ _ (sm_drop _ _ _ hf) dgb)).
Qed.

Lemma sm_recip_head j B c K (hc:0<c) (hk:/c<=K) f (hf:Small j B f)
   (low:forall x,0<=x<=1 -> c<=f x) x (hx:0<=x<=1) :
   continuity_pt (fun y=> / f y) x /\ Rabs (/ f x)<=K.
Proof.
  specialize (low x hx). split.
  - apply (continuity_pt_inv f x); [exact (proj1 (sm_head _ _ _ hf x hx))|lra].
  - rewrite Rabs_inv,Rabs_right by lra.
    exact (Rle_trans _ _ _ (Rinv_le_contravar _ _ hc low) hk).
Qed.

Lemma sm_recip_deriv (f:R->R) x d (df:derivable_pt_lim f x d) (nz:f x<>0) :
    derivable_pt_lim (fun y=> / f y) x (-1*(d*(/ f x * / f x))).
Proof.
  pose proof (derivable_pt_lim_div _ _ _ _ _ (derivable_pt_lim_const 1 x) df nz) as h.
  unfold fct_cte, div_fct, Rsqr in h.
  replace ((0*f x-d*1)/(f x*f x)) with (-1*(d*(/ f x * / f x))) in h
     by (field; lra).
  refine (derivable_pt_lim_ext _ _ _ _ _ h). intro y. unfold Rdiv. ring.
Qed.

Theorem sm_recip j B c (hb:0<B) (hc:0<c) :
    exists K:R,0<K /\ forall f,Small j B f ->
      (forall x,0<=x<=1 -> c<=f x) -> Small j K (fun x=> / f x).
Proof.
  pose proof (Rinv_0_lt_compat c hc) as cp.
  induction j.
  - exists (/c). split; [exact cp|]. intros f hf low. split; [|exact I].
    exact (sm_recip_head _ _ _ _ hc (Rle_refl _) f hf low).
  - destruct IHj as [K [hk rec]].
    set (D:=2^j*B*(2^j*K*K)).
    exists (Rmax (/c) D). split; [exact (Rlt_le_trans _ _ _ cp (Rmax_l _ _))|].
    intros f hf low. split; [exact (sm_recip_head _ _ _ _ hc (Rmax_l _ _) f hf low)|].
    destruct (proj2 hf) as [df [hd hb']].
    exists (fun x=> -1*(df x*(/ f x * / f x))). split.
    + intros x hx. apply sm_recip_deriv; [exact (hd x hx)|specialize (low x hx);lra].
    + pose proof (rec f (sm_drop _ _ _ hf) low) as hr.
      pose proof (sm_scale j D (-1) _ (sm_prod j _ _ _ _ hb' (sm_prod j _ _ _ _ hr hr))) as h.
      assert (n:Rabs (-1)=1) by (rewrite Rabs_left;lra).
      rewrite n,Rmult_1_l in h. exact (small_increase _ _ _ _ h (Rmax_r _ _)).
Qed.

Lemma sm_comp_head j B K a f g (hk:1<=K) (hf:Small j a f) (hg:Small j B g)
    (map:forall x,0<=x<=1 -> 0<=g x<=1) x (hx:0<=x<=1) :
    continuity_pt (fun y=>f (g y)) x /\ Rabs (f (g x))<=K*a.
Proof.
  destruct (sm_head _ _ _ hf _ (map x hx)) as [cf bf].
  split; [exact (continuity_pt_comp _ _ _ (proj1 (sm_head _ _ _ hg _ hx)) cf)|].
  pose proof (Rabs_pos (f (g x))). nra.
Qed.

Theorem sm_comp j B (hb:0<B) :
    exists K:R,0<K /\ forall a f g, Small j a f -> Small j B g ->
      (forall x,0<=x<=1 -> 0<=g x<=1) -> Small j (K*a) (fun x=>f (g x)).
Proof.
  induction j.
  - exists 1. split; [lra|]. intros a f g hf hg map. split; [|exact I].
    exact (sm_comp_head _ _ _ _ _ _ (Rle_refl 1) hf hg map).
  - destruct IHj as [K [hk rec]].
    set (D:=2^j*K*B).
    exists (Rmax 1 D). split; [exact (Rlt_le_trans _ _ _ Rlt_0_1 (Rmax_l _ _))|].
    intros a f g hf hg map. split; [exact (sm_comp_head _ _ _ _ _ _ (Rmax_l _ _) hf hg map)|].
    destruct (proj2 hf) as [df [hd fb]].
    destruct (proj2 hg) as [dg [gd gb]].
    exists (fun x=>df (g x)*dg x). split.
    + intros x hx. exact (derivable_pt_lim_comp _ _ _ _ _ (gd x hx) (hd _ (map _ hx))).
    + pose proof (rec a df g fb (sm_drop _ _ _ hg) map) as c.
      apply (small_increase _ _ _ _ (sm_prod j _ _ _ _ c gb)).
      replace (2^j*(K*a)*B) with (D*a) by (unfold D; ring).
      apply Rmult_le_compat_r; [exact (sm_nonneg _ _ _ hf)|apply Rmax_r].
Qed.
