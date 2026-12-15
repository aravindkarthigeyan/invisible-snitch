(** Uniform C^j estimates for the landing chart near a=1, r=0.
    The input curves may have no uniform estimates outside [0,1]. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Import Main Initial Flatten GlobalInverse Model JetBounds.
Local Open Scope R_scope.

Definition LandingRate j (f:R->R->R) :=
  exists K:R, 0<K /\ forall t, 0<t<=1 -> forall a r:R->R,
    Small j t (fun x=>a x-1) -> Small j t r ->
    Small j (K*t) (fun x=>f (a x) (r x)-f 1 0).

Lemma lr_bounded j f (h:LandingRate j f) :
  exists K:R, 0<K /\ forall t, 0<t<=1 -> forall a r:R->R,
    Small j t (fun x=>a x-1) -> Small j t r ->
    Small j K (fun x=>f (a x) (r x)).
Proof.
  destruct h as [L [hl bound]].
  exists (L+Rabs (f 1 0)). split; [pose proof (Rabs_pos (f 1 0));lra|].
  intros t ht a r ha hr.
  specialize (bound t ht a r ha hr).
  pose proof (small_constant j _ _ (Rle_refl (Rabs (f 1 0)))) as c.
  pose proof (sm_sum _ _ _ _ _ (small_increase j _ L _ bound ltac:(nra)) c) as b.
  replace (fun x:R=>f (a x) (r x)) with (fun x=>f (a x) (r x)-f 1 0+f 1 0)
    by (apply functional_extensionality; intro x; ring).
  exact b.
Qed.

Lemma lr_a j : LandingRate j (fun a _=>a).
Proof.
  exists 1. split; [lra|]. intros t ht a r ha hr. now rewrite Rmult_1_l.
Qed.

Lemma lr_const j c : LandingRate j (fun _ _=>c).
Proof.
  exists 1. split; [lra|]. intros t ht a r ha hr. apply small_constant.
  rewrite Rminus_diag,Rabs_R0. lra.
Qed.

Lemma lr_add j f g (hf:LandingRate j f) (hg:LandingRate j g) :
  LandingRate j (fun a r=>f a r+g a r).
Proof.
  destruct hf as [K [hk bf]]. destruct hg as [L [hl bg]].
  exists (K+L). split; [lra|]. intros t ht a r ha hr.
  rewrite Rmult_plus_distr_r.
  replace (fun x:R=>f (a x) (r x)+g (a x) (r x)-(f 1 0+g 1 0))
    with (fun x=>f (a x) (r x)-f 1 0+(g (a x) (r x)-g 1 0))
    by (apply functional_extensionality; intro x; ring).
  exact (sm_sum _ _ _ _ _ (bf t ht a r ha hr) (bg t ht a r ha hr)).
Qed.

Lemma lr_scale j c f (hf:LandingRate j f) :
  LandingRate j (fun a r=>c*f a r).
Proof.
  destruct hf as [K [hk bf]]. pose proof (Rabs_pos c).
  exists (Rabs c*K+1). split; [nra|]. intros t ht a r ha hr.
  replace (fun x:R=>c*f (a x) (r x)-c*f 1 0)
    with (fun x=>c*(f (a x) (r x)-f 1 0))
    by (apply functional_extensionality; intro x; ring).
  eapply small_increase; [exact (sm_scale _ _ c _ (bf t ht a r ha hr))|]. nra.
Qed.

Lemma lr_sub j f g (hf:LandingRate j f) (hg:LandingRate j g) :
  LandingRate j (fun a r=>f a r-g a r).
Proof.
  replace (fun a r=>f a r-g a r) with (fun a r=>f a r+ -1*g a r)
    by (apply functional_extensionality;intro a;apply functional_extensionality;intro r;ring).
  apply lr_add; [exact hf|now apply lr_scale].
Qed.

Lemma lr_mul j f g (hf:LandingRate j f) (hg:LandingRate j g) :
    LandingRate j (fun a r=>f a r*g a r).
Proof.
  destruct (lr_bounded _ _ hg) as [B [hb bound]].
  destruct hf as [K [hk bf]]. destruct hg as [L [hl bg]].
  pose proof (pow_lt 2 j ltac:(lra)) as hp. pose proof (Rabs_pos (f 1 0)) as hc.
  exists (2^j*K*B + Rabs(f 1 0)*L). split.
  - apply Rplus_lt_le_0_compat; [repeat apply Rmult_lt_0_compat; assumption|now apply Rmult_le_pos;lra].
  - intros t ht a r ha hr.
    pose proof (sm_prod _ _ _ _ _ (bf t ht a r ha hr) (bound t ht a r ha hr)) as f1.
    pose proof (sm_scale _ _ (f 1 0) _ (bg t ht a r ha hr)) as g1.
    replace (fun x:R=>f (a x) (r x)*g (a x) (r x)-f 1 0*g 1 0)
      with (fun x=>(f (a x) (r x)-f 1 0)*g (a x) (r x)+f 1 0*(g (a x) (r x)-g 1 0))
      by (apply functional_extensionality; intro x; ring).
    eapply small_increase; [exact (sm_sum _ _ _ _ _ f1 g1)|]. right. ring.
Qed.

Lemma lr_pow j f n (hf:LandingRate j f) :
    LandingRate j (fun a r=>(f a r)^n).
Proof.
  induction n; [exact (lr_const j 1)|exact (lr_mul _ _ _ hf IHn)].
Qed.

Lemma lr_recip j f c (hf:LandingRate j f) (hc:0<c)
    (pos:forall a r,0<f a r) (low:forall a r, Rabs r<=1 -> c<=f a r) :
    LandingRate j (fun a r=> / f a r).
Proof.
  destruct (lr_bounded _ _ hf) as [B [hb bound]].
  destruct (sm_recip j B c hb hc) as [D [hd inv]].
  destruct hf as [K [hk bf]].
  pose proof (pow_lt 2 j ltac:(lra)) as hp. pose proof (Rabs_pos (- / f 1 0)) as H.
  exists (1+Rabs(- / f 1 0)*(2^j*K*D)). split.
  - apply Rplus_lt_le_0_compat; [lra|repeat apply Rmult_le_pos; lra].
  - intros t ht a r ha hr.
    specialize (inv _ (bound t ht a r ha hr)).
    assert (ok:forall x,0<=x<=1 -> c<=f (a x) (r x)).
    { intros x hx. apply low. pose proof (proj2 (sm_head _ _ _ hr _ hx)). lra. }
    pose proof (sm_prod _ _ _ _ _ (bf t ht a r ha hr) (inv ok)) as prod.
    pose proof (sm_scale _ _ (- / f 1 0) _ prod) as alpha.
    replace (fun x:R=> / f (a x) (r x) - / f 1 0)
      with (fun x=>(- / f 1 0)*((f (a x) (r x)-f 1 0)* / f (a x) (r x))).
    + apply (small_increase _ _ _ _ alpha). nra.
    + apply functional_extensionality. intro x.
      pose proof (pos (a x) (r x)). pose proof (pos 1 0). field. lra.
Qed.

Lemma lr_invFinv p j (hp:(2<=p)%nat)
    (hf:LandingRate j (fun _ r=>Finv p r)) :
    LandingRate j (fun _ r=> / Finv p r).
Proof.
  refine (lr_recip _ _ (Finv p 1) hf (Finv_pos p hp 1) (fun _ r=>Finv_pos p hp r) _).
  intros _ r hr. pose proof (Rle_abs r).
  destruct (Req_dec r 1) as [->|hn]; [right; reflexivity|].
  left. apply Finv_decr; [exact hp|lra].
Qed.

(** Once the inverse has order j bounds, its derivative has order j
    bounds as well. The global inequality DF <= -1/2 protects this
    reciprocal even as the contact coordinate passes its sole root. *)
Lemma lr_Finv_D p j (hp:(2<=p)%nat)
    (hf:LandingRate j (fun _ r=>Finv p r)) :
    LandingRate j (fun _ r=>1/DF p (Finv p r)).
Proof.
  pose proof (lr_invFinv p j hp hf) as hi.
  pose proof (lr_add _ _ _ (lr_mul _ _ _ hi hi) (lr_pow _ _ (2*p-2)%nat hf)) as hb.
  pose proof (lr_scale _ ((2*INR p-1)/(2*INR p)) _ hb) as hn.
  assert (hd:LandingRate j (fun _ r=> -DF p (Finv p r))).
  { replace (fun _ r:R=> -DF p (Finv p r)) with
      (fun _ r:R=>(2*INR p-1)/(2*INR p) *
         (/ Finv p r * / Finv p r + Finv p r^(2*p-2))).
    - exact hn.
    - apply functional_extensionality. intro a. apply functional_extensionality. intro r.
      unfold DF. pose proof (F_p_lower p hp). pose proof (Finv_pos p hp r).
      field. lra. }
  assert (low:forall r,1/2<= -DF p (Finv p r)).
  { intro r. pose proof (DF_global_bound p hp _ (Finv_pos p hp r)). lra. }
  pose proof (lr_recip _ _ (1/2) hd ltac:(lra)
    ltac:(intros a r; specialize (low r);lra) (fun a r _=>low r)) as h.
  replace (fun _ r:R=>1/DF p (Finv p r)) with
    (fun _ r:R=> -1*(/ -DF p (Finv p r))).
  - exact (lr_scale _ (-1) _ h).
  - apply functional_extensionality. intro a. apply functional_extensionality. intro r.
    specialize (low r). field. lra.
Qed.

Lemma lr_Finv_head p j (hp:(2<=p)%nat) t r (hr:Small j t r) x (hx:0<=x<=1) :
    continuity_pt (fun y=>Finv p (r y)-Finv p 0) x /\
    Rabs (Finv p (r x)-Finv p 0)<=2*t.
Proof.
  destruct (sm_head _ _ _ hr x hx) as [c b]. split.
  - exact (continuity_pt_minus (comp (Finv p) r) (fct_cte (Finv p 0)) x
      (continuity_pt_comp _ _ _ c (Finv_cont p hp _))
      (cont_d _ _ _ (derivable_pt_lim_const _ _))).
  - pose proof (Finv_lip p hp 0 (r x)) as h. rewrite Rminus_0_r in h. lra.
Qed.

Theorem lr_Finv p j (hp:(2<=p)%nat) :
    LandingRate j (fun _ r=>Finv p r).
Proof.
  induction j as [|j ih].
  - exists 2. split; [lra|]. intros t ht a r ha hr.
    split; [exact (lr_Finv_head _ _ hp t r hr)|exact I].
  - destruct (lr_bounded _ _ (lr_Finv_D _ _ hp ih)) as [B [hb bound]].
    pose proof (pow_lt 2 j ltac:(lra)).
    exists (2+2^j*B). split; [nra|].
    intros t ht a r ha hr. split.
    + intros x hx. destruct (lr_Finv_head _ _ hp t r hr x hx) as [c b].
      split; [exact c|]. assert (0<2^j*B) by nra. nra.
    + specialize (bound t ht a r (sm_drop _ _ _ ha) (sm_drop _ _ _ hr)).
      destruct (proj2 hr) as [dr [der est]].
      exists (fun x=>(1/DF p (Finv p (r x)))*dr x). split.
      * intros x hx. pose proof (derivable_pt_lim_comp _ _ _ _ _
          (der x hx) (Finv_deriv p hp _)) as d.
        pose proof (derivable_pt_lim_minus _ _ _ _ _ d
          (derivable_pt_lim_const (Finv p 0) x)) as e.
        rewrite Rminus_0_r in e. exact e.
      * eapply small_increase; [exact (sm_prod _ _ _ _ _ bound est)|]. nra.
Qed.
