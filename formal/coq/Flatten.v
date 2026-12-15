(** The waiting estimate of curves.tex, lines 445-456. Assume that
    the surviving set is contained in a polar graph with positive
    radius on a normalized unit interval, after any gaps have been
    filled. An explicit finite wait makes the normalized radial error
    small through any prescribed finite derivative order. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Import Model Glue Prefix Similarity Waiting Main Initial.
Local Open Scope R_scope.

Definition polarPoint (a r:R) : Point := (r*cos a,r*sin a).

Definition polarFamily (angle radius:R->R) : Family :=
  fun z=>exists x, 0<=x<=1 /\ z=polarPoint (angle x) (radius x).

Definition waitedRadius (f:R->R) (w x:R) := (f x+w)/(f 0+w).

Lemma polar_range a r (hr:0<=r) :
  length (fst (polarPoint a r)) (snd (polarPoint a r))=r.
Proof.
  unfold polarPoint,length,length2. cbn [fst snd].
  replace (r*cos a*(r*cos a)+r*sin a*(r*sin a)) with (r^2).
  - now apply sqrt_pow2.
  - pose proof (sin2_cos2 a) as h. unfold Rsqr in h.
    replace (r*cos a*(r*cos a)+r*sin a*(r*sin a))
      with (r^2*(sin a*sin a + cos a*cos a)) by ring. rewrite h. ring.
Qed.

Lemma polar_translate a r w (hr:0<r) :
    radial w (polarPoint a r)=polarPoint a (r+w).
Proof.
  unfold radial. rewrite polar_range by lra.
  unfold polarPoint. cbn [fst snd]. f_equal; field; lra.
Qed.

(** No assumption about smoothness or injectivity of the angle
    function is needed to realize this physical stage. *)
Theorem polar_wait v w angle f (C:Family) (hv:0<v) (hw:0<=w)
    (hf:forall x,0<=x<=1 -> 0<f x)
    (hc:forall z,C z -> polarFamily angle f z) :
    Stage v C (Image (f 0+w) 1 0 (polarFamily angle (waitedRadius f w)))
          (fun _=>origin) (w/v).
Proof.
  refine (stage_mono _ _ _ _ _ _ _ (wait_increment v w C hv hw)
        (fun x h=>h) _).
  intros z [P [hp [_ ->]]]. destruct (hc _ hp) as [x [hx ->]].
  pose proof (hf 0 ltac:(lra)) as h0. specialize (hf x hx).
  rewrite polar_translate by exact hf.
  exists (polarPoint (angle x) (waitedRadius f w x)). split.
  - exists x. split; [exact hx|reflexivity].
  - unfold polarPoint, similarity, waitedRadius. cbn [fst snd]. f_equal; field; lra.
Qed.

Lemma small_increase j a b f (h:Small j a f) (hab:a<=b) : Small j b f.
Proof.
  revert f h. induction j; intros f h; split.
  1,3: intros x hx; destruct (sm_head _ _ _ h x hx); split; [assumption|lra].
  - exact I.
  - destruct (proj2 h) as [g [dg hg]]. exists g. split; [exact dg|now apply IHj].
Qed.

Lemma small_constant j a c (ha:Rabs c<=a) : Small j a (fun _=>c).
Proof.
  revert c ha. induction j; intros c ha; split.
  1,3: intros x hx; split; [apply continuity_pt_const; intros u v; reflexivity|assumption].
  - exact I.
  - exists (fun _=>0). split.
    + intros x hx. exact (derivable_pt_lim_const c x).
    + apply IHj. rewrite Rabs_R0. pose proof (Rabs_pos c). lra.
Qed.

Lemma waited_radius_estimate j B e f w
    (he:0<e) (hw:0<=w) (hb:2*B<=e*w)
    (hp:0<f 0) (hf:Small j B f) :
    Small j e (fun x=>waitedRadius f w x-1).
Proof.
  pose proof (proj2 (sm_head _ _ _ hf 0 ltac:(lra))) as h0.
  assert (cc:Small j B (fun _=> -f 0)) by
    (apply small_constant; now rewrite Rabs_Ropp).
  pose proof (sm_sum j _ _ _ _ hf cc) as hs.
  pose proof (sm_scale j _ (/(f 0+w)) _ hs) as h.
  replace (fun x=>waitedRadius f w x-1)
     with (fun x=> /(f 0+w)*(f x+ -f 0)).
  - apply (small_increase _ _ _ _ h). rewrite Rabs_right by (left;apply Rinv_0_lt_compat;lra).
    apply Rmult_le_reg_r with (f 0+w); [lra|].
    replace (/(f 0+w)*(B+B)*(f 0+w)) with (2*B) by (field;lra). nra.
  - apply functional_extensionality. intro x. unfold waitedRadius. field;lra.
Qed.

(** A common range increment w=2B/e suffices. The target moves at
    speed v, so the time cost is w/v. The number B may be arbitrarily
    large and need not be uniform over different preparations. *)
Theorem flatten_by_wait j B e v angle f (C:Family)
    (he:0<e) (hv:0<v) (hf:Small j B f)
    (hp:forall x,0<=x<=1 -> 0<f x)
    (hc:forall z,C z -> polarFamily angle f z) :
    let w:=2*B/e in let r:=waitedRadius f w in
    0<w /\ 0<f 0+w /\ r 0=1 /\
    (forall x,0<=x<=1 -> 0<r x) /\ Small j e (fun x=>r x-1) /\
    Stage v C (Image (f 0+w) 1 0 (polarFamily angle r)) (fun _=>origin) (w/v).
Proof.
  cbv zeta. pose proof (hp 0 ltac:(lra)) as h0.
  pose proof (proj2 (sm_head _ _ _ hf 0 ltac:(lra))) as b0.
  pose proof (Rle_abs (f 0)).
  assert (hw:0<2*B/e) by (apply Rdiv_lt_0_compat; lra).
  split; [exact hw|]. split; [lra|]. split; [unfold waitedRadius;apply Rdiv_diag;lra|].
  split.
  - intros x hx. specialize (hp x hx). apply Rdiv_lt_0_compat; lra.
  - split.
    + refine (waited_radius_estimate j B _ _ _ he (Rlt_le _ _ hw) _ h0 hf).
      right. field; lra.
    + exact (polar_wait v _ angle f C hv (Rlt_le _ _ hw) hp hc).
Qed.

(** Specialize to the normalized bearing coordinate x=s/ell. *)
Corollary flatten_bearing j B ell v f (C:Family)
    (hl:0<ell) (hv:0<v) (hf:Small j B f)
    (hp:forall x,0<=x<=1 -> 0<f x)
    (hc:forall z,C z -> polarFamily (fun x=>ell*x) f z) :
    exists t s r, 0<t /\ 0<s /\ r 0=1 /\
    (forall x,0<=x<=1 -> 0<r x) /\ Small j (ell^2) (fun x=>r x-1) /\
    Stage v C (Image s 1 0 (polarFamily (fun x=>ell*x) r)) (fun _=>origin) t.
Proof.
  destruct (flatten_by_wait j B (ell^2) v _ f C ltac:(nra) hv hf hp hc)
       as [hw [hs [hr [hpr [hb hsweep]]]]].
  exists (2*B/ell^2/v),(f 0+2*B/ell^2),(waitedRadius f (2*B/ell^2)).
  split; [now apply Rdiv_lt_0_compat|]. exact (conj hs (conj hr (conj hpr (conj hb hsweep)))).
Qed.
