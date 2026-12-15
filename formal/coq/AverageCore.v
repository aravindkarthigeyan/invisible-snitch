(** Properties of averages and compact-interval parameter estimates. *)
From Coq Require Import Reals Psatz Field Classical_Prop FunctionalExtensionality.
From Snitch Require Export PowerMean Joint.
Local Open Scope R_scope.

Lemma trace_cont f (hf: JC f) x a : continuity (traceF f x a).
Proof.
  intro t. apply (jc_path f (fun s=>a+s*(x-a)) (fun _=>a) t hf).
  - exact (pm_plus_c _ _ (pm_const_c a)
           (pm_mult_c _ _ pm_id_c (pm_const_c (x-a))) t).
  - exact (pm_const_c a t).
Qed.

Lemma avg_add j f g (hf:JC f) (hg:JC g) x a :
  avg j (fun y b=>f y b+g y b) x a = avg j f x a + avg j g x a.
Proof. exact (pm_add j _ _ (trace_cont _ hf x a) (trace_cont _ hg x a)). Qed.

Lemma avg_sub j f g (hf:JC f) (hg:JC g) x a :
  avg j (fun y b=>f y b-g y b) x a = avg j f x a - avg j g x a.
Proof. exact (pm_sub j _ _ (trace_cont _ hf x a) (trace_cont _ hg x a)). Qed.

Lemma avg_scale j c f (hf:JC f) x a :
  avg j (fun y b=>c*f y b) x a = c*avg j f x a.
Proof. exact (pm_scale j _ c (trace_cont _ hf x a)). Qed.

Lemma avg_diag j f (hf:JC f) a : avg j f a a = f a a.
Proof.
  transitivity (powerMean j (fun _=>f a a)); [|apply pm_const].
  apply pm_ext. intro t. unfold traceF. replace (a+t*(a-a)) with a by ring.
  reflexivity.
Qed.

Lemma avg_bound j m f (hf:JC f) (b:Sup m f) : Sup m (avg j f).
Proof.
  intros x a ha. apply (pm_bound _ _ _ (trace_cont _ hf x a)).
  intros t _. apply b, ha.
Qed.

Lemma avg_near j e f g (hf:JC f) (hg:JC g) (hc:Close e f g) :
    Close e (avg j f) (avg j g).
Proof.
  intros x a ha. apply (pm_near _ _ _ _ (trace_cont _ hf x a) (trace_cont _ hg x a)).
  intros t _. apply hc, ha.
Qed.

Lemma avg_lip j m f (hf:JC f) (hm:0<=m) (h:Lip m f) : Lip m (avg j f).
Proof.
  intros x y a ha.
  apply (pm_near _ _ _ _ (trace_cont _ hf x a) (trace_cont _ hf y a)).
  intros t ht. unfold traceF.
  eapply Rle_trans; [apply h; exact ha|]. apply Rmult_le_compat_l; [assumption|].
  replace (a+t*(x-a)-(a+t*(y-a))) with (t*(x-y)) by ring.
  rewrite Rabs_mult, Rabs_right by lra. pose proof (Rabs_pos (x-y)). nra.
Qed.

Lemma avg_ftc f (hf:GX f) x a : (x-a)*avg 0 (Dx f) x a=f x a-f a a.
Proof.
  destruct hf as [hf [df cf]].
  assert (L : forall t, derivable_pt_lim (fun r=>a+r*(x-a)) t (x-a)).
  { intro t. pose proof (derivable_pt_lim_plus _ _ _ _ _
       (derivable_pt_lim_const a t)
       (derivable_pt_lim_mult _ _ _ _ _ (derivable_pt_lim_id t)
             (derivable_pt_lim_const (x-a) t))) as D.
    unfold id, fct_cte in D. replace (0+(1*(x-a)+t*0)) with (x-a) in D by ring.
    exact D. }
  unfold avg, powerMean.
  rewrite <- (int01_scale _ _ (pm_mult_c _ _ (density_c 0) (trace_cont _ cf x a))).
  rewrite (int01_ftc (traceF f x a)).
  - unfold traceF. replace (a+1*(x-a)) with x by ring. replace (a+0*(x-a)) with a by ring.
    reflexivity.
  - intros t. unfold density, traceF. cbn [pow INR].
    replace ((x-a)*(1*1*Dx f (a+t*(x-a)) a)) with
      (Dx f (a+t*(x-a)) a*(x-a)) by ring.
    exact (derivable_pt_lim_comp _ _ _ _ _ (L t) (df _ _)).
  - apply pm_mult_c; [apply pm_const_c|].
    exact (pm_mult_c _ _ (density_c 0) (trace_cont _ cf x a)).
Qed.

(** A compactness lemma without an implicit choice of a local modulus.
    If a monotone test has a positive radius locally around every point,
    it has one positive radius on the whole compact parameter interval. *)
Lemma tube_uniform (P:R->R->Prop)
    (down : forall t r s, 0<s<=r -> P t r -> P t s)
    (loc : forall t, 0<=t<=1 -> exists r, 0<r /\
           forall s, Rabs(s-t)<r -> P s r) :
  exists r, 0<r /\ forall t, 0<=t<=1 -> P t r.
Proof.
  set (G := fun z:R => 0<=z<=1 /\ exists r, 0<r /\
                         forall t, 0<=t<=z -> P t r).
  assert (base:G 0).
  { destruct (loc 0 ltac:(lra)) as [r [hr H]].
    split; [lra|]. exists r. split; [assumption|]. intros t ht. apply H.
    apply Rabs_def1; lra. }
  assert (B:bound G).
  { exists 1. intros z [[_ L] _]. exact L. }
  destruct (completeness G B (ex_intro _ _ base)) as [m [U L]].
  assert (hm : 0<=m<=1).
  { split; [exact (U _ base)|]. apply L. intros y [[_ hi] _]. exact hi. }
  destruct (loc m hm) as [r [hr D]].
  assert (near : exists z, G z /\ m-r < z).
  { apply NNPP. intro H.
    assert (M : m<=m-r).
    { apply L. intros y hy. apply Rnot_lt_le. intro N. apply H. now exists y. }
    lra. }
  destruct near as [z [[hz [s [hs S]]] hz']].
  assert (step : forall w, 0<=w<=1 -> w<m+r -> G w).
  { intros w hw hw'. split; [exact hw|]. exists (Rmin s r).
    split; [now apply Rmin_pos|]. intros t ht.
    pose proof (Rmin_pos s r hs hr).
    destruct (Rle_dec t z).
    - apply (down t s); [split; [assumption|apply Rmin_l]|apply S; lra].
    - apply (down t r); [split; [assumption|apply Rmin_r]|].
      apply D. apply Rabs_def1; lra. }
  assert (fin : 1<m+r).
  { apply Rnot_le_lt. intro h.
    pose proof (U _ (step (m+r/2) ltac:(lra) ltac:(lra))). lra. }
  exact (proj2 (step 1 ltac:(lra) fin)).
Qed.

(** Uniform continuity in a tube around any fixed spatial segment. *)
Lemma tube_field (f:Field) (hf:JC f) (w:R->R) (cw:continuity w) (a e:R)
    (he:0<e) :
  exists r, 0<r /\ forall t, 0<=t<=1 -> forall y b,
      Rabs(y-w t)<r -> Rabs(b-a)<r -> Rabs(f y b-f (w t) a)<e.
Proof.
  apply (tube_uniform (fun t r => forall y b,
      Rabs(y-w t)<r -> Rabs(b-a)<r -> Rabs(f y b-f (w t) a)<e)).
  - intros t r s h M y b hy hb. apply M; lra.
  - intros t ht. destruct (hf (w t) a (e/2) ltac:(lra)) as [d [hd D]].
    destruct (cw t (d/2) ltac:(lra)) as [s [hs S]].
    exists (Rmin s (d/2)). split; [apply Rmin_pos; lra|].
    intros v hv y b hy hb. pose proof (Rmin_l s (d/2)). pose proof (Rmin_r s (d/2)).
    assert (near : Rabs(w v - w t)<d/2).
    { destruct (Req_dec t v) as [->|ne].
      - rewrite Rminus_diag_eq, Rabs_R0; lra.
      - apply S. split; [split; [exact I|exact ne]|]. change (Rabs(v-t)<s). lra. }
    pose proof (tri y (w v) (w t)).
    pose proof (D y b ltac:(lra) ltac:(lra)).
    pose proof (D (w v) a ltac:(lra) ltac:(rewrite Rminus_diag_eq, Rabs_R0; lra)).
    eapply Rle_lt_trans; [apply (tri _ (f (w t) a) _)|].
    rewrite (Rabs_minus_sym (f (w t) a)). lra.
Qed.

Definition mix (x a t:R) := a+t*(x-a).

Lemma mix_cont x a : continuity (mix x a).
Proof.
  exact (pm_plus_c _ _ (pm_const_c a)
      (pm_mult_c _ _ pm_id_c (pm_const_c (x-a)))).
Qed.

Lemma mix_near x a y b t r (ht:0<=t<=1) (hy:Rabs(y-x)<r)
    (hb:Rabs(b-a)<r) :
  Rabs (mix y b t-mix x a t)<r.
Proof.
  unfold mix. destruct (Rabs_def2 _ _ hy). destruct (Rabs_def2 _ _ hb).
  assert (step: forall a b, a<r -> b<r -> (1-t)*a+t*b<r).
  { intros u v U V. destruct (Rlt_dec u v).
    - assert ((1-t)*u+t*v <= v) by nra. lra.
    - assert ((1-t)*u+t*v <= u) by nra. lra. }
  pose proof (step (b-a) (y-x) ltac:(lra) ltac:(lra)).
  pose proof (step (a-b) (x-y) ltac:(lra) ltac:(lra)).
  apply Rabs_def1; nra.
Qed.

Theorem avg_joint j f (hf:JC f) : JC (avg j f).
Proof.
  intros x a e he.
  destruct (tube_field _ hf _ (mix_cont x a) a (e/2) ltac:(lra)) as [r [hr C]].
  exists r. split; [exact hr|]. intros y b hy hb.
  apply Rle_lt_trans with (e/2); [|lra].
  apply (pm_near _ _ _ _ (trace_cont _ hf y b) (trace_cont _ hf x a)).
  intros t ht. apply Rlt_le. exact (C t ht _ _ (mix_near _ _ _ _ _ _ ht hy hb) hb).
Qed.
