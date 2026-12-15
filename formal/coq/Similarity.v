(** A change of length unit and rotation about the pursuer.
    Scaling both space and time by the same positive factor preserves
    admissibility, the outward equation and the first-contact property. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model.
Open Scope R_scope.

Definition similarity (s c d:R) (x:Point) : Point :=
  (s*(c*fst x-d*snd x),s*(d*fst x+c*snd x)).

Definition Image (s c d:R) (C:Family) : Family :=
  fun y => exists x, C x /\ y=similarity s c d x.

Definition similar_path (s c d:R) (P:Path) : Path :=
  fun t => similarity s c d (P (t/s)).

Section SimilarityFacts.
Variables s c d : R.
Hypothesis hs : 0 < s.
Hypothesis hr : c*c + d*d = 1.

Lemma similarity_sqdist (x y:Point) :
  sqdist (similarity s c d x) (similarity s c d y) = s*s*sqdist x y.
Proof.
  unfold sqdist, similarity. cbn. unfold length2.
  transitivity (s*s*(c*c+d*d)*
    ((fst x-fst y)*(fst x-fst y)+(snd x-snd y)*(snd x-snd y))).
  - ring.
  - rewrite hr. ring.
Qed.

Lemma similarity_length (x y:Point) :
  length (fst (similarity s c d x)-fst (similarity s c d y))
         (snd (similarity s c d x)-snd (similarity s c d y)) =
    s * length (fst x-fst y) (snd x-snd y).
Proof.
  change (sqrt (sqdist (similarity s c d x) (similarity s c d y)) =
    s*sqrt (sqdist x y)).
  rewrite similarity_sqdist.
  rewrite sqrt_mult by (try apply Rle_0_sqr; apply Rplus_le_le_0_compat; apply Rle_0_sqr).
  replace (sqrt (s*s)) with s by (symmetry; apply sqrt_Rsqr; lra). reflexivity.
Qed.

Lemma similarity_injective (x y:Point) :
  similarity s c d x = similarity s c d y -> x = y.
Proof.
  intro he.
  pose proof (similarity_sqdist x y) as h. rewrite he in h.
  assert (h0 : sqdist x y = 0).
  { unfold sqdist, length2 in h. rewrite !Rminus_diag in h.
    unfold sqdist, length2. apply (Rmult_eq_reg_l (s*s)); nra. }
  destruct x as [u v], y as [w z]. unfold sqdist,length2 in h0.
  cbn in h0. pose proof (Rle_0_sqr (u-w)). pose proof (Rle_0_sqr (v-z)). unfold Rsqr in *. f_equal; nra.
Qed.

Lemma similar_continuity (P:Path) (t:R) (hc:ContinuousAt P (t/s)) :
  ContinuousAt (similar_path s c d P) t.
Proof.
  assert (ht : continuity_pt (fun u => u / s) t).
  { exact (cont_d _ _ _ (derivable_pt_lim_div_scal id t 1 s (derivable_pt_lim_id t))). }
  pose proof (continuity_pt_comp _ (X P) _ ht (proj1 hc)) as hx.
  pose proof (continuity_pt_comp _ (Y P) _ ht (proj2 hc)) as hy.
  split.
  - exact (continuity_pt_scal _ s _ (continuity_pt_minus _ _ _
      (continuity_pt_scal _ c _ hx) (continuity_pt_scal _ d _ hy))).
  - exact (continuity_pt_scal _ s _ (continuity_pt_plus _ _ _
      (continuity_pt_scal _ d _ hx) (continuity_pt_scal _ c _ hy))).
Qed.

Lemma similar_velocity (P:Path) (t u v:R) (hv:Velocity P (t/s) u v) :
  Velocity (similar_path s c d P) t (c*u-d*v) (d*u+c*v).
Proof.
  pose proof (derivable_pt_lim_div_scal id t 1 s (derivable_pt_lim_id t)) as ht.
  pose proof (derivable_pt_lim_comp _ (X P) _ _ _ ht (proj1 hv)) as hx.
  pose proof (derivable_pt_lim_comp _ (Y P) _ _ _ ht (proj2 hv)) as hy.
  split.
  - replace (c*u-d*v) with (s*(c*(u*(1/s))-d*(v*(1/s)))) by (field; lra).
    exact (derivable_pt_lim_scal _ s _ _ (derivable_pt_lim_minus _ _ _ _ _
      (derivable_pt_lim_scal _ c _ _ hx) (derivable_pt_lim_scal _ d _ _ hy))).
  - replace (d*u+c*v) with (s*(d*(u*(1/s))+c*(v*(1/s)))) by (field; lra).
    exact (derivable_pt_lim_scal _ s _ _ (derivable_pt_lim_plus _ _ _ _ _
      (derivable_pt_lim_scal _ d _ _ hx) (derivable_pt_lim_scal _ c _ _ hy))).
Qed.

Lemma similar_outward (P H:Path) (v t:R) (ho:Outward v H P (t/s)) :
  Outward v (similar_path s c d H) (similar_path s c d P) t.
Proof.
  unfold Outward in *. cbv zeta in *.
  pose proof (similar_velocity _ _ _ _ ho) as h.
  unfold X, Y, similar_path in *.
  rewrite similarity_length.
  assert (hR : forall r u:R, v*(s*u)/(s*r) = v*u/r).
  { intros r u. unfold Rdiv. rewrite Rinv_mult.
    replace (v*(s*u)*(/s * /r)) with (v*u*(s*/s)* /r) by ring.
    rewrite Rinv_r by lra. ring. }
  unfold similarity. cbn.
  rewrite <- !Rmult_minus_distr_l, !hR.
  enough (hv : forall (F:Path) (r u w z Z:R), Velocity F r u w -> u=z -> w=Z -> Velocity F r z Z).
  - eapply hv; [exact h|unfold Rdiv; ring|unfold Rdiv; ring].
  - intros F r u w z Z hd <- <-. exact hd.
Qed.

Lemma similar_admissible (H:Path) T (ha:Admissible H T) :
  Admissible (similar_path s c d H) (s*T).
Proof.
  destruct ha as [h0 [hT hA]].
  unfold similar_path. split.
  - rewrite Rdiv_0_l, h0. unfold origin,similarity. cbn. f_equal; ring.
  - split; [nra|].
    intros u t hu hut ht.
    assert (hu' : s*(u/s) = u) by (field; lra).
    assert (ht' : s*(t/s) = t) by (field; lra).
    specialize (hA (u/s) (t/s) ltac:(nra) ltac:(nra) ltac:(nra)).
    rewrite similarity_sqdist.
    apply Rle_trans with (s*s*(t/s-u/s)^2).
    + apply Rmult_le_compat_l; [nra|assumption].
    + right. field; lra.
Qed.

Lemma similar_hit (v b:R) (x:Point) (H P:Path) (hh:FirstHit v H P x b) :
  FirstHit v (similar_path s c d H) (similar_path s c d P)
    (similarity s c d x) (s*b).
Proof.
  destruct hh as [hi [hb [hc [hn [ho hf]]]]].
  assert (ht : forall t:R, s*(t/s)=t) by (intros; field; lra).
  split; [unfold similar_path; now rewrite Rdiv_0_l, hi |].
  split; [nra|].
  split.
  - intros t h. specialize (ht t). apply similar_continuity, hc; nra.
  - split.
    + intros t h he. specialize (ht t). apply (hn (t/s) ltac:(nra)).
      exact (similarity_injective _ _ he).
    + split.
      * intros t h. specialize (ht t). apply similar_outward, ho; nra.
      * unfold similar_path. replace (s*b/s) with b by (field; lra).
        now rewrite hf.
Qed.

Theorem similar_wins_within (v T:R) (C:Family) (hw:WinsWithin v C T) :
  WinsWithin v (Image s c d C) (s*T).
Proof.
  destruct hw as [H [ha h]].
  exists (similar_path s c d H). split; [apply similar_admissible; assumption|].
  intros y [x [hx ->]]. destruct (h x hx) as [P [b [hb hP]]].
  exists (similar_path s c d P), (s*b).
  split; [nra|apply similar_hit; assumption].
Qed.

End SimilarityFacts.

Theorem similar_wins (v s c d:R) (C:Family) (hs:0<s) (hr:c*c+d*d=1)
    (hw:Wins v C) : Wins v (Image s c d C).
Proof.
  destruct hw as [T hT]. exists (s*T).
  exact (similar_wins_within s c d hs hr v T C hT).
Qed.
