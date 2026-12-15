(** Changing reference frames in a physical prefix. A positive common
    scale multiplies lengths and durations. Rotation sends the relative
    offset handed to the next stage to its rotated copy. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export Prefix Similarity.
Local Open Scope R_scope.

Lemma similarity_sub s c d (x y:Point) :
  (fst (similarity s c d x) - fst (similarity s c d y),
   snd (similarity s c d x) - snd (similarity s c d y)) =
  similarity s c d (fst x-fst y,snd x-snd y).
Proof. unfold similarity. cbn. f_equal; ring. Qed.

Lemma similarity_undo s c d (hs:0<s) (hr:c*c+d*d=1) (x:Point) :
  similarity s c d (similarity (/s) c (-d) x) = x.
Proof.
  destruct x as [x y]. unfold similarity. cbn.
  transitivity ((c*c+d*d)*x,(c*c+d*d)*y).
  - f_equal; field; lra.
  - rewrite hr. now rewrite !Rmult_1_l.
Qed.

Theorem similar_stage s c d (hs:0<s) (hr:c*c+d*d=1)
    v C D P A (hp:Stage v C D P A) :
  Stage v (Image s c d C) (Image s c d D) (similar_path s c d P) (s*A).
Proof.
  destruct hp as [ap [cp p]].
  assert (ht:forall t:R,s*(t/s)=t) by (intro t;field;lra).
  split; [exact (similar_admissible _ _ _ hs hr _ _ ap)|]. split.
  - intros t h. specialize (ht t). apply similar_continuity, cp; nra.
  - intros y [x [hx ->]].
    destruct (p x hx) as [[S [b [hb hit]]]|[S [hi [cs [ns [ds hd]]]]]].
    + left. exists (similar_path s c d S), (s*b).
      split; [nra|exact (similar_hit _ _ _ hs hr _ _ _ _ _ hit)].
    + right. exists (similar_path s c d S).
      split; [unfold similar_path; now rewrite Rdiv_0_l, hi|]. split.
      * intros t h. specialize (ht t). apply similar_continuity, cs; nra.
      * split.
        -- intros t h he. specialize (ht t).
           apply (ns (t/s) ltac:(nra)).
           exact (similarity_injective s c d hs hr _ _ he).
        -- split.
           ++ intros t h. specialize (ht t).
              apply (similar_outward _ _ _ hs hr),ds; nra.
           ++ exists (X S A-X P A,Y S A-Y P A). split; [exact hd|].
              unfold X,Y,similar_path.
              replace (s*A/s) with A by (field;lra). apply similarity_sub.
Qed.

(** To act on C in a chosen frame, construct the motion on the inverse
    image of C, then take the forward image of the resulting stage. *)
Theorem stage_similar_preimage v s c d C D P A (hs:0<s) (hr:c*c+d*d=1)
    (hp:Stage v (Image (/s) c (-d) C) D P A) :
  Stage v C (Image s c d D) (similar_path s c d P) (s*A).
Proof.
  apply (stage_mono _ _ _ _ _ _ _ (similar_stage s c d hs hr _ _ _ _ _ hp)).
  - intros x hx. exists (similarity (/s) c (-d) x). split.
    + exists x. now split.
    + symmetry. apply similarity_undo; assumption.
  - intros y hy. exact hy.
Qed.

Theorem stage_rotated_preimage v c d C D P A (hr:c*c+d*d=1)
    (hp:Stage v (Image 1 c (-d) C) D P A) :
  Stage v C (Image 1 c d D) (similar_path 1 c d P) A.
Proof.
  assert (h:Stage v (Image (/1) c (-d) C) D P A) by now rewrite Rinv_1.
  pose proof (stage_similar_preimage v 1 c d C D P A Rlt_0_1 hr h) as H.
  now rewrite Rmult_1_l in H.
Qed.

Corollary prepared_rotated_preimage v c d C D (hr:c*c+d*d=1)
    (hp:Prepared v (Image 1 c (-d) C) D) :
  Prepared v C (Image 1 c d D).
Proof.
  destruct hp as [P [A h]]. exists (similar_path 1 c d P),A.
  exact (stage_rotated_preimage _ _ _ _ _ _ _ hr h).
Qed.
