(** Open exactly one loop in the completed front. The arbitrary
    complement in count_front lets every recursive call use the
    same ambient transversality and separation theorems. *)
From Coq Require Import Reals Psatz Field Classical_Prop.
From Snitch Require Export SurgeryArc LoopOpening Untouched.
Local Open Scope R_scope.
Lemma combine_families U (fam:FamilyOfCurves U) X (extra:FamilyOfCurves X)
    (sep:forall z,U z -> ~X z) :
    FamilyOfCurves (fun z=>U z \/ X z).
Proof.
  induction fam as [U empty|A B C comp nz fam ih dis un].
  - destruct extra as [X none|A B X comp nz rest dis un].
    + apply empty_curves. intros z [az|xz];[exact (empty _ az)|exact (none _ xz)].
    + apply (add_curve A B);try assumption. intro z. rewrite un. specialize (empty z). tauto.
  - apply (add_curve A (fun z=>B z \/ X z));try assumption.
    + apply ih. intros z bz. apply sep,un. auto.
    + intros z az [bz|xz];[exact (dis _ az bz)|].
      exact (sep z (proj2 (un z) (or_introl az)) xz).
    + intro z. rewrite un. tauto.
Qed.


Lemma splice_split E C X A B (sp:SplitFamily E C X) (parts:SplitFamily C A B)
    (extra:FamilyOfCurves X) (comp:Component A) (nz:~A origin) :
    FamilyOfCurves (fun z=>A z \/ X z) /\ SplitFamily E B (fun z=>A z \/ X z).
Proof.
  destruct sp as [dis un],parts as [sep both]. split.
  - apply (add_curve A X);try assumption.
    + intros z az. apply dis. apply both. auto.
    + tauto.
  - split.
    + intros z bz [az|xz];[exact (sep z az bz)|].
      exact (dis z (proj2 (both z) (or_intror bz)) xz).
    + intro z. rewrite un,both. tauto.
Qed.

Section Front.
Variables (p:nat) (E L:Family) (d:R).
Hypothesis hp:(2<=p)%nat.
Hypothesis cut:CutResult p E L d.
Local Notation T := (cutTime p d).
Local Notation F := (completedFront p T).
Hypothesis stage:CompletedStage p T E.
Hypothesis avoid:~E origin.
Let hd := chosen_positive _ _ _ _ cut.
Let ht := Rlt_le _ _ (cutTime_pos p hp d hd).
Let good := cut_transverse _ _ _ _ cut.

Lemma only_marked z (mem:L z) (hit:struck p T z) : z=(d,0).
Proof. apply (proj1 (chosen_only _ _ _ _ cut z mem)),run_wait_hit_iff;assumption. Qed.

Lemma chosen_open A (loop:LoopTrace A) (sub:forall z,A z -> E z)
    (mark:forall z,A z -> L z) (hit:A (d,0)) : ArcTrace (F A).
Proof.
  destruct loop as (P & l & r & hl & lr & hr & reg & loop & trace).
  assert (inside:exists a,l<=a<r /\ P a=(d,0)).
  { destruct (proj1 (trace _) hit) as (a & ha & eq).
    destruct (Req_dec a r) as [->|ne].
    - exists l. split;[lra|]. pose proof (proj2 loop l hl ltac:(lra)) as seam.
      replace (l+(r-l)) with r in seam by ring. congruence.
    - exists a. split;[lra|auto]. }
  destruct inside as (a & ha & eq).
  destruct (proj2 reg a ltac:(lra)) as (x & y & (dx & dy) & vel).
  refine (open_loop p hp A P l r a d y hl ha hr reg loop trace hd eq dy _ _).
  - refine (intrinsic_transverse E good P l r lr reg _ a ltac:(lra) d hd eq y dy).
    intros t h. apply sub,trace. now exists t.
  - intros z az. exact (only_marked z (mark _ az)).
Qed.

Lemma count_front n C D (dc:Decomposition n C D) :
    forall X,FamilyOfCurves X -> SplitFamily E C X ->
    (forall z,D z -> L z) -> (C (d,0) -> D (d,0)) ->
    exists m H,Decomposition m (F C) H /\
      ((D (d,0) /\ n=S m) \/ (~D (d,0) /\ n=m)).
Proof.
  induction dc as [C empty|n A B C D P l r b reg arc tr no rest ih sep un|
    n A B C D P l r b reg loop tr no rest ih sep un];intros X extra sp marked chosen.
  - exists O,(fun _=>False). split;[|tauto].
    apply dc_empty. intros q [z [hz _]]. exact (empty _ hz).
  - assert (a:ArcTrace A) by (exists P,l,r;tauto).
    assert (sub:forall z,C z -> E z) by (intros z cz;apply (proj2 sp);auto).
    assert (inc:forall z,A z -> E z) by (intros z az;apply sub,un;auto).
    pose proof (conj sep un:SplitFamily C A B) as parts.
    destruct (decomposition_facts _ _ _ rest) as (fam & ds & _).
    destruct (splice_split _ _ _ _ _ sp parts extra (traced_arc_component _ a) no)
      as [tail rem].
    destruct (ih _ tail rem marked (fun bz=>chosen (proj2 (un _) (or_intror bz))))
      as (m & H & dec & count).
    assert (miss:~A (d,0)).
    { intro az. apply (sep _ az),ds,chosen,un. auto. }
    assert (more:FamilyOfCurves (fun z=>B z \/ X z)).
    { apply combine_families;try assumption. intros z bz. apply (proj1 sp),un. auto. }
    assert (split:SplitFamily E A (fun z=>B z \/ X z)).
    { split.
      - intros z az [bz|xz];[exact (sep _ az bz)|].
        exact (proj1 sp z (proj2 (un z) (or_introl az)) xz).
      - intro z. rewrite (proj2 sp),un. tauto. }
    exists m,H. split;[|assumption].
    exact (attach_arc _ _ _ _ _ (earlier_arc p hp E good avoid d hd stage A _ more split a miss)
      (completed_avoids p T E stage A inc) (completed_split _ _ _ stage C A B sub parts) dec).
  - assert (a:LoopTrace A) by (exists P,l,r;tauto).
    assert (sub:forall z,C z -> E z) by (intros z cz;apply (proj2 sp);auto).
    assert (inc:forall z,A z -> E z) by (intros z az;apply sub,un;auto).
    assert (mark:forall z,A z -> L z) by (intros z az;apply marked;auto).
    pose proof (conj sep un:SplitFamily C A B) as parts.
    destruct (splice_split _ _ _ _ _ sp parts extra (traced_loop_component _ a) no)
      as [tail rem].
    assert (chosen_tail:B (d,0) -> D (d,0)).
    { intro bz. destruct (chosen (proj2 (un _) (or_intror bz))) as [az|dz].
      - exact (False_rect _ (sep _ az bz)).
      - assumption. }
    destruct (ih _ tail rem (fun z dz=>marked z (or_intror dz)) chosen_tail)
      as (m & H & dec & count).
    pose proof (completed_avoids p T E stage A inc) as nz.
    pose proof (completed_split _ _ _ stage C A B sub parts) as split.
    destruct (classic (A (d,0))) as [yes|miss].
    + exists m,H. split.
      * exact (attach_arc _ _ _ _ _ (chosen_open A a inc mark yes) nz split dec).
      * left. split;[auto|]. destruct count as [[dz _]|[_ eq]];[|lia].
        exfalso. apply (sep _ yes). exact (proj1 (proj2 (decomposition_facts _ _ _ rest)) _ dz).
    + assert (safe:forall z,A z -> ~struck p T z).
      { intros z az hit. apply miss. now rewrite <-(only_marked z (mark _ az) hit). }
      exists (S m),(fun z=>F A z \/ H z). split.
      * exact (attach_loop _ _ _ _ _ (untouched_loop p hp T ht A a safe) nz split dec).
      * destruct count as [[dz eq]|[nd eq]].
        -- left. split;[auto|lia].
        -- right. split;[tauto|lia].
Qed.
End Front.

Theorem loop_surgery : LoopSurgery.
Proof.
  intros p n C D c d r hp dc rot E cut stage.
  destruct (rotate_decomposition c d rot (S n) C D dc) as (L & dec & labels).
  assert (hit:L (r,0)) by (apply labels;exact (chosen_member _ _ _ _ cut)).
  pose proof (curves_exclude_origin _ (proj1 (decomposition_facts _ _ _ dec))) as avoid.
  assert (empty:FamilyOfCurves (fun _=>False)) by (apply empty_curves;tauto).
  assert (sp:SplitFamily E E (fun _=>False)) by (split;[intros z h;tauto|intro z;tauto]).
  destruct (count_front p E _ r hp cut stage avoid _ _ _ dec _ empty sp
    (fun z=>proj1 (labels z)) (fun _=>hit)) as (m & H & next & count).
  assert (m=n) by (destruct count as [[_ eq]|[miss _]];[lia|contradiction]).
  subst m. now exists H.
Qed.

Theorem geometry_of_long_reshaping : LongReshaping -> GeometryStep.
Proof. exact (geometry_reduction loop_surgery). Qed.

Theorem smooth_curves_of_long_reshaping : LongReshaping -> SmoothCurves.
Proof. exact (smooth_curves_reduction loop_surgery). Qed.
