(** A loop struck at a single transverse label opens into a single
    compact smooth arc. The inserted points are exactly its two ends. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export LoopGlue Unwrap.
Local Open Scope R_scope.

Section Opened.
Variable p:nat.
Hypothesis hp:(2<=p)%nat.
Variable A:Family.
Variable d:R.
Hypothesis hd:0<d.
Let T:=cutTime p d.
Variable Z:Path.
Hypothesis cyc:IsLoop (1/4) (3/4) Z.
Hypothesis z1:Z (1/4)=(d,0).
Hypothesis z2:Z (3/4)=(d,0).
Hypothesis cover:forall z,A z <-> exists t,1/4<=t<=3/4 /\ z=Z t.
Hypothesis only:forall z,A z -> struck p T z -> z=(d,0).

Lemma slowed_mem t (ht:1/4<t<3/4) : A (slowedLoop p Z t).
Proof.
  apply cover. exists (loopClock p t). split;[|reflexivity].
  pose proof (loopClock_mapped p hp t ht). lra.
Qed.

Lemma slowed_safe t (ht:1/4<t<3/4) : ~struck p T (slowedLoop p Z t).
Proof.
  intro hit. pose proof (only _ (slowed_mem t ht) hit) as bad.
  rewrite <- z1 in bad. unfold slowedLoop in bad.
  pose proof (loopClock_mapped p hp t ht).
  apply (proj1 cyc (loopClock p t) (1/4) ltac:(lra) ltac:(lra)) in bad. lra.
Qed.

Variable Q:Path.
Variable s:R.
Hypothesis hs:s*s=1.
Hypothesis start:Q (1/4)=cut_end (normalized p) s.
Hypothesis finish:Q (3/4)=cut_end (normalized p) (-s).
Hypothesis interior:forall t,1/4<t<3/4 ->
    Q t=endAfter p T (slowedLoop p Z t).

Lemma opened_survivors z :
    postWait p T A z <-> exists t,1/4<t<3/4 /\ z=Q t.
Proof.
  assert (pos:0<T) by exact (cutTime_pos p hp d hd).
  rewrite (postWait_iff _ hp _ (Rlt_le _ _ pos)).
  split.
  - intros (x & mem & safe & ->).
    apply cover in mem. destruct mem as (u & hu & ->).
    assert (hit:struck p T (d,0)) by (apply (axial_time p hp T d hd);apply Rle_refl).
    assert (u<>1/4) by (intro e;rewrite e,z1 in safe;contradiction).
    assert (u<>3/4) by (intro e;rewrite e,z2 in safe;contradiction).
    destruct (loopClock_onto p hp u ltac:(lra)) as (t & ht & et).
    exists t. split;[exact ht|]. rewrite (interior t ht).
    unfold slowedLoop. now rewrite et.
  - intros (t & ht & ->). exists (slowedLoop p Z t).
    split;[exact (slowed_mem t ht)|]. split;[exact (slowed_safe t ht)|].
    exact (interior t ht).
Qed.

Lemma opened_limits z : auxiliary p T A z <-> z=Q (1/4) \/ z=Q (3/4).
Proof.
  rewrite start,finish. split.
  - intros (r & hr & mem & added).
    assert (hit:struck p T (r,0)).
    { apply (axial_time p hp T r hr). destruct added as [[h _]|[h _]];lra. }
    pose proof (only _ mem hit) as e. injection e as er. subst r.
    destruct added as [[h _]|[_ (u & hu & ->)]].
    + unfold T in h. lra.
    + assert (u=s \/ u= -s) by nra. destruct H as [-> | ->];auto.
  - intro eq. exists d. split;[exact hd|]. split.
    + apply cover. exists (1/4). split;[lra|now symmetry].
    + right. split;[reflexivity|]. destruct eq as [eq|eq].
      * exists s. auto.
      * exists (-s). split;[nra|assumption].
Qed.

Lemma opened_trace z :
    completedFront p T A z <-> exists t,1/4<=t<=3/4 /\ z=Q t.
Proof.
  assert (pos:0<T) by exact (cutTime_pos p hp d hd).
  rewrite (completed_decomposition _ hp _ (Rlt_le _ _ pos)),
    opened_survivors,opened_limits. split.
  - intros [(t & ht & eq)|[eq|eq]];[exists t|exists (1/4)|exists (3/4)];
      split;[lra|assumption|lra|assumption|lra|assumption].
  - intros (t & ht & eq).
    destruct (Req_dec t (1/4)) as [->|ne];[auto|].
    destruct (Req_dec t (3/4)) as [->|ne'];[auto|].
    left. exists t. split;[lra|assumption].
Qed.

Lemma opened_arc : IsArc (1/4) (3/4) Q.
Proof.
  pose proof (normalized_range _ hp) as hv.
  assert (different:Q (1/4)<>Q (3/4)).
  { rewrite start,finish. pose proof (cut_end_distinct _ hv).
    assert (e:s=1 \/ s= -1) by nra.
    destruct e as [-> | ->];[assumption|replace (- (-1)) with 1 by lra;congruence]. }
  assert (fresh:forall t,1/4<t<3/4 -> Q t<>Q (1/4) /\ Q t<>Q (3/4)).
  { intros t ht. assert (mem:postWait p T A (Q t)) by
      (apply opened_survivors;now exists t).
    rewrite start,finish. split;intro e;rewrite e in mem.
    - exact (cut_end_fresh _ _ _ hv hs mem).
    - exact (cut_end_fresh _ (-s) _ hv ltac:(nra) mem). }
  intros x y hx hy eq.
  destruct (Req_dec x (1/4)),(Req_dec x (3/4)),
           (Req_dec y (1/4)),(Req_dec y (3/4));
    try lra; try congruence;
    try (destruct (fresh x ltac:(lra));congruence);
    try (destruct (fresh y ltac:(lra));congruence).
  assert (ix:1/4<x<3/4) by lra. assert (iy:1/4<y<3/4) by lra.
  assert (same:slowedLoop p Z x=slowedLoop p Z y).
  { apply (expansion_equal _ Q x y);[|exact eq]. rewrite (interior x ix),(interior y iy).
    exact (endAfter_expands _ hp _ (Rlt_le _ _ (cutTime_pos _ hp d hd)) _ _
      (slowed_safe x ix) (slowed_safe y iy)). }
  pose proof (loopClock_mapped p hp x ix).
  pose proof (loopClock_mapped p hp y iy).
  unfold slowedLoop in same. apply (proj1 cyc (loopClock p x) (loopClock p y) ltac:(lra) ltac:(lra)) in same.
  destruct (Rtotal_order x y) as [xy|[xy|yx]];[|assumption|].
  - pose proof (loopClock_lt p hp x y ltac:(lra) ltac:(lra) xy). lra.
  - pose proof (loopClock_lt p hp y x ltac:(lra) ltac:(lra) yx). lra.
Qed.
End Opened.

Theorem open_loop p (hp:(2<=p)%nat) (A:Family) P l r a d v
    (hl:0<l) (ha:l<=a<r) (hr:r<1) (reg:RegularParam l r P) (loop:IsLoop l r P)
    (trace:forall z,A z <-> exists x,l<=x<=r /\ z=P x)
    (hd:0<d) (eq:P a=(d,0)) (dy:derivable_pt_lim (Y P) a v) (nz:v<>0)
    (only:forall z,A z -> struck p (cutTime p d) z -> z=(d,0)) :
    exists (Q:Path) L R0,0<L /\ L<R0 /\ R0<1 /\ RegularParam L R0 Q /\ IsArc L R0 Q /\
      (forall z,completedFront p (cutTime p d) A z <-> exists t,L<=t<=R0 /\ z=Q t).
Proof.
  destruct (unwrap_loop P l r a hl ha hr reg loop d v eq dy nz)
    as (Z & w & rz & cyc & z1 & z2 & nw & dz1 & dz2 & same).
  assert (cover:forall z,A z <-> exists x,1/4<=x<=3/4 /\ z=Z x)
    by (intro z;rewrite trace;apply same).
  pose proof (slowed_safe p hp A d Z cyc z1 cover only) as safe.
  assert (choice:exists s:R,s*s=1 /\ 0<s*w).
  { destruct (Rlt_dec w 0);[exists (-1)|exists 1];split;lra. }
  destruct choice as (s & hs & orient).
  pose proof (opening_chart p hp Z d (1/4) 1 s w rz ltac:(left;auto)
    hd z1 hs orient dz1) as left_chart.
  pose proof (opening_chart p hp Z d (3/4) (-1) s w rz ltac:(right;auto)
    hd z2 hs orient dz2) as right_chart.
  destruct (glue_seam p hp Z d s hd rz safe left_chart right_chart)
    as (F & step & pos & op & vel & start & finish & middle).
  pose proof (opened_arc p hp A d hd Z cyc z1 z2 cover only
    F s hs start finish middle) as arc.
  pose proof (opened_trace p hp A d hd Z cyc z1 z2 cover only
    F s hs start finish middle) as front.
  destruct (restrict_open_arc F (1/4) (3/4) step ltac:(lra) pos op vel arc)
    as (Q & L & R0 & hL & lr & hR & rq & aq & fq).
  exists Q,L,R0. split;[exact hL|]. split;[exact lr|]. split;[exact hR|].
  split;[exact rq|]. split;[exact aq|]. intro z. rewrite front. apply fq.
Qed.
