(** The completed neighborhoods on both sides of the stopped crossing
    are disjoint compact smooth embedded arcs in the sense of Main.v. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export StopCompletion LocalArc.
Local Open Scope R_scope.

Definition EndArc p C r s (A:Family) :=
  Component A /\ ~A origin /\ A (cut_end (normalized p) s) /\
  (forall z,A z -> 0<s*snd z) /\
  (forall z,A z -> z<>cut_end (normalized p) s -> postWait p (cutTime p r) C z).

Lemma extract_end_arc p C r (comp:StopCompletion p C r) (hp:(2<=p)%nat)
    s (hs:s*s=1) : exists A,EndArc p C r s A.
Proof.
  destruct comp as [P [a [delta [_ [_ [_ [_ sides]]]]]]].
  destruct (sides s hs) as (q & Q & _ & _ & (eq & sm & (u & v & vel & reg) & _) & agrees & _).
  pose proof (normalized_range _ hp).
  assert (pos:0<s*Y Q (1/2)).
  { unfold Y. rewrite eq. unfold cut_end. cbn [snd]. rewrite <- Rmult_assoc,hs.
    rewrite Rmult_1_l. apply sqrt_lt_R0. nra. }
  assert (nz:Q (1/2)<>origin).
  { intro z. unfold Y in pos. rewrite z in pos. unfold origin in pos. cbn in pos. lra. }
  destruct (local_arc Q (1/2) u v sm ltac:(lra) vel reg nz) as [d [pd arc]].
  destruct (arc_positive_near (fun t=>s*Y Q t) (1/2)
    (continuity_pt_scal _ _ _ (corder_cont _ _ (proj2 (sm 0%nat)) (1/2) ltac:(lra))) pos)
    as [b [pb region]].
  set (R0:=1/2+Rmin d b/2).
  assert (h:1/2<R0 /\ R0-1/2<d /\ R0-1/2<b)
    by (unfold R0;pose proof (Rmin_l d b);pose proof (Rmin_r d b);
        pose proof (Rmin_pos _ _ pd pb);lra).
  destruct (arc (1/2) R0 ltac:(lra) ltac:(lra) ltac:(lra))
    as [_ [lt1 [_ [_ [component avoids]]]]].
  exists (arc_image Q (1/2) R0).
  split; [exact component|]. split; [exact avoids|]. split.
  - exists (1/2). split; [lra|now symmetry].
  - split.
    + intros z [x [hx ->]]. apply (region x). apply Rabs_def1; lra.
    + intros z [x [hx ->]] ne.
      assert (neq:x<>1/2) by (intro same;apply ne;now rewrite same).
      exact (proj2 (proj2 (agrees x ltac:(lra)))).
Qed.

Theorem first_loop_arcs p (hp:(2<=p)%nat) C (hc:FamilyOfCurves C)
    (D:Family) (sub:forall z,D z -> C z) (hd:ContainsLoop D) :
  exists c d r,c*c+d*d=1 /\ let E:=Image 1 c d C in
    CutResult p E (Image 1 c d D) r /\ StopCompletion p E r /\
    exists A B,EndArc p E r 1 A /\ EndArc p E r (-1) B /\
      (forall z,A z -> ~B z) /\ FamilyOfCurves (fun z=>A z \/ B z).
Proof.
  destruct (first_loop_cut _ hp _ hc D sub hd) as (c & d & r & rot & cut).
  exists c,d,r. split; [exact rot|]. cbv zeta. split; [exact cut|].
  assert (hit:Image 1 c d C (r,0)).
  { destruct (chosen_member _ _ _ _ cut) as [z [mem eq]].
    exists z. split;[now apply sub|exact eq]. }
  pose proof (smooth_stop p hp _ (cut_transverse _ _ _ _ cut)
    r (chosen_positive _ _ _ _ cut) hit) as comp.
  split; [exact comp|].
  destruct (extract_end_arc _ _ _ comp hp 1 ltac:(ring)) as [A plus].
  destruct (extract_end_arc _ _ _ comp hp (-1) ltac:(ring)) as [B minus].
  exists A,B. split; [exact plus|]. split; [exact minus|].
  destruct plus as (a & na & _ & pa & _), minus as (b & nb & _ & pb & _).
  assert (disj:forall z,A z -> ~B z).
  { intros z za zb. specialize (pa _ za). specialize (pb _ zb). lra. }
  split; [exact disj|].
  apply (add_curve A B);try assumption;[|tauto].
  apply (add_curve B (fun _=>False));try assumption;[apply empty_curves| |];tauto.
Qed.
