(** A complete two-leg construction.  We run right for one unit,
    then upwards.  Pull the vertical segment back through the first run
    by the contact coordinates (2).  This yields an explicitly given
    rational arc of possible initial positions. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model Speed Similarity Glue ChartInverse ChartMotion RationalArc.
Open Scope R_scope.

Definition normalized (p:nat) := (INR p-1)/INR p.
Definition arcFamily (p:nat) : Family := fun x =>
  exists k:R, 1/4 <= k <= 1/2 /\ x=(arcX p k,arcY p k).
Definition vertical (s:R) := Image s 0 1 unit_segment.

Lemma side_mono p k l (hp:(2<=p)%nat) (hk:0<k<=l) (hl:l<1) :
  side p k <= side p l.
Proof.
  destruct hk as [hk [hkl| ->]]; [|lra].
  pose proof (F_decr p hp k l ltac:(lra)) as hf.
  change (shape p l < shape p k) in hf.
  pose proof (shape_gap p l hp ltac:(lra)).
  unfold side,Rdiv. apply Rmult_le_compat_l.
  - left. apply numerator_pos. exact hp.
  - left. apply Rinv_lt_contravar; nra.
Qed.

Lemma chart_trace p a (hp:(2<=p)%nat) (ha:0<a<1) :
  exists S:Path, S 0 = (arcX p a,arcY p a) /\
    (forall t, 0<=t<=1 -> ContinuousAt S t) /\
    (forall t, 0<=t<=1 -> S t <> straight t) /\
    (forall t, 0<t<1 -> Outward (normalized p) straight S t) /\
    (X S 1-X straight 1,Y S 1-Y straight 1) = (0,side p a).
Proof.
  destruct (chart_inverse p hp a ha) as [g [left [right dif]]].
  set (h:=fun t:R=> F p a+(F p 1-F p a)*t).
  set (k:=fun t:R=>g (h t)).
  pose proof (F_decr _ hp a 1 ha) as gap.
  pose proof (side_pos p a hp ha) as pos.
  assert (hh:forall t, 0<=t<=1 -> F p 1<=h t<=F p a).
  { intros t ht. unfold h. split; nra. }
  assert (hk:forall t, 0<=t<=1 -> 0<k t).
  { intros t ht. unfold k. pose proof (proj1 (right _ (hh t ht))). lra. }
  assert (dh:forall t, derivable_pt_lim h t (F p 1-F p a)).
  { intros t. pose proof (derivable_pt_lim_plus _ _ _ _ _
       (derivable_pt_lim_const (F p a) t)
       (derivable_pt_lim_scal id (F p 1-F p a) t 1 (derivable_pt_lim_id t))) as e.
    rewrite Rplus_0_l,Rmult_1_r in e. exact e. }
  assert (hk0:k 0=a) by (unfold k,h; rewrite Rmult_0_r,Rplus_0_r; apply left; lra).
  assert (hk1:k 1=1).
  { unfold k,h. replace (F p a+(F p 1-F p a)*1) with (F p 1) by ring.
    apply left. lra. }
  exists (chartTarget p (side p a) k). split.
  - unfold chartTarget. rewrite hk0, Rplus_0_l. reflexivity.
  - split.
    + intros t ht. apply chart_continuous; [apply hk, ht|].
      exact (continuity_pt_comp h g t (cont_d _ _ _ (dh t)) (proj2 (proj2 (right _ (hh t ht))))).
    + split.
      * intros t ht. apply chart_separated; [exact pos|apply hk, ht].
      * split.
        -- intros t ht. apply chart_motion; [exact hp|exact pos|apply hk; lra|].
           assert (e : -(1-((INR p-1)/INR p)^2)/side p a = F p 1-F p a).
           { change (-(1-((INR p-1)/INR p)^2)/
             ((1-((INR p-1)/INR p)^2)/(F p a-F p 1)) = F p 1-F p a).
             generalize (numerator_pos p hp). generalize (1-((INR p-1)/INR p)^2).
             intros num hnum. field. split; lra. }
           rewrite e, Rmult_comm. apply (derivable_pt_lim_comp h g).
           ++ apply dh.
           ++ apply dif. unfold h. split; nra.
        -- unfold X,Y,chartTarget,straight. cbn [fst snd].
           rewrite hk1. unfold cx,cy. rewrite !pow1. f_equal; field.
Qed.

Lemma normalized_range p (hp:(2<=p)%nat) : 0<normalized p<1.
Proof.
  pose proof (lt_1_INR p hp). unfold normalized.
  split; [apply Rdiv_lt_0_compat; lra|].
  apply (Rmult_lt_reg_r (INR p)); [lra|].
  replace ((INR p-1)/INR p * INR p) with (INR p-1) by (field; lra). lra.
Qed.

Theorem arc_stage p (hp:(2<=p)%nat) :
    Stage (normalized p) (arcFamily p) (vertical (side p (1/2))) straight 1.
Proof.
  split.
  - split; [reflexivity|]. split; [lra|].
    intros s t _ _ _. unfold straight,sqdist,length2. cbn [fst snd]. nra.
  - split.
    + intros t _. split.
      * exact (cont_d _ _ _ (derivable_pt_lim_id t)).
      * exact (cont_d _ _ _ (derivable_pt_lim_const 0 t)).
    + intros x [k [hk ->]]. right.
      destruct (chart_trace p k hp ltac:(lra)) as [S [hi [hc [hne [ho he]]]]].
      exists S. split; [exact hi|]. split; [exact hc|]. split; [exact hne|].
      split; [exact ho|]. rewrite he.
      pose proof (side_pos p k hp ltac:(lra)).
      pose proof (side_pos p (1/2) hp ltac:(lra)).
      pose proof (side_mono _ k (1/2) hp ltac:(lra) ltac:(lra)).
      set (w:=side p k/side p (1/2)).
      assert (hw:side p (1/2)*w=side p k) by (unfold w; field; lra).
      exists (w,0). split.
      * exists w. split; [split; nra|reflexivity].
      * unfold similarity. cbn [fst snd]. f_equal; nra.
Qed.

Definition arcDeadline (p:nat) := 1 + side p (1/2)*(1/(1-normalized p)).

Theorem rational_arc_capture p (hp:(2<=p)%nat) :
    WinsWithin (normalized p) (arcFamily p) (arcDeadline p).
Proof.
  apply (splice_within _ _ _ _ _ _ (arc_stage _ hp)).
  exact (similar_wins_within (side p (1/2)) 0 1 (side_pos p (1/2) hp ltac:(lra))
       ltac:(nra) _ _ _ (unit_segment_deadline _ (normalized_range p hp))).
Qed.

(** For each fixed p the SAME initial arc works for an interval of
    speeds. The slowing factor changes with v. *)
Theorem arc_capture_slower p (hp:(2<=p)%nat) v (hv:0<v<=normalized p) :
    WinsWithin v (arcFamily p) (arcDeadline p / (v / normalized p)).
Proof.
  pose proof (retime_cancel (normalized p) v ltac:(lra)) as he.
  rewrite <-he at 1. apply retime_win; [split; nra|now apply rational_arc_capture].
Qed.

Theorem every_speed_has_an_arc (v:R) (hv:0<v<1) :
  exists p:nat, (2<=p)%nat /\ v <= normalized p /\
     WinsWithin v (arcFamily p) (arcDeadline p / (v / normalized p)).
Proof.
  destruct (choose_integer_speed v hv) as [p [hp [_ [h _]]]].
  exists p. split; [assumption|]. split; [exact h|].
  apply arc_capture_slower; [exact hp|]. split; [lra|exact h].
Qed.

Theorem example_half : WinsWithin (1/2) (arcFamily 2) (79/31).
Proof.
  replace (79/31) with (arcDeadline 2) by
    (unfold arcDeadline,side,normalized,shape; simpl; field).
  replace (1/2) with (normalized 2) by (unfold normalized; simpl; field).
  apply rational_arc_capture; lia.
Qed.
