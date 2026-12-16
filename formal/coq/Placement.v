(** Reach a fixed list of ideal far arcs to arbitrary first-order
    accuracy. The range and accuracy are chosen *after* the ideal
    arcs, their separation margin and their derivative bound.
    The construction uses the physical stages through reshaping,
    without invoking capture or the final graph sweep. *)
From Coq Require Import Reals List Psatz.
From Snitch Require Export Capture.
Local Open Scope R_scope.

Definition StablePlacement p C :=
  exists Q M gap e,1<=M /\ 0<gap /\ 0<e /\
    good_arcs (p+3) M gap Q /\
    (forall B,Forall2 (arc_close (p+3) e) Q B ->
      good_arcs (p+3) (M+1) (gap/2) B) /\
    forall Rmin delta,0<delta -> exists R0 B s a b,
      Rmin<=R0 /\ Forall2 (arc_close (p+3) delta) Q B /\
      0<s /\ a*a+b*b=1 /\
      Prepared (normalized p) C (Image s a b (far_family R0 B)).

(** Rotate an entire later preparation back into the original
    coordinates. Only the final output frame needs to be changed. *)
Lemma prepared_in_frame v C D E c d s a b (rot:c*c+d*d=1)
    (first:Prepared v C (Image 1 c d D))
    (last:Prepared v D (Image s a b E)) :
    Prepared v C (Image s (c*a-d*b) (d*a+c*b) E).
Proof.
  refine (prepared_trans _ _ _ _ first _).
  destruct last as (P & t & stage).
  pose proof (similar_stage 1 c d Rlt_0_1 rot _ _ _ _ _ stage) as moved.
  exists (similar_path 1 c d P),(1*t).
  refine (stage_mono _ _ _ _ _ _ _ moved (fun _ h=>h) _).
  intros z (w & (x & mem & ->) & ->).
  exists x. split;[exact mem|]. rewrite similarity_compose,Rmult_1_l. reflexivity.
Qed.

Lemma placement_in_frame p C D c d (rot:c*c+d*d=1)
    (first:Prepared (normalized p) C (Image 1 c d D))
    (last:StablePlacement p D) : StablePlacement p C.
Proof.
  destruct last as (Q & M & gap & e & hm & hg & pe & good & stable & place).
  exists Q,M,gap,e. split;[exact hm|]. split;[exact hg|]. split;[exact pe|].
  split;[exact good|]. split;[exact stable|]. intros Rmin delta pd.
  destruct (place Rmin delta pd) as (R0 & B & s & a & b & far & close & ps & unit & pre).
  exists R0,B,s,(c*a-d*b),(d*a+c*b).
  split;[exact far|]. split;[exact close|]. split;[exact ps|].
  split;[now apply unit_rotation_compose|].
  exact (prepared_in_frame _ _ _ _ _ _ _ _ _ rot first pre).
Qed.

Lemma placement_of_arcs (reshape:LongReshaping) p (hp:(2<=p)%nat)
    C D (dc:Decomposition O C D) : StablePlacement p C.
Proof.
  destruct (generic_long_run p hp C (proj1 (decomposition_facts _ _ _ dc)))
    as (c & d & T0 & rot & pos & good & inject & run).
  destruct (reshape p C D c d T0 hp dc rot pos good inject
      (fun T ht=>conj (proj1 (run T ht)) (proj1 (proj2 (run T ht)))))
    as (m & L & prof & (nd & reg & sep) & realize).
  destruct (shear_shorten_stable (p+3) ltac:(lia) L nd reg sep)
    as (k & tau & M & gap & e & time & hm & hg & pe & ideal & stable).
  exists (short_target k tau L),M,gap,e.
  split;[exact hm|]. split;[exact hg|]. split;[exact pe|].
  split;[exact ideal|]. split;[exact stable|]. intros Rmin delta pd.
  destruct (realize k tau delta Rmin time pd)
    as (T & R0 & B & s & a & b & late & far & ps & unit & motion).
  destruct (tracked_preparation _ _ _ _ _ _ _ _ _ _ _ _ _ prof motion) as [close pre].
  exists R0,B,s,(c*a-(-d)*b),((-d)*a+c*b).
  split;[exact far|]. split;[exact close|]. split;[exact ps|].
  assert (rev:c*c+ -d* -d=1) by nra.
  split;[now apply unit_rotation_compose|].
  refine (prepared_in_frame _ _ _ _ _ _ _ _ _ rev _ pre).
  eexists _,_. exact (proj2 (proj2 (run T late))).
Qed.

Lemma placement_of_counted (cut:LoopSurgery) (reshape:LongReshaping)
    p (hp:(2<=p)%nat) :
    forall n C D,Decomposition n C D -> StablePlacement p C.
Proof.
  induction n;intros C D dc.
  - exact (placement_of_arcs reshape p hp C D dc).
  - destruct (decomposition_facts _ _ _ dc) as (fam & sub & contains).
    destruct (first_loop_cut p hp C fam D sub (contains ltac:(lia)))
       as (c & d & r & rot & result).
    pose proof (cutTime_pos p hp r (chosen_positive _ _ _ _ result)) as pos.
    pose proof (complete_run p hp _ (Rlt_le _ _ pos) _ (cut_transverse _ _ _ _ result)) as stage.
    destruct (cut p n C D c d r hp dc rot result stage) as [D' next].
    assert (rev:c*c+ -d* -d=1) by nra.
    refine (placement_in_frame _ _ _ _ _ rev _ (IHn _ D' next)).
    eexists _,_. apply (stage_rotated_preimage _ _ _ _ _
      (runWait (cutTime p r)) (cutTime p r+1/normalized p) rev).
    rewrite Ropp_involutive. exact (completed_stage _ _ _ stage).
Qed.

Theorem stable_placement p (hp:(2<=p)%nat) C (fam:FamilyOfCurves C) :
    StablePlacement p C.
Proof.
  destruct (count_loops C fam) as (n & D & dc).
  exact (placement_of_counted loop_surgery long_reshaping p hp n C D dc).
Qed.

Theorem far_placement : FarPlacement.
Proof.
  intros p C hp fam.
  destruct (stable_placement p hp C fam)
    as (Q & M & gap & e & hm & hg & pe & _ & stable & place).
  exists (M+1),(gap/2). split;[lra|]. split;[lra|]. intro Rmin.
  destruct (place Rmin e pe) as (R0 & B & s & a & b & far & close & ps & rot & pre).
  exists R0,B,s,a,b. split;[exact far|]. split;[exact (stable _ close)|].
  exact (conj ps (conj rot pre)).
Qed.
