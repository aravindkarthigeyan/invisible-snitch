(** Connecting the two ends of the geometric proof. The two remaining
    propositions are explicit hypotheses of geometry_reduction.
    Neither is declared as an axiom. *)
From Coq Require Import Reals List Psatz.
From Snitch Require Export Tracking.
Local Open Scope R_scope.

(** D is the union of exactly the components tagged as loops. *)
Inductive Decomposition : nat -> Family -> Family -> Prop :=
| dc_empty (C:Family) (empty:forall z,~C z) :
    Decomposition O C (fun _=>False)
| dc_arc n A B C D (P:Path) l r
    (bounds:0<l /\ l<r /\ r<1) (reg:RegularParam l r P) (arc:IsArc l r P)
    (trace:forall x,A x <-> exists a,l<=a<=r /\ x=P a)
    (avoids:~A origin) (rest:Decomposition n B D)
    (disjoint:forall x,A x -> ~B x) (union:forall x,C x <-> A x \/ B x) :
    Decomposition n C D
| dc_loop n A B C D (P:Path) l r
    (bounds:0<l /\ l<r /\ r<1) (reg:RegularParam l r P) (loop:IsLoop l r P)
    (trace:forall x,A x <-> exists a,l<=a<=r /\ x=P a)
    (avoids:~A origin) (rest:Decomposition n B D)
    (disjoint:forall x,A x -> ~B x) (union:forall x,C x <-> A x \/ B x) :
    Decomposition (S n) C (fun x=>A x \/ D x).

Theorem count_loops C (hc:FamilyOfCurves C) : exists n D,Decomposition n C D.
Proof.
  induction hc as [C no|A B C h ho rest ih disj un].
  - exists O,(fun _=>False). now constructor.
  - destruct ih as (n & D & count).
    destruct h as (P & l & r & hl & lr & hr & reg & [arc|loop] & trace).
    + exists n,D. exact (dc_arc n A B C D P l r ltac:(tauto) reg arc trace ho count disj un).
    + exists (S n),(fun x=>A x \/ D x).
      exact (dc_loop n A B C D P l r ltac:(tauto) reg loop trace ho count disj un).
Qed.

Lemma decomposition_facts n C D (dc:Decomposition n C D) :
    FamilyOfCurves C /\ (forall z,D z -> C z) /\ ((0<n)%nat -> ContainsLoop D).
Proof.
  induction dc as [C empty|n A B C D P l r b reg arc tr no rest ih sep un|
    n A B C D P l r b reg loop tr no rest ih sep un].
  - split;[apply empty_curves;assumption|]. split;[tauto|lia].
  - destruct ih as (fam & sub & contains). split.
    + apply (add_curve A B);try assumption. exists P,l,r. tauto.
    + split;[intros z h;apply un;right;exact (sub _ h)|exact contains].
  - destruct ih as (fam & sub & contains). split.
    + apply (add_curve A B);try assumption. exists P,l,r. tauto.
    + split.
      * intros z [h|h];apply un;[left;assumption|right;exact (sub _ h)].
      * intros _. exists P,l,r. destruct b as (hl & lr & hr).
        split;[assumption|]. split;[assumption|]. split;[assumption|].
        split;[assumption|]. split;[assumption|].
        intros x hx. left. apply tr. now exists x.
Qed.

(** Global gluing obligation. Its inputs include the checked finite
    additions, local completions and separation. It is a statement
    about the explicit set, without any existential pursuit paths. *)
Definition LoopSurgery : Prop :=
  forall p n C D c d r, (2<=p)%nat -> Decomposition (S n) C D ->
    c*c+d*d=1 -> let E:=Image 1 c d C in
    CutResult p E (Image 1 c d D) r -> CompletedStage p (cutTime p r) E ->
    exists D',Decomposition n (completedFront p (cutTime p r) E) D'.

(** After the last long run, realize a finite shortening and a linear
    shear up to the requested first-order tolerance. Crucially the
    ideal list is fixed before the tolerance, whereas T may depend
    on it. The range required for landing is also chosen before T. *)
Definition LongReshaping : Prop :=
  forall p C D c d T0,(2<=p)%nat -> Decomposition O C D ->
    c*c+d*d=1 -> 0<=T0 -> let E:=Image 1 c d C in
    GoodFamily 0 E ->
    (forall x y,E x -> E y -> long_data p x=long_data p y -> x=y) ->
    (forall T,T0<T -> (forall z,E z -> past p T z) /\
       (forall r,0<r -> E (r,0) -> BackCompletion p E T r)) ->
    exists m L,Profiles p E m L /\ InitialFrames (p+3) L /\
      forall k tau e Rmin:R,0<tau -> 0<e ->
      exists T R0 B s a b,T0<T /\ Rmin<=R0 /\
        0<s /\ a*a+b*b=1 /\
        TrackedMotion p E m L k tau e T R0 B s a b.

Theorem prepare_arcs (reshape:LongReshaping) p (hp:(2<=p)%nat)
    C D (dc:Decomposition O C D) cap (hc:0<cap) : PreparedGraph p cap C.
Proof.
  destruct (generic_long_run p hp C (proj1 (decomposition_facts _ _ _ dc)))
    as (c & d & T0 & rot & pos & good & inject & run).
  destruct (reshape p C D c d T0 hp dc rot pos good inject
      (fun T ht=>conj (proj1 (run T ht)) (proj1 (proj2 (run T ht)))))
    as (m & L & prof & init & realize).
  destruct (robust_landing p hp cap hc L init) as (k & tau & e & Rmin & time & pe & land).
  destruct (realize k tau e Rmin time pe) as
     (T & R0 & B & s & a & b & late & far & ps & unit & motion).
  destruct (tracked_preparation _ _ _ _ _ _ _ _ _ _ _ _ _ prof motion) as [close pre].
  pose proof (prepared_graph_sim _ _ _ s a b ps unit (land R0 B far close)) as last.
  pose proof (prepared_graph_prefix p cap _ _ pre last) as mid.
  refine (prepared_graph_prefix p cap _ _ _
     (prepared_graph_sim p cap _ 1 c (-d) ltac:(lra) ltac:(nra) mid)).
  eexists _,_. exact (proj2 (proj2 (run T late))).
Qed.

Theorem prepare_counted (cut:LoopSurgery) (reshape:LongReshaping)
    p (hp:(2<=p)%nat) cap (hc:0<cap) :
    forall n C D,Decomposition n C D -> PreparedGraph p cap C.
Proof.
  induction n;intros C D dc.
  - exact (prepare_arcs reshape p hp C D dc cap hc).
  - destruct (decomposition_facts _ _ _ dc) as (fam & sub & contains).
    destruct (first_loop_cut p hp C fam D sub (contains ltac:(lia)))
       as (c & d & r & rot & result).
    pose proof (cutTime_pos p hp r (chosen_positive _ _ _ _ result)) as pos.
    pose proof (complete_run p hp _ (Rlt_le _ _ pos) _ (cut_transverse _ _ _ _ result)) as stage.
    destruct (cut p n C D c d r hp dc rot result stage) as [D' next].
    pose proof (IHn _ D' next) as rest.
    assert (rev:c*c+ -d* -d=1) by nra.
    refine (prepared_graph_prefix p cap _ _ _
      (prepared_graph_sim p cap _ 1 c (-d) ltac:(lra) rev rest)).
    eexists _,_. apply (stage_rotated_preimage _ _ _ _ _ (runWait (cutTime p r)) (cutTime p r+1/normalized p) rev).
    rewrite Ropp_involutive. exact (completed_stage _ _ _ stage).
Qed.

Theorem geometry_reduction : LoopSurgery -> LongReshaping -> GeometryStep.
Proof.
  intros cut reshape p C hp fam cap hc.
  destruct (count_loops C fam) as (n & D & dc).
  exact (prepare_counted cut reshape p hp cap hc n C D dc).
Qed.

Theorem smooth_curves_reduction : LoopSurgery -> LongReshaping -> SmoothCurves.
Proof.
  intros cut reshape. exact (smooth_curves_of_geometry (geometry_reduction cut reshape)).
Qed.
