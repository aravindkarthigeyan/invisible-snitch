(** A geometric sufficient condition with no pursuit or ODE hypotheses.
    A list of straight runs and waits acts on sets of relative positions.
    Durations use the normalized speed. Every test is on initial points,
    explicit coordinate maps, or the final small graph. *)
From Coq Require Import Reals Psatz Field List.
From Snitch Require Export StraightRun SimilarStage Sharper.
Import ListNotations.
Local Open Scope R_scope.

Inductive Move :=
| Run (c d T:R)   (* direction (c,d), duration T *)
| Wait (T:R).

Definition valid (w:Move) :=
  match w with
  | Run c d T => c*c+d*d=1 /\ 0<=T
  | Wait T => 0<=T
  end.

Definition duration (w:Move) :=
  match w with Run _ _ T | Wait T => T end.

Definition advance (p:nat) (C:Family) (w:Move) : Family :=
  match w with
  | Run c d T => Image 1 c d (afterRun p T (Image 1 c (-d) C))
  | Wait T => expanded (normalized p*T) C
  end.

Fixpoint positions (p:nat) (C:Family) (l:list Move) : Family :=
  match l with
  | [] => C
  | w::r => positions p (advance p C w) r
  end.

Fixpoint totalTime (l:list Move) : R :=
  match l with [] => 0 | w::r => duration w + totalTime r end.

Definition leg (w:Move) : Path :=
  match w with
  | Run c d _ => similar_path 1 c d straight
  | Wait _ => fun _=>origin
  end.

Fixpoint route (l:list Move) : Path :=
  match l with
  | [] => fun _=>origin
  | w::r => joined (duration w) (leg w (duration w)) (leg w) (route r)
  end.

Lemma move_stage p (hp:(2<=p)%nat) C w (hw:valid w) :
    Stage (normalized p) C (advance p C w) (leg w) (duration w).
Proof.
  destruct w as [c d T|T]; cbn [valid advance leg duration] in *.
  - destruct hw as [h ht]. apply stage_rotated_preimage; [exact h|].
    apply straight_stage; assumption.
  - apply wait_stage; [exact (proj1 (normalized_range _ hp))|exact hw].
Qed.

Theorem route_stage p (hp:(2<=p)%nat) C l (hl:Forall valid l) :
    Stage (normalized p) C (positions p C l) (route l) (totalTime l).
Proof.
  revert C. induction hl; intro C; [apply stage_zero|].
  exact (stage_compose _ _ _ _ _ _ _ _ (move_stage _ hp C _ H) (IHhl _)).
Qed.

Definition Lands (p:nat) (e:R) (C:Family) (l:list Move)
    (s c d:R) (f0:R->R) :=
  Forall valid l /\ 0<s /\ c*c+d*d=1 /\ SmallLipGraph p e f0 /\
  forall z, positions p C l z -> Image s c d (Graph f0) z.

Theorem landing_stage p (hp:(2<=p)%nat) e C l s c d f0
    (h:Lands p e C l s c d f0) :
    Stage (normalized p) C (Image s c d (Graph f0)) (route l) (totalTime l).
Proof.
  destruct h as [hl [_ [_ [_ sub]]]].
  exact (stage_mono _ _ _ _ _ _ _ (route_stage _ hp C l hl) (fun _ h=>h) sub).
Qed.

Theorem finite_landing_capture (p:nat) (hp:(2<=p)%nat) delta (hd:0<delta) :
    exists e, 0<e /\ forall C l s c d f0, Lands p e C l s c d f0 ->
    forall v, 0<v<=normalized p ->
    exists T, 0<T<=(totalTime l+s*INR p*(1+delta))*normalized p/v /\ ExactBy v C T.
Proof.
  destruct (near_optimal_sweep p hp delta hd) as [e [he sweep]].
  exists e. split; [exact he|]. intros C l s c d f0 land v hv.
  pose proof (landing_stage _ hp _ _ _ _ _ _ _ land) as stage.
  destruct land as [_ [hs [rot [hf _]]]].
  destruct (sweep _ hf) as [t [bounds w]].
  pose proof (splice_within _ _ _ _ _ _ stage (similar_wins_within s c d hs rot _ _ _ w)) as win.
  set (V:=normalized p) in *. pose proof (proj1 (proj2 (proj1 stage))) as hn.
  pose proof (lt_1_INR p hp) as hi.
  pose proof (retime_cancel V v ltac:(lra)) as can.
  assert (hk:0<v/V<=1) by (split;nra).
  pose proof (retime_win _ _ _ _ hk win) as slowed. rewrite can in slowed.
  exists ((totalTime l+s*t)/(v/V)). split; [|apply exact_by;[lra|exact slowed]].
  split; [apply Rdiv_lt_0_compat; nra|].
  apply (Rmult_le_reg_r (v/V)); [lra|].
  replace ((totalTime l+s*t)/(v/V)*(v/V)) with (totalTime l+s*t) by (field;lra).
  replace ((totalTime l+s*INR p*(1+delta))*V/v*(v/V))
    with (totalTime l+s*INR p*(1+delta)) by (field;lra).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ hs) (proj2 bounds)). nra.
Qed.

(** This stronger geometric target asks only about sets and finite
    lists of real parameters. We do not assert that the lists exist. *)
Definition FiniteLanding :=
  forall p (C:Family), (2<=p)%nat -> FamilyOfCurves C ->
    forall e:R, 0<e -> exists l s c d f0, Lands p e C l s c d f0.

Theorem smooth_curves_of_finite_landing : FiniteLanding -> SmoothCurves.
Proof.
  intros land C v hc hv.
  destruct (choose_integer_speed v hv) as [p [hp [_ [h _]]]].
  destruct (finite_landing_capture p hp 1 Rlt_0_1) as [e [he sweep]].
  destruct (land p C hp hc e he) as [l [s [c [d [f0 cert]]]]].
  destruct (sweep _ _ _ _ _ _ cert v (conj (proj1 hv) h)) as [T [_ [H [adm w]]]].
  exists T,H. split; [exact adm|]. intros x hx.
  destruct (w x hx) as [S [b [hb [hit _]]]]. now exists S,b.
Qed.
