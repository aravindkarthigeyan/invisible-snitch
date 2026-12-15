(** Physical approximation with a fixed correspondence of labels.
    The initial profiles must be the actual data from the long run.
    Every label must stay alive during reshaping. *)
From Coq Require Import Reals List Psatz.
From Snitch Require Export LongRun RobustLanding.
Local Open Scope R_scope.

Definition profile p m z : Point :=
  let w:=long_data p z in (-m*snd w,m*fst w/(1-normalized p)).

Definition Profiles p (E:Family) m L :=
  0<m /\ forall w,far_family 0 L w <-> exists z,E z /\ w=profile p m z.

Definition Tracks p (E:Family) m k tau e T R0 s a b H duration A B :=
  let W:=shear_arc k A in
  arc_close (p+3) e (short_arc (exp (-tau)) W) B /\
  forall u z,0<=u<=1 -> E z ->
    let x:=short_param 1 W u in
    profile p m z=(0+ax A x,ay A x) ->
    survives (normalized p) duration H (longEnd p T z)
      (similarity s a b (R0+ax B u,ay B u)).

Definition TrackedMotion p E m L k tau e T R0 B s a b :=
  exists H duration,Admissible H duration /\
    (forall t,0<=t<=duration -> ContinuousAt H t) /\
    Forall2 (Tracks p E m k tau e T R0 s a b H duration) L B.

Lemma tracking_cover {A B:Type} (rel:A->B->Prop) L K (h:Forall2 rel L K) x
    (hx:In x L) : exists y, In y K /\ rel x y.
Proof.
  induction h as [|u v L K edge rest ih].
  - contradiction.
  - destruct hx as [<-|mem].
    + exists v. split;[left;reflexivity|exact edge].
    + destruct (ih mem) as [y [inside r]]. exists y. split;[right;exact inside|exact r].
Qed.

Theorem tracked_preparation p E m L k tau e T R0 B s a b
    (prof:Profiles p E m L) (motion:TrackedMotion p E m L k tau e T R0 B s a b) :
  Forall2 (arc_close (p+3) e) (short_target k tau L) B /\
  Prepared (normalized p) (longFront p T E) (Image s a b (far_family R0 B)).
Proof.
  destruct motion as (H & duration & adm & cont & pairs).
  destruct prof as [pos eq]. split.
  - clear eq. induction pairs as [|A B L K pair rest ih].
    + constructor.
    + constructor;[exact (proj1 pair)|exact ih].
  - exists H,duration. split;[exact adm|]. split;[exact cont|].
    intros w (z & mem & ->).
    destruct (proj2 (eq (profile p m z)) (ex_intro _ z (conj mem eq_refl)))
      as (A & inside & x & hx & matchx).
    destruct (tracking_cover _ _ _ pairs A inside) as (D & card & track).
    destruct (short_param_onto 1 (shear_arc k A) x Rlt_0_1 hx) as (u & hu & arg).
    pose proof (proj2 track u z hu mem) as label. cbv zeta in label. rewrite arg in label.
    destruct (label matchx) as (S & init & continuous & alive & outward & target).
    right. exists S. split; [exact init|]. split; [exact continuous|].
    split; [exact alive|]. split; [exact outward|].
    exists (R0+ax D u,ay D u). split; [|exact target].
    exists D. split; [exact card|now exists u].
Qed.
