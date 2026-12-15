(** A quantitative exit criterion for approximation. Choose a single
    shear, finite time and positive error tolerance before any physical
    approximation is supplied. Every sufficiently distant approximation
    within that tolerance admits exact capture. *)
From Coq Require Import Reals List Psatz.
From Snitch Require Export FarLanding ShearShorten.
Local Open Scope R_scope.

Definition InitialFrames j (L:list FarArc) :=
  NoDup L /\
  (forall A,In A L -> finite_norm j (ax A) /\ finite_norm j (ay A) /\
      exists dx dy,derivable_pt_lim (ax A) 0 dx /\
         derivable_pt_lim (ay A) 0 dy /\ 0<dx*dx+dy*dy) /\
  (forall A B,In A L -> In B L -> A<>B -> (ax A 0,ay A 0)<>(ax B 0,ay B 0)).

Definition short_target k T L :=
  map (short_arc (exp (-T))) (map (shear_arc k) L).

Theorem robust_landing p (hp:(2<=p)%nat) cap (hc:0<cap) L
    (init:InitialFrames (p+3) L) :
  exists k T e Rmin,0<T /\ 0<e /\
    forall R0 B,Rmin<=R0 ->
      Forall2 (arc_close (p+3) e) (short_target k T L) B ->
      PreparedGraph p cap (far_family R0 B).
Proof.
  destruct init as (nd & reg & sep).
  destruct (shear_shorten_stable (p+3) ltac:(lia) L nd reg sep)
    as (k & T & M & g & e & pt & hm & pg & pe & _ & good).
  destruct (far_landing p hp cap hc (M+1) (g/2) ltac:(lra) ltac:(lra))
    as [Rmin result].
  exists k,T,e,Rmin. split;[exact pt|]. split;[exact pe|].
  intros R0 B far near. exact (result _ far B (good B near)).
Qed.

Theorem robust_exact_capture v (hv:0<v<1) :
  exists p,(2<=p)%nat /\ INR p-1<1/(1-v)<=INR p /\
  forall L, InitialFrames (p+3) L ->
    exists k T e Rmin,0<T /\ 0<e /\
    forall R0 B,Rmin<=R0 ->
      Forall2 (arc_close (p+3) e) (short_target k T L) B ->
      exists deadline,ExactBy v (far_family R0 B) deadline.
Proof.
  destruct (preparation_suffices v hv) as (p & cap & hp & ceil & hc & capture).
  exists p. split;[exact hp|]. split;[exact ceil|]. intros L init.
  destruct (robust_landing p hp cap hc L init) as (k & T & e & Rmin & pt & pe & land).
  exists k,T,e,Rmin. split;[exact pt|]. split;[exact pe|].
  intros R0 B far near. exact (capture _ (land _ _ far near)).
Qed.

