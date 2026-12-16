(** The sharp upper speed, with no regularity or closedness required
    of a subset of an admissible family. The origin may be added. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export Capture.
Local Open Scope R_scope.

Theorem covered_capture (C E:Family) (v:R) (family:FamilyOfCurves C)
    (cover:forall x,E x -> C x \/ x=origin) (hv:0<v<1) :
    exists T,ExactBy v E T.
Proof.
  destruct (smooth_curves C v family hv) as (T & H & adm & hit).
  exists T. apply exact_by;[lra|]. exists H. split;[assumption|].
  intros z hz. destruct (cover _ hz) as [inside| ->];[now apply hit|].
  exists (fun _=>origin),0. exact (conj (proj1 (proj2 adm)) (origin_hit v H (proj1 adm))).
Qed.

Theorem needs_speed_advantage (E:Family) v (outside:exists x,E x /\ x<>origin)
    (win:Wins v E) : v<1.
Proof.
  destruct outside as ([x y] & mem & ne).
  destruct win as (T & H & adm & all).
  destruct (all _ mem) as (S & b & time & hit).
  pose proof (necessary_time _ _ _ _ _ _ adm time hit) as bound.
  pose proof (proj1 (proj2 hit)) as pb.
  assert (positive:0<sqdist (x,y) origin).
  { unfold sqdist,length2,origin. cbn [fst snd]. rewrite !Rminus_0_r.
    destruct (Req_dec x 0) as [->|nx];[|nra].
    assert (y<>0) by (intro;subst;contradiction). nra. }
  pose proof (sqrt_lt_R0 _ positive). nra.
Qed.

Theorem sharp_threshold (C E:Family) v (family:FamilyOfCurves C)
    (cover:forall x,E x -> C x \/ x=origin)
    (outside:exists x,E x /\ x<>origin) (hv:0<v) :
    (exists T,ExactBy v E T) <-> v<1.
Proof.
  split.
  - intros (T & H & adm & hits). apply (needs_speed_advantage E v outside).
    exists T,H. split;[assumption|]. intros x hx.
    destruct (hits _ hx) as (S & b & time & hit & _). now exists S,b.
  - intro h. exact (covered_capture C E v family cover (conj hv h)).
Qed.
