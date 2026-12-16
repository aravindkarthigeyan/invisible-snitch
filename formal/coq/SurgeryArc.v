(** The same intrinsic crossing test supplies the input for both the
    finite-time front and the limiting long-run profile. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export SurgeryMotion Intrinsic ProfileArc.
Local Open Scope R_scope.

Lemma regular_crossings E (good:GoodFamily 0 E) (avoid:~E origin) A B
    (tail:FamilyOfCurves B) (sp:SplitFamily E A B) P l r (lr:l<r)
    (reg:RegularParam l r P) (arc:IsArc l r P)
    (trace:forall z,A z <-> exists t,l<=t<=r /\ z=P t)
    t (ht:l<=t<=r) (yz:Y P t=0) (ge:0<=X P t) :
    l<t<r /\ 0<X P t /\ exists v,derivable_pt_lim (Y P) t v /\ v<>0.
Proof.
  assert (sub:forall s,l<=s<=r -> E (P s)).
  { intros s hs. apply (proj2 sp). left. apply trace. now exists s. }
  assert (eq:P t=(X P t,0)) by (rewrite <-yz;apply surjective_pairing).
  assert (pos:0<X P t).
  { destruct (Req_dec (X P t) 0) as [zero|ne];[|lra].
    pose proof (sub t ht) as m. rewrite eq,zero in m. exact (False_rect _ (avoid m)). }
  split.
  - exact (intrinsic_interior E good A B tail (proj1 sp) (proj2 sp)
      P l r lr reg arc trace t ht _ pos eq).
  - split;[exact pos|]. destruct (proj2 reg _ ht) as (x & y & (dx & dy) & speed).
    exists y. split;[exact dy|]. exact (intrinsic_transverse E good P l r lr reg sub t ht _ pos eq y dy).
Qed.

Theorem earlier_arc p (hp:(2<=p)%nat) E (good:GoodFamily 0 E) (avoid:~E origin)
    d (hd:0<d) (stage:CompletedStage p (cutTime p d) E) A B
    (tail:FamilyOfCurves B) (sp:SplitFamily E A B) (arc:ArcTrace A) (miss:~A (d,0)) :
    ArcTrace (completedFront p (cutTime p d) A).
Proof.
  destruct arc as (P & l & r & hl & lr & hr & reg & shape & trace).
  assert (sub:forall z,A z -> E z) by (intros z az;apply (proj2 sp);auto).
  refine (arc_complete p hp _ (Rlt_le _ _ (cutTime_pos p hp _ hd)) E stage A sub
    P l r hl lr hr reg shape trace _).
  intros t ht [yz [ge le]].
  destruct (regular_crossings E good avoid A B tail sp P l r lr reg shape trace t ht yz ge)
    as (inside & pos & trans).
  refine (conj inside (conj pos (conj _ trans))).
  pose proof (normalized_range p hp).
  change (X P t <= (1-normalized p)*cutTime p d) in le.
  replace ((1-normalized p)*cutTime p d) with d in le by (unfold cutTime;field;lra).
  assert (ne:X P t<>d).
  { intro eq. apply miss. apply trace. exists t. split;[assumption|].
    change (Y P t=0) in yz. rewrite <-eq,<-yz. symmetry. apply surjective_pairing. }
  unfold cutTime,Rdiv. apply Rmult_lt_compat_r;[apply Rinv_0_lt_compat|];lra.
Qed.

Theorem embedded_profiles p (hp:(2<=p)%nat) E D (arc:Decomposition O E D)
    (good:GoodFamily 0 E) m (hm:0<m) :
    exists L,Profiles p E m L /\ SmoothList L /\ InitialFrames (p+3) L.
Proof.
  pose proof (long_data_injective p hp E good) as inj.
  apply (profile_list p hp E D arc m hm inj).
  intros A B tail sp (P & l & r & hl & lr & hr & reg & shape & trace).
  destruct (past_all p hp E good) as (b & pos & late).
  assert (sub:forall z,A z -> E z) by (intros z az;apply (proj2 sp);auto).
  pose proof (curves_exclude_origin _ (proj1 (decomposition_facts _ _ _ arc))) as avoid.
  refine (arc_profile p hp m hm (b+1) ltac:(lra) A P l r hl lr hr reg shape trace _ _ _).
  - intros z az. apply late;[lra|now apply sub].
  - intros z w az aw eq. exact (inj z w (sub z az) (sub w aw) eq).
  - exact (regular_crossings E good avoid A B tail sp P l r lr reg shape trace).
Qed.
