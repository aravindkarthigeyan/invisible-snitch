(** Axial labels on a rightward unit-speed run. A label ahead of
    the pursuer recedes until time x/(1-v). A label behind it moves
    to the left and cannot be reached on this run. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model ChartMotion Speed Uniqueness.
Local Open Scope R_scope.

Lemma straight_admissible T (ht:0<=T) : Admissible straight T.
Proof.
  split; [reflexivity|]. split; [assumption|].
  intros s t _ _ _. unfold sqdist,straight,length2. cbn [fst snd]. nra.
Qed.

Lemma straight_cont t : ContinuousAt straight t.
Proof.
  split.
  - exact (cont_d _ _ _ (derivable_pt_lim_id t)).
  - exact (cont_d _ _ _ (derivable_pt_lim_const 0 t)).
Qed.

Definition axisEnd (v T x:R) : Point :=
  (if Rlt_dec x 0 then x-(1+v)*T else x-(1-v)*T,0).

Theorem axis_hit v T x (hv:0<v<1) (ht:0<=T) (hx:0<=x<=(1-v)*T) :
  exists S b, b<=T /\ FirstHit v straight S (x,0) b.
Proof.
  exists (flee_right v x), (x/(1-v)). split.
  - pose proof (retime_cancel (1-v) x ltac:(lra)). nra.
  - exact (segment_hit _ _ (proj2 hv) (proj1 hx)).
Qed.

Lemma behind_outward v x t (hv:0<v) (hx:x<0) (ht:0<=t) :
  Outward v straight (flee_right (-v) x) t.
Proof.
  set (d:=x+ -v*t-t).
  assert (neg:d<0) by (unfold d; nra).
  change (Velocity (flee_right (-v) x) t
    (v*d/length d (0-0)) (v*(0-0)/length d (0-0))).
  assert (l:length d (0-0) = -d).
  { unfold length, length2. replace (d*d+(0-0)*(0-0)) with (Rsqr (-d))
       by (unfold Rsqr; ring). apply sqrt_Rsqr; lra. }
  rewrite l. replace (v*d/ -d) with (-v) by (field; lra).
  replace (v*(0-0)/ -d) with 0 by (field; lra). apply flee_velocity.
Qed.

Theorem axis_survivor v T x (hv:0<v<1) (ht:0<=T) (hx:~(0<=x<=(1-v)*T)) :
    exists S:Path, S 0=(x,0) /\
      (forall t, 0<=t<=T -> ContinuousAt S t) /\
      (forall t, 0<=t<=T -> S t <> straight t) /\
      (forall t, 0<t<T -> Outward v straight S t) /\
      (X S T - X straight T, Y S T - Y straight T)=axisEnd v T x.
Proof.
  unfold axisEnd. destruct (Rlt_dec x 0) as [xb|xf].
  - exists (flee_right (-v) x).
    split; [unfold flee_right; f_equal; ring|]. split.
    + intros t _. destruct (flee_velocity (-v) x t) as [dx dy].
      split; [exact (cont_d _ _ _ dx)|exact (cont_d _ _ _ dy)].
    + split.
      * intros t ht' he. unfold flee_right,straight in he. inversion he. nra.
      * split.
        -- intros t ht'. apply behind_outward; lra.
        -- unfold X,Y,straight,flee_right. cbn [fst snd]. f_equal; ring.
  - pose proof (retime_cancel (1-v) x ltac:(lra)).
    assert (later:T<x/(1-v)) by nra.
    destruct (segment_hit v x (proj2 hv) ltac:(lra)) as [init [_ [cs [miss [out _]]]]].
    exists (flee_right v x). split; [assumption|]. split.
    + intros t h. apply cs; lra.
    + split.
      * intros t h. apply miss; lra.
      * split.
        -- intros t h. apply out; lra.
        -- unfold X,Y,straight,flee_right. cbn [fst snd]. f_equal; ring.
Qed.

(** Completeness of the axial classification, even for a different
    candidate ODE solution. *)
Theorem axis_hit_iff v T x (hv:0<v<1) (ht:0<=T) :
    (exists S b, b<=T /\ FirstHit v straight S (x,0) b) <->
    0<=x<=(1-v)*T.
Proof.
  split; [|apply axis_hit; assumption].
  intros [S [b [hb hit]]].
  destruct (Rle_dec 0 x) as [hx|hx].
  - pose proof (segment_hit v x (proj2 hv) hx) as other.
    set (T':=Rmax T (x/(1-v))).
    assert (tt:T<=T') by apply Rmax_l.
    assert (xt:x/(1-v)<=T') by apply Rmax_r.
    pose proof (unique_hit_time _ _ _ _ _ _ _ _ (Rlt_le _ _ (proj1 hv))
      (straight_admissible T' ltac:(lra)) (Rle_trans _ _ _ hb tt) xt hit other).
    pose proof (retime_cancel (1-v) x ltac:(lra)). split; nra.
  - exfalso.
    destruct (axis_survivor v T x hv ht ltac:(lra)) as [U [init [cu [nu [ou _]]]]].
    exact (cannot_avoid_hit _ _ _ _ _ _ _ (Rlt_le _ _ (proj1 hv))
      (straight_admissible _ ht) hb hit init (fun t h=>cu t ltac:(lra))
      (fun t h=>ou t ltac:(lra)) (fun t h=>nu t ltac:(lra))).
Qed.
