(** The completed set after a transverse run and a wait. This is an
    explicit finite enlargement of the true survivor set. Every added
    point has a witness by genuine survivors. *)
From Coq Require Import Reals Psatz Field List Classical_Prop.
From Snitch Require Export BackCompletion CutArcs CompletedSeparation.
Local Open Scope R_scope.

Definition AddedAt p T r q :=
  (cutTime p r<T /\ q=(earlier_axial p T r-1,0)) \/
  (cutTime p r=T /\ exists s,s*s=1 /\ q=cut_end (normalized p) s).

Definition CompletedAt p T (C:Family) z q :=
  C z /\ ((~struck p T z /\ q=endAfter p T z) \/
           exists r,0<r /\ z=(r,0) /\ AddedAt p T r q).

Definition completedFront p T C : Family := fun q=>exists z,CompletedAt p T C z q.

Lemma axial_time p (hp:(2<=p)%nat) T r (hr:0<r) :
    struck p T (r,0) <-> cutTime p r<=T.
Proof.
  pose proof (normalized_range _ hp).
  unfold struck,cutTime. cbn [fst snd].
  assert (e:r/(1-normalized p)*(1-normalized p)=r) by (field;lra).
  split.
  - intros [_ [_ h]]. apply Rmult_le_reg_r with (1-normalized p);lra.
  - intro h. split; [reflexivity|]. split; [lra|nra].
Qed.

Lemma added_limit p (hp:(2<=p)%nat) T C (good:GoodFamily 0 C) r
    (hr:0<r) (hit:C (r,0)) q (added:AddedAt p T r q) :
    LimitLabel p T C (r,0) q.
Proof.
  destruct (axis_chart C good r hr hit)
    as (P & t & dx & dy & delta & (hx & hy) & ny & x0 & y0 & pd & inside).
  destruct added as [[late ->]|[<- (s & hs & ->)]].
  - destruct (transverse_sides_near (Y P) t dy hy ny y0 1 ltac:(ring) delta pd)
      as [u [hu live]].
    pose proof (continuity_seq _ u t (cont_d _ _ _ hx) hu) as cxu.
    pose proof (continuity_seq _ u t (cont_d _ _ _ hy) hu) as cyu.
    rewrite x0 in cxu. rewrite y0 in cyu.
    exists (fun n=>(X P (u n),Y P (u n))). split.
    + intro n. destruct (live n) as [near [nz _]].
      split; [exact (inside _ near)|intros [z _];exact (nz z)].
    + split; [exact (conj cxu cyu)|].
      exact (earlier_side_limit p hp r hr T late (fun n=>X P (u n))
        (fun n=>Y P (u n)) cxu cyu (fun n=>proj1 (proj2 (live n)))).
  - apply cut_limit_label;try assumption.
    rewrite <-x0. exact (reached_side p hp C _ _ _ _ _ hx hy ny y0 ltac:(lra)
      _ pd inside s hs).
Qed.

Lemma completed_limit p (hp:(2<=p)%nat) T C (good:GoodFamily 0 C) z q
    (mem:CompletedAt p T C z q) : LimitLabel p T C z q.
Proof.
  destruct mem as [hz [[ns ->]|(r & pos & -> & added)]].
  - apply survivor_limit;assumption.
  - now apply added_limit.
Qed.

Lemma completed_total p (hp:(2<=p)%nat) T C (good:GoodFamily 0 C) z
    (hz:C z) : exists q,CompletedAt p T C z q.
Proof.
  destruct (classic (struck p T z)) as [hit|surv].
  - assert (nz:~C origin).
    { clear hz hit. induction good as [C empty|A B C a no b ih dis un].
      - apply empty.
      - intro h. destruct (proj1 (un _) h);contradiction. }
    destruct z as [r y]. destruct hit as [eq [pos stop]]. cbn [fst snd] in *.
    subst y. assert (hr:0<r).
    { destruct (Req_dec r 0);[subst;contradiction|lra]. }
    assert (time:cutTime p r<=T) by
      (apply axial_time;[exact hp|exact hr|exact (conj eq_refl (conj pos stop))]).
    destruct (Rle_lt_or_eq_dec _ _ time) as [early|atEnd].
    + exists (earlier_axial p T r-1,0). split; [exact hz|].
      right. exists r. split; [exact hr|]. split;[reflexivity|left;auto].
    + exists (cut_end (normalized p) 1). split; [exact hz|].
      right. exists r. split; [exact hr|]. split; [reflexivity|right].
      split; [exact atEnd|]. exists 1. split;[ring|reflexivity].
  - exists (endAfter p T z). split; [exact hz|left;auto].
Qed.

Definition auxiliary p T (C:Family) : Family :=
  fun q=>exists r,0<r /\ C (r,0) /\ AddedAt p T r q.

Lemma finite_auxiliary p T C (good:GoodFamily 0 C) :
  exists L, NoDup L /\ forall q, In q L <-> auxiliary p T C q.
Proof.
  destruct (crossings_exact _ _ good) as [L [_ cover]].
  set (E:=(cut_end (normalized p) 1)::(cut_end (normalized p) (-1))::
     map (fun z:Point=>(earlier_axial p T (fst z)-1,0)) L).
  destruct (trim_cover (auxiliary p T C) E) as [K [nd eq]].
  exists K. split; [exact nd|]. intro q. rewrite eq.
  split; [tauto|]. intro h. split; [|exact h].
  destruct h as (r & hr & mem & [[_ ->]|[_ (s & hs & ->)]]).
  - right. right. apply in_map_iff. exists (r,0). split; [reflexivity|].
    apply cover. split; [exact mem|]. unfold OnRay. cbn. split; lra.
  - assert (s=1 \/ s= -1) by nra. destruct H;subst;[left|right;left];reflexivity.
Qed.

Lemma completed_decomposition p (hp:(2<=p)%nat) T (ht:0<=T) C q :
  completedFront p T C q <-> postWait p T C q \/ auxiliary p T C q.
Proof.
  rewrite (postWait_iff _ hp _ ht C q). split.
  - intros (z & mem & [[ns eq]|(r & hr & -> & added)]).
    + left. now exists z.
    + right. now exists r.
  - intros [(z & mem & ns & eq)|(r & hr & mem & added)].
    + exists z. split; [exact mem|left;auto].
    + exists (r,0). split; [exact mem|right;now exists r].
Qed.

Record CompletedStage p T C : Prop := {
  completed_stage : Stage (normalized p) C (completedFront p T C)
    (runWait T) (T+1/normalized p);
  source_covered : forall z,C z -> exists q,CompletedAt p T C z q;
  front_separated : forall z w q u,
    CompletedAt p T C z q -> CompletedAt p T C w u -> sqdist z w<=sqdist q u;
  front_range : forall q,completedFront p T C q -> 1<=length (fst q) (snd q);
  front_finite_addition : exists L,NoDup L /\
    (forall q,completedFront p T C q <-> postWait p T C q \/ In q L) /\
    (forall q,In q L -> ~postWait p T C q);
  addition_charts : forall r q,0<r -> C (r,0) -> AddedAt p T r q ->
    ((cutTime p r<T /\ BackCompletion p C T r) \/
     (cutTime p r=T /\ StopCompletion p C r))
}.

Theorem complete_run p (hp:(2<=p)%nat) T (ht:0<=T) C (good:GoodFamily 0 C) :
    CompletedStage p T C.
Proof.
  constructor.
  - apply (stage_mono _ _ _ _ _ _ _ (run_wait_stage p hp T ht C)); [auto|].
    intros q h. apply (completed_decomposition _ hp _ ht). now left.
  - exact (completed_total p hp T C good).
  - intros z w q u a b. apply (completed_separation _ hp _ ht C C);
      now apply completed_limit.
  - intros q [z mem]. exact (completed_range _ hp _ ht _ _ _
      (completed_limit _ hp _ _ good _ _ mem)).
  - destruct (finite_auxiliary p T C good) as [L [nd spec]].
    exists L. split;[exact nd|]. split.
    + intro q. rewrite (spec q). apply completed_decomposition;assumption.
    + intros q hin. destruct (proj1 (spec q) hin) as (r & hr & mem & add).
      apply (caught_limit_fresh _ hp _ ht C C (r,0) q);
        [apply (proj2 (axial_time p hp T r hr)); destruct add as [[l _]|[l _]];lra|].
      exact (added_limit _ hp _ _ good _ hr mem q add).
  - intros r q hr mem [[lt _]|[eq _]].
    + left. split;[exact lt|now apply smooth_earlier].
    + right. split;[exact eq|now apply smooth_stop].
Qed.
