(** A simultaneous resolution of the long-run profile on an arc.
    Extend the strict past inequality across both endpoints before
    applying the power change of parameter. This prevents a new
    positive-axis singularity in the smooth extension of the arc. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export ArcCompletion ProfileList OrdinaryProfile.
Local Open Scope R_scope.

Lemma past_near p T (P:Path) (sm:forall n,Corder n (X P) /\ Corder n (Y P))
    t (ht:0<t<1) (pastt:past p T (P t)) :
    exists d,0<d /\ forall x,Rabs(x-t)<d -> past p T (P x).
Proof.
  set (B:=fun x=>remainingB p (X P x) (Y P x) T).
  assert (cb:continuity_pt B t).
  { apply remainingB_cont.
    - exact (corder_cont _ _ (proj1 (sm O)) _ ht).
    - exact (corder_cont _ _ (proj2 (sm O)) _ ht). }
  change (B t<0) in pastt.
  destruct (crossing_cont B _ (-B t) cb ltac:(lra)) as (d & pos & close).
  exists d. split;[exact pos|]. intros x hx. change (B x<0).
  specialize (close x hx). apply Rabs_def2 in close. lra.
Qed.

Lemma past_parameters p (hp:(2<=p)%nat) T (ht:0<=T)
    P l r (hl:0<l) (lr:l<r) (hr:r<1) (reg:RegularParam l r P)
    (late:forall t,l<=t<=r -> past p T (P t))
    (hit:forall t,l<=t<=r -> Y P t=0 -> 0<=X P t ->
      l<t<r /\ 0<X P t /\ exists d,derivable_pt_lim (Y P) t d /\ d<>0) :
    exists q L U,ArcPower p T P l r q L U /\
          forall t,0<t<1 -> past p T (P (q t)).
Proof.
  assert (earlier:EarlierHits p T P l r).
  { intros t rng [zero [pos _]].
    destruct (hit _ rng zero pos) as (inner & px & der).
    split;[exact inner|]. split;[exact px|]. split;[|exact der].
    apply (past_forward p hp T _ px).
    change (Y P t=0) in zero. rewrite <-zero.
    change (past p T (fst (P t),snd (P t))).
    rewrite <-surjective_pairing. exact (late t rng). }
  destruct (past_near p T P (proj1 reg) l ltac:(lra) (late l ltac:(lra)))
      as (a & pa & left).
  destruct (past_near p T P (proj1 reg) r ltac:(lra) (late r ltac:(lra)))
      as (b & pb & right).
  destruct (arc_parameters_in p hp T ht P l r hl lr hr reg earlier
      (Rmin a b) ltac:(unfold Rmin;destruct Rle_dec;lra))
      as (q & L & U & param & near).
  exists q,L,U. split;[exact param|]. intros t ht'. specialize (near _ ht').
  pose proof (Rmin_l a b). pose proof (Rmin_r a b).
  destruct (Rlt_dec (q t) l);[apply left,Rabs_def1;lra|].
  destruct (Rlt_dec r (q t));[apply right,Rabs_def1;lra|].
  apply late;lra.
Qed.

Lemma profile_chart_positive p (hp:(2<=p)%nat) T (ht:0<=T) z
    (late:past p T z) (safe:~struck p T z) :
    0<length (fst z) (snd z)-fst z.
Proof.
  destruct z as [x y]. cbn [fst snd].
  destruct (Req_dec y 0) as [->|nz].
  - destruct (Rlt_dec x 0).
    + unfold length. pose proof (sqrt_pos (length2 x 0)). lra.
    + destruct (Req_dec x 0) as [->|nx].
      * exfalso. apply safe. unfold struck. cbn [fst snd]. split;[reflexivity|].
        pose proof (normalized_range _ hp). split; nra.
      * exfalso. apply safe. apply (axial_time p hp T x ltac:(lra)).
        left. exact (past_forward p hp T x ltac:(lra) late).
  - destruct (off_axis_length x y nz). nra.
Qed.

Lemma profile_label_velocity p T P l r q L U (param:ArcPower p T P l r q L U)
    (reg:RegularParam l r P) t (ht:L<=t<=U) (safe:~struck p T (P (q t))) :
    let B:=fun s=>P (q s) in
    exists u v,Velocity B t u v /\ 0<u*u+v*v.
Proof.
  intro B.
  pose proof (ap_bounds _ _ _ _ _ _ _ _ param).
  destruct (ap_regular _ _ _ _ _ _ _ _ param t ltac:(lra) safe) as (d & pos & der).
  destruct (proj2 reg _ (ap_map _ _ _ _ _ _ _ _ param t ht))
    as (u & v & [du dv] & speed).
  exists (u*d),(v*d). split.
  - split; [exact (derivable_pt_lim_comp _ _ _ _ _ der du)|
            exact (derivable_pt_lim_comp _ _ _ _ _ der dv)].
  - replace (u*d*(u*d)+v*d*(v*d)) with ((u*u+v*v)*d^2) by ring.
    apply Rmult_lt_0_compat;[exact speed|nra].
Qed.

Lemma profile_regular p (hp:(2<=p)%nat) m (hm:0<m) T (ht:0<=T)
    P l r q L U (param:ArcPower p T P l r q L U)
    (reg:RegularParam l r P)
    (late:forall t,0<t<1 -> past p T (P (q t))) :
    RegularParam L U (fun t=>profile p m (P (q t))).
Proof.
  set (B:=fun t=>P (q t)). set (Q:=fun t=>profile p m (B t)).
  pose proof (power_path_smooth _ _ _ _ _ _ _ _ param (proj1 reg)) as sm.
  assert (signed:forall t,0<t<1 -> struck p T (B t) ->
      (exists d,0<d /\ forall n,path_extension n Q t d) /\
      (exists dx dy,Velocity Q t dx dy /\ 0<dx*dx+dy*dy)).
  { intros t h caught.
    destruct (ap_hit _ _ _ _ _ _ _ _ param _ h caught)
      as (_ & pos & _ & g & sg & nz & form).
    exact (signed_profile p hp m hm B sm t h pos g sg nz form). }
  split.
  - intro n. apply path_extension_smooth. intros t h.
    destruct (arc_struck_dec p T (B t)) as [caught|safe].
    + destruct (proj1 (signed _ h caught)) as (d & pd & ext).
      exists d. split;[exact pd|exact (ext n)].
    + pose proof (profile_chart_positive p hp T ht _ (late t h) safe) as pos.
      destruct (ordinary_profile_smooth p hp m hm B sm t h pos) as (d & pd & ext).
      exists d. split;[exact pd|exact (ext n)].
  - intros t rng. pose proof (ap_bounds _ _ _ _ _ _ _ _ param).
    assert (h:0<t<1) by lra.
    destruct (arc_struck_dec p T (B t)) as [caught|safe].
    + exact (proj2 (signed _ h caught)).
    + pose proof (profile_chart_positive p hp T ht _ (late t h) safe) as pos.
      destruct (profile_label_velocity _ _ _ _ _ _ _ _ param reg t rng safe)
        as (u & v & vel & nz).
      exact (proj2 (ordinary_profile p hp m hm B sm t h pos u v vel nz)).
Qed.

Theorem arc_profile p (hp:(2<=p)%nat) m (hm:0<m) T (ht:0<=T)
    (A:Family) P l r (hl:0<l) (lr:l<r) (hr:r<1)
    (reg:RegularParam l r P) (arc:IsArc l r P)
    (trace:forall z,A z <-> exists t,l<=t<=r /\ z=P t)
    (pastA:forall z,A z -> past p T z)
    (inj:forall z w,A z -> A w -> long_data p z=long_data p w -> z=w)
    (hit:forall t,l<=t<=r -> Y P t=0 -> 0<=X P t ->
      l<t<r /\ 0<X P t /\ exists d,derivable_pt_lim (Y P) t d /\ d<>0) :
    ArcTrace (fun z=>exists w,A w /\ z=profile p m w).
Proof.
  assert (mem:forall t,l<=t<=r -> A (P t)).
  { intros t h. apply trace. now exists t. }
  destruct (past_parameters p hp T ht P l r hl lr hr reg (fun t h=>pastA _ (mem _ h)) hit)
    as (q & L & U & param & late).
  pose proof (ap_map _ _ _ _ _ _ _ _ param) as mapped.
  destruct (ap_bounds _ _ _ _ _ _ _ _ param) as (pl & span & right).
  exists (fun t=>profile p m (P (q t))),L,U.
  split;[exact pl|]. split;[exact span|]. split;[exact right|].
  split;[exact (profile_regular p hp m hm T ht _ _ _ _ _ _ param reg late)|].
  split.
  - intros x y hx hy same.
    pose proof (mapped _ hx) as rx. pose proof (mapped _ hy) as ry.
    pose proof (inj _ _ (mem _ rx) (mem _ ry)
      (profile_injective p hp m hm _ _ same)) as eq.
    pose proof (arc _ _ rx ry eq). pose proof (ap_strict _ _ _ _ _ _ _ _ param) as up.
    destruct (Rtotal_order x y) as [lt|[e|gt]];
      [specialize (up x y lt)| |specialize (up y x gt)];lra.
  - intro z. split.
    + intros (w & hw & ->). destruct (proj1 (trace _) hw) as (t & rng & ->).
      destruct (ap_cover _ _ _ _ _ _ _ _ param t rng) as (s & hs & <-).
      now exists s.
    + intros (s & hs & ->). exists (P (q s)).
      exact (conj (mem _ (mapped _ hs)) eq_refl).
Qed.
