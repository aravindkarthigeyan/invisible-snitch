(** The last long run. The pair (b0,G) is independent of the time T
    and separates all labels, even those put back on the negative axis.
    A single threshold makes the positive-root formula apply everywhere. *)
From Coq Require Import Reals Ranalysis5 Psatz Field.
From Snitch Require Export CompletedRun OrdinaryMotion BackOrdinary.
Local Open Scope R_scope.

Definition long_data p (z:Point) : Point :=
  (straightB p (fst z) (snd z),ordinaryG p (fst z) (snd z)).

Definition from_data p T (w:Point) :=
  let v:=normalized p in let b:=fst w-(1-v^2)*T in let G:=snd w in
  backPoint p G (backRoot (2*p-1) v (1-v) b G).

Definition longEnd p T z := from_data p T (long_data p z).
Definition longFront p T (C:Family) : Family :=
  fun w=>exists z,C z /\ w=longEnd p T z.
Definition past p T (z:Point) := remainingB p (fst z) (snd z) T<0.

Lemma front_bound p C (hc:GoodFamily 0 C) :
  exists M:R,0<=M /\ forall z,C z -> straightB p (fst z) (snd z)<=M.
Proof.
  induction hc as [C no|A B C a ho b ih di un].
  - exists 0. split; [lra|intros z hz;contradiction (no z hz)].
  - destruct ih as (m & pm & bound).
    destruct a as (P & l & r & hl & lr & hr & reg & kind & cv & _).
    set (f:=fun t=>remainingB p (X P t) (Y P t) 0).
    assert (cont:forall t,l<=t<=r -> continuity_pt f t).
    { intros t ht. destruct (proj1 reg 0%nat) as [cx cy].
      apply remainingB_cont;apply (corder_cont O);try assumption;lra. }
    destruct (continuity_ab_maj _ _ _ (Rlt_le _ _ lr) cont) as (t & top & _).
    exists (Rmax (f t) m). split; [eapply Rle_trans;[exact pm|apply Rmax_r]|].
    intros z hz. destruct (proj1 (un _) hz) as [mem|mem].
    + destruct (proj1 (cv _) mem) as (x & hx & ->).
      apply Rle_trans with (f t); [|apply Rmax_l]. specialize (top _ hx).
      unfold f,remainingB in top. rewrite !Rmult_0_r,!Rminus_0_r in top.
      unfold f,remainingB. rewrite Rmult_0_r,Rminus_0_r. exact top.
    + apply Rle_trans with m;[exact (bound _ mem)|apply Rmax_r].
Qed.

Lemma past_all p (hp:(2<=p)%nat) C (hc:GoodFamily 0 C) :
  exists T0,0<=T0 /\ forall T,T0<T -> forall z,C z -> past p T z.
Proof.
  destruct (front_bound p _ hc) as (m & pm & bound).
  set (k:=1-(normalized p)^2).
  assert (pos:0<k) by (unfold k;pose proof (normalized_range _ hp);nra).
  exists (m/k). split.
  - unfold Rdiv. apply Rmult_le_pos;[assumption|left;apply Rinv_0_lt_compat;assumption].
  - intros T far z hz. unfold past,remainingB. fold k.
    pose proof (bound z hz). assert (m/k*k=m) by (field;lra). nra.
Qed.

Lemma long_survivor p (hp:(2<=p)%nat) T z (late:past p T z) (safe:~struck p T z) :
    runEnd p T z=longEnd p T z.
Proof.
  destruct z as [x y]. unfold past in late. cbn [fst snd] in late.
  pose proof (normalized_range _ hp) as hv.
  assert (pos:0<length x y-x).
  { destruct (Req_dec y 0) as [->|nz].
    - assert (e:length x 0=Rabs x).
      { unfold length,length2. rewrite Rmult_0_l,Rplus_0_r. apply sqrt_Rsqr_abs. }
      destruct (Rlt_dec x 0).
      + rewrite e,Rabs_left by lra. lra.
      + exfalso. apply safe. split;[reflexivity|]. cbn [fst snd].
        unfold remainingB,straightB in late. rewrite e,Rabs_right in late by lra.
        assert ((1+normalized p)*(x-(1-normalized p)*T)<0) by nra.
        split; nra.
    - destruct (off_axis_length x y nz). nra. }
  apply ordinary_chart;[exact hp|exact pos|apply backRoot_pos|apply backRoot_eq];
    try lia;try lra;exact late.
Qed.

Lemma past_forward p (hp:(2<=p)%nat) T r (hr:0<r) (late:past p T (r,0)) :
    cutTime p r<T.
Proof.
  unfold past,remainingB,straightB in late. cbn [fst snd] in late.
  assert (e:length r 0=r).
  { unfold length,length2. replace (r*r+0*0) with (r^2) by ring.
    rewrite sqrt_pow2; lra. }
  rewrite e in late. pose proof (normalized_range _ hp).
  apply Rmult_lt_reg_l with (1-(normalized p)^2);[nra|].
  replace ((1-(normalized p)^2)*cutTime p r) with ((1+normalized p)*r)
      by (unfold cutTime; field;lra). lra.
Qed.

Lemma long_added p (hp:(2<=p)%nat) T r (hr:0<r) (late:past p T (r,0)) :
    radial 1 (longEnd p T (r,0))=(earlier_axial p T r-1,0).
Proof.
  set (G:=fun _ :R=>ordinaryG p r 0).
  set (K:=fun u=>backRoot (2*p-1) (normalized p) (1-normalized p)
     (remainingB p r 0 T) (G u)).
  pose proof (normalized_range _ hp) as hv.
  assert (hk:0<K 0) by (apply backRoot_pos; [lia|lra|lra|exact late]).
  assert (hz:G 0=0) by (unfold G,ordinaryG,Rdiv;ring).
  exact (proj2 (back_axis_formula p hp T r hr G K 0 hz hk
    (backRoot_eq (2*p-1) (normalized p) (1-normalized p) _ (G 0)
       ltac:(lia) (proj1 hv) ltac:(lra) late))).
Qed.

Lemma long_image p (hp:(2<=p)%nat) T C z q (late:past p T z)
    (mem:CompletedAt p T C z q) : q=radial 1 (longEnd p T z).
Proof.
  destruct mem as [hz [[safe ->]|(r & hr & -> & [[_ ->]|[stop _]])]].
  - unfold endAfter. now rewrite (long_survivor _ hp _ _ late safe).
  - symmetry. now apply long_added.
  - pose proof (past_forward _ hp _ _ hr late). lra.
Qed.

Lemma long_limit p (hp:(2<=p)%nat) T C (good:GoodFamily 0 C)
    z (hz:C z) (late:past p T z) :
    LimitLabel p T C z (radial 1 (longEnd p T z)).
Proof.
  destruct (completed_total p hp T C good z hz) as [q mem].
  rewrite <- (long_image _ hp _ _ _ _ late mem).
  exact (completed_limit p hp T C good z q mem).
Qed.

Theorem long_data_injective p (hp:(2<=p)%nat) C (good:GoodFamily 0 C) z w
    (hz:C z) (hw:C w) (eq:long_data p z=long_data p w) : z=w.
Proof.
  destruct (past_all _ hp _ good) as (T & pos & pastT).
  pose proof (pastT (T+1) ltac:(lra)) as late.
  pose proof (long_limit _ hp _ _ good _ hz (late z hz)) as a.
  pose proof (long_limit _ hp _ _ good _ hw (late w hw)) as b.
  unfold longEnd in a,b. rewrite eq in a.
  exact (limit_source_unique _ hp (T+1) ltac:(lra) C C z w _ a b).
Qed.

Theorem generic_long_run p (hp:(2<=p)%nat) C (hc:FamilyOfCurves C) :
    exists c d T0,c*c+d*d=1 /\ 0<=T0 /\
      let D:=Image 1 c d C in
      GoodFamily 0 D /\
      (forall x y,D x -> D y -> long_data p x=long_data p y -> x=y) /\
      forall T,T0<T ->
        (forall z,D z -> past p T z) /\
        (forall r,0<r -> D (r,0) -> BackCompletion p D T r) /\
        Stage (normalized p) C (Image 1 c (-d) (longFront p T D))
          (similar_path 1 c (-d) straight) T.
Proof.
  destruct (generic_family C hc 0 1 ltac:(lra)) as (u & v & _ & uv & _ & all).
  set (t:=(u+v)/2). assert (ht:u<t<v) by (unfold t;lra).
  destruct (axis_frame t) as (c & d & pos & eq & rot).
  pose proof (axis_family t c d pos eq rot C (all _ ht)) as good.
  set (D:=Image 1 c d C) in *.
  destruct (past_all p hp D good) as (T0 & ht0 & late).
  exists c,d,T0. split;[exact rot|]. split;[exact ht0|]. cbv zeta.
  split;[exact good|]. split;[exact (long_data_injective p hp D good)|].
  intros T far. specialize (late T far). split; [exact late|]. split.
  - intros r hr mem. exact (smooth_earlier _ hp _ good r hr mem T
      (past_forward p hp T r hr (late _ mem))).
  - apply (stage_rotated_preimage (normalized p) c (-d) _ _ straight T ltac:(nra)).
    rewrite Ropp_involutive.
    apply (stage_mono _ _ _ _ _ _ _ (straight_stage p hp T ltac:(lra) D)); [auto|].
    intros q (z & mem & safe & ->). exists z. split;[exact mem|].
    exact (long_survivor _ hp _ _ (late _ mem) safe).
Qed.
