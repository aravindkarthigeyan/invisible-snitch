(** Signed straight runs for arbitrary initial labels, curves.tex 103-135.
    The inverse k is evaluated at arbitrary real b/A. In particular the
    construction continues past b=0 for every nonaxial label. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export Model ChartMotion ChartInverse Curved SignedChart
  GlobalInverse Offset Axis Waiting Prefix.
From Snitch Require Import Uniqueness.
Local Open Scope R_scope.

Definition flipY (s:R) (S:Path) : Path := fun t => (X S t,s*Y S t).
Lemma flip_cont s S t (hc:ContinuousAt S t) : ContinuousAt (flipY s S) t.
Proof. exact (conj (proj1 hc) (continuity_pt_scal _ s _ (proj2 hc))). Qed.

Lemma flip_motion v s S t (hs:s*s=1) (law:Outward v straight S t) :
    Outward v straight (flipY s S) t.
Proof.
  assert (hl:length (X S t-t) (s*Y S t) = length (X S t-t) (Y S t)).
  { unfold length,length2. f_equal.
    replace (s*Y S t*(s*Y S t)) with (s*s*(Y S t*Y S t)) by ring.
    rewrite hs. ring. }
  unfold Outward,Velocity in *. cbn zeta in *.
  change (Y straight t) with 0 in *. change (X straight t) with t in *.
  change (X (flipY s S)) with (X S).
  change (Y (flipY s S)) with (fun u=>s*Y S u).
  cbn beta. rewrite !Rminus_0_r,hl. rewrite !Rminus_0_r in law.
  split; [exact (proj1 law)|].
  replace (v*(s*Y S t)/length (X S t-t) (Y S t))
    with (s*(v*Y S t/length (X S t-t) (Y S t))) by (unfold Rdiv;ring).
  exact (derivable_pt_lim_scal _ s _ _ (proj2 law)).
Qed.

Definition remainingB (p:nat) (x y t:R) :=
  straightB p x y - (1-(normalized p)^2)*t.
Definition runK (p:nat) (x y t:R) :=
  Finv p (remainingB p x y t / scaleY p x y).
Definition signedRun (p:nat) (x y:R) : Path :=
  flipY (signY y) (chartTarget p (scaleY p x y) (runK p x y)).

Lemma runK_derivative p (hp:(2<=p)%nat) x y t :
    derivable_pt_lim (runK p x y) t
    ((-(1-(normalized p)^2)/scaleY p x y)*(1/DF p (runK p x y t))).
Proof.
  rewrite Rmult_comm. apply (derivable_pt_lim_comp
    (fun u=>remainingB p x y u/scaleY p x y) (Finv p)); [|apply Finv_deriv,hp].
  unfold remainingB,Rdiv.
  replace (-(1-(normalized p)^2) * /scaleY p x y)
    with ((0-(1-(normalized p)^2)*1)* /scaleY p x y +
      (straightB p x y-(1-(normalized p)^2)*t)*0) by ring.
  exact (derivable_pt_lim_mult _ _ _ _ _
    (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_const _ _)
      (derivable_pt_lim_scal id _ _ _ (derivable_pt_lim_id t)))
    (derivable_pt_lim_const _ _)).
Qed.

Definition runEnd (p:nat) (T:R) (z:Point) : Point :=
  let x:=fst z in let y:=snd z in
  if Req_EM_T y 0 then axisEnd (normalized p) T x
  else chart_offset p (signY y) (scaleY p x y) (remainingB p x y T).

Definition struck (p:nat) (T:R) (z:Point) :=
  snd z=0 /\ 0<=fst z<=(1-normalized p)*T.
Definition afterRun (p:nat) (T:R) (C:Family) : Family :=
  fun q=>exists z, C z /\ ~struck p T z /\ q=runEnd p T z.

Lemma signed_start p (hp:(2<=p)%nat) x y (hy:y<>0) : signedRun p x y 0=(x,y).
Proof.
  destruct (initial_chart p hp x y hy) as [ha [k [hk [hx [ey hb]]]]].
  assert (hz:runK p x y 0=k).
  { unfold runK, remainingB. rewrite Rmult_0_r,Rminus_0_r, <- hb.
    replace (scaleY p x y * F p k / scaleY p x y) with (F p k) by (field;lra).
    apply Finv_left; assumption. }
  unfold signedRun,flipY,X,Y,chartTarget. cbn [fst snd].
  rewrite hz,Rplus_0_l,hx,ey. reflexivity.
Qed.

Lemma signed_trace p (hp:(2<=p)%nat) x y (hy:y<>0) t :
    ContinuousAt (signedRun p x y) t /\
    signedRun p x y t <> straight t /\
    Outward (normalized p) straight (signedRun p x y) t.
Proof.
  pose proof (proj1 (initial_chart p hp x y hy)) as hA.
  assert (hk:0<runK p x y t) by (apply Finv_pos; exact hp).
  split.
  - apply flip_cont,chart_continuous; [exact hk|].
    exact (cont_d _ _ _ (runK_derivative p hp x y t)).
  - split.
    + intros eq. apply (f_equal (@snd R R)) in eq.
      change (signY y*(scaleY p x y * runK p x y t^(p-1))=0) in eq.
      pose proof (pow_lt _ (p-1) hk).
      destruct (Rmult_integral _ _ eq); [pose proof (signY_sq y);nra|nra].
    + apply flip_motion; [apply signY_sq|].
      apply chart_motion; [exact hp|exact hA|exact hk|].
      exact (runK_derivative p hp x y t).
Qed.

Definition survives (v T:R) (H:Path) (z q:Point) :=
  exists S:Path, S 0=z /\
    (forall t, 0<=t<=T -> ContinuousAt S t) /\
    (forall t, 0<=t<=T -> S t <> H t) /\
    (forall t, 0<t<T -> Outward v H S t) /\
    (X S T-X H T,Y S T-Y H T)=q.

Theorem straight_survivor p (hp:(2<=p)%nat) T (ht:0<=T) z
    (hz:~struck p T z) :
    survives (normalized p) T straight z (runEnd p T z).
Proof.
  destruct z as [x y]. unfold runEnd. cbn [fst snd].
  destruct (Req_EM_T y 0) as [->|hy].
  - apply axis_survivor; [exact (normalized_range _ hp)|exact ht|].
    intro h. apply hz. exact (conj eq_refl h).
  - exists (signedRun p x y). split; [now apply signed_start|].
    split; [intros t _; exact (proj1 (signed_trace _ hp _ _ hy t))|].
    split; [intros t _; exact (proj1 (proj2 (signed_trace _ hp _ _ hy t)))|].
    split; [intros t _; exact (proj2 (proj2 (signed_trace _ hp _ _ hy t)))|].
    unfold signedRun,flipY,X,Y,chartTarget,straight. cbn [fst snd].
    rewrite Rminus_0_r. replace (T+cx p (scaleY p x y) (runK p x y T)-T)
      with (cx p (scaleY p x y) (runK p x y T)) by ring. reflexivity.
Qed.

Theorem straight_hit_iff p (hp:(2<=p)%nat) T (ht:0<=T) z :
    (exists S b, b<=T /\ FirstHit (normalized p) straight S z b) <-> struck p T z.
Proof.
  destruct z as [x y]. unfold struck. cbn [fst snd].
  destruct (Req_dec y 0) as [->|hy].
  - rewrite axis_hit_iff by (try exact ht; exact (normalized_range _ hp)). tauto.
  - split; [|tauto]. intros [S [b [hb hit]]].
    assert (ns:~struck p T (x,y)) by (intros [e _];exact (hy e)).
    destruct (straight_survivor p hp T ht _ ns) as [W [hw [cw [nw [dw _]]]]].
    exfalso. pose proof (normalized_range _ hp).
    exact (cannot_avoid_hit (normalized p) _ _ _ _ _ _ ltac:(lra) (straight_admissible T ht) hb hit hw
      (fun t ht=>cw t ltac:(lra)) (fun t ht=>dw t ltac:(lra)) (fun t ht=>nw t ltac:(lra))).
Qed.

Theorem straight_stage p (hp:(2<=p)%nat) T (ht:0<=T) C :
    Stage (normalized p) C (afterRun p T C) straight T.
Proof.
  split; [apply straight_admissible,ht|]. split; [intros t _;apply straight_cont|].
  intros z hc. destruct (Classical_Prop.classic (struck p T z)) as [h|h].
  - left. exact (proj2 (straight_hit_iff _ hp _ ht z) h).
  - right. destruct (straight_survivor p hp T ht z h) as [S [i [c [n [d e]]]]].
    exists S. split; [exact i|]. split; [exact c|]. split; [exact n|].
    split; [exact d|]. exists z. auto.
Qed.

(** The image is exact. No auxiliary labels have yet been inserted. *)
Theorem straight_endpoint_iff p (hp:(2<=p)%nat) T (ht:0<=T) z q :
    survives (normalized p) T straight z q <->
    ~struck p T z /\ q=runEnd p T z.
Proof.
  split; [|intros [h ->]; now apply straight_survivor].
  intros [S [i [c [n [d e]]]]].
  pose proof (normalized_range _ hp).
  assert (h:~struck p T z).
  { intro l. destruct (proj2 (straight_hit_iff _ hp _ ht z) l) as [U [b [hb hit]]].
    exact (cannot_avoid_hit (normalized p) _ _ _ _ _ _ ltac:(lra) (straight_admissible T ht)
      hb hit i (fun t ht=>c t ltac:(lra)) (fun t ht=>d t ltac:(lra)) (fun t ht=>n t ltac:(lra))). }
  split; [exact h|].
  destruct (straight_survivor _ hp _ ht _ h) as [U [i' [c' [n' [d' e']]]]].
  pose proof (agree_until (normalized p) straight S U T T ltac:(lra)
    (straight_admissible _ ht) ltac:(lra) ltac:(congruence) c c'
    (fun t ht=>n t ltac:(lra)) n' d d') as eu.
  rewrite <-e, <-e'. unfold X,Y. now rewrite eu.
Qed.

Lemma runEnd_nonzero p (hp:(2<=p)%nat) T (ht:0<=T) z (h:~struck p T z) :
   runEnd p T z<>origin.
Proof.
  destruct (straight_survivor _ hp _ ht _ h) as [S [_ [_ [n [_ e]]]]].
  intro eq. apply (n T ltac:(lra)). rewrite eq in e.
  unfold X,Y,origin in e. destruct (S T), (straight T). cbn in e.
  injection e as e1 e2. f_equal; lra.
Qed.

Theorem straight_separation p (hp:(2<=p)%nat) T (ht:0<=T) z w
    (hz:~struck p T z) (hw:~struck p T w) :
    sqdist z w <= sqdist (runEnd p T z) (runEnd p T w).
Proof.
  destruct (straight_survivor _ hp _ ht _ hz) as [S [i [c [n [d e]]]]].
  destruct (straight_survivor _ hp _ ht _ hw) as [U [j [a [b [f g]]]]].
  pose proof (normalized_range _ hp).
  pose proof (model_separation (normalized p) straight S U T ltac:(lra) ht c a
    (fun t h=>conj (n t ltac:(lra)) (d t h)) (fun t h=>conj (b t ltac:(lra)) (f t h))) as h.
  rewrite i,j in h. rewrite <-e,<-g. eapply Rle_trans; [exact h|].
  unfold sqdist,X,Y,length2. cbn [fst snd]. right. ring.
Qed.

Definition runWait (T:R) := joined T (straight T) straight (fun _=>origin).
Definition postWait p T C := expanded 1 (afterRun p T C).

Theorem run_wait_stage p (hp:(2<=p)%nat) T (ht:0<=T) C :
    Stage (normalized p) C (postWait p T C) (runWait T) (T+1/normalized p).
Proof.
  exact (stage_compose _ _ _ _ _ _ _ _ (straight_stage p hp T ht C)
    (wait_increment _ 1 _ (proj1 (normalized_range p hp)) Rle_0_1)).
Qed.

Theorem postWait_iff p (hp:(2<=p)%nat) T (ht:0<=T) C q :
    postWait p T C q <-> exists z,C z /\ ~struck p T z /\ q=radial 1 (runEnd p T z).
Proof.
  split.
  - intros [w [[z [hc [hs ->]]] [ne ->]]]. exists z. auto.
  - intros [z [hc [hs ->]]]. exists (runEnd p T z).
    split; [exists z;auto|]. split; [now apply runEnd_nonzero|reflexivity].
Qed.

Lemma survivors_compose v A B P Q x y z (hA:0<=A) (hB:0<=B)
    (cp:ContinuousAt P A) (cq:ContinuousAt Q 0) (hq:Q 0=origin)
    (h:survives v A P x y) (k:survives v B Q y z) :
    survives v (A+B) (joined A (P A) P Q) x z.
Proof.
  destruct h as [S [hs [cs [ns [ds <-]]]]].
  destruct k as [F [hf [cf [nf [df ez]]]]].
  pose proof (until_compose v P Q S F x A B hA cp cq hq hs cs ns ds
    (conj hf (conj hB (conj cf (conj (fun t (ht:0<=t<B)=>nf t ltac:(lra)) df)))))
    as [hi [_ [cu [_ du]]]].
  exists (joined A (P A) S F). split; [exact hi|]. split; [exact cu|].
  split.
  - intros t ht. destruct (Rle_dec t A).
    + rewrite !joined_left by lra. apply ns. lra.
    + rewrite !joined_right by lra. apply shift_ne. apply nf. lra.
  - split; [exact du|]. unfold X,Y.
    rewrite (joined_end _ _ _ _ _ hB (shift_match _ _ _ _ hf)),
            (joined_end _ _ _ _ _ hB (shift_origin A (P A) Q hq)). cbn [fst snd].
    rewrite <-ez. f_equal; ring.
Qed.

Theorem run_wait_survivor p (hp:(2<=p)%nat) T (ht:0<=T) z (hz:~struck p T z) :
    survives (normalized p) (T+1/normalized p) (runWait T) z (radial 1 (runEnd p T z)).
Proof.
  pose proof (normalized_range _ hp) as v.
  pose proof (runEnd_nonzero _ hp _ ht _ hz) as ne.
  assert (tw:0<=1/normalized p) by (left; apply Rdiv_lt_0_compat; lra).
  assert (cw:ContinuousAt (fun _=>origin) 0) by (split; apply continuity_pt_const; intros u w; reflexivity).
  apply (survivors_compose _ _ _ _ _ _ _ _ ht tw (straight_cont T) cw eq_refl (straight_survivor _ hp _ ht z hz)).
  - exists (waiting_target (normalized p) (runEnd p T z)). split.
    + unfold waiting_target. rewrite Rmult_0_r. apply radial_zero.
    + split; [intros; apply waiting_cont|].
      split; [intros;apply radial_alive; [exact ne|nra]|].
      split; [intros;apply waiting_outward; [exact ne|nra]|].
      unfold X,Y,waiting_target,origin. cbn [fst snd].
      replace (normalized p*(1/normalized p)) with 1 by (field;lra).
      rewrite !Rminus_0_r. destruct (radial 1 (runEnd p T z)). reflexivity.
Qed.
