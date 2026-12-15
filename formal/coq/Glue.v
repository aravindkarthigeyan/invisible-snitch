(** Concatenation of two physical maneuvers.  A preparation of duration A
    either catches a label or leaves it alive at a known relative offset.
    The pursuer is only assumed Lipschitz during the second stage.
    Target differentiability at an interior join follows from the MVT
    and continuity of the outward velocity away from contact. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model.
Local Open Scope R_scope.

Definition Stage (v:R) (C D:Family) (P:Path) (A:R) : Prop :=
  Admissible P A /\
    (forall t, 0 <= t <= A -> ContinuousAt P t) /\
    forall x, C x ->
      (exists S b, b <= A /\ FirstHit v P S x b) \/
      (exists S:Path, S 0 = x /\
        (forall t, 0 <= t <= A -> ContinuousAt S t) /\
        (forall t, 0 <= t <= A -> S t <> P t) /\
        (forall t, 0 < t < A -> Outward v P S t) /\
        D (X S A - X P A, Y S A - Y P A)).

Definition Prepared (v:R) (C D:Family) := exists P A, Stage v C D P A.

Definition shifted (A:R) (c:Point) (F:Path) : Path :=
  fun t => (fst c + X F (t-A), snd c + Y F (t-A)).
Definition joined (A:R) (c:Point) (F G:Path) : Path :=
  fun t => if Rle_dec t A then F t else shifted A c G t.

Lemma joined_left A c F G t (h : t <= A) :
    joined A c F G t = F t.
Proof. unfold joined. destruct Rle_dec; [reflexivity|lra]. Qed.

Lemma joined_right A c F G t (h : A < t) :
    joined A c F G t = shifted A c G t.
Proof. unfold joined. destruct Rle_dec; [lra|reflexivity]. Qed.

Lemma shift_origin A c G (hg : G 0 = origin) : shifted A c G A = c.
Proof.
  unfold shifted, X, Y. replace (A-A) with 0 by ring. rewrite hg.
  destruct c. unfold origin. simpl. now rewrite !Rplus_0_r.
Qed.

Lemma shift_match A P S F
    (hs : F 0 = (X S A-X P A,Y S A-Y P A)) :
    shifted A (P A) F A = S A.
Proof.
  unfold shifted, X, Y in *. replace (A-A) with 0 by ring. rewrite hs.
  destruct (S A) as [x y]. simpl. f_equal; ring.
Qed.

Lemma shift_ne A c G H t (hn : G (t-A) <> H (t-A)) :
    shifted A c G t <> shifted A c H t.
Proof.
  unfold shifted, X, Y. destruct (G (t-A)), (H (t-A)). simpl.
  intros he. inversion he. apply hn. f_equal; lra.
Qed.

Lemma chord_join (a b c : Point) (s t:R) (hs : 0 <= s) (ht : 0 <= t)
    (h1 : sqdist b a <= s^2) (h2 : sqdist c b <= t^2) :
    sqdist c a <= (s+t)^2.
Proof.
  destruct a as [x y], b as [u z], c as [r q].
  unfold sqdist, length2 in *. simpl in *.
  set (X1 := u-x) in *. set (Y1 := z-y) in *.
  set (X2 := r-u) in *. set (Y2 := q-z) in *.
  replace (r-x) with (X1+X2) by (unfold X1, X2; ring).
  replace (q-y) with (Y1+Y2) by (unfold Y1, Y2; ring).
  assert (C : (X1*X2+Y1*Y2)^2 <= (s*t)^2).
  { replace ((X1*X2+Y1*Y2)^2) with
      ((X1*X1+Y1*Y1)*(X2*X2+Y2*Y2) - (X1*Y2-X2*Y1)^2) by ring.
    pose proof (Rmult_le_compat (X1*X1+Y1*Y1) (s^2) (X2*X2+Y2*Y2) (t^2) ltac:(nra) ltac:(nra) h1 h2).
    pose proof (Rle_0_sqr (X1*Y2-X2*Y1)). unfold Rsqr in *. nra. }
  assert (D : X1*X2+Y1*Y2 <= s*t).
  { pose proof (Rmult_le_pos _ _ hs ht). nra. }
  nra.
Qed.

Lemma shifted_chord A c G s t :
    sqdist (shifted A c G t) (shifted A c G s) =
      sqdist (G (t-A)) (G (s-A)).
Proof. unfold shifted, sqdist, length2, X, Y. simpl. ring. Qed.

Lemma joined_admissible P H A T (hp : Admissible P A) (hh : Admissible H T) :
    Admissible (joined A (P A) P H) (A+T).
Proof.
  destruct hp as [hp [ha hcp]], hh as [hh [ht hch]].
  split; [now rewrite joined_left|]. split; [lra|].
  intros s t hs hst ht'.
  destruct (Rle_dec t A) as [hl|hr].
  - rewrite !joined_left by lra. now apply hcp.
  - rewrite joined_right by lra.
    destruct (Rle_dec s A) as [hl'|hr'].
    + rewrite joined_left by lra.
      replace (t-s) with ((A-s)+(t-A)) by ring.
      apply (chord_join _ (P A) _ (A-s) (t-A) ltac:(lra) ltac:(lra)).
      * apply hcp; lra.
      * pose proof (shifted_chord A (P A) H A t) as E.
        rewrite shift_origin in E by assumption. rewrite E.
        replace (A-A) with 0 by ring.
        specialize (hch 0 (t-A) ltac:(lra) ltac:(lra) ltac:(lra)).
        now rewrite Rminus_0_r in hch.
    + rewrite joined_right, shifted_chord by lra.
      specialize (hch (s-A) (t-A) ltac:(lra) ltac:(lra) ltac:(lra)).
      replace (t-A-(s-A)) with (t-s) in hch by ring. exact hch.
Qed.

Lemma admissible_cont_interior H T (hh : Admissible H T) t (ht : 0 < t < T) :
    ContinuousAt H t.
Proof.
  destruct hh as [_ [_ h]].
  assert (Hsq : forall x, 0 <= x <= T ->
      (X H x-X H t)^2 <= (x-t)^2 /\ (Y H x-Y H t)^2 <= (x-t)^2).
  { intros x hx. unfold X, Y. unfold sqdist,length2 in h.
    destruct (Rle_dec x t).
    - pose proof (h x t ltac:(lra) ltac:(lra) ltac:(lra)).
      pose proof (Rle_0_sqr (fst (H t)-fst (H x))).
      pose proof (Rle_0_sqr (snd (H t)-snd (H x))).
      unfold Rsqr in *. split; nra.
    - pose proof (h t x ltac:(lra) ltac:(lra) ltac:(lra)).
      pose proof (Rle_0_sqr (fst (H x)-fst (H t))).
      pose proof (Rle_0_sqr (snd (H x)-snd (H t))).
      unfold Rsqr in *. split; nra. }
  assert (c : forall f:R->R, (forall x, 0 <= x <= T -> (f x-f t)^2 <= (x-t)^2) ->
                            continuity_pt f t).
  { intros f hf eps he. exists (Rmin eps (Rmin t (T-t))).
    split; [apply Rmin_pos; [lra|apply Rmin_pos; lra]|].
    intros x [_ hx]. change R in x. change (Rabs (x-t)<Rmin eps (Rmin t (T-t))) in hx.
    pose proof (Rabs_def2 _ _ hx) as h1.
    pose proof (Rmin_l eps (Rmin t (T-t))). pose proof (Rmin_r eps (Rmin t (T-t))).
    pose proof (Rmin_l t (T-t)). pose proof (Rmin_r t (T-t)).
    specialize (hf x ltac:(lra)).
    change (Rabs (f x-f t)<eps). apply Rabs_def1; nra. }
  split; apply c; intros x hx; apply Hsq, hx.
Qed.

Lemma shift_derivative (f:R -> R) A c t d (hd : derivable_pt_lim f (t-A) d) :
    derivable_pt_lim (fun y => c + f (y-A)) t d.
Proof.
  intros eps he. destruct (hd eps he) as [r hr].
  exists r. intros h hn hs.
  replace (c+f (t+h-A)-(c+f (t-A))) with (f (t-A+h)-f (t-A))
    by (replace (t+h-A) with (t-A+h) by ring; ring).
  exact (hr h hn hs).
Qed.

Lemma shifted_cont A c G t (hc : ContinuousAt G (t-A)) :
    ContinuousAt (shifted A c G) t.
Proof.
  assert (step : forall (f:R->R) b, continuity_pt f (t-A) ->
      continuity_pt (fun y => b+f (y-A)) t).
  { intros f b h.
    assert (cd : continuity_pt (fun y => y-A) t).
    { pose proof (derivable_pt_lim_minus id (fct_cte A) t 1 0
        (derivable_pt_lim_id t) (derivable_pt_lim_const A t)) as D.
      exact (cont_d _ _ _ D). }
    exact (continuity_pt_plus _ _ t (cont_d _ _ _ (derivable_pt_lim_const b t))
      (continuity_pt_comp _ _ t cd h)). }
  split.
  - exact (step (X G) (fst c) (proj1 hc)).
  - exact (step (Y G) (snd c) (proj2 hc)).
Qed.

Lemma shifted_outward v A c H F t (h : Outward v H F (t-A)) :
    Outward v (shifted A c H) (shifted A c F) t.
Proof.
  unfold Outward. cbv zeta.
  replace (X (shifted A c F) t - X (shifted A c H) t)
    with (X F (t-A)-X H (t-A)) by (unfold shifted, X; simpl; ring).
  replace (Y (shifted A c F) t - Y (shifted A c H) t)
    with (Y F (t-A)-Y H (t-A)) by (unfold shifted, Y; simpl; ring).
  split.
  - exact (shift_derivative (X F) A (fst c) t _ (proj1 h)).
  - exact (shift_derivative (Y F) A (snd c) t _ (proj2 h)).
Qed.

Lemma joint_cont_component (A:R) (f g q:R->R)
    (hl : forall t, t <= A -> q t = f t)
    (hr : forall t, A < t -> q t = g t)
    (hm : f A = g A) (t:R)
    (cf : t <= A -> continuity_pt f t)
    (cg : A <= t -> continuity_pt g t) : continuity_pt q t.
Proof.
  destruct (Rtotal_order t A) as [hlt|[->|hgt]].
  - apply (continuity_pt_locally_ext f q (A-t) t ltac:(lra)).
    + intros y hy. unfold Rdist in hy. pose proof (Rabs_def2 _ _ hy).
      symmetry. apply hl. lra.
    + apply cf. lra.
  - intros eps he. destruct (cf ltac:(lra) eps he) as [d [hd Hd]].
    destruct (cg ltac:(lra) eps he) as [b [hb Hb]].
    exists (Rmin d b). split; [apply Rmin_pos; assumption|].
    intros y [hy hz]. change R in y.
    change (Rabs (y-A)<Rmin d b) in hz.
    change (Rabs (q y-q A)<eps).
    rewrite (hl A ltac:(lra)).
    destruct (Rle_dec y A) as [h|h].
    + rewrite hl by assumption. apply Hd. split; [exact hy|].
      apply (Rlt_le_trans _ _ _ hz (Rmin_l _ _)).
    + rewrite hr by lra. rewrite hm. apply Hb. split; [exact hy|].
      apply (Rlt_le_trans _ _ _ hz (Rmin_r _ _)).
  - apply (continuity_pt_locally_ext g q (t-A) t ltac:(lra)).
    + intros y hy. unfold Rdist in hy. pose proof (Rabs_def2 _ _ hy).
      symmetry. apply hr. lra.
    + apply cg. lra.
Qed.

Lemma joined_cont A c F G t (hm : F A = shifted A c G A)
    (cf : t <= A -> ContinuousAt F t)
    (cg : A <= t -> ContinuousAt G (t-A)) :
    ContinuousAt (joined A c F G) t.
Proof.
  split.
  - apply (joint_cont_component A (X F) (X (shifted A c G))).
    + intros s h. unfold X. now rewrite joined_left.
    + intros s h. unfold X. now rewrite joined_right.
    + unfold X. now rewrite hm.
    + intros h. exact (proj1 (cf h)).
    + intros h. exact (proj1 (shifted_cont A c G t (cg h))).
  - apply (joint_cont_component A (Y F) (Y (shifted A c G))).
    + intros s h. unfold Y. now rewrite joined_left.
    + intros s h. unfold Y. now rewrite joined_right.
    + unfold Y. now rewrite hm.
    + intros h. exact (proj2 (cf h)).
    + intros h. exact (proj2 (shifted_cont A c G t (cg h))).
Qed.

Lemma outward_local v H H' F F' l r t
    (ht : l < t < r) (hh : H t = H' t)
    (hf : forall s, l < s < r -> F s = F' s)
    (hd : Outward v H F t) :
    Outward v H' F' t.
Proof.
  unfold Outward in *. cbv zeta in *. unfold X, Y in *.
  rewrite <- hh, <- (hf t ht). split.
  - eapply (derivable_pt_lim_locally_ext (X F) (X F') t l r _ ht).
    + intros z hz. unfold X. now rewrite (hf z hz).
    + exact (proj1 hd).
  - eapply (derivable_pt_lim_locally_ext (Y F) (Y F') t l r _ ht).
    + intros z hz. unfold Y. now rewrite (hf z hz).
    + exact (proj2 hd).
Qed.

Lemma joined_outward_off v A c P H S F t (hne : t <> A)
    (hl : t < A -> Outward v P S t)
    (hr : A < t -> Outward v H F (t-A)) :
    Outward v (joined A c P H) (joined A c S F) t.
Proof.
  destruct (Rlt_dec t A).
  - apply (outward_local v P _ S _ (t-1) A t ltac:(lra)).
    + symmetry. apply joined_left. lra.
    + intros s hs. symmetry. apply joined_left. lra.
    + apply hl; lra.
  - apply (outward_local v (shifted A c H) _ (shifted A c F) _ A (t+1) t ltac:(lra)).
    + symmetry. apply joined_right. lra.
    + intros s hs. symmetry. apply joined_right. lra.
    + apply shifted_outward. apply hr. lra.
Qed.

(** Differentiability at a join is an actual requirement in FirstHit.
    Establish it from punctured differentiability on both sides. *)
Lemma join_mvt (f d:R->R) l r (h : l < r)
    (hc : forall t, l <= t <= r -> continuity_pt f t)
    (hd : forall t, l < t < r -> derivable_pt_lim f t (d t)) :
    exists t, l < t < r /\ f r - f l = d t * (r-l).
Proof.
  pose (df := fun (t:R) (ht:l<t<r) =>
    exist (derivable_pt_lim f t) (d t) (hd t ht)).
  destruct (MVT f id l r df (fun t _ => derivable_pt_id t) h hc
    (fun t _ => derivable_continuous_pt id t (derivable_pt_id t))) as [x [hx he]].
  assert (d1 : derive_pt id x (derivable_pt_id x) = 1).
  { apply derive_pt_eq, derivable_pt_lim_id. }
  assert (dfx : derive_pt f x (df x hx) = d x).
  { apply derive_pt_eq, hd, hx. }
  rewrite d1, dfx in he. unfold id in he. exists x. split; [exact hx|].
  nra.
Qed.

Lemma derivative_fill (f d:R->R) A T (ha : 0 < A < T)
    (hc : forall t, 0 <= t <= T -> continuity_pt f t)
    (hd : forall t, 0 < t < T -> t <> A -> derivable_pt_lim f t (d t))
    (hcont : continuity_pt d A) : derivable_pt_lim f A (d A).
Proof.
  intros eps he. destruct (hcont eps he) as [r [hr Hr]].
  assert (pr : 0 < Rmin r (Rmin A (T-A))) by (apply Rmin_pos; [lra|apply Rmin_pos; lra]).
  exists (mkposreal _ pr). intros h hn hsmall.
  change (Rabs h < Rmin r (Rmin A (T-A))) in hsmall.
  pose proof (Rmin_l r (Rmin A (T-A))). pose proof (Rmin_r r (Rmin A (T-A))).
  pose proof (Rmin_l A (T-A)). pose proof (Rmin_r A (T-A)).
  pose proof (Rabs_def2 _ _ hsmall).
  assert (E : exists c, c <> A /\ Rabs (c-A) < r /\ f (A+h)-f A = d c * h).
  { destruct (Rlt_dec h 0).
    - destruct (join_mvt f d (A+h) A ltac:(lra)
        (fun t ht => hc t ltac:(lra))
        (fun t ht => hd t ltac:(lra) ltac:(lra))) as [c [hc' heq]].
      exists c. split; [lra|]. split; [apply Rabs_def1; lra|nra].
    - destruct (join_mvt f d A (A+h) ltac:(lra)
        (fun t ht => hc t ltac:(lra))
        (fun t ht => hd t ltac:(lra) ltac:(lra))) as [c [hc' heq]].
      exists c. split; [lra|]. split; [apply Rabs_def1; lra|nra]. }
  destruct E as [c [hne [hcr heq]]].
  rewrite heq. replace (d c*h/h) with (d c) by (field; lra).
  apply Hr. split; [split; [exact I|lra]|exact hcr].
Qed.

Lemma outward_fill v H F A T (ha : 0 < A < T)
    (hc : forall t, 0 <= t <= T -> ContinuousAt F t)
    (hh : ContinuousAt H A)
    (hne : F A <> H A)
    (hd : forall t, 0 < t < T -> t <> A -> Outward v H F t) :
    Outward v H F A.
Proof.
  set (dx := fun t => X F t-X H t).
  set (dy := fun t => Y F t-Y H t).
  assert (cx : continuity_pt dx A).
  { exact (continuity_pt_minus _ _ A (proj1 (hc A ltac:(lra))) (proj1 hh)). }
  assert (cy : continuity_pt dy A).
  { exact (continuity_pt_minus _ _ A (proj2 (hc A ltac:(lra))) (proj2 hh)). }
  assert (pos : 0 < length2 (dx A) (dy A)).
  { unfold dx, dy, length2, X, Y.
    destruct (F A) as [x y], (H A) as [r q]. simpl.
    destruct (Req_dec x r), (Req_dec y q); try congruence; nra. }
  assert (cr : continuity_pt (fun t => length (dx t) (dy t)) A).
  { refine (continuity_pt_comp (fun t => length2 (dx t) (dy t)) sqrt A _ _).
    - exact (continuity_pt_plus _ _ A
        (continuity_pt_mult _ _ A cx cx) (continuity_pt_mult _ _ A cy cy)).
    - apply continuity_pt_sqrt. lra. }
  assert (nz : length (dx A) (dy A) <> 0).
  { unfold length. pose proof (sqrt_lt_R0 _ pos). lra. }
  split.
  - apply (derivative_fill (X F) (fun t => v*dx t/length (dx t) (dy t)) A T ha).
    + exact (fun t ht => proj1 (hc t ht)).
    + exact (fun t ht h => proj1 (hd t ht h)).
    + exact (continuity_pt_div _ _ A (continuity_pt_scal _ v A cx) cr nz).
  - apply (derivative_fill (Y F) (fun t => v*dy t/length (dx t) (dy t)) A T ha).
    + exact (fun t ht => proj2 (hc t ht)).
    + exact (fun t ht h => proj2 (hd t ht h)).
    + exact (continuity_pt_div _ _ A (continuity_pt_scal _ v A cy) cr nz).
Qed.

Lemma hit_in_first_stage v A c P H S x b
    (hb : b <= A) (hh : FirstHit v P S x b) :
    FirstHit v (joined A c P H) S x b.
Proof.
  destruct hh as [hs [hb' [hc [hne [hd he]]]]].
  split; [exact hs|]. split; [exact hb'|]. split; [exact hc|].
  split.
  - intros t ht. rewrite joined_left by lra. apply hne; lra.
  - split.
    + intros t ht.
      apply (outward_local v P _ S _ 0 b t ht).
      * symmetry. apply joined_left. lra.
      * intros. reflexivity.
      * apply hd; lra.
    + rewrite joined_left by lra. exact he.
Qed.

Theorem splice_within (v:R) (C D:Family) (P:Path) (A T:R)
    (hp:Stage v C D P A) (hw:WinsWithin v D T) :
    WinsWithin v C (A+T).
Proof.
  destruct hp as [hap [_ prep]].
  destruct hw as [H [hah win]].
  pose proof (proj1 (proj2 hap)) as ha.
  pose proof (proj1 (proj2 hah)) as ht.
  pose proof (joined_admissible P H A T hap hah) as adm.
  exists (joined A (P A) P H). split; [exact adm|].
  intros x hx.
  destruct (prep x hx) as [[S [b [hb hit]]]|[S [hs [hc [hne [hd hD]]]]]].
  - exists S,b. split; [lra|]. apply hit_in_first_stage; assumption.
  - destruct (win _ hD) as [F [b [hb [hf [hb0 [hcf [hnf [hdf he]]]]]]]].
    assert (hbpos : 0 < b).
    { destruct (Req_dec b 0) as [hz|hz]; [|lra].
      subst b. pose proof (shift_match A P S F hf) as hm.
      assert (E : F 0 = origin) by (rewrite he; exact (proj1 hah)).
      rewrite shift_origin in hm by exact E.
      exfalso. apply (hne A ltac:(lra)). symmetry. exact hm. }
    pose (J := joined A (P A) P H).
    pose (U := joined A (P A) S F).
    assert (cu : forall t, 0 <= t <= A+b -> ContinuousAt U t).
    { intros t Ht. unfold U. apply joined_cont.
      - symmetry. exact (shift_match A P S F hf).
      - intros. apply hc; lra.
      - intros. apply hcf; lra. }
    assert (nu : forall t, 0 <= t < A+b -> U t <> J t).
    { intros t Ht. unfold U,J. destruct (Rle_dec t A).
      - rewrite !joined_left by lra. apply hne; lra.
      - rewrite !joined_right by lra. apply shift_ne. apply hnf; lra. }
    assert (du : forall t, 0 < t < A+b -> t <> A -> Outward v J U t).
    { intros t Ht Ht'. unfold U,J. apply joined_outward_off; [exact Ht'| |].
      - intros. apply hd; lra.
      - intros. apply hdf; lra. }
    exists U, (A+b). split; [lra|]. split.
    + unfold U. rewrite joined_left by lra. exact hs.
    + split; [lra|]. split; [exact cu|]. split; [exact nu|]. split.
      * intros t Ht. destruct (Req_dec t A) as [->|Hne].
        -- exact (outward_fill v J U A (A+b) Ht cu
              (admissible_cont_interior J (A+T) adm A ltac:(lra))
              (nu A ltac:(lra)) du).
        -- exact (du t Ht Hne).
      * unfold U,J. rewrite !joined_right by lra.
        unfold shifted, X, Y. replace (A+b-A) with b by ring.
        now rewrite he.
Qed.


Theorem splice (v:R) (C D:Family) (hp:Prepared v C D) (hw:Wins v D) :
    Wins v C.
Proof.
  destruct hp as [P [A st]]. destruct hw as [T ht].
  exists (A+T). exact (splice_within v C D P A T st ht).
Qed.
