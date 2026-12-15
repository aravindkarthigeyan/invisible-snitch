(** Initial data for the transport equation, manuscript lines 508–513
    and 591–592. Multiplication by x costs j+1 in C^j, so the argument
    gives an explicit factor for every finite transformation order. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Import Main Transform AnalysisBase.
Local Open Scope R_scope.

Lemma sm_head (j:nat) (e:R) f (h:Small j e f) :
    forall x, 0<=x<=1 -> continuity_pt f x /\ Rabs (f x)<=e.
Proof. destruct j; exact (proj1 h). Qed.

Lemma sm_intro j e f
    (h : forall x, 0<=x<=1 -> continuity_pt f x /\ Rabs (f x)<=e)
    (hs:forall k, j=S k ->
       exists g, (forall x, 0<=x<=1 -> derivable_pt_lim f x (g x)) /\ Small k e g) :
    Small j e f.
Proof. destruct j; [exact (conj h I)|exact (conj h (hs _ eq_refl))]. Qed.

Lemma sm_drop (j:nat) (e:R) f (h:Small (S j) e f) : Small j e f.
Proof.
  revert f h. induction j; intros f h; split.
  - exact (proj1 h).
  - exact I.
  - exact (proj1 h).
  - destruct (proj2 h) as [g [hd hg]]. exists g. split; [exact hd|auto].
Qed.

Lemma sm_sum (j:nat) (e b:R) f g (hf:Small j e f) (hg:Small j b g) :
    Small j (e+b) (fun x=> f x + g x).
Proof.
  revert f g hf hg. induction j; intros f g hf hg; apply sm_intro.
  1,3: intros x hx; destruct (sm_head _ _ _ hf x hx) as [cf bf];
       destruct (sm_head _ _ _ hg x hx) as [cg bg]; split;
       [exact (continuity_pt_plus _ _ _ cf cg)|pose proof (Rabs_triang (f x) (g x)); lra].
  - intros k hk; discriminate.
  - intros k hk. injection hk as hk. subst k.
    destruct (proj2 hf) as [df [hdf hf']].
    destruct (proj2 hg) as [dg [hdg hg']].
    exists (fun x=>df x+dg x). split; [|now apply IHj].
    intros x hx. exact (derivable_pt_lim_plus _ _ _ _ _ (hdf x hx) (hdg x hx)).
Qed.

Lemma sm_scale (j:nat) (e c:R) f (hf:Small j e f) :
    Small j (Rabs c * e) (fun x=>c*f x).
Proof.
  revert f hf. induction j; intros f hf; apply sm_intro.
  1,3: intros x hx; destruct (sm_head _ _ _ hf x hx) as [cf bf]; split;
       [exact (continuity_pt_scal _ c _ cf)|rewrite Rabs_mult;
        apply Rmult_le_compat_l; [apply Rabs_pos|exact bf]].
  - intros k hk; discriminate.
  - intros k hk. injection hk as hk. subst k.
    destruct (proj2 hf) as [df [hdf hf']].
    exists (fun x=>c*df x). split; [|now apply IHj].
    intros x hx. exact (derivable_pt_lim_scal _ c _ _ (hdf x hx)).
Qed.

Lemma sm_times_x (j:nat) (e:R) f (he:0<=e) (hf:Small j e f) :
    Small j ((INR j+1)*e) (fun x=>x*f x).
Proof.
  revert f hf. induction j; intros f hf; apply sm_intro.
  1,3: intros x hx; destruct (sm_head _ _ _ hf x hx) as [cf bf]; split;
       [exact (continuity_pt_mult id f x
            (derivable_continuous_pt _ _ (derivable_pt_id x)) cf)|
        rewrite Rabs_mult, Rabs_right by lra;
        match goal with |- _ <= (INR ?k+1)*_ => pose proof (pos_INR k) end;
        pose proof (Rabs_pos (f x)); nra].
  - intros k hk; discriminate.
  - intros k hk. injection hk as hk. subst k.
    destruct (proj2 hf) as [df [hdf hf']].
    exists (fun x=>f x+x*df x). split.
    + intros x hx. pose proof (derivable_pt_lim_mult id f x 1 _ (derivable_pt_lim_id x)
         (hdf x hx)) as hd. rewrite Rmult_1_l in hd. exact hd.
    + rewrite S_INR. replace ((INR j+1+1)*e) with (e+(INR j+1)*e) by ring.
      exact (sm_sum _ _ _ _ _ (sm_drop _ _ _ hf) (IHj _ hf')).
Qed.

Lemma sm_weight (j n:nat) (e:R) f (he:0<=e) (hf:Small j e f) :
    Small j ((INR j+1)^n*e) (fun x=>x^n*f x).
Proof.
  induction n.
  - replace (fun x:R=>x^0*f x) with f.
    + replace ((INR j+1)^0*e) with e by ring. exact hf.
    + apply functional_extensionality. intro x. ring.
  - assert (hbe:0<=(INR j+1)^n*e)
      by (apply Rmult_le_pos; [apply pow_le; pose proof (pos_INR j); lra|exact he]).
    replace (fun x:R=>x^S n*f x) with (fun x:R=>x*(x^n*f x)).
    + replace ((INR j+1)^S n*e) with ((INR j+1)*((INR j+1)^n*e))
        by (cbn [pow]; ring).
      exact (sm_times_x j _ _ hbe IHn).
    + apply functional_extensionality. intro x. cbn [pow]. ring.
Qed.

Lemma sm_jet (p:nat) (e:R) f (hf:Small (p+2)%nat e f) :
    exists J, J O = f /\ has_jet 0 1 0 p J /\ Small 2 e (J p).
Proof.
  revert f hf. induction p; intros f hf.
  - exists (fun _=>f). split; [reflexivity|].
    split; [intros i x hi; lia|exact hf].
  - destruct (proj2 hf) as [df [hdf hf']].
    destruct (IHp _ hf') as [J [h0 [hj ht]]].
    exists (fun i=>match i with O=>f | S k => J k end).
    split; [reflexivity|]. split; [|exact ht].
    intros [|i] x hi hx.
    + change (derivable_pt_lim f x (J O x)). rewrite h0.
      apply hdf. unfold off_diagonal in hx. lra.
    + exact (hj i x ltac:(lia) hx).
Qed.

Definition initial_factor (n:nat) :=
  Rabs (/ INR (fact (S n))) * (INR (S n+2) + 1)^n.

Theorem initial_factor_pos (n:nat) : 0 < initial_factor n.
Proof.
  unfold initial_factor. apply Rmult_lt_0_compat.
  - apply Rabs_pos_lt, Rinv_neq_0_compat, INR_fact_neq_0.
  - apply pow_lt. pose proof (pos_INR (S n+2)). lra.
Qed.

Theorem initial_local (n:nat) e f0 (he:0<=e) (hf:SmallGraph (S n) e f0) :
    exists u, weighted_transform 0 1 0 n f0 u /\
              Small 2 (initial_factor n*e) u.
Proof.
  destruct (sm_jet (S n) _ _ (sm_weight _ n e _ he (proj2 hf)))
    as [J [h0 [hj ht]]].
  exists (fun x=> / INR (fact (S n))*J (S n) x). split.
  - exists J. split; [exact hj|]. split; intros x _.
    + rewrite h0. rewrite Rminus_0_r. reflexivity.
    + field. apply INR_fact_neq_0.
  - unfold initial_factor. rewrite Rmult_assoc. exact (sm_scale _ _ _ _ ht).
Qed.

(** Extension with a global Lipschitz derivative. First extend u' by
    clamping and multiplying by a tent function. Then integrate and
    fix the integration constant. The derivative vanishes outside
    [-1,2]. This avoids any smooth cutoff assumption. *)
Definition pin (x:R) := Rmax 0 (Rmin x 1).

Lemma pin_range x : 0<=pin x<=1.
Proof. unfold pin,Rmin,Rmax. repeat destruct Rle_dec; lra. Qed.

Lemma pin_id x (hx:0<=x<=1) : pin x=x.
Proof. unfold pin. rewrite Rmin_left, Rmax_right; lra. Qed.

Lemma pin_contraction x y : Rabs(pin x-pin y)<=Rabs(x-y).
Proof.
  apply Rabs_le. pose proof (Rle_abs (x-y)).
  pose proof (Rle_abs (-(x-y))) as h. rewrite Rabs_Ropp in h.
  unfold pin,Rmin,Rmax. repeat destruct Rle_dec; lra.
Qed.

Definition tent (x:R) := 1 - pin (Rabs (x-pin x)).
Definition extend_d (du:R->R) (x:R) := du (pin x) * tent x.

Lemma tent_bound x : Rabs (tent x)<=1.
Proof. unfold tent. pose proof (pin_range (Rabs (x-pin x))). apply Rabs_le; lra. Qed.

Lemma tent_lip x y : Rabs (tent x-tent y)<=2*Rabs(x-y).
Proof.
  unfold tent. replace (1-pin (Rabs (x-pin x))-(1-pin (Rabs(y-pin y))))
    with (pin (Rabs (y-pin y))-pin (Rabs (x-pin x))) by ring.
  eapply Rle_trans; [apply pin_contraction|].
  eapply Rle_trans; [apply Rabs_triang_inv2|].
  replace (y-pin y-(x-pin x)) with ((y-x)+(pin x-pin y)) by ring.
  pose proof (Rabs_triang (y-x) (pin x-pin y)).
  rewrite Rabs_minus_sym with y x in H.
  pose proof (pin_contraction x y). lra.
Qed.

Lemma extend_d_id du x (hx:0<=x<=1) : extend_d du x=du x.
Proof.
  unfold extend_d, tent. rewrite (pin_id x hx), Rminus_diag, Rabs_R0,
    (pin_id 0 ltac:(lra)). ring.
Qed.

Lemma extend_d_zero du x (hx:x<= -1 \/ 2<=x) : extend_d du x=0.
Proof.
  assert (h: 1<=Rabs(x-pin x)).
  { pose proof (pin_range x). unfold Rabs. destruct Rcase_abs; lra. }
  unfold extend_d,tent. unfold pin at 2.
  rewrite Rmin_right by assumption. rewrite Rmax_right by lra. ring.
Qed.

Lemma extend_d_bound e du (h:Small 1 e du) x : Rabs(extend_d du x)<=e.
Proof.
  unfold extend_d. rewrite Rabs_mult.
  pose proof (proj2 (sm_head _ _ _ h _ (pin_range x))).
  pose proof (tent_bound x). pose proof (Rabs_pos (du (pin x))). nra.
Qed.

Lemma sm_1_lip e du (h:Small 1 e du) x y (hx:0<=x<=1) (hy:0<=y<=1) :
    Rabs(du x-du y)<=e*Rabs(x-y).
Proof.
  destruct (proj2 h) as [d [hd hh]].
  assert (hinc : forall s t, 0<=s -> s<=t -> t<=1 ->
           Rabs(du t-du s)<=e*Rabs(t-s)).
  { intros s t hs hst ht. destruct hst as [hst|he].
    - destruct (MVT_cor2 du d s t hst (fun a ha=>hd a ltac:(lra)))
        as [c [hc hc']]. rewrite hc, Rabs_mult.
      apply Rmult_le_compat_r; [apply Rabs_pos|].
      exact (proj2 ((proj1 hh) c ltac:(lra))).
    - rewrite he, !Rminus_diag, Rabs_R0. nra. }
  destruct (Rle_dec y x).
  - apply hinc; lra.
  - rewrite (Rabs_minus_sym (du x)), (Rabs_minus_sym x). apply hinc; lra.
Qed.

Lemma extend_d_lip e du (he:0<=e) (h:Small 1 e du) x y :
    Rabs(extend_d du x-extend_d du y)<=3*e*Rabs(x-y).
Proof.
  unfold extend_d.
  replace (du (pin x)*tent x-du (pin y)*tent y)
    with ((du (pin x)-du (pin y))*tent x + du (pin y)*(tent x-tent y)) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  rewrite !Rabs_mult.
  replace (3*e*Rabs(x-y)) with (e*Rabs(x-y)*1 + e*(2*Rabs(x-y))) by ring.
  apply Rplus_le_compat; apply Rmult_le_compat; try apply Rabs_pos.
  - eapply Rle_trans; [apply (sm_1_lip e du h); apply pin_range|].
    apply Rmult_le_compat_l; [assumption|apply pin_contraction].
  - apply tent_bound.
  - exact (proj2 (sm_head _ _ _ h _ (pin_range y))).
  - apply tent_lip.
Qed.

Lemma extend_d_cont e du (he:0<=e) (h:Small 1 e du) :
    continuity (extend_d du).
Proof.
  intros x eps hpos. exists (eps/(3*e+1)).
  split; [apply Rdiv_lt_0_compat; lra|].
  intros y [_ hy]. change (Rabs(y-x)<eps/(3*e+1)) in hy.
  change (Rabs(extend_d du y-extend_d du x)<eps).
  pose proof (extend_d_lip _ _ he h y x).
  assert (heq:eps/(3*e+1)*(3*e+1)=eps) by (field; lra).
  pose proof (Rabs_pos (y-x)). nra.
Qed.

Lemma primitive_extended (v:R->R)
    (hc:continuity v) (hz:forall x:R, x<= -1 \/ 2<=x -> v x=0) :
    exists P:R->R, forall x:R, derivable_pt_lim P x (v x).
Proof.
  assert (hl:-1<=2) by lra.
  assert (hd: forall x:R, -1<=x<=2 -> continuity_pt v x) by (intros; apply hc).
  pose (it:=@FTC_P1 v (-1) 2 hl hd).
  exists (@primitive v (-1) 2 hl it). intro x.
  destruct (Rle_dec (-1) x) as [hlo|hlo]; [destruct (Rle_dec x 2) as [hhi|hhi]|].
  - exact (@RiemannInt_P28 v (-1) 2 x hl hd ltac:(lra)).
  - rewrite (hz x ltac:(lra)).
    apply (derivable_pt_lim_locally_ext
      (fct_cte (RiemannInt (it 2 hl (Rle_refl 2)))) _ x 2 (x+1) 0);
      [lra| |apply derivable_pt_lim_const].
    intros y hy. unfold primitive, fct_cte. destruct (Rle_dec (-1) y); [|lra].
    destruct (Rle_dec y 2); [exfalso; lra|]. rewrite (hz 2 ltac:(lra)). ring.
  - rewrite (hz x ltac:(lra)).
    apply (derivable_pt_lim_locally_ext (fct_cte 0) _ x (x-1) (-1) 0);
      [lra| |apply derivable_pt_lim_const].
    intros y hy. unfold primitive, fct_cte. destruct (Rle_dec (-1) y); [exfalso; lra|].
    rewrite (hz (-1) ltac:(lra)). ring.
Qed.

Lemma primitive_extended_bound e du P (he:0<=e) (h:Small 1 e du)
    (dP:forall x, derivable_pt_lim P x (extend_d du x)) x :
    Rabs(P x-P 0)<=2*e.
Proof.
  assert (hm:forall s t, s<t ->
           exists c, P t-P s=extend_d du c * (t-s) /\ s<c<t).
  { intros s t hst. apply MVT_cor2; [exact hst|]. intros u _. apply dP. }
  assert (hin:forall y, -1<=y<=2 -> Rabs(P y-P 0)<=2*e).
  { intros y hy. destruct (Rtotal_order y 0) as [hlt|[->|hgt]].
    - destruct (hm y 0 hlt) as [c [hc _]].
      rewrite Rabs_minus_sym, hc, Rabs_mult, (Rabs_right (0-y)) by lra.
      pose proof (extend_d_bound _ _ h c). nra.
    - rewrite Rminus_diag, Rabs_R0. lra.
    - destruct (hm 0 y hgt) as [c [hc _]].
      rewrite hc, Rabs_mult, (Rabs_right (y-0)) by lra.
      pose proof (extend_d_bound _ _ h c). nra. }
  destruct (Rlt_dec x (-1)) as [lo|lo].
  - destruct (hm x (-1) lo) as [c [hc hb]].
    rewrite extend_d_zero in hc by lra.
    replace (P x) with (P (-1)) by lra. apply hin. lra.
  - destruct (Rlt_dec 2 x) as [hi|hi].
    + destruct (hm 2 x hi) as [c [hc hb]].
      rewrite extend_d_zero in hc by lra.
      replace (P x) with (P 2) by lra. apply hin. lra.
    + apply hin. lra.
Qed.

Lemma init_joint (u:R->R) (hc:continuity u) : JC (initField u).
Proof.
  intros x a eps he. destruct (hc x eps he) as [d [hd hd']].
  exists d. split; [exact hd|]. intros y t hy _.
  unfold initField. destruct (Req_dec x y) as [->|hne].
  - rewrite Rminus_diag, Rabs_R0. exact he.
  - exact (hd' y (conj (conj I hne) hy)).
Qed.

Theorem extend_small (e m:R) (u:R->R)
    (he:0<=e) (hm:3*e<=m) (h:Small 2 e u) :
    exists i:R->R, Reg m (initField i) /\ forall x, 0<=x<=1 -> i x=u x.
Proof.
  destruct (proj2 h) as [du [hu hd]].
  assert (hdu : Small 1 e du) by exact hd.
  pose proof (extend_d_cont e du he hdu) as hc.
  destruct (primitive_extended _ hc (extend_d_zero du)) as [P dP].
  set (i:= fun x=>u 0 + (P x-P 0)).
  assert (di : forall x, derivable_pt_lim i x (extend_d du x)).
  { intros x. pose proof (derivable_pt_lim_plus _ _ _ _ _
      (derivable_pt_lim_const (u 0) x)
      (derivable_pt_lim_minus _ _ _ _ _ (dP x) (derivable_pt_lim_const (P 0) x))) as d.
    rewrite Rminus_0_r, Rplus_0_l in d. exact d. }
  assert (dx: Dx (initField i)=initField (extend_d du)).
  { apply functional_extensionality. intro x. apply functional_extensionality.
    intro a. exact (diff_eq i x _ (di x)). }
  exists i. split.
  - unfold Reg, GX. rewrite dx.
    split.
    + split.
      * apply init_joint. intro x. apply derivable_continuous_pt.
        exists (extend_d du x). exact (di x).
      * split; [intros x a; exact (di x)|exact (init_joint _ hc)].
    + split.
      * intros x a _. unfold initField, i.
        pose proof (Rabs_triang (u 0) (P x-P 0)).
        pose proof (proj2 (sm_head _ _ _ h 0 ltac:(lra))).
        pose proof (primitive_extended_bound e du P he hdu dP x). lra.
      * split.
        -- intros x a _. unfold initField. pose proof (extend_d_bound e du hdu x). lra.
        -- intros x y a _. unfold initField. eapply Rle_trans.
           ++ exact (extend_d_lip e du he hdu x y).
           ++ apply Rmult_le_compat_r; [apply Rabs_pos|assumption].
  - intros x hx. destruct (Req_dec x 0) as [->|hne]; [unfold i; ring|].
    assert (hz:forall a:R, 0<=a<=x -> derivable_pt_lim (fun y=>i y-u y) a 0).
    { intros a ha. pose proof (derivable_pt_lim_minus _ _ _ _ _
         (di a) (hu a ltac:(lra))) as d.
      rewrite extend_d_id, Rminus_diag in d by lra. exact d. }
    destruct (MVT_cor2 _ (fun _=>0) 0 x ltac:(lra) hz) as [c [eq _]].
    assert (i 0=u 0) by (unfold i; ring). lra.
Qed.

Theorem initial_transform (n:nat) :
    exists C:R, 1<=C /\ forall e f0, 0<e -> SmallGraph (S n) e f0 ->
      exists i, Reg (C*e) (initField i) /\ weighted_transform 0 1 0 n f0 i.
Proof.
  pose proof (initial_factor_pos n).
  exists (1+3*initial_factor n). split; [lra|]. intros e f0 he hf.
  destruct (initial_local n e f0 ltac:(lra) hf) as [u [hU hs]].
  destruct (extend_small (initial_factor n*e) ((1+3*initial_factor n)*e) u ltac:(nra)
       ltac:(nra) hs) as [i [hr eq]].
  exists i. split; [exact hr|].
  destruct hU as [J [hj [h0 ht]]].
  exists J. split; [exact hj|]. split; [exact h0|].
  intros x hx. rewrite eq by (unfold off_diagonal in hx; lra). exact (ht x hx).
Qed.

