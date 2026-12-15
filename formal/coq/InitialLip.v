(** Initial transform under C^{p+1,1} estimates. The top derivative
    is Lipschitz on [0,1]. It need not be differentiable. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Import Main Transform AnalysisBase Initial.
Local Open Scope R_scope.

Fixpoint SmallLip (j:nat) (e:R) (f:R->R) : Prop :=
  (forall x, 0<=x<=1 -> continuity_pt f x /\ Rabs (f x)<=e) /\
  match j with
  | O => forall x y, 0<=x<=1 -> 0<=y<=1 -> Rabs(f x-f y)<=e*Rabs(x-y)
  | S k => exists g, (forall x, 0<=x<=1 -> derivable_pt_lim f x (g x)) /\ SmallLip k e g
  end.

Definition SmallLipGraph (p:nat) (e:R) (f0:R->R) :=
  f0 0=0 /\ SmallLip (S p) e f0.

Lemma sm_lip_head (j:nat) (e:R) f (h:SmallLip j e f) :
    forall x, 0<=x<=1 -> continuity_pt f x /\ Rabs (f x)<=e.
Proof. destruct j; exact (proj1 h). Qed.

Lemma sm_lip_forget j e f (h:SmallLip j e f) : Small j e f.
Proof.
  revert f h. induction j; intros f h; split; try exact (proj1 h).
  - exact I.
  - destruct (proj2 h) as [d [hd hr]]. exists d. split; [exact hd|auto].
Qed.

Lemma sm_lip_from_small j e f (h:Small (S j) e f) : SmallLip j e f.
Proof.
  revert f h. induction j; intros f h; split; try exact (proj1 h).
  - exact (sm_1_lip e f h).
  - destruct (proj2 h) as [d [hd hr]]. exists d. split; [exact hd|auto].
Qed.

Lemma sm_lip_inclusion p e f0 (h:SmallGraph p e f0) : SmallLipGraph p e f0.
Proof.
  destruct h as [h0 hs]. split; [exact h0|]. apply sm_lip_from_small.
  replace (S (S p)) with (p+2)%nat by lia. exact hs.
Qed.

Lemma sm_lip_drop j e f (h:SmallLip (S j) e f) : SmallLip j e f.
Proof. exact (sm_lip_from_small j e f (sm_lip_forget _ _ _ h)). Qed.

Lemma sm_lip_sum (j:nat) (e b:R) f g (hf:SmallLip j e f) (hg:SmallLip j b g) :
    SmallLip j (e+b) (fun x=> f x + g x).
Proof.
  revert f g hf hg. induction j; intros f g hf hg; split.
  1,3: intros x hx; destruct (sm_lip_head _ _ _ hf x hx) as [cf bf];
       destruct (sm_lip_head _ _ _ hg x hx) as [cg bg]; split;
       [exact (continuity_pt_plus _ _ _ cf cg)|pose proof (Rabs_triang (f x) (g x)); lra].
  - intros x y hx hy. pose proof (proj2 hf x y hx hy). pose proof (proj2 hg x y hx hy).
    replace (f x+g x-(f y+g y)) with ((f x-f y)+(g x-g y)) by ring.
    eapply Rle_trans; [apply Rabs_triang|]. nra.
  - destruct (proj2 hf) as [df [hdf hf']].
    destruct (proj2 hg) as [dg [hdg hg']].
    exists (fun x=>df x+dg x). split; [|now apply IHj].
    intros x hx. exact (derivable_pt_lim_plus _ _ _ _ _ (hdf x hx) (hdg x hx)).
Qed.

Lemma sm_lip_scale (j:nat) (e c:R) f (hf:SmallLip j e f) :
    SmallLip j (Rabs c * e) (fun x=>c*f x).
Proof.
  revert f hf. induction j; intros f hf; split.
  1,3: intros x hx; destruct (sm_lip_head _ _ _ hf x hx) as [cf bf]; split;
       [exact (continuity_pt_scal _ c _ cf)|rewrite Rabs_mult;
        apply Rmult_le_compat_l; [apply Rabs_pos|exact bf]].
  - intros x y hx hy. rewrite <- Rmult_minus_distr_l, Rabs_mult, Rmult_assoc.
    apply Rmult_le_compat_l; [apply Rabs_pos|]. exact (proj2 hf x y hx hy).
  - destruct (proj2 hf) as [df [hdf hf']].
    exists (fun x=>c*df x). split; [|now apply IHj].
    intros x hx. exact (derivable_pt_lim_scal _ c _ _ (hdf x hx)).
Qed.

Lemma sm_lip_times_x (j:nat) (e:R) f (he:0<=e) (hf:SmallLip j e f) :
    SmallLip j ((INR j+2)*e) (fun x=>x*f x).
Proof.
  revert f hf. induction j; intros f hf; split.
  1,3: intros x hx; destruct (sm_lip_head _ _ _ hf x hx) as [cf bf]; split;
       [exact (continuity_pt_mult id f x
            (derivable_continuous_pt _ _ (derivable_pt_id x)) cf)|
        rewrite Rabs_mult, Rabs_right by lra;
        match goal with |- _ <= (INR ?k+2)*_ => pose proof (pos_INR k) end;
        pose proof (Rabs_pos (f x)); nra].
  - intros x y hx hy. change (Rabs(x*f x-y*f y)<=(0+2)*e*Rabs(x-y)).
    replace (x*f x-y*f y) with (x*(f x-f y)+f y*(x-y)) by ring.
    eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult, (Rabs_right x) by lra.
    pose proof (proj2 hf x y hx hy). pose proof (proj2 (sm_lip_head _ _ _ hf y hy)).
    pose proof (Rabs_pos (x-y)). pose proof (Rabs_pos (f x-f y)). nra.
  - destruct (proj2 hf) as [df [hdf hf']].
    exists (fun x=>f x+x*df x). split.
    + intros x hx. pose proof (derivable_pt_lim_mult id f x 1 _ (derivable_pt_lim_id x)
         (hdf x hx)) as hd. rewrite Rmult_1_l in hd. exact hd.
    + rewrite S_INR. replace ((INR j+1+2)*e) with (e+(INR j+2)*e) by ring.
      exact (sm_lip_sum _ _ _ _ _ (sm_lip_drop _ _ _ hf) (IHj _ hf')).
Qed.

Lemma sm_lip_weight (j n:nat) (e:R) f (he:0<=e) (hf:SmallLip j e f) :
    SmallLip j ((INR j+2)^n*e) (fun x=>x^n*f x).
Proof.
  induction n.
  - replace (fun x:R=>x^0*f x) with f.
    + replace ((INR j+2)^0*e) with e by ring. exact hf.
    + apply functional_extensionality. intro x. ring.
  - assert (hbe:0<=(INR j+2)^n*e)
      by (apply Rmult_le_pos; [apply pow_le; pose proof (pos_INR j); lra|exact he]).
    replace (fun x:R=>x^S n*f x) with (fun x:R=>x*(x^n*f x)).
    + replace ((INR j+2)^S n*e) with ((INR j+2)*((INR j+2)^n*e))
        by (cbn [pow]; ring).
      exact (sm_lip_times_x j _ _ hbe IHn).
    + apply functional_extensionality. intro x. cbn [pow]. ring.
Qed.

Lemma sm_lip_jet (p:nat) (e:R) f (hf:SmallLip (S p) e f) :
    exists J, J O = f /\ has_jet 0 1 0 p J /\ SmallLip 1 e (J p).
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

Theorem initial_lip_local (n:nat) e f0 (he:0<=e) (hf:SmallLipGraph (S n) e f0) :
    exists u, weighted_transform 0 1 0 n f0 u /\
              SmallLip 1 (initial_factor n*e) u.
Proof.
  destruct (sm_lip_jet (S n) _ _ (sm_lip_weight (S (S n)) n e _ he (proj2 hf)))
    as [J [h0 [hj ht]]].
  exists (fun x=> / INR (fact (S n))*J (S n) x). split.
  - exists J. split; [exact hj|]. split; intros x _.
    + rewrite h0. rewrite Rminus_0_r. reflexivity.
    + field. apply INR_fact_neq_0.
  - unfold initial_factor. 
    replace (INR (S n+2)+1) with (INR (S (S n))+2).
    + rewrite Rmult_assoc. exact (sm_lip_scale _ _ _ _ ht).
    + rewrite plus_INR, (S_INR (S n)). replace (INR 2) with 2 by (simpl; ring). ring.
Qed.

Lemma extend_lip_d_bound e du (h:SmallLip 0 e du) x : Rabs(extend_d du x)<=e.
Proof.
  unfold extend_d. rewrite Rabs_mult.
  pose proof (proj2 (sm_lip_head _ _ _ h _ (pin_range x))).
  pose proof (tent_bound x). pose proof (Rabs_pos (du (pin x))). nra.
Qed.

Lemma extend_lip_d_lip e du (he:0<=e) (h:SmallLip 0 e du) x y :
    Rabs(extend_d du x-extend_d du y)<=3*e*Rabs(x-y).
Proof.
  unfold extend_d.
  replace (du (pin x)*tent x-du (pin y)*tent y)
    with ((du (pin x)-du (pin y))*tent x + du (pin y)*(tent x-tent y)) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  rewrite !Rabs_mult.
  replace (3*e*Rabs(x-y)) with (e*Rabs(x-y)*1 + e*(2*Rabs(x-y))) by ring.
  apply Rplus_le_compat; apply Rmult_le_compat; try apply Rabs_pos.
  - eapply Rle_trans; [apply (proj2 h); apply pin_range|].
    apply Rmult_le_compat_l; [assumption|apply pin_contraction].
  - apply tent_bound.
  - exact (proj2 (sm_lip_head _ _ _ h _ (pin_range y))).
  - apply tent_lip.
Qed.

Lemma extend_lip_d_cont e du (he:0<=e) (h:SmallLip 0 e du) :
    continuity (extend_d du).
Proof.
  intros x eps hpos. exists (eps/(3*e+1)).
  split; [apply Rdiv_lt_0_compat; lra|].
  intros y [_ hy]. change (Rabs(y-x)<eps/(3*e+1)) in hy.
  change (Rabs(extend_d du y-extend_d du x)<eps).
  pose proof (extend_lip_d_lip _ _ he h y x).
  assert (heq:eps/(3*e+1)*(3*e+1)=eps) by (field; lra).
  pose proof (Rabs_pos (y-x)). nra.
Qed.

Lemma primitive_lip_extended_bound e du P (he:0<=e) (h:SmallLip 0 e du)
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
      pose proof (extend_lip_d_bound _ _ h c). nra.
    - rewrite Rminus_diag, Rabs_R0. lra.
    - destruct (hm 0 y hgt) as [c [hc _]].
      rewrite hc, Rabs_mult, (Rabs_right (y-0)) by lra.
      pose proof (extend_lip_d_bound _ _ h c). nra. }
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

Theorem extend_lip_small (e m:R) (u:R->R)
    (he:0<=e) (hm:3*e<=m) (h:SmallLip 1 e u) :
    exists i:R->R, Reg m (initField i) /\ forall x, 0<=x<=1 -> i x=u x.
Proof.
  destruct (proj2 h) as [du [hu hd]].
  assert (hdu : SmallLip 0 e du) by exact hd.
  pose proof (extend_lip_d_cont e du he hdu) as hc.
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
        pose proof (proj2 (sm_lip_head _ _ _ h 0 ltac:(lra))).
        pose proof (primitive_lip_extended_bound e du P he hdu dP x). lra.
      * split.
        -- intros x a _. unfold initField. pose proof (extend_lip_d_bound e du hdu x). lra.
        -- intros x y a _. unfold initField. eapply Rle_trans.
           ++ exact (extend_lip_d_lip e du he hdu x y).
           ++ apply Rmult_le_compat_r; [apply Rabs_pos|assumption].
  - intros x hx. destruct (Req_dec x 0) as [->|hne]; [unfold i; ring|].
    assert (hz:forall a:R, 0<=a<=x -> derivable_pt_lim (fun y=>i y-u y) a 0).
    { intros a ha. pose proof (derivable_pt_lim_minus _ _ _ _ _
         (di a) (hu a ltac:(lra))) as d.
      rewrite extend_d_id, Rminus_diag in d by lra. exact d. }
    destruct (MVT_cor2 _ (fun _=>0) 0 x ltac:(lra) hz) as [c [eq _]].
    assert (i 0=u 0) by (unfold i; ring). lra.
Qed.

Theorem initial_transform_lip (n:nat) :
    exists C:R, 1<=C /\ forall e f0, 0<e -> SmallLipGraph (S n) e f0 ->
      exists i, Reg (C*e) (initField i) /\ weighted_transform 0 1 0 n f0 i.
Proof.
  pose proof (initial_factor_pos n).
  exists (1+3*initial_factor n). split; [lra|]. intros e f0 he hf.
  destruct (initial_lip_local n e f0 ltac:(lra) hf) as [u [hU hs]].
  destruct (extend_lip_small (initial_factor n*e) ((1+3*initial_factor n)*e) u ltac:(nra)
       ltac:(nra) hs) as [i [hr eq]].
  exists i. split; [exact hr|].
  destruct hU as [J [hj [h0 ht]]].
  exists J. split; [exact hj|]. split; [exact h0|].
  intros x hx. rewrite eq by (unfold off_diagonal in hx; lra). exact (ht x hx).
Qed.

