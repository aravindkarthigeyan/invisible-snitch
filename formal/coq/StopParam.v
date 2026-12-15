(** Smooth parameters on both sides of an axial, transverse hit.
    The centered variable on each side is u=t-1/2. For 0<u<1/2,
    the ordinate is s*e*u^p. Negative u supplies a smooth extension
    for differentiation at the endpoint. *)
From Coq Require Import Reals Ranalysis5 Psatz Field.
From Snitch Require Export LoopCut InverseSmooth CrossingInverse.
Local Open Scope R_scope.

Lemma smooth_axis_chart C (good:GoodFamily 0 C) r (hr:0<r) (hit:C (r,0)) :
  exists (P:Path) l a b d, 0<l /\ l<a<b /\ b<1 /\
    (forall n,Corder n (X P) /\ Corder n (Y P)) /\
    P a=(r,0) /\ derivable_pt_lim (Y P) a d /\ d<>0 /\
    (forall x,l<=x<=b -> C (P x) /\ 0<X P x).
Proof.
  induction good as [C no|A B C hA ho hB ih disj un].
  - contradiction (no _ hit).
  - destruct (proj1 (un _) hit) as [inA|inB].
    + destruct hA as [P [l [b [hl [lb [hb [reg [kind [im [nl [nb tr]]]]]]]]]]].
      destruct (proj1 (im _) inA) as [a [ha eq]].
      assert (ray:OnRay 0 (P a)).
      { rewrite <-eq. unfold OnRay. cbn. split;lra. }
      assert (inner:l<a<b).
      { destruct (Req_dec a l), (Req_dec a b); subst; try contradiction; lra. }
      destruct (tr _ ha ray) as [dx [dy [[vx vy] nz]]].
      assert (px:0<X P a) by exact (proj1 ray).
      destruct (cont_d _ _ _ vx _ px) as [D [pd close]].
      set (L:=Rmax l (a-D/2)). set (B':=Rmin b (a+D/2)).
      assert (least:l<=L<a) by (unfold L,Rmax;destruct Rle_dec;lra).
      assert (great:a<B'<=b) by (unfold B',Rmin;destruct Rle_dec;lra).
      exists P,L,a,B',dy. split; [lra|]. split; [lra|]. split; [lra|].
      split; [exact (proj1 reg)|]. split; [exact (eq_sym eq)|].
      split; [exact vy|]. split; [lra|]. intros x hx. split.
      * apply un. left. apply im. exists x. split; [lra|reflexivity].
      * destruct (Req_dec x a) as [->|ne]; [exact px|].
        assert (near:Rabs(x-a)<D).
        { pose proof (Rmax_r l (a-D/2)). pose proof (Rmin_r b (a+D/2)).
          unfold L,B' in hx. apply Rabs_def1;lra. }
        specialize (close x ltac:(split; [split;[exact I|lra]|exact near])).
        change (Rabs (X P x-X P a)<X P a) in close. apply Rabs_def2 in close. lra.
    + destruct (ih inB) as [P [l [a [b [d [hl [ha [hb [smooth [eq [vel [nz ok]]]]]]]]]]]].
      exists P,l,a,b,d. split; [exact hl|]. split; [exact ha|]. split; [exact hb|].
      split; [exact smooth|]. split; [exact eq|]. split; [exact vel|]. split; [exact nz|].
      intros x hx. destruct (ok x hx) as [h px]. split; [apply un;now right|exact px].
Qed.

Definition side_arg (p:nat) (s t:R) := 1/2+s*(t-1/2)^p.

Lemma side_arg_mid p (hp:(2<=p)%nat) s : side_arg p s (1/2)=1/2.
Proof. unfold side_arg. rewrite Rminus_diag,pow_i by lia. ring. Qed.

Lemma side_arg_in p (hp:(2<=p)%nat) s (hs:s*s=1) t (ht:0<t<1) :
    0<side_arg p s t<1.
Proof.
  assert (small:Rabs (t-1/2)<1/2) by (apply Rabs_def1;lra).
  assert (bd:forall k:nat,Rabs ((t-1/2)^k)<=1).
  { intro k. induction k as [|k ih].
    - cbn [pow]. rewrite Rabs_R1. lra.
    - cbn [pow]. rewrite Rabs_mult. pose proof (Rabs_pos (t-1/2)). nra. }
  destruct p as [|p]; [lia|].
  pose proof (bd p).
  assert (val:Rabs ((t-1/2)^(S p))<1/2).
  { cbn [pow]. rewrite Rabs_mult. pose proof (Rabs_pos (t-1/2)). nra. }
  apply Rabs_def2 in val. unfold side_arg.
  assert (s=1 \/ s= -1) by nra.
  destruct H0;subst;split;nra.
Qed.

Lemma side_arg_smooth p s n : Corder n (side_arg p s).
Proof.
  unfold side_arg. apply corder_plus; [apply corder_const|].
  apply corder_mult; [apply corder_const|]. apply corder_pow,corder_minus.
  - exact (rational_smooth _ _ rat_id).
  - apply corder_const.
Qed.

Lemma side_arg_flat p (hp:(2<=p)%nat) s :
    derivable_pt_lim (side_arg p s) (1/2) 0.
Proof.
  pose proof (derivable_pt_lim_minus id (fct_cte (1/2)) (1/2) 1 0
      (derivable_pt_lim_id _) (derivable_pt_lim_const _ _)) as du.
  pose proof (derivable_pt_lim_comp _ _ _ _ _ du (derivable_pt_lim_pow _ p)) as dw.
  unfold minus_fct,id,fct_cte in dw. rewrite Rminus_diag,pow_i in dw by lia.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const (1/2) (1/2))
      (derivable_pt_lim_scal _ s _ _ dw)) as dc.
  rewrite !Rmult_0_r in dc. rewrite !Rmult_0_l in dc. now rewrite Rplus_0_l,!Rmult_0_r in dc.
Qed.

Lemma side_comp_flat p (hp:(2<=p)%nat) s f (hf:Corder 1 f) :
    derivable_pt_lim (fun t=>f (side_arg p s t)) (1/2) 0.
Proof.
  destruct (proj2 hf) as [d [hd _]].
  pose proof (hd (1/2) ltac:(lra)) as h.
  rewrite <- (side_arg_mid p hp s) in h.
  pose proof (derivable_pt_lim_comp _ _ _ _ _ (side_arg_flat p hp s) h) as comp.
  now rewrite Rmult_0_r in comp.
Qed.

(** Every strictly interior target value of the power is attained
    strictly to the right of the center, for odd and even p alike. *)
Lemma side_root p (hp:(2<=p)%nat) v (hv:0<v<(1/2)^p) :
   exists t,1/2<t<1 /\ (t-1/2)^p=v.
Proof.
  assert (cont:continuity (fun x=>x^p-v)).
  { intro x. exact (continuity_pt_minus _ _ _ (cont_d _ _ _ (derivable_pt_lim_pow _ p))
                  (cont_d _ _ _ (derivable_pt_lim_const v x))). }
  destruct (IVT _ 0 (1/2) cont ltac:(lra) ltac:(cbn beta; rewrite pow_i by lia;lra) ltac:(lra))
    as [x [hx eq]].
  assert (xx:0<x<1/2).
  { destruct (Req_dec x 0) as [->|nz]; [rewrite pow_i in eq by lia;lra|].
    destruct (Req_dec x (1/2)) as [->|ne];lra. }
  exists (x+1/2). split; [lra|]. replace (x+1/2-1/2) with x by ring. lra.
Qed.

Lemma side_cover p (hp:(2<=p)%nat) e (he:0<e) y
    (hy:Rabs y<e*(1/2)^p) s (hs:s*s=1) (sign:0<s*y) :
    exists t,1/2<t<1 /\ side_arg p s t=1/2+y/e.
Proof.
  assert (pos:0<s*y/e) by (apply Rdiv_lt_0_compat;assumption).
  assert (bound:s*y/e < (1/2)^p).
  { apply (Rmult_lt_reg_l e); [exact he|].
    replace (e*(s*y/e)) with (s*y) by (field;lra).
    assert (s=1 \/ s= -1) by nra.
    apply Rabs_def2 in hy. destruct H;subst;lra. }
  destruct (side_root p hp _ (conj pos bound)) as [t [ht eq]].
  exists t. split; [exact ht|]. unfold side_arg. rewrite eq.
  replace (s*(s*y/e)) with (s*s*y/e) by (unfold Rdiv;ring). rewrite hs,Rmult_1_l. reflexivity.
Qed.

Lemma small_ordinates (f:R->R) a d (hd:0<d) (hf:f a=0)
    (cf:continuity_pt f a) b (hb:0<b) :
    exists delta,0<delta /\ forall x,Rabs(x-a)<delta -> Rabs(x-a)<d /\ Rabs(f x)<b.
Proof.
  destruct (cf b hb) as [w [hw H]].
  exists (Rmin w d). split; [apply Rmin_pos;lra|]. intros x hx.
  split; [exact (Rlt_le_trans _ _ _ hx (Rmin_r _ _))|].
  destruct (Req_dec x a) as [->|ne]; [now rewrite hf,Rabs_R0|].
  specialize (H x ltac:(split;[split;[exact I|lra]|exact (Rlt_le_trans _ _ _ hx (Rmin_l _ _))])).
  change (Rabs(f x-f a)<b) in H. now rewrite hf,Rminus_0_r in H.
Qed.

Theorem stop_param C (good:GoodFamily 0 C) r (hr:0<r) (hit:C (r,0))
    p (hp:(2<=p)%nat) :
   exists (P:Path) (a e delta:R) (q:R->R->R),
     0<a<1 /\ 0<e /\ 0<delta /\ P a=(r,0) /\
     (forall s,s*s=1 -> q s (1/2)=a /\
       derivable_pt_lim (fun t=>X P (q s t)) (1/2) 0 /\
       derivable_pt_lim (fun t=>Y P (q s t)) (1/2) 0 /\
       (forall n,Corder n (q s) /\
          Corder n (fun t=>X P (q s t)) /\ Corder n (fun t=>Y P (q s t))) /\
       (forall t,0<t<1 -> 0<q s t<1 /\ C (P (q s t)) /\
          0<X P (q s t) /\ Y P (q s t)=s*e*(t-1/2)^p)) /\
     (forall x,Rabs(x-a)<delta -> (x<>a -> Y P x<>0) /\
       forall s,s*s=1 -> 0<s*Y P x -> exists t,1/2<t<1 /\ q s t=x).
Proof.
  destruct (smooth_axis_chart _ good _ hr hit) as
     [P [l [a [b [d [hl [ha [hb [sm [eq [der [nz cp]]]]]]]]]]]].
  assert (hz:Y P a=0) by (unfold Y;now rewrite eq).
  destruct (crossing_inverse (X P) (Y P) l a b d (fun n=>proj1 (sm n))
      (fun n=>proj2 (sm n)) hl ha hb hz der nz) as
    [e [D [Q [pe [pd [range [smooth [smooth_x [mid [ord inv]]]]]]]]]].
  destruct (small_ordinates _ _ _ pd hz (cont_d _ _ _ der) (e*(1/2)^p)
      (Rmult_lt_0_compat _ _ pe (pow_lt (1/2) p ltac:(lra)))) as [delta [pdelta close]].
  assert (smooth_y:forall n,Corder n (fun u=>Y P (Q u))).
  { intro n. apply corder_comp; [apply sm|apply smooth|].
    intros u hu. specialize (range _ hu). lra. }
  exists P,a,e,delta,(fun s t=>Q (side_arg p s t)).
  split; [lra|]. split; [exact pe|]. split; [exact pdelta|]. split; [exact eq|].
  split.
  - intros s hs. pose proof (side_arg_in _ hp _ hs) as inside.
    split; [now rewrite side_arg_mid|].
    split; [exact (side_comp_flat p hp s _ (smooth_x 1%nat))|].
    split; [exact (side_comp_flat p hp s _ (smooth_y 1%nat))|].
    split.
    + intro n. split; [exact (corder_comp _ _ _ (smooth n) (side_arg_smooth _ _ _) inside)|].
      split.
      * exact (corder_comp _ _ _ (smooth_x n) (side_arg_smooth _ _ _) inside).
      * exact (corder_comp _ _ _ (smooth_y n) (side_arg_smooth _ _ _) inside).
    + intros t ht. pose proof (range _ (inside t ht)) as ht'.
      destruct (cp _ ltac:(split; apply Rlt_le; [exact (proj1 ht')|exact (proj2 ht')])) as [mem pos].
      split; [lra|]. split; [exact mem|]. split; [exact pos|].
      rewrite ord by now apply inside. unfold side_arg. ring.
  - intros x hx. destruct (close _ hx) as [hD small].
    pose proof (proj2 (inv _ hD)) as back.
    split.
    + intros ne zero. rewrite zero,Rdiv_0_l,Rplus_0_r,mid in back. contradiction (ne (eq_sym back)).
    + intros s hs sy. destruct (side_cover _ hp e pe _ small s hs sy) as [t [ht val]].
      exists t. split; [exact ht|]. now rewrite val.
Qed.

(** Together the two half-branches cover the punctured parameter
    neighborhood. For each point the sign is uniquely prescribed. *)
Lemma both_sides_cover (P:Path) a delta (q:R->R->R)
    (cov:forall x,Rabs(x-a)<delta -> (x<>a -> Y P x<>0) /\
       forall s,s*s=1 -> 0<s*Y P x -> exists t,1/2<t<1 /\ q s t=x)
    x (near:Rabs(x-a)<delta) (ne:x<>a) :
    exists t,1/2<t<1 /\ q (signY (Y P x)) t=x.
Proof.
  destruct (cov _ near) as [non hit]. apply hit; [apply signY_sq|].
  specialize (non ne). unfold signY. destruct Rlt_dec;lra.
Qed.
