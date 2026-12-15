(** The smooth scalar functions used in the graph coefficients. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export Algebra.
From Snitch Require Import Slopes.
Local Open Scope R_scope.

Definition scalarN (m:R) := sqrt (1+m*m).
Definition scalarI (m:R) := /scalarN m.

Lemma scalarN_sq m : scalarN m*scalarN m=1+m*m.
Proof. apply sqrt_def. nra. Qed.
Lemma scalarN_lower m : 1<=scalarN m.
Proof. apply norm_graph_lower. Qed.
Lemma scalarN_upper m u (hm:Rabs m<=u) (hu:0<=u<=1) : Rabs (scalarN m)<=2.
Proof.
  pose proof (norm_graph_bounds _ _ hm). unfold scalarN. rewrite Rabs_pos_eq; nra.
Qed.
Lemma scalarI_bound m : Rabs (scalarI m)<=1.
Proof.
  pose proof (scalarN_lower m).
  unfold scalarI. rewrite Rabs_inv,Rabs_pos_eq by lra.
  pose proof (Rinv_le_contravar 1 (scalarN m) ltac:(lra) ltac:(lra)) as h.
  now rewrite Rinv_1 in h.
Qed.
Lemma scalarV_bound m : Rabs (scalarV m)<=1.
Proof.
  unfold scalarV. rewrite Rdiv_1_l,Rabs_inv,Rabs_pos_eq by nra.
  pose proof (Rinv_le_contravar 1 (1+m*m) ltac:(lra) ltac:(nra)) as h.
  now rewrite Rinv_1 in h.
Qed.
Lemma scalarB_ratio c m : 1-scalarB c m = scalarN c * scalarI m.
Proof. unfold scalarB, scalarI, scalarN, Rdiv. ring. Qed.

Lemma scalarN_close x y u e (hx:Rabs x<=u) (hy:Rabs y<=u)
    (he:Rabs(x-y)<=e) :
    Rabs (scalarN x-scalarN y) <= u*e.
Proof.
  pose proof (scalarN_lower x). pose proof (scalarN_lower y).
  assert (eq:(scalarN x-scalarN y)*(scalarN x+scalarN y)=(x+y)*(x-y)).
  { pose proof (scalarN_sq x). pose proof (scalarN_sq y). nra. }
  apply (f_equal Rabs) in eq. rewrite Rabs_mult, (Rabs_pos_eq (scalarN x+scalarN y)) in eq by lra.
  pose proof (alg_mul _ _ _ _ (alg_add _ _ _ _ hx hy) he) as b.
  pose proof (Rabs_pos (scalarN x-scalarN y)). nra.
Qed.
Lemma scalarI_close x y u e (hx:Rabs x<=u) (hy:Rabs y<=u)
    (he:Rabs(x-y)<=e) :
    Rabs (scalarI x-scalarI y) <= u*e.
Proof.
  pose proof (scalarN_lower x). pose proof (scalarN_lower y).
  replace (scalarI x-scalarI y) with (scalarI x * scalarI y * (scalarN y - scalarN x))
    by (unfold scalarI; field; split; lra).
  pose proof (alg_mul _ _ _ _ (alg_mul _ _ _ _ (scalarI_bound x) (scalarI_bound y))
    (scalarN_close y x u e hy hx ltac:(now rewrite Rabs_minus_sym))). lra.
Qed.
Lemma scalarV_close x y u e (hx:Rabs x<=u) (hy:Rabs y<=u)
    (he:Rabs(x-y)<=e) :
    Rabs (scalarV x-scalarV y) <= 2*u*e.
Proof.
  replace (scalarV x-scalarV y) with (scalarV x * scalarV y * ((x+y)*(y-x)))
    by (unfold scalarV; field; split; nra).
  pose proof (alg_mul _ _ _ _ (alg_mul _ _ _ _ (scalarV_bound x) (scalarV_bound y))
    (alg_mul (x+y) (y-x) (u+u) e (alg_add _ _ _ _ hx hy)
      ltac:(now rewrite Rabs_minus_sym))). nra.
Qed.

Lemma close_scalarV f F u e (hf:Reg u f) (hF:Reg u F) (hu:0<=u<=1)
    (cf:Close e f F) :
    Close (64*e) (fun x a=>scalarV (f x a)) (fun x a=>scalarV (F x a)).
Proof.
  intros x a ha. pose proof (close_nonneg _ _ _ cf).
  eapply Rle_trans.
  - exact (scalarV_close _ _ u e (proj1 (proj2 hf) x a ha)
      (proj1 (proj2 hF) x a ha) (cf x a ha)).
  - nra.
Qed.

Lemma close_scalarB f F g G u e (hf:Reg u f) (hF:Reg u F) (hg:Reg u g)
    (hG:Reg u G) (hu:0<=u<=1) (cf:Close e f F) (cg:Close e g G) :
    Close (64*u*e) (fun x a=>scalarB (g a a) (f x a))
      (fun x a=>scalarB (G a a) (F x a)).
Proof.
  intros x a ha. pose proof (close_nonneg _ _ _ cf).
  replace (scalarB (g a a) (f x a)-scalarB (G a a) (F x a))
    with (- (scalarN (g a a)*scalarI (f x a)-scalarN (G a a)*scalarI (F x a)))
    by (unfold scalarB,scalarN,scalarI,Rdiv; unfold scalarN; ring).
  rewrite Rabs_Ropp.
  eapply Rle_trans.
  - exact (alg_prod_delta _ _ _ _ _ _ _ _
      (scalarN_upper _ _ (proj1 (proj2 hg) a a ha) hu)
      (scalarI_bound _)
      (scalarN_close _ _ _ _ (proj1 (proj2 hg) a a ha)
        (proj1 (proj2 hG) a a ha) (cg a a ha))
      (scalarI_close _ _ _ _ (proj1 (proj2 hf) x a ha)
        (proj1 (proj2 hF) x a ha) (cf x a ha))).
  - nra.
Qed.

Lemma scalarN_jc f (hf:JC f) : JC (fun x a=>scalarN (f x a)).
Proof.
  apply (jc_sqrt _ (jc_add _ _ (jc_const 1) (jc_mul _ _ hf hf))). intros; nra.
Qed.
Lemma scalarI_jc f (hf:JC f) : JC (fun x a=>scalarI (f x a)).
Proof.
  apply (jc_inv _ (scalarN_jc _ hf)).
  intros x a. pose proof (scalarN_lower (f x a)). lra.
Qed.
Lemma scalarV_jc f (hf:JC f) : JC (fun x a=>scalarV (f x a)).
Proof.
  apply (jc_div _ _ (jc_const 1) (jc_add _ _ (jc_const 1) (jc_mul _ _ hf hf))).
  intros; nra.
Qed.
Lemma scalarB_jc f g (hf:JC f) (hg:JC g) :
    JC (fun x a=>scalarB (g a a) (f x a)).
Proof.
  exact (jc_sub _ _ (jc_const 1) (jc_mul _ _ (scalarN_jc _ (jc_diag _ hg)) (scalarI_jc _ hf))).
Qed.

Lemma scalarSq_deriv (f:R->R) x d (h:derivable_pt_lim f x d) :
    derivable_pt_lim (fun t=>1+f t*f t) x (2*f x*d).
Proof.
  replace (2*f x*d) with (0+(d*f x+f x*d)) by ring.
  exact (derivable_pt_lim_plus _ _ x _ _ (derivable_pt_lim_const 1 x)
      (derivable_pt_lim_mult f f _ _ _ h h)).
Qed.
Lemma scalarN_deriv (f:R->R) x d (h:derivable_pt_lim f x d) :
    derivable_pt_lim (fun t=>scalarN (f t)) x (scalarI (f x)*f x*d).
Proof.
  pose proof (scalarN_lower (f x)).
  replace (scalarI (f x)*f x*d) with (/ (2*scalarN (f x)) * (2*f x*d))
     by (unfold scalarI; field; lra).
  exact (derivable_pt_lim_comp (fun t=>1+f t*f t) sqrt x _ _
    (scalarSq_deriv f x d h) (derivable_pt_lim_sqrt (1+f x*f x) ltac:(nra))).
Qed.

Lemma scalarI_deriv (f:R->R) x d (h:derivable_pt_lim f x d) :
    derivable_pt_lim (fun t=>scalarI (f t)) x
      ((-1)*scalarI (f x)*scalarV (f x)*f x*d).
Proof.
  pose proof (scalarN_lower (f x)).
  pose proof (derivable_pt_lim_div (fct_cte 1) (fun t=>scalarN (f t)) x _ _
       (derivable_pt_lim_const 1 x) (scalarN_deriv f x d h) ltac:(lra)) as D.
  eapply (derivable_pt_lim_ext (fun t=>1/scalarN (f t)) _ x).
  - intros t. unfold scalarI. apply Rdiv_1_l.
  - replace ((-1)*scalarI (f x)*scalarV (f x)*f x*d) with
     ((0*scalarN (f x)-scalarI (f x)*f x*d*1)/Rsqr (scalarN (f x))).
    + exact D.
    + unfold scalarV, scalarI, Rsqr. rewrite <- (scalarN_sq (f x)). field; lra.
Qed.

Lemma scalarV_deriv (f:R->R) x d (h:derivable_pt_lim f x d) :
    derivable_pt_lim (fun t=>scalarV (f t)) x
      (-2*(scalarV (f x)*scalarV (f x))*(f x*d)).
Proof.
  replace (-2*(scalarV (f x)*scalarV (f x))*(f x*d)) with
    ((0*(1+f x*f x)-2*f x*d*1)/Rsqr (1+f x*f x))
    by (unfold scalarV, Rsqr; field; nra).
  exact (derivable_pt_lim_div (fct_cte 1) (fun t=>1+f t*f t) x _ _
       (derivable_pt_lim_const 1 x) (scalarSq_deriv f x d h) ltac:(nra)).
Qed.

Lemma scalarB_deriv (f:R->R) c x d (h:derivable_pt_lim f x d) :
    derivable_pt_lim (fun t=>scalarB c (f t)) x
      ((scalarN c*scalarI (f x)*scalarV (f x))*(f x*d)).
Proof.
  pose proof (derivable_pt_lim_minus _ _ x _ _ (derivable_pt_lim_const 1 x)
    (derivable_pt_lim_scal _ (scalarN c) x _ (scalarI_deriv f x d h))) as D.
  replace ((scalarN c*scalarI (f x)*scalarV (f x))*(f x*d)) with
    (0-scalarN c*((-1)*scalarI (f x)*scalarV (f x)*f x*d)) by ring.
  exact D.
Qed.

(** Four auxiliary estimates for Lipschitz products. *)
Lemma sc_sup_mul f g A B (sf:Sup A f) (sg:Sup B g) :
    Sup (A*B) (fun x a=>f x a*g x a).
Proof.
  intros x a ha. exact (alg_mul _ _ _ _ (sf x a ha) (sg x a ha)).
Qed.

Lemma sc_sup_incr f A B (sf:Sup A f) (h:A<=B) : Sup B f.
Proof. intros x a ha. exact (Rle_trans _ _ _ (sf x a ha) h). Qed.

Lemma sc_lip_incr f A B (lf:Lip A f) (h:A<=B) : Lip B f.
Proof.
  intros x y a ha. eapply Rle_trans; [apply lf,ha|].
  apply Rmult_le_compat_r; [apply Rabs_pos|exact h].
Qed.

Lemma sc_const c : Sup (Rabs c) (fun _ _=>c) /\ Lip 0 (fun _ _=>c).
Proof.
  split; [intros x a ha; right; reflexivity|].
  intros x y a ha. rewrite Rminus_diag_eq,Rabs_R0; lra.
Qed.

Lemma scalarV_est f u (hf:Reg u f) (hu:0<=u<=1) :
    Sup 1 (fun x a=>scalarV (f x a)) /\ Lip 2 (fun x a=>scalarV (f x a)).
Proof.
  split; [intros x a _; apply scalarV_bound|].
  pose proof (reg_lip f u hf) as lf.
  pose proof (proj1 (proj2 hf)) as sf.
  intros x y a ha.
  eapply Rle_trans; [exact (scalarV_close _ _ _ _ (sf x a ha) (sf y a ha) (lf x y a ha))|].
  rewrite <-Rmult_assoc. apply Rmult_le_compat_r; [apply Rabs_pos|nra].
Qed.
Lemma scalarN_est f u (hf:Reg u f) (hu:0<=u<=1) :
    Sup 2 (fun x a=>scalarN (f x a)) /\ Lip 1 (fun x a=>scalarN (f x a)).
Proof.
  pose proof (reg_lip f u hf) as lf. pose proof (proj1 (proj2 hf)) as sf.
  split; [intros x a ha; exact (scalarN_upper _ _ (sf x a ha) hu)|].
  intros x y a ha.
  eapply Rle_trans; [exact (scalarN_close _ _ _ _ (sf x a ha) (sf y a ha) (lf x y a ha))|].
  rewrite <-Rmult_assoc. apply Rmult_le_compat_r; [apply Rabs_pos|nra].
Qed.
Lemma scalarI_est f u (hf:Reg u f) (hu:0<=u<=1) :
    Sup 1 (fun x a=>scalarI (f x a)) /\ Lip 1 (fun x a=>scalarI (f x a)).
Proof.
  split; [intros x a _; apply scalarI_bound|].
  pose proof (reg_lip f u hf) as lf. pose proof (proj1 (proj2 hf)) as sf.
  intros x y a ha.
  eapply Rle_trans; [exact (scalarI_close _ _ _ _ (sf x a ha) (sf y a ha) (lf x y a ha))|].
  rewrite <-Rmult_assoc. apply Rmult_le_compat_r; [apply Rabs_pos|nra].
Qed.

(** A common chain-rule estimate. Writing the derivative in the form
    c f f_x makes the two small factors explicit. *)
Lemma sc_compose (f F c:Field) u K (hf:Reg u f) (hF:JC F)
    (hc:JC c) (der:HasX F (fun x a=>c x a*(f x a*Dx f x a)))
    (sf:Sup K F) (sc:Sup 4 c) (lc:Lip 16 c) (hK:24*u^2<=K) :
    Reg K F.
Proof.
  pose proof (reg_lip _ _ hf) as lf.
  destruct hf as [[jf [df jdf]] [bf [bdf ldf]]].
  pose proof (sc_sup_mul _ _ _ _ bf bdf) as sfdf.
  pose proof (alg_lip_mul _ _ _ _ _ _ bf bdf lf ldf) as lfdf.
  apply (reg_intro _ _ K hF (jc_mul _ _ hc (jc_mul _ _ jf jdf)) der sf).
  - eapply sc_sup_incr; [exact (sc_sup_mul _ _ _ _ sc sfdf)|nra].
  - eapply sc_lip_incr; [exact (alg_lip_mul _ _ _ _ _ _ sc sfdf lc lfdf)|nra].
Qed.

Theorem reg_scalarV f u (hf:Reg u f) (hu:0<=u<=1) :
    Reg 64 (fun x a=>scalarV (f x a)).
Proof.
  pose proof (proj1 (proj1 hf)) as jf.
  pose proof (scalarV_jc _ jf) as jv. destruct (scalarV_est _ _ hf hu) as [sv lv].
  destruct (sc_const (-2)) as [s2 l2].
  replace (Rabs (-2)) with 2 in s2 by (rewrite Rabs_left; lra).
  apply (sc_compose _ _ (fun x a=> -2*(scalarV (f x a)*scalarV (f x a))) u 64 hf jv).
  - exact (jc_scale _ _ (jc_mul _ _ jv jv)).
  - intros x a. exact (scalarV_deriv _ _ _ (proj1 (proj2 (proj1 hf)) x a)).
  - eapply sc_sup_incr; [exact sv|lra].
  - eapply sc_sup_incr; [exact (sc_sup_mul _ _ _ _ s2 (sc_sup_mul _ _ _ _ sv sv))|lra].
  - eapply sc_lip_incr.
    + exact (alg_lip_mul _ _ _ _ _ _ s2 (sc_sup_mul _ _ _ _ sv sv)
        l2 (alg_lip_mul _ _ _ _ _ _ sv sv lv lv)).
    + lra.
  - nra.
Qed.

Theorem reg_scalarB f g u (hf:Reg u f) (hg:Reg u g) (hu:0<=u<=1) :
    Reg (64*u^2) (fun x a=>scalarB (g a a) (f x a)).
Proof.
  pose proof (proj1 (proj1 hf)) as jf. pose proof (proj1 (proj1 hg)) as jg.
  pose proof (scalarB_jc _ _ jf jg) as jb.
  destruct (scalarV_est _ _ hf hu) as [sv lv].
  destruct (scalarN_est _ _ (reg_diag _ _ hg) hu) as [sn ln].
  destruct (scalarI_est _ _ hf hu) as [si li].
  pose proof (sc_sup_mul _ _ _ _ sn si) as sl.
  pose proof (alg_lip_mul _ _ _ _ _ _ sn si ln li) as ll.
  apply (sc_compose _ _ (fun x a=>scalarN (g a a)*scalarI (f x a)*scalarV (f x a))
        u _ hf jb).
  - exact (jc_mul _ _ (jc_mul _ _ (scalarN_jc _ (jc_diag _ jg)) (scalarI_jc _ jf))
      (scalarV_jc _ jf)).
  - intros x a. exact (scalarB_deriv _ (g a a) _ _ (proj1 (proj2 (proj1 hf)) x a)).
  - intros x a ha. eapply Rle_trans.
    + exact (graph_ratio_bounds _ _ _ (proj1 (proj2 hf) x a ha) (proj1 (proj2 hg) a a ha)).
    + nra.
  - eapply sc_sup_incr; [exact (sc_sup_mul _ _ _ _ sl sv)|lra].
  - eapply sc_lip_incr; [exact (alg_lip_mul _ _ _ _ _ _ sl sv ll lv)|lra].
  - nra.
Qed.

Theorem reg_scalarN f u (hf:Reg u f) (hu:0<=u<=1) :
    Reg 24 (fun x a=>sqrt (1+f x a*f x a)).
Proof.
  pose proof (proj1 (proj1 hf)) as jf.
  destruct (scalarI_est _ _ hf hu) as [si li].
  apply (sc_compose _ _ _ u 24 hf (scalarN_jc _ jf) (scalarI_jc _ jf)).
  - intros x a. rewrite <- Rmult_assoc.
    exact (scalarN_deriv _ _ _ (proj1 (proj2 (proj1 hf)) x a)).
  - eapply sc_sup_incr; [exact (proj1 (scalarN_est _ _ hf hu))|lra].
  - eapply sc_sup_incr; [exact si|lra].
  - eapply sc_lip_incr; [exact li|lra].
  - nra.
Qed.

Theorem reg_scalarI f u (hf:Reg u f) (hu:0<=u<=1) :
    Reg 24 (fun x a=> /sqrt (1+f x a*f x a)).
Proof.
  pose proof (proj1 (proj1 hf)) as jf.
  destruct (scalarI_est _ _ hf hu) as [si li].
  destruct (scalarV_est _ _ hf hu) as [sv lv].
  destruct (sc_const (-1)) as [s1 l1].
  replace (Rabs (-1)) with 1 in s1 by (rewrite Rabs_left; lra).
  pose proof (sc_sup_mul _ _ _ _ s1 si) as sn.
  pose proof (alg_lip_mul _ _ _ _ _ _ s1 si l1 li) as ln.
  apply (sc_compose _ _ (fun x a=>(-1)*scalarI (f x a)*scalarV (f x a))
        u 24 hf (scalarI_jc _ jf)).
  - exact (jc_mul _ _ (jc_scale _ _ (scalarI_jc _ jf)) (scalarV_jc _ jf)).
  - intros x a. rewrite <- Rmult_assoc.
    exact (scalarI_deriv _ _ _ (proj1 (proj2 (proj1 hf)) x a)).
  - eapply sc_sup_incr; [exact si|lra].
  - eapply sc_sup_incr; [exact (sc_sup_mul _ _ _ _ sn sv)|lra].
  - eapply sc_lip_incr; [exact (alg_lip_mul _ _ _ _ _ _ sn sv ln lv)|lra].
  - nra.
Qed.

Lemma close_scalarN f F u e (hf:Reg u f) (hF:Reg u F) (cf:Close e f F) :
    Close (u*e) (fun x a=>sqrt (1+f x a*f x a)) (fun x a=>sqrt (1+F x a*F x a)).
Proof.
  intros x a ha. exact (scalarN_close _ _ u e (proj1 (proj2 hf) x a ha)
      (proj1 (proj2 hF) x a ha) (cf x a ha)).
Qed.
Lemma close_scalarI f F u e (hf:Reg u f) (hF:Reg u F) (cf:Close e f F) :
    Close (u*e) (fun x a=> /sqrt (1+f x a*f x a)) (fun x a=> /sqrt (1+F x a*F x a)).
Proof.
  intros x a ha. exact (scalarI_close _ _ u e (proj1 (proj2 hf) x a ha)
      (proj1 (proj2 hF) x a ha) (cf x a ha)).
Qed.
