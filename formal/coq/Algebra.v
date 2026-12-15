(** Quantitative scalar calculus for the transformed transport equation.
    All fields have a jointly continuous first spatial derivative on R^2.
    Bounds are uniform on R times the sweep time window. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export Joint.
From Snitch Require Import Quotient Slopes.
Local Open Scope R_scope.

Definition scalarV (m:R) := 1/(1+m*m).
Definition scalarB (c m:R) := 1-sqrt(1+c*c)/sqrt(1+m*m).

Lemma sup_nonneg f A (h:Sup A f) : 0 <= A.
Proof. pose proof (h 0 0 ltac:(unfold window; lra)). pose proof (Rabs_pos (f 0 0)). lra. Qed.

Lemma close_nonneg f g A (h:Close A f g) : 0 <= A.
Proof.
  pose proof (h 0 0 ltac:(unfold window; lra)). pose proof (Rabs_pos (f 0 0-g 0 0)). lra.
Qed.

Lemma reg_nonneg f A (h:Reg A f) : 0 <= A.
Proof. exact (sup_nonneg f A (proj1 (proj2 h))). Qed.

Lemma reg_intro f d A (jf:JC f) (jd:JC d) (hd:HasX f d)
    (sf:Sup A f) (sd:Sup A d) (ld:Lip A d) : Reg A f.
Proof.
  assert (E:Dx f=d).
  { apply functional_extensionality; intro x.
    apply functional_extensionality; intro a. apply diff_eq. apply hd. }
  unfold Reg, GX. now rewrite E.
Qed.

Lemma reg_increase f A B (hf:Reg A f) (le:A<=B) : Reg B f.
Proof.
  destruct hf as [gx [sf [sd ld]]]. split; [assumption|]. split.
  - intros x a ha. exact (Rle_trans _ _ _ (sf x a ha) le).
  - split.
    + intros x a ha. exact (Rle_trans _ _ _ (sd x a ha) le).
    + intros x y a ha. eapply Rle_trans; [apply ld,ha|].
      apply Rmult_le_compat_r; [apply Rabs_pos|exact le].
Qed.

Lemma close_increase f g A B (cf:Close A f g) (le:A<=B) : Close B f g.
Proof. intros x a ha. exact (Rle_trans _ _ _ (cf x a ha) le). Qed.

Lemma reg_lip f A (hf:Reg A f) : Lip A f.
Proof.
  destruct hf as [[_ [hd _]] [_ [sd _]]]. intros x y a ha.
  destruct (MVT_abs (fun t=>f t a) (fun t=>Dx f t a) y x
    (fun t _=>hd t a)) as [c [hc _]].
  rewrite hc. apply Rmult_le_compat_r; [apply Rabs_pos|apply sd,ha].
Qed.

Lemma alg_add x y A B (hx:Rabs x<=A) (hy:Rabs y<=B) : Rabs (x+y)<=A+B.
Proof. eapply Rle_trans; [apply Rabs_triang|lra]. Qed.
Lemma alg_sub x y A B (hx:Rabs x<=A) (hy:Rabs y<=B) : Rabs (x-y)<=A+B.
Proof. unfold Rminus. apply alg_add; [exact hx|now rewrite Rabs_Ropp]. Qed.
Lemma alg_mul x y A B (hx:Rabs x<=A) (hy:Rabs y<=B) : Rabs (x*y)<=A*B.
Proof. rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; assumption. Qed.

Lemma alg_prod_delta x y X Y A B e k (hx:Rabs x<=A) (hY:Rabs Y<=B)
    (dx:Rabs(x-X)<=e) (dy:Rabs(y-Y)<=k) : Rabs (x*y-X*Y)<=A*k+e*B.
Proof.
  replace (x*y-X*Y) with (x*(y-Y)+(x-X)*Y) by ring.
  apply alg_add; apply alg_mul; assumption.
Qed.

Lemma close_add f F g G e k (cf:Close e f F) (cg:Close k g G) :
    Close (e+k) (fun x a=>f x a+g x a) (fun x a=>F x a+G x a).
Proof.
  intros x a ha.
  replace (f x a+g x a-(F x a+G x a)) with ((f x a-F x a)+(g x a-G x a)) by ring.
  apply alg_add; [apply cf|apply cg]; exact ha.
Qed.
Lemma close_sub f F g G e k (cf:Close e f F) (cg:Close k g G) :
    Close (e+k) (fun x a=>f x a-g x a) (fun x a=>F x a-G x a).
Proof.
  intros x a ha.
  replace (f x a-g x a-(F x a-G x a)) with ((f x a-F x a)-(g x a-G x a)) by ring.
  apply alg_sub; [apply cf|apply cg]; exact ha.
Qed.
Lemma close_scale c f F e (cf:Close e f F) :
    Close (Rabs c*e) (fun x a=>c*f x a) (fun x a=>c*F x a).
Proof.
  intros x a ha. rewrite <- Rmult_minus_distr_l.
  apply alg_mul; [right; reflexivity|apply cf,ha].
Qed.
Lemma close_mul f F g G A B e k (hf:Reg A f) (hG:Reg B G)
    (cf:Close e f F) (cg:Close k g G) :
    Close (A*k+e*B) (fun x a=>f x a*g x a) (fun x a=>F x a*G x a).
Proof.
  intros x a ha. apply alg_prod_delta.
  - exact (proj1 (proj2 hf) x a ha).
  - exact (proj1 (proj2 hG) x a ha).
  - apply cf,ha.
  - apply cg,ha.
Qed.

Lemma alg_lip_mul f g A B K L (sf:Sup A f) (sg:Sup B g)
    (lf:Lip K f) (lg:Lip L g) :
    Lip (A*L+K*B) (fun x a=>f x a*g x a).
Proof.
  intros x y a ha. replace ((A*L+K*B)*Rabs(x-y))
    with (A*(L*Rabs(x-y))+(K*Rabs(x-y))*B) by ring.
  exact (alg_prod_delta _ _ _ _ _ _ _ _ (sf x a ha) (sg y a ha)
    (lf x y a ha) (lg x y a ha)).
Qed.

Lemma alg_lip_add f g A B (lf:Lip A f) (lg:Lip B g) :
    Lip (A+B) (fun x a=>f x a+g x a).
Proof.
  intros x y a ha. rewrite Rmult_plus_distr_r.
  replace (f x a+g x a-(f y a+g y a)) with ((f x a-f y a)+(g x a-g y a)) by ring.
  apply alg_add; [apply lf|apply lg]; exact ha.
Qed.
Lemma alg_lip_sub f g A B (lf:Lip A f) (lg:Lip B g) :
    Lip (A+B) (fun x a=>f x a-g x a).
Proof.
  intros x y a ha. rewrite Rmult_plus_distr_r.
  replace (f x a-g x a-(f y a-g y a)) with ((f x a-f y a)-(g x a-g y a)) by ring.
  apply alg_sub; [apply lf|apply lg]; exact ha.
Qed.

Lemma reg_add f g A B (hf:Reg A f) (hg:Reg B g) :
    Reg (A+B) (fun x a=>f x a+g x a).
Proof.
  destruct hf as [[jf [df jdf]] [sf [sdf ldf]]].
  destruct hg as [[jg [dg jdg]] [sg [sdg ldg]]].
  eapply reg_intro.
  - exact (jc_add _ _ jf jg).
  - exact (jc_add _ _ jdf jdg).
  - intros x a. exact (derivable_pt_lim_plus _ _ _ _ _ (df x a) (dg x a)).
  - intros x a ha. apply alg_add; [apply sf|apply sg]; exact ha.
  - intros x a ha. apply alg_add; [apply sdf|apply sdg]; exact ha.
  - exact (alg_lip_add _ _ _ _ ldf ldg).
Qed.

Lemma reg_sub f g A B (hf:Reg A f) (hg:Reg B g) :
    Reg (A+B) (fun x a=>f x a-g x a).
Proof.
  destruct hf as [[jf [df jdf]] [sf [sdf ldf]]].
  destruct hg as [[jg [dg jdg]] [sg [sdg ldg]]].
  eapply reg_intro.
  - exact (jc_sub _ _ jf jg).
  - exact (jc_sub _ _ jdf jdg).
  - intros x a. exact (derivable_pt_lim_minus _ _ _ _ _ (df x a) (dg x a)).
  - intros x a ha. apply alg_sub; [apply sf|apply sg]; exact ha.
  - intros x a ha. apply alg_sub; [apply sdf|apply sdg]; exact ha.
  - exact (alg_lip_sub _ _ _ _ ldf ldg).
Qed.

Lemma reg_mul f g A B (hf:Reg A f) (hg:Reg B g) :
    Reg (4*A*B) (fun x a=>f x a*g x a).
Proof.
  pose proof (reg_lip _ _ hf) as lf. pose proof (reg_lip _ _ hg) as lg.
  pose proof (reg_nonneg _ _ hf) as ha. pose proof (reg_nonneg _ _ hg) as hb.
  destruct hf as [[jf [df jdf]] [sf [sdf ldf]]].
  destruct hg as [[jg [dg jdg]] [sg [sdg ldg]]].
  eapply reg_intro.
  - exact (jc_mul _ _ jf jg).
  - exact (jc_add _ _ (jc_mul _ _ jdf jg) (jc_mul _ _ jf jdg)).
  - intros x a. exact (derivable_pt_lim_mult _ _ _ _ _ (df x a) (dg x a)).
  - intros x a ha'. eapply Rle_trans; [apply (alg_mul _ _ A B); [apply sf|apply sg]; exact ha' |nra].
  - intros x a ha'. eapply Rle_trans.
    + exact (alg_add _ _ _ _ (alg_mul _ _ _ _ (sdf x a ha') (sg x a ha'))
                               (alg_mul _ _ _ _ (sf x a ha') (sdg x a ha'))).
    + nra.
  - replace (4*A*B) with ((A*B+A*B)+(A*B+A*B)) by ring.
    exact (alg_lip_add _ _ _ _ (alg_lip_mul _ _ _ _ _ _ sdf sg ldf lg)
      (alg_lip_mul _ _ _ _ _ _ sf sdg lf ldg)).
Qed.

Lemma reg_scale c f A (hf:Reg A f) :
    Reg (Rabs c*A) (fun x a=>c*f x a).
Proof.
  destruct hf as [[jf [df jdf]] [sf [sdf ldf]]].
  eapply reg_intro.
  - exact (jc_scale c _ jf).
  - exact (jc_scale c _ jdf).
  - intros x a. exact (derivable_pt_lim_scal _ c _ _ (df x a)).
  - intros x a ha. apply alg_mul; [right; reflexivity|apply sf,ha].
  - intros x a ha. apply alg_mul; [right; reflexivity|apply sdf,ha].
  - intros x y a ha. rewrite <- Rmult_minus_distr_l, Rmult_assoc.
    apply alg_mul; [right; reflexivity|apply ldf,ha].
Qed.

Lemma reg_static k A (j:JC (fun _ a=>k a)) (s:forall a, window a -> Rabs (k a)<=A) :
    Reg A (fun _ a=>k a).
Proof.
  assert (ha:0<=A) by (apply (sup_nonneg (fun _ a=>k a)); intros x a h; apply s,h).
  eapply reg_intro.
  - exact j.
  - exact (jc_const 0).
  - intros x a. apply derivable_pt_lim_const.
  - intros x a h. apply s,h.
  - intros. intros x a h. now rewrite Rabs_R0.
  - intros x y a h. rewrite Rminus_diag_eq, Rabs_R0; [apply Rmult_le_pos; [exact ha|apply Rabs_pos]|reflexivity].
Qed.
Lemma reg_const c : Reg (Rabs c) (fun _ _=>c).
Proof. apply (reg_static (fun _=>c)); [apply jc_const|intros; right; reflexivity]. Qed.
Lemma reg_diag f A (hf:Reg A f) : Reg A (fun _ a=>f a a).
Proof.
  apply (reg_static (fun a=>f a a)).
  - exact (jc_diag f (proj1 (proj1 hf))).
  - intros a ha. exact (proj1 (proj2 hf) a a ha).
Qed.

(** Secants with moving anchor. The pointwise cancellation on the
    diagonal is quantitatively stable in the spatial Lipschitz norm. *)
Definition asec (f:Field) : Field :=
  fun x a=>vanishing_secant a (fun y=>f y a) (fun y=>Dx f y a) x.
Definition arem (f:Field) : Field := fun x a=>Dx f x a-asec f x a.

Lemma asec_at f a : asec f a a=Dx f a a.
Proof. exact (vanishing_secant_at a (fun y=>f y a) (fun y=>Dx f y a)). Qed.
Lemma asec_off f x a (hne:x<>a) : asec f x a=f x a/(x-a).
Proof. exact (vanishing_secant_off a (fun y=>f y a) (fun y=>Dx f y a) x hne). Qed.
Lemma asec_times f x a (vf:Vanish f) : asec f x a * (x-a) = f x a.
Proof.
  destruct (Req_dec x a) as [->|hn].
  - rewrite (vf a). ring.
  - rewrite asec_off by assumption. field; lra.
Qed.

Lemma asec_mvt f (hf:GX f) (vf:Vanish f) x a :
    exists y, (x<=y<=a \/ a<=y<=x) /\ asec f x a = Dx f y a.
Proof.
  destruct hf as [_ [df _]].
  destruct (Rtotal_order x a) as [H|[->|H]].
  - destruct (MVT_cor2 (fun t=>f t a) (fun t=>Dx f t a) x a H
      (fun y _ => df y a)) as [y [he h]].
    exists y. split; [left;lra|]. rewrite (vf a) in he.
    rewrite asec_off by lra. replace (f x a) with (Dx f y a*(x-a)) by nra.
    field; lra.
  - exists a. split; [left;lra|apply asec_at].
  - destruct (MVT_cor2 (fun t=>f t a) (fun t=>Dx f t a) a x H
      (fun y _ => df y a)) as [y [he h]].
    exists y. split; [right;lra|]. rewrite (vf a), Rminus_0_r in he.
    rewrite asec_off by lra. rewrite he. field; lra.
Qed.

Lemma asec_joint f (hf:GX f) (vf:Vanish f) : JC (asec f).
Proof.
  destruct hf as [jf [df jdf]].
  intros x a. destruct (Req_dec x a) as [->|hn].
  - intros e he. destruct (jdf a a e he) as [d [hd h]].
    exists d. split; [exact hd|]. intros y b hy hb.
    destruct (asec_mvt f (conj jf (conj df jdf)) vf y b) as [z [hz hsec]].
    rewrite hsec, asec_at. apply h; [|exact hb].
    apply Rabs_def2 in hy. apply Rabs_def2 in hb. apply Rabs_def1; lra.
  - assert (hi:continuity_pt Rinv (x-a)).
    { apply (continuity_pt_inv id); [apply derivable_continuous_pt,derivable_pt_id|unfold id;lra]. }
    pose proof (jc_at_comp _ _ x a (jc_sub _ _ jc_x jc_a x a) hi) as hinv.
    pose proof (jc_at_mul _ _ x a (jf x a) hinv) as hmul.
    intros e he. destruct (hmul e he) as [d [hd h]].
    assert (hp:0<Rabs(x-a)/2) by (pose proof (Rabs_pos_lt (x-a) ltac:(lra));lra).
    exists (Rmin d (Rabs(x-a)/2)). split; [apply Rmin_pos; auto|].
    intros y b hy hb.
    pose proof (Rmin_l d (Rabs(x-a)/2)). pose proof (Rmin_r d (Rabs(x-a)/2)).
    assert (hne:y<>b).
    { intro E. subst b. pose proof (tri x y a). rewrite (Rabs_minus_sym x y) in H1. lra. }
    rewrite (asec_off f y b hne), (asec_off f x a hn).
    exact (h y b ltac:(lra) ltac:(lra)).
Qed.

Lemma asec_sup f A (hf:Reg A f) (vf:Vanish f) : Sup A (asec f).
Proof.
  intros x a ha. destruct (asec_mvt f (proj1 hf) vf x a) as [y [_ E]].
  rewrite E. exact (proj1 (proj2 (proj2 hf)) y a ha).
Qed.

Lemma asec_anchor f A (hf:Reg A f) (vf:Vanish f) x a (ha:window a) :
    Rabs (asec f x a-Dx f a a)<=A*Rabs (x-a) /\
    Rabs (Dx f x a-asec f x a)<=A*Rabs (x-a).
Proof.
  destruct (asec_mvt f (proj1 hf) vf x a) as [y [hy E]]. rewrite E.
  pose proof (reg_nonneg _ _ hf) as hp.
  pose proof (proj2 (proj2 (proj2 hf))) as L.
  split; eapply Rle_trans; [apply L,ha| |apply L,ha|].
  all: apply Rmult_le_compat_l; try assumption.
  all: destruct hy; [rewrite !Rabs_left1 by lra|rewrite !Rabs_pos_eq by lra]; lra.
Qed.

Lemma asec_lip f A (hf:Reg A f) (vf:Vanish f) : Lip A (asec f).
Proof.
  pose proof (reg_nonneg _ _ hf) as hp.
  assert (E:forall x y a, window a -> x<=y ->
    Rabs (asec f x a-asec f y a)<=A*Rabs (x-y)).
  { intros x y a ha hxy.
    destruct (Req_dec x y) as [->|hn].
    { rewrite !Rminus_diag_eq, !Rabs_R0; nra. }
    destruct (Rle_dec x a), (Rle_dec a y).
    { eapply Rle_trans; [apply (tri _ (Dx f a a))|].
      rewrite (Rabs_minus_sym (Dx f a a) (asec f y a)).
      eapply Rle_trans.
      + exact (Rplus_le_compat _ _ _ _ (proj1 (asec_anchor f A hf vf x a ha))
                  (proj1 (asec_anchor f A hf vf y a ha))).
      + rewrite (Rabs_left1 (x-a)), (Rabs_pos_eq (y-a)), (Rabs_left1 (x-y)) by lra. nra. }
    all: assert (off:forall z, x<=z<=y -> z<>a) by (intros; lra).
    all: destruct (MVT_abs (fun t=>asec f t a)
        (fun t=>(Dx f t a-asec f t a)/(t-a)) y x) as [c [hc hxy']].
    all: try (intros c hc; rewrite Rmin_right, Rmax_left in hc by lra;
      exact (vanishing_secant_derivative a (fun t=>f t a) (fun t=>Dx f t a) c
              (off c hc) (proj1 (proj2 (proj1 hf)) c a))).
    all: rewrite Rmin_right, Rmax_left in hxy' by lra;
      rewrite hc; apply Rmult_le_compat_r; [apply Rabs_pos|];
      pose proof (off c hxy') as hne;
      apply (Rmult_le_reg_r (Rabs(c-a))); [apply Rabs_pos_lt; lra|];
      rewrite <-Rabs_mult; replace ((Dx f c a-asec f c a)/(c-a)*(c-a))
         with (Dx f c a-asec f c a) by (field;lra);
      exact (proj2 (asec_anchor f A hf vf c a ha)). }
  intros x y a ha. destruct (Rle_dec x y).
  - apply E; assumption.
  - rewrite Rabs_minus_sym, (Rabs_minus_sym x y). apply E; [assumption|lra].
Qed.

Lemma close_quot f F g G A B e k (hf:Reg A f) (hG:Reg B G)
    (vf:Vanish f) (vG:Vanish G) (cf:Close e f F) (cg:Close k g G) :
    Close (A*k+e*B) (fun x a=>f x a*g x a/(x-a)) (fun x a=>F x a*G x a/(x-a)).
Proof.
  intros x a ha. destruct (Req_dec x a) as [->|hn].
  - replace (a-a) with 0 by ring. unfold Rdiv. rewrite Rinv_0,!Rmult_0_r,
      Rminus_diag_eq,Rabs_R0 by reflexivity.
    apply Rplus_le_le_0_compat; apply Rmult_le_pos;
      [exact (reg_nonneg _ _ hf)|exact (close_nonneg _ _ _ cg)|
       exact (close_nonneg _ _ _ cf)|exact (reg_nonneg _ _ hG)].
  - replace (f x a*g x a/(x-a)-F x a*G x a/(x-a))
      with (asec f x a*(g x a-G x a)+(f x a-F x a)*asec G x a)
      by (rewrite !asec_off by lra; unfold Rdiv; ring).
    apply alg_add; apply alg_mul.
    + exact (asec_sup f A hf vf x a ha).
    + apply cg,ha.
    + apply cf,ha.
    + exact (asec_sup G B hG vG x a ha).
Qed.

Lemma arem_sup f A (hf:Reg A f) (vf:Vanish f) : Sup (A+A) (arem f).
Proof.
  intros x a ha.
  exact (alg_sub _ _ _ _ (proj1 (proj2 (proj2 hf)) x a ha)
      (asec_sup f A hf vf x a ha)).
Qed.
Lemma arem_lip f A (hf:Reg A f) (vf:Vanish f) : Lip (A+A) (arem f).
Proof.
  exact (alg_lip_sub _ _ _ _ (proj2 (proj2 (proj2 hf))) (asec_lip f A hf vf)).
Qed.

Lemma reg_quot f g A B (hf:Reg A f) (hg:Reg B g) (vf:Vanish f) (vg:Vanish g) :
    Reg (14*A*B) (fun x a=>f x a*g x a/(x-a)).
Proof.
  pose proof (reg_nonneg _ _ hf) as ha. pose proof (reg_nonneg _ _ hg) as hb.
  pose proof (asec_joint _ (proj1 hf) vf) as jsf.
  pose proof (asec_joint _ (proj1 hg) vg) as jsg.
  pose proof (arem_sup _ _ hf vf) as rf. pose proof (arem_sup _ _ hg vg) as rg.
  pose proof (arem_lip _ _ hf vf) as lrf. pose proof (arem_lip _ _ hg vg) as lrg.
  pose proof (asec_sup _ _ hf vf) as sf'.
  destruct hf as [[jf [df jdf]] [sf [sdf ldf]]].
  destruct hg as [[jg [dg jdg]] [sg [sdg ldg]]].
  assert (E:(fun x a=>f x a*g x a/(x-a))=(fun x a=>asec f x a*g x a)).
  { apply functional_extensionality; intro x. apply functional_extensionality; intro a.
    destruct (Req_dec x a) as [->|hn].
    - rewrite (vg a). unfold Rdiv. ring.
    - rewrite asec_off by assumption. unfold Rdiv. ring. }
  apply (reg_intro _ (fun x a=>Dx f x a*Dx g x a-arem f x a*arem g x a)).
  - rewrite E. exact (jc_mul _ _ jsf jg).
  - exact (jc_sub _ _ (jc_mul _ _ jdf jdg)
      (jc_mul _ _ (jc_sub _ _ jdf jsf) (jc_sub _ _ jdg jsg))).
  - intros x a. exact (quotient_derivative a (fun y=>f y a) (fun y=>Dx f y a)
      (fun y=>g y a) (fun y=>Dx g y a) x (vf a) (vg a) (df x a) (dg x a)).
  - rewrite E. intros x a hw.
    eapply Rle_trans; [exact (alg_mul _ _ _ _ (sf' x a hw) (sg x a hw))|nra].
  - intros x a hw. eapply Rle_trans.
    + exact (alg_sub _ _ _ _ (alg_mul _ _ _ _ (sdf x a hw) (sdg x a hw))
            (alg_mul _ _ _ _ (rf x a hw) (rg x a hw))).
    + nra.
  - pose proof (alg_lip_sub _ _ _ _ (alg_lip_mul _ _ _ _ _ _ sdf sdg ldf ldg)
       (alg_lip_mul _ _ _ _ _ _ rf rg lrf lrg)) as L.
    intros x y a hw. eapply Rle_trans; [exact (L x y a hw)|].
    apply Rmult_le_compat_r; [apply Rabs_pos|nra].
Qed.
