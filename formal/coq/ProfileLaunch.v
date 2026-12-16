(** Uniform long-run offsets for a list of actual profiles.  The
    profiles already resolve the singular original parametrizations
    at axial hits. Recover (b0,G) from these profiles by a fixed linear
    map, without using any differentiability of the original labels. *)
From Coq Require Import Reals Psatz Field List FunctionalExtensionality.
From Snitch Require Export ProfileList LongBounds.
From Snitch Require Import Initial ArcGraph RadialGlue.
Local Open Scope R_scope.

Definition launch_b p m (A:FarArc) u := ((1-normalized p)/m)*ay A u.
Definition launch_g m (A:FarArc) u := (-1/m)*ax A u.

Definition launch_arc p m R0 (A:FarArc) : FarArc :=
  {| ax:=fun u=>launchX p (normalized p) R0 (launch_b p m A u) (launch_g m A u);
     ay:=fun u=>launchY p (normalized p) R0 (launch_b p m A u) (launch_g m A u) |}.

Definition launch_ideal p m R0 (A:FarArc) : FarArc :=
  {| ax:=fun u=>(-1/m)*ay A u;
     ay:=fun u=>(launchL p R0/m)*ax A u |}.

(** Finite norms here and below are on the closed unit interval,
    including two-sided derivatives of the extensions at each end.
    We require no uniform upper bounds on the higher derivatives. *)
Lemma launch_fn_step j f d
    (der:forall u,0<=u<=1 -> derivable_pt_lim f u (d u))
    (sm:finite_norm j d) : finite_norm (S j) f.
Proof.
  destruct sm as [K hd].
  destruct (compact_small_zero f (fun u hu=>cont_d _ _ _ (der u hu))) as [M hf].
  exists (Rmax M K). split.
  - exact (proj1 (small_increase _ _ _ _ hf (Rmax_l _ _))).
  - exists d. split;[exact der|exact (small_increase _ _ _ _ hd (Rmax_r _ _))].
Qed.

Lemma launch_fn_opp j f (hf:finite_norm j f) :
    finite_norm j (fun u=> - f u).
Proof.
  replace (fun u=> - f u) with (fun u=> -1*f u) by (apply functional_extensionality;intro;ring).
  apply fn_mul;[apply fn_constant|exact hf].
Qed.

Lemma launch_fn_pow j n f (hf:finite_norm j f) :
    finite_norm j (fun u=>f u^n).
Proof.
  induction n; cbn [pow]; [apply fn_constant|apply fn_mul;assumption].
Qed.

Lemma launch_fn_div j f g (hf:finite_norm j f) (hg:finite_norm j g)
    (pos:forall u,0<=u<=1 -> 0<g u) :
    finite_norm j (fun u=>f u/g u).
Proof. unfold Rdiv. apply fn_mul;[exact hf|now apply fn_inv]. Qed.

Lemma launch_fn_real j f a (hf:finite_norm j f)
    (pos:forall u,0<=u<=1 -> 0<f u) :
    finite_norm j (fun u=>Rpower (f u) a).
Proof.
  revert a. induction j;intro a.
  - destruct hf as [K hf]. apply compact_small_zero. intros u hu.
    exact (continuity_pt_comp _ _ _ (proj1 (sm_head _ _ _ hf u hu))
      (cont_d _ _ _ (derivable_pt_lim_power _ a (pos u hu)))).
  - destruct hf as [K hf]. destruct (proj2 hf) as [d [der sm]].
    apply (launch_fn_step _ _ (fun u=>a*Rpower (f u) (a-1)*d u)).
    + intros u hu. exact (derivable_pt_lim_comp _ _ _ _ _ (der u hu)
        (derivable_pt_lim_power _ a (pos u hu))).
    + apply fn_mul;[apply fn_mul;[apply fn_constant|apply IHj]|exists K;exact sm].
      exists K. now apply sm_drop.
Qed.

Lemma launch_fn_inverse n (hn:(1<=n)%nat) j f (hf:finite_norm j f)
    (pos:forall u,0<=u<=1 -> 0<=f u) :
    finite_norm j (fun u=>brInv n (f u)).
Proof.
  induction j.
  - destruct hf as [K hf]. apply compact_small_zero. intros u hu.
    exact (continuity_pt_comp _ _ _ (proj1 (sm_head _ _ _ hf u hu))
      (cont_d _ _ _ (brInv_D n hn _ (pos u hu)))).
  - destruct hf as [K hf]. destruct (proj2 hf) as [d [der sm]].
    apply (launch_fn_step _ _ (fun u=>1/brD n (brInv n (f u))*d u)).
    + intros u hu. exact (derivable_pt_lim_comp _ _ _ _ _ (der u hu) (brInv_D n hn _ (pos u hu))).
    + apply fn_mul;[|exists K;exact sm]. apply launch_fn_div;[apply fn_constant| |].
      * unfold brD. apply fn_diff;[|apply fn_constant]. apply fn_mul;[apply fn_constant|].
        apply launch_fn_pow,IHj. exists K. now apply sm_drop.
      * intros u hu. pose proof (pos u hu). pose proof (brLow_neg n hn).
        pose proof (brD_bound _ hn _ (proj1 (brInv_spec _ hn (f u) ltac:(lra)))). lra.
Qed.

Lemma launch_fn_root n (hn:(1<=n)%nat) v c (hv:0<v) (hc:0<c)
    j b g (hb:finite_norm j b) (hg:finite_norm j g)
    (neg:forall u,0<=u<=1 -> b u<0) :
    finite_norm j (fun u=>backRoot n v c (b u) (g u)).
Proof.
  assert (scale:finite_norm j (fun u=>brScale n c (b u))).
  { unfold brScale. apply launch_fn_real.
    - apply launch_fn_div;[apply fn_mul;[apply fn_constant|exact hb]|apply fn_constant|intros;exact hc].
    - intros u hu. specialize (neg _ hu). apply Rdiv_lt_0_compat;lra. }
  unfold backRoot. apply fn_mul;[exact scale|].
  apply launch_fn_inverse;[exact hn| |intros;apply brArg_nonneg;assumption].
  unfold brArg. apply launch_fn_div.
  - apply fn_mul;[apply fn_constant|apply launch_fn_pow;exact hg].
  - apply fn_mul;[apply fn_constant|apply launch_fn_pow;exact scale].
  - intros u hu. apply Rmult_lt_0_compat;[exact hc|apply pow_lt,brScale_pos].
Qed.

Lemma launch_fn_coordinates p (hp:(2<=p)%nat) v (hv:0<v<1) R0
    j b g (hb:finite_norm j b) (hg:finite_norm j g)
    (neg:forall u,0<=u<=1 -> b u-(1-v)*R0<0) :
    finite_norm j (fun u=>launchX p v R0 (b u) (g u)) /\
    finite_norm j (fun u=>launchY p v R0 (b u) (g u)).
Proof.
  assert (hk:finite_norm j (fun u=>launchK p v R0 (b u) (g u))).
  { unfold launchK. apply launch_fn_root;[lia|lra|lra| |exact hg|exact neg].
    apply fn_diff;[exact hb|apply fn_constant]. }
  unfold launchX,launchY,backPoint. cbn [fst snd]. split.
  - apply fn_diff;[|apply fn_constant]. apply launch_fn_opp,launch_fn_div;
      [|apply fn_constant|intros;lra].
    apply fn_diff; [|apply launch_fn_pow;exact hk].
    apply launch_fn_div;[apply launch_fn_pow;exact hg|exact hk|].
    intros u hu. unfold launchK. apply backRoot_pos;[lia|lra|lra|apply neg;exact hu].
  - apply launch_fn_opp,fn_mul;[exact hg|apply launch_fn_pow;exact hk].
Qed.

Lemma launch_profile_norms p m A (ha:SmoothArc A) j :
    finite_norm j (ax A) /\ finite_norm j (ay A) /\
    finite_norm j (launch_b p m A) /\ finite_norm j (launch_g m A).
Proof.
  assert (sm:finite_norm j (ax A) /\ finite_norm j (ay A)).
  { destruct ha as (P & l & r & hl & lr & hr & reg & _ & ->).
    destruct (proj1 reg j) as [hx hy].
    exact (conj (unit_affine_norm _ _ hl lr hr j _ hx) (unit_affine_norm _ _ hl lr hr j _ hy)). }
  destruct sm as [hx hy]. split;[exact hx|]. split; [exact hy|].
  unfold launch_b,launch_g. split;apply fn_mul;[apply fn_constant|exact hy|apply fn_constant|exact hx].
Qed.

Definition LaunchBound p m M A :=
   Small 1 M (launch_b p m A) /\ Small 1 M (launch_g m A).

Lemma launch_uniform p m L (smooth:forall A,In A L -> SmoothArc A) :
   exists M,1<=M /\ forall A,In A L -> LaunchBound p m M A.
Proof.
  induction L as [|A L ih].
  - exists 1. split;[lra|intros a no;contradiction].
  - destruct (ih (fun a ha=>smooth a (or_intror ha))) as [M [hm tail]].
    destruct (launch_profile_norms p m A (smooth A (or_introl eq_refl)) 1)
      as (_ & _ & [U hu] & [V hv]).
    exists (Rmax M (Rmax U V)). split;[eapply Rle_trans;[exact hm|apply Rmax_l]|].
    intros B [<-|hb].
    + split; [apply (small_increase _ _ _ _ hu)|apply (small_increase _ _ _ _ hv)];
        eapply Rle_trans;[|apply Rmax_r| |apply Rmax_r]; [apply Rmax_l|apply Rmax_r].
    + destruct (tail B hb) as [bu bv]. split; [apply (small_increase _ _ _ _ bu)|
        apply (small_increase _ _ _ _ bv)]; apply Rmax_l.
Qed.

Lemma launch_arc_norms p (hp:(2<=p)%nat) m M (hm:1<=M) R0 A
    (hr:launchC (normalized p) M<=R0) (ha:SmoothArc A)
    (bound:LaunchBound p m M A) j :
    let B:=launch_arc p m R0 A in
    finite_norm j (ax B) /\ finite_norm j (ay B).
Proof.
  destruct (launch_profile_norms p m A ha j) as (_ & _ & hb & hg).
  pose proof (normalized_range _ hp) as hv.
  apply (launch_fn_coordinates p hp _ hv _ _ _ _ hb hg).
  intros u hu. destruct (launch_size _ _ _ hv hm hr) as (_ & _ & _ & top).
  pose proof (proj2 (sm_head _ _ _ (proj1 bound) u hu)).
  pose proof (Rle_abs (launch_b p m A u)). lra.
Qed.

Lemma launch_tighten e f (fn:finite_norm 1 f)
    (close:forall u,0<=u<=1 -> Rabs (f u)<=e /\
      exists d,derivable_pt_lim f u d /\ Rabs d<=e) :
    Small 1 e f.
Proof.
  destruct fn as [K [cont [D [der sm]]]]. split.
  - intros u hu. exact (conj (proj1 (cont _ hu)) (proj1 (close _ hu))).
  - exists D. split;[exact der|]. split;[|exact I].
    intros u hu. split;[exact (proj1 (sm_head _ _ _ sm u hu))|].
    destruct (proj2 (close _ hu)) as (d & hd & bd).
    now rewrite (uniqueness_limite _ _ _ _ (der _ hu) hd).
Qed.

Lemma launch_coord_close f g e (sm:Small 1 e (fun u=>g u-f u)) :
    coord_close e f g.
Proof.
  intros u hu. split;[exact (proj2 (sm_head _ _ _ sm u hu))|].
  intros d hd. destruct (proj2 sm) as [D [der bd]]. exists (D u+d). split.
  - apply (derivable_pt_lim_ext (fun x=>g x-f x+f x));[intro;ring|].
    exact (derivable_pt_lim_plus _ _ _ _ _ (der _ hu) hd).
  - replace (D u+d-d) with (D u) by ring. exact (proj2 (proj1 bd u hu)).
Qed.

(** Exact bounds, before taking the limit R0 -> infinity. *)
Definition LaunchEstimates p m R0 M A :=
    let H:=launchH p R0 in let C:=launchC (normalized p) M in
    let B:=launch_arc p m R0 A in let I:=launch_ideal p m R0 A in
    (forall j,finite_norm j (ax B) /\ finite_norm j (ay B)) /\
    Small 1 (C/H) (fun u=>ax B u-ax I u) /\
    Small 1 (2*C*M/H^p) (fun u=>ay B u-ay I u).

Lemma launch_estimate p (hp:(2<=p)%nat) m (pm:0<m) M (hm:1<=M)
    R0 A (hr:launchC (normalized p) M<=R0) (ha:SmoothArc A)
    (bound:LaunchBound p m M A) :
    LaunchEstimates p m R0 M A.
Proof.
  pose proof (normalized_range _ hp) as hv.
  pose proof (launch_arc_norms _ hp _ _ hm _ _ hr ha bound) as smooth.
  split; [exact smooth|].
  destruct (smooth 1%nat) as [fx fy].
  destruct (launch_profile_norms p m A ha 1) as (sx & sy & _).
  set (b:=launch_b p m A). set (g:=launch_g m A).
  set (B:=launch_arc p m R0 A). set (I:=launch_ideal p m R0 A).
  set (v:=normalized p). set (C:=launchC v M).
  set (H:=launchH p R0). set (L:=launchL p R0).
  assert (ix:forall u,ax I u= - (b u/(1-v))).
  { intro u. unfold I,launch_ideal,b,launch_b,v. cbn [ax]. field;lra. }
  assert (iy:forall u,ay I u= - (L*g u)).
  { intro u. unfold I,launch_ideal,g,launch_g,L. cbn [ay]. field;lra. }
  assert (pts:forall u,0<=u<=1 ->
      (Rabs (ax B u-ax I u)<=C/H /\ exists x,
        derivable_pt_lim (fun t=>ax B t-ax I t) u x /\ Rabs x<=C/H) /\
      (Rabs (ay B u-ay I u)<=2*C*M/H^p /\ exists y,
        derivable_pt_lim (fun t=>ay B t-ay I t) u y /\ Rabs y<=2*C*M/H^p)).
  { intros u hu.
    destruct bound as [[cb [db [vb bd]]] [cg [dg [vg gd]]]].
    destruct (launch_bounds p hp v hv R0 M hm hr b g u _ _ (vb _ hu) (vg _ hu)
       (proj2 (cb _ hu)) (proj2 (cg _ hu)) (proj2 (proj1 bd u hu))
       (proj2 (proj1 gd u hu)))
      as (_ & _ & _ & x0 & y0 & dp & dx & dy & _ & vx & vy & _ & x1 & y1).
    split.
    - rewrite ix. unfold Rminus at 1. rewrite Ropp_involutive. split;[exact x0|].
      exists (dx+db u/(1-v)). split; [|exact x1].
      apply (derivable_pt_lim_ext (fun t=>ax B t+(/(1-v))*b t)).
      + intro t. rewrite ix. unfold Rdiv;ring.
      + replace (db u/(1-v)) with ((/(1-v))*db u) by (unfold Rdiv;ring).
        exact (derivable_pt_lim_plus _ _ _ _ _ vx (derivable_pt_lim_scal _ _ _ _ (vb _ hu))).
    - rewrite iy. unfold Rminus at 1. rewrite Ropp_involutive. split;[exact y0|].
      exists (dy+L*dg u). split; [|exact y1].
      apply (derivable_pt_lim_ext (fun t=>ay B t+L*g t)).
      + intro t. rewrite iy. ring.
      + exact (derivable_pt_lim_plus _ _ _ _ _ vy (derivable_pt_lim_scal _ L _ _ (vg _ hu))). }
  split; apply launch_tighten.
  - apply fn_diff;[exact fx|]. unfold I,launch_ideal. cbn [ax]. apply fn_mul;[apply fn_constant|exact sy].
  - intros u hu. exact (proj1 (pts u hu)).
  - apply fn_diff;[exact fy|]. unfold I,launch_ideal. cbn [ay]. apply fn_mul;[apply fn_constant|exact sx].
  - intros u hu. exact (proj2 (pts u hu)).
Qed.

(** Label correspondence is exact even before estimating the errors. *)
Definition launch_position p m T A u : Point :=
    let R0:=(1+normalized p)*T in let B:=launch_arc p m R0 A in
    (-(R0+ax B u), -ay B u).

Lemma launch_data_label p (hp:(2<=p)%nat) m (pm:0<m) z A u
    (eq:profile p m z=(ax A u,ay A u)) :
    fst (long_data p z)=launch_b p m A u /\
    snd (long_data p z)=launch_g m A u.
Proof.
  unfold profile in eq. injection eq as ex ey.
  pose proof (normalized_range _ hp).
  unfold launch_b,launch_g. rewrite <-ex,<-ey. unfold long_data. cbn [fst snd]. split;field;lra.
Qed.

Theorem launch_label p (hp:(2<=p)%nat) m (pm:0<m) T z A u
    (eq:profile p m z=(ax A u,ay A u)) :
    longEnd p T z=launch_position p m T A u.
Proof.
  destruct (launch_data_label p hp m pm z A u eq) as [b g].
  rewrite launch_coordinates,b,g. reflexivity.
Qed.

Lemma launch_label_exists p E m L (prof:Profiles p E m L) z (hz:E z) :
    exists A u,In A L /\ 0<=u<=1 /\ profile p m z=(ax A u,ay A u).
Proof.
  assert (mem:far_family 0 L (profile p m z)) by (apply (proj2 prof);now exists z).
  destruct (proj1 (far_unit _ _) mem) as (A & ha & u & hu & eq).
  exists A,u. auto.
Qed.

Lemma launch_label_unique L (smooth:SmoothList L) A B u v
    (ha:In A L) (hb:In B L) (hu:0<=u<=1) (hv:0<=v<=1)
    (eq:(ax A u,ay A u)=(ax B v,ay B v)) : A=B /\ u=v.
Proof.
  assert (ab:A=B).
  { apply Classical_Prop.NNPP. intro ne.
    exact (proj2 (proj2 smooth) _ _ ha hb ne u v hu hv eq). }
  subst B. split;[reflexivity|].
  exact (smooth_arc_injective _ (proj1 (proj2 smooth) _ ha) _ _ hu hv eq).
Qed.

Lemma launch_original_exists p E m L (prof:Profiles p E m L) A u
    (ha:In A L) (hu:0<=u<=1) :
    exists z,E z /\ profile p m z=(ax A u,ay A u).
Proof.
  assert (mem:far_family 0 L (ax A u,ay A u)).
  { apply far_unit. exists A. split;[exact ha|now exists u]. }
  destruct (proj1 (proj2 prof _) mem) as (z & hz & eq). exists z. auto.
Qed.

Lemma launch_original_unique p (hp:(2<=p)%nat) E (good:GoodFamily 0 E)
    m (pm:0<m) z w (hz:E z) (hw:E w) (eq:profile p m z=profile p m w) : z=w.
Proof.
  exact (long_data_injective p hp E good z w hz hw (profile_injective _ hp _ pm _ _ eq)).
Qed.

Definition LaunchLabels p (E:Family) m L T :=
   (forall z,E z -> exists A u,In A L /\ 0<=u<=1 /\
      profile p m z=(ax A u,ay A u) /\
      forall B v,In B L -> 0<=v<=1 -> profile p m z=(ax B v,ay B v) -> A=B /\ u=v) /\
   (forall A,In A L -> forall u,0<=u<=1 ->
      exists z,E z /\ profile p m z=(ax A u,ay A u)) /\
   (forall A u z,profile p m z=(ax A u,ay A u) ->
       longEnd p T z=launch_position p m T A u) /\
   (forall w,longFront p T E w <->
      exists A,In A L /\ exists u,0<=u<=1 /\ w=launch_position p m T A u).

Theorem launch_labels p (hp:(2<=p)%nat) E m L (prof:Profiles p E m L)
    (smooth:SmoothList L) T : LaunchLabels p E m L T.
Proof.
  pose proof (launch_label p hp m (proj1 prof) T) as label.
  split.
  - intros z hz. destruct (launch_label_exists _ _ _ _ prof _ hz) as (A & u & ha & hu & eq).
    exists A,u. split;[exact ha|]. split;[exact hu|]. split;[exact eq|].
    intros B v hb hv eq'. apply (launch_label_unique L smooth A B u v ha hb hu hv).
    now rewrite <-eq,<-eq'.
  - split.
    + intros A ha u hu. exact (launch_original_exists _ _ _ _ prof _ _ ha hu).
    + split;[intros A u z;apply label|]. intro w. split.
      * intros (z & hz & ->).
        destruct (launch_label_exists _ _ _ _ prof _ hz) as (A & u & ha & hu & eq).
        exists A. split;[exact ha|]. exists u. split;[exact hu|now apply label].
      * intros (A & ha & u & hu & ->).
        destruct (launch_original_exists _ _ _ _ prof _ _ ha hu) as (z & hz & eq).
        exists z. split;[exact hz|symmetry;now apply label].
Qed.

(** One constant for the entire list, including the empty list.  The
    threshold also puts every original label strictly in the past chart. *)
Theorem profile_launch p (hp:(2<=p)%nat) E m L (prof:Profiles p E m L)
    (smooth:SmoothList L) :
    exists M,1<=M /\ forall T,let R0:=(1+normalized p)*T in
      launchC (normalized p) M<=R0 ->
      (forall A,In A L -> LaunchEstimates p m R0 M A) /\
      LaunchLabels p E m L T /\ (forall z,E z -> past p T z).
Proof.
  destruct (launch_uniform p m L (proj1 (proj2 smooth))) as [M [hm bound]].
  exists M. split;[exact hm|]. intros T R0 hr. split.
  - intros A ha. exact (launch_estimate p hp m (proj1 prof) M hm R0 A hr
      (proj1 (proj2 smooth) A ha) (bound _ ha)).
  - split;[exact (launch_labels _ hp _ _ _ prof smooth T)|].
    intros z hz. destruct (launch_label_exists _ _ _ _ prof _ hz) as (A & u & ha & hu & eq).
    pose proof (proj1 (launch_data_label p hp m (proj1 prof) z A u eq)) as b.
    pose proof (proj2 (sm_head _ _ _ (proj1 (bound _ ha)) u hu)).
    pose proof (Rle_abs (launch_b p m A u)).
    destruct (launch_size _ _ _ (normalized_range _ hp) hm hr) as (_ & _ & _ & two).
    unfold past,remainingB.
    change (fst (long_data p z)-(1-normalized p^2)*T<0).
    replace ((1-normalized p^2)*T) with ((1-normalized p)*R0) by (unfold R0;ring).
    lra.
Qed.

Lemma launch_estimates_close p m R0 M A (est:LaunchEstimates p m R0 M A)
    e (ex:launchC (normalized p) M/launchH p R0<=e)
    (ey:2*launchC (normalized p) M*M/(launchH p R0)^p<=e) j :
    arc_close j e (launch_ideal p m R0 A) (launch_arc p m R0 A).
Proof.
  destruct est as (sm & bx & by'). destruct (sm j) as [x y].
  split;[exact x|]. split;[exact y|]. split;apply launch_coord_close.
  - exact (small_increase _ _ _ _ bx ex).
  - exact (small_increase _ _ _ _ by' ey).
Qed.

Theorem profile_launch_close p (hp:(2<=p)%nat) E m L (prof:Profiles p E m L)
    (smooth:SmoothList L) e (pe:0<e) :
    exists T0,0<=T0 /\ forall T,T0<=T ->
      let R0:=(1+normalized p)*T in let W:=launchL p R0 in
      (forall A,In A L -> forall j,
         arc_close j e (launch_ideal p m R0 A) (launch_arc p m R0 A)) /\
      LaunchLabels p E m L T /\ (forall z,E z -> past p T z) /\
      W^2/R0<e /\ 1/e<W.
Proof.
  destruct (profile_launch p hp E m L prof smooth) as [M [hm estimates]].
  pose proof (normalized_range _ hp) as hv.
  destruct (launch_decay p hp _ hv M hm e pe) as [N [hn decay]].
  destruct (launch_size _ _ _ hv hm hn) as (_ & c1 & _).
  exists N. split;[lra|]. intros T ht R0 W.
  assert (hr:N<=R0) by (unfold R0;nra).
  destruct (estimates T (Rle_trans _ _ _ hn hr)) as (est & labels & late).
  destruct (decay R0 hr) as (ex & ey & sub & large).
  split.
  - intros A ha j. exact (launch_estimates_close _ _ _ _ _ (est _ ha) e
      (Rlt_le _ _ ex) (Rlt_le _ _ ey) j).
  - exact (conj labels (conj late (conj sub large))).
Qed.
