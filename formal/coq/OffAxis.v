(** Smoothness off the axis, for every finite derivative order separately.
    Neither X>0 nor an externally supplied sign for Y is needed. We write
    |Y| as sqrt(Y*Y), then signY as Y/|Y| on the open parameter interval.
    The argument includes an arbitrary fixed range increment after the run. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export FirstCut CrossingInverse.
From Snitch Require Import Bearing StopScale BackWait DivideInterior.
Local Open Scope R_scope.

Lemma corder_agree n f g (hf:Corder n f)
    (eq:forall t,0<t<1 -> f t=g t) : Corder n g.
Proof.
  assert (h:forall t,0<t<1 -> continuity_pt g t).
  { intros t ht. apply (continuity_pt_locally_ext f _ (Rmin t (1-t))).
    - apply Rmin_pos;lra.
    - intros u hu. apply eq. unfold Rdist in hu. apply Rabs_def2 in hu.
      pose proof (Rmin_l t (1-t)). pose proof (Rmin_r t (1-t)). lra.
    - exact (corder_cont _ _ hf t ht). }
  destruct n; split; [exact h|exact I|exact h|].
  destruct hf as [_ [u [d c]]]. exists u. split; [|exact c].
  intros t ht. exact (derivable_pt_lim_locally_ext f _ t 0 1 _ ht eq (d t ht)).
Qed.

Lemma off_axis_sign n y (hy:Corder n y) (ny:forall t,0<t<1 -> y t<>0) :
    Corder n (fun t=>Rabs (y t)) /\ Corder n (fun t=>signY (y t)).
Proof.
  assert (ab:Corder n (fun t=>Rabs (y t))).
  { apply (corder_agree _ (fun t=>sqrt (y t*y t))).
    - apply corder_sqrt; [now apply corder_mult|].
      intros t ht. specialize (ny t ht). nra.
    - intros t _. apply sqrt_Rsqr_abs. }
  split; [exact ab|]. apply (corder_agree _ (fun t=>y t/Rabs (y t))).
  - apply corder_div; [exact hy|exact ab|].
    intros t ht. pose proof (Rabs_pos_lt _ (ny t ht)). lra.
  - intros t ht. pose proof (Rabs_pos_lt _ (ny t ht)).
    apply (Rmult_eq_reg_r (Rabs (y t))); [|lra].
    rewrite signY_abs. field. lra.
Qed.

Lemma off_axis_coordinates p T n x y (hx:Corder n x) (hy:Corder n y)
    (ny:forall t,0<t<1 -> y t<>0) :
    Corder n (fun t=>scaleY p (x t) (y t)) /\
    Corder n (fun t=>remainingB p (x t) (y t) T) /\
    Corder n (fun t=>signY (y t)).
Proof.
  destruct (off_axis_sign _ _ hy ny) as [ab sg].
  assert (hl:Corder n (fun t=>length (x t) (y t))).
  { unfold length,length2. apply corder_sqrt.
    - apply corder_plus; now apply corder_mult.
    - intros t ht. specialize (ny t ht). nra. }
  split.
  - unfold scaleY. apply corder_mult; apply corder_rpower.
    + exact ab.
    + intros t ht. apply Rabs_pos_lt,ny,ht.
    + now apply corder_plus.
    + intros t ht. exact (proj1 (off_axis_length _ _ (ny t ht))).
  - split; [|exact sg]. unfold remainingB, straightB.
    apply corder_minus; [|apply corder_const].
    apply corder_plus; [exact hx|]. apply corder_mult; [apply corder_const|exact hl].
Qed.

Lemma runEnd_off_axis p (hp:(2<=p)%nat) T z (ny:snd z<>0) :
    snd (runEnd p T z)<>0.
Proof.
  unfold runEnd. destruct (Req_EM_T (snd z) 0); [contradiction|].
  unfold chart_offset,cy. cbn [snd].
  apply Rmult_integral_contrapositive_currified.
  - pose proof (signY_sq (snd z)). nra.
  - apply Rgt_not_eq,Rmult_lt_0_compat; [apply scaleY_pos|].
    apply pow_lt,Finv_pos,hp.
Qed.

Theorem off_axis_run_order p (hp:(2<=p)%nat) T (P:Path) n
    (hx:Corder n (X P)) (hy:Corder n (Y P))
    (ny:forall t,0<t<1 -> Y P t<>0) :
    let F:=fun t=>runEnd p T (P t) in
    Corder n (X F) /\ Corder n (Y F).
Proof.
  destruct (off_axis_coordinates p T n _ _ hx hy ny) as [ha [hb hs]].
  set (A:=fun t=>scaleY p (X P t) (Y P t)) in *.
  set (B:=fun t=>remainingB p (X P t) (Y P t) T) in *.
  assert (hr:Corder n (fun t=>B t/A t)).
  { apply corder_div; [exact hb|exact ha|].
    intros t _. apply Rgt_not_eq,scaleY_pos. }
  destruct (landing_smooth _ hp _ _ _ ha hr) as [cx cy].
  set (U:=fun t=>chart_offset p (signY (Y P t)) (A t) (B t)).
  intros F. assert (eq:forall t,0<t<1 -> U t=F t).
  { intros t ht. unfold F,runEnd. destruct (Req_EM_T (snd (P t)) 0);
      [contradiction (ny t ht)|reflexivity]. }
  split.
  - apply (corder_agree n (X U) _ cx). intros t ht. unfold X. now rewrite eq.
  - apply (corder_agree n (Y U) _ (corder_mult _ _ _ hs cy)).
    intros t ht. unfold Y. now rewrite eq.
Qed.

Theorem off_axis_wait_order p (hp:(2<=p)%nat) T r (P:Path) n
    (hx:Corder n (X P)) (hy:Corder n (Y P))
    (ny:forall t,0<t<1 -> Y P t<>0) :
    let Q:=fun t=>radial r (runEnd p T (P t)) in
    Corder n (X Q) /\ Corder n (Y Q).
Proof.
  destruct (off_axis_run_order p hp T P _ hx hy ny) as [fx fy].
  set (F:=fun t=>runEnd p T (P t)).
  assert (alive:forall t,0<t<1 -> F t<>origin).
  { intros t ht eq. apply (runEnd_off_axis p hp T (P t) (ny t ht)).
    fold (F t). now rewrite eq. }
  pose proof (wait_factor_smooth r F n fx fy alive) as h.
  exact (conj (corder_mult _ _ _ h fx) (corder_mult _ _ _ h fy)).
Qed.

Theorem off_axis_smooth p (hp:(2<=p)%nat) T (P:Path)
    (hs:forall n,Corder n (X P) /\ Corder n (Y P))
    (ny:forall t,0<t<1 -> Y P t<>0) :
    let F:=fun t=>runEnd p T (P t) in
    let Q:=fun t=>endAfter p T (P t) in
    (forall n,Corder n (X F) /\ Corder n (Y F)) /\
    (forall n,Corder n (X Q) /\ Corder n (Y Q)).
Proof.
  split; intro n; destruct (hs n) as [hx hy].
  - exact (off_axis_run_order _ hp T P n hx hy ny).
  - exact (off_axis_wait_order _ hp T 1 P n hx hy ny).
Qed.

(** Center a subinterval at an individual off-axis parameter. The same
    width works for every order of differentiability. *)
Definition centered_label (a h t:R) := a+h*(t-1/2).

Theorem off_axis_near p (hp:(2<=p)%nat) T (P:Path)
    (hs:forall n,Corder n (X P) /\ Corder n (Y P))
    a (ha:0<a<1) (na:Y P a<>0) :
    exists h,0<h /\
    (forall t,0<=t<=1 -> 0<centered_label a h t<1 /\
        Y P (centered_label a h t)<>0) /\
    let Z:=fun t=>P (centered_label a h t) in
    let F:=fun t=>runEnd p T (Z t) in
    let Q:=fun t=>endAfter p T (Z t) in
    (forall n,Corder n (X F) /\ Corder n (Y F)) /\
    (forall n,Corder n (X Q) /\ Corder n (Y Q)).
Proof.
  destruct (crossing_cont _ a _ (corder_cont _ _ (proj2 (hs O)) a ha)
              (Rabs_pos_lt _ na)) as [d [pd near]].
  set (h:=Rmin d (Rmin a (1-a))).
  assert (ph:0<h) by (unfold h;apply Rmin_pos;[assumption|apply Rmin_pos;lra]).
  assert (ok:forall t,0<=t<=1 -> 0<centered_label a h t<1 /\
        Y P (centered_label a h t)<>0).
  { intros t ht. pose proof (Rmin_l d (Rmin a (1-a))) as hd.
    pose proof (Rmin_r d (Rmin a (1-a))) as h1. fold h in hd,h1.
    pose proof (Rmin_l a (1-a)). pose proof (Rmin_r a (1-a)).
    split; [unfold centered_label;nra|]. intro hz.
    specialize (near (centered_label a h t) ltac:(apply Rabs_def1;unfold centered_label;nra)).
    rewrite hz,Rminus_0_l,Rabs_Ropp in near. lra. }
  exists h. split; [exact ph|]. split; [exact ok|].
  apply (off_axis_smooth _ hp T (fun t=>P (centered_label a h t))).
  - intro n.
    assert (cg:Corder n (centered_label a h)).
    { unfold centered_label. apply corder_plus; [apply corder_const|].
      apply corder_mult; [apply corder_const|].
      apply corder_minus; [apply rational_smooth,rat_id|apply corder_const]. }
    assert (rng:forall t,0<t<1 -> 0<centered_label a h t<1)
      by (intros t ht;exact (proj1 (ok t ltac:(lra)))).
    exact (conj (corder_comp _ _ _ (proj1 (hs n)) cg rng)
                (corder_comp _ _ _ (proj2 (hs n)) cg rng)).
  - intros t ht. exact (proj2 (ok t ltac:(lra))).
Qed.

Lemma wide_affine j f b c (hf:wide_order j f) :
    wide_order j (fun t=>f (b+c*t)).
Proof.
  set (g:=fun t=>b+c*t).
  assert (dg:forall t,derivable_pt_lim g t c).
  { intro t. pose proof (derivable_pt_lim_plus _ _ _ _ _
      (derivable_pt_lim_const b t)
      (derivable_pt_lim_scal id c t 1 (derivable_pt_lim_id t))) as h.
    rewrite Rplus_0_l,Rmult_1_r in h. exact h. }
  revert f hf. induction j; intros f hf; split.
  1,3: intro t; exact (continuity_pt_comp g f t (cont_d _ _ _ (dg t)) (proj1 hf _)).
  - exact I.
  - destruct (proj2 hf) as [u [du cu]].
    exists (fun t=>c*u (g t)). split.
    + intro t. rewrite Rmult_comm.
      exact (derivable_pt_lim_comp _ _ _ _ _ (dg t) (du _)).
    + exact (wide_scale _ _ _ (IHj _ cu)).
Qed.

Lemma centered_extension j f a h (ph:0<h)
    (hf:Corder j (fun t=>f (centered_label a h t))) :
    exists g,wide_order j g /\ forall t,Rabs (t-a)<h/4 -> g t=f t.
Proof.
  destruct (wide_extension _ _ (1/4) (3/4) hf ltac:(lra) ltac:(lra) ltac:(lra))
    as [F [w eq]].
  exists (fun t=>F (1/2-a/h+/h*t)). split; [now apply wide_affine|].
  intros t ht. apply Rabs_def2 in ht.
  assert (ok:1/4<=1/2-a/h+/h*t<=3/4).
  { split; apply (Rmult_le_reg_l h); try exact ph;
      replace (h*(1/2-a/h+/h*t)) with (h/2-a+t) by (field;lra);lra. }
  rewrite (eq _ ok). unfold centered_label. f_equal. field. lra.
Qed.

(** Local smoothness in the original parameter, suitable for gluing by
    [corder_of_wide_local]. The extensions may depend on the order;
    the neighborhood on which they agree with the physical paths does not. *)
Definition path_extension (j:nat) (P:Path) (a d:R) :=
   exists G:Path,wide_order j (X G) /\ wide_order j (Y G) /\
    forall t,Rabs (t-a)<d -> G t=P t.

Lemma centered_path_extension j P a h (ph:0<h)
    (hx:Corder j (fun t=>X P (centered_label a h t)))
    (hy:Corder j (fun t=>Y P (centered_label a h t))) :
    path_extension j P a (h/4).
Proof.
  destruct (centered_extension j (X P) a h ph hx) as [x [wx ex]].
  destruct (centered_extension j (Y P) a h ph hy) as [y [wy ey]].
  exists (fun t=>(x t,y t)). split; [exact wx|]. split; [exact wy|].
  intros t ht. rewrite ex,ey by exact ht. symmetry. apply surjective_pairing.
Qed.

Theorem off_axis_local p (hp:(2<=p)%nat) T (P:Path)
    (hs:forall n,Corder n (X P) /\ Corder n (Y P))
    a (ha:0<a<1) (na:Y P a<>0) :
    exists d,0<d /\ forall n,
      path_extension n (fun t=>runEnd p T (P t)) a d /\
      path_extension n (fun t=>endAfter p T (P t)) a d.
Proof.
  destruct (off_axis_near _ hp T P hs a ha na) as [h [ph [_ [cf cq]]]].
  exists (h/4). split; [lra|]. intro n. split.
  - exact (centered_path_extension n _ _ _ ph (proj1 (cf n)) (proj2 (cf n))).
  - exact (centered_path_extension n _ _ _ ph (proj1 (cq n)) (proj2 (cq n))).
Qed.
