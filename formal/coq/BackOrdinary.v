(** Ordinary smooth charts for a late straight run.
    On the open set rho-x>0 the invariant G=y/(rho-x)^nu works
    through the whole negative axis, including tangencies. We use
    the positive root when the terminal b is negative. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import BackChart BackWait BackRoot FirstCut InverseSmooth Bearing.
Local Open Scope R_scope.

Definition ordinaryG (p:nat) x y :=
  y/Rpower (length x y-x) (INR (p-1)/INR (2*p-1)).

Lemma ordinaryG_signed p (hp:(2<=p)%nat) x y (hy:y<>0) :
  ordinaryG p x y=backG p x y.
Proof.
  destruct (off_axis_length x y hy) as [h e].
  pose proof (Rabs_pos_lt _ hy) as ra.
  assert (k:0<length x y-x) by nra.
  set (n:=(2*p-1)%nat).
  set (nu:=INR (p-1)/INR n).
  assert (hn:0<INR n) by (apply lt_0_INR;unfold n; lia).
  assert (eq:1/INR n + nu +nu=1).
  { unfold nu. assert (ee:INR n=1+INR (p-1)+INR (p-1)).
    { replace 1 with (INR 1) at 1 by reflexivity.
      rewrite <- !plus_INR. f_equal. unfold n. lia. }
    replace (1/INR n+INR (p-1)/INR n+INR (p-1)/INR n) with (INR n/INR n) by (unfold Rdiv;rewrite ee;ring). field;lra. }
  unfold ordinaryG,backG. fold n nu.
  apply (Rmult_eq_reg_r (Rpower (length x y-x) nu)); [|apply Rgt_not_eq,exp_pos].
  replace (y/Rpower (length x y-x) nu * Rpower (length x y-x) nu)
    with y by (field;apply Rgt_not_eq,exp_pos).
  rewrite Rmult_assoc, Rpower_mult_distr by assumption.
  pose proof (Rsqr_abs y) as ey. unfold Rsqr in ey.
  rewrite e,ey, <-Rpower_mult_distr by assumption.
  rewrite Rmult_assoc, <-Rmult_assoc with (r1:=Rpower (Rabs y) (1/INR n)).
  rewrite <- !Rpower_plus, eq, Rpower_1 by exact ra.
  symmetry. apply signY_abs.
Qed.

Lemma axis_backward_region x (hx:0<length x 0-x) : x<0 /\ length x 0= -x.
Proof.
  assert (eq:length x 0=Rabs x).
  { unfold length,length2. rewrite Rmult_0_l,Rplus_0_r. apply sqrt_Rsqr_abs. }
  rewrite eq in *. unfold Rabs in *. destruct Rcase_abs; lra.
Qed.

Lemma ordinary_axis p (hp:(2<=p)%nat) x T K (hx:0<length x 0-x) (hk:0<K)
    (he:(1-normalized p)*K^(2*p-1+1)+2*remainingB p x 0 T*K=
        (1+normalized p)*(ordinaryG p x 0)^2) :
    runEnd p T (x,0)=backPoint p (ordinaryG p x 0) K.
Proof.
  destruct (axis_backward_region x hx) as [hn e].
  assert (g:ordinaryG p x 0=0) by (unfold ordinaryG,Rdiv;ring).
  rewrite g in he |- *. unfold remainingB,straightB in he.
  rewrite e,pow_add in he. replace (K^1) with K in he by ring.
  pose proof (normalized_range p hp).
  unfold runEnd. cbn [fst snd]. destruct (Req_EM_T 0 0); [|contradiction].
  unfold axisEnd,backPoint. destruct (Rlt_dec x 0); [|lra].
  f_equal; [|ring].
  replace (0^2/K) with 0 by (unfold Rdiv;ring).
  apply (Rmult_eq_reg_r (K*(1-normalized p))); [|nra]. nra.
Qed.

(** Agreement with physical motion. No regularity assumption on
    the parameter is needed for this identity. *)
Lemma ordinary_chart p (hp:(2<=p)%nat) x y T K
    (hx:0<length x y-x) (hk:0<K)
    (he:(1-normalized p)*K^(2*p-1+1)+2*remainingB p x y T*K=
        (1+normalized p)*(ordinaryG p x y)^2) :
    runEnd p T (x,y)=backPoint p (ordinaryG p x y) K.
Proof.
  destruct (Req_dec y 0) as [->|hy]; [apply ordinary_axis;assumption|].
  rewrite (ordinaryG_signed p hp x y hy) in he |- *. now apply back_chart.
Qed.

Lemma corder_agree_inside n f g (hf:Corder n f) (eq:forall t,0<t<1 -> f t=g t) :
    Corder n g.
Proof.
  assert (c:forall t,0<t<1 -> continuity_pt g t).
  { intros t ht. apply (continuity_pt_locally_ext f _ (Rmin t (1-t))).
    - apply Rmin_glb_lt; lra.
    - intros s hs. unfold Rdist in hs. apply Rabs_def2 in hs.
      pose proof (Rmin_l t (1-t)). pose proof (Rmin_r t (1-t)). apply eq. lra.
    - exact (corder_cont _ _ hf t ht). }
  destruct n; split; try exact c; [exact I|].
  destruct (proj2 hf) as [df [hd hg]]. exists df. split; [|exact hg].
  intros t ht. exact (derivable_pt_lim_locally_ext f g t 0 1 _ ht eq (hd t ht)).
Qed.

Lemma ordinary_length_smooth n x y (hx:Corder n x) (hy:Corder n y)
    (pos:forall t,0<t<1 -> 0<length (x t) (y t)-x t) :
    Corder n (fun t=>length (x t) (y t)).
Proof.
  unfold length,length2. apply corder_sqrt; [apply corder_plus;now apply corder_mult|].
  intros t ht. destruct (bearing_length (x t) (y t)) as [hn e].
  specialize (pos _ ht). destruct (Req_dec (x t) 0) as [z|z]; nra.
Qed.

Lemma ordinary_data_smooth p T (x y:R->R) n (hx:Corder n x) (hy:Corder n y)
    (pos:forall t,0<t<1 -> 0<length (x t) (y t)-x t) :
    Corder n (fun t=>remainingB p (x t) (y t) T) /\
    Corder n (fun t=>ordinaryG p (x t) (y t)).
Proof.
  pose proof (ordinary_length_smooth n x y hx hy pos) as hl.
  split.
  - unfold remainingB,straightB. apply corder_minus; [|apply corder_const].
    apply corder_plus; [exact hx|]. apply corder_mult; [apply corder_const|exact hl].
  - unfold ordinaryG. apply corder_div; [exact hy| |intros;apply Rgt_not_eq,exp_pos].
    apply corder_rpower; [exact (corder_minus _ _ _ hl hx)|exact pos].
Qed.

(** The result includes both the terminal offset and its unit radial
    translation. Arbitrarily many backward-axis crossings are allowed. *)
Theorem back_ordinary p (hp:(2<=p)%nat) T (P:Path)
    (smooth:forall n,Corder n (X P) /\ Corder n (Y P))
    (pos:forall t,0<t<1 -> 0<length (X P t) (Y P t)-X P t)
    (late:forall t,0<t<1 -> remainingB p (X P t) (Y P t) T<0) :
    let Q:=fun t=>runEnd p T (P t) in let W:=fun t=>endAfter p T (P t) in
    (forall t,0<t<1 -> Q t<>origin /\ W t<>origin) /\
    (forall n,Corder n (X Q) /\ Corder n (Y Q)) /\
    (forall n,Corder n (X W) /\ Corder n (Y W)).
Proof.
  cbv zeta. set (Q:=fun t=>runEnd p T (P t)).
  set (b:=fun t=>remainingB p (X P t) (Y P t) T).
  set (G:=fun t=>ordinaryG p (X P t) (Y P t)).
  set (K:=fun t=>backRoot (2*p-1) (normalized p) (1-normalized p) (b t) (G t)).
  assert (sbg:forall n,Corder n b /\ Corder n G).
  { intro n. apply ordinary_data_smooth; [apply smooth|apply smooth|exact pos]. }
  pose proof (normalized_range p hp) as hv.
  assert (h1:(1<=2*p-1)%nat) by lia.
  assert (hc:0<1-normalized p) by lra.
  assert (sk:forall n,Corder n K).
  { exact (backRoot_smooth _ _ _ b G h1 (proj1 hv) hc late
        (fun n=>proj1 (sbg n)) (fun n=>proj2 (sbg n))). }
  assert (pk:forall t,0<t<1 -> 0<K t).
  { intros t ht. exact (backRoot_pos _ _ _ _ _ h1 (proj1 hv) hc (late _ ht)). }
  assert (eq:forall t,0<t<1 -> back_point p G K t=Q t).
  { intros t ht. unfold Q. rewrite (surjective_pairing (P t)).
    symmetry. exact (ordinary_chart p hp _ _ _ _ (pos t ht) (pk t ht)
      (backRoot_eq _ _ _ _ _ h1 (proj1 hv) hc (late t ht))). }
  assert (nz:forall t,0<t<1 -> Q t<>origin).
  { intros t ht. rewrite <- (eq t ht). exact (back_point_alive _ _ _ _ (pk t ht)). }
  assert (sq:forall n,Corder n (X Q) /\ Corder n (Y Q)).
  { intro n. destruct (back_point_smooth p G K n (proj2 (sbg n)) (sk n) pk)
      as [sx sy]. split.
    - apply (corder_agree_inside _ _ _ sx). intros t ht. unfold X. now rewrite eq.
    - apply (corder_agree_inside _ _ _ sy). intros t ht. unfold Y. now rewrite eq. }
  split.
  - intros t ht. split; [exact (nz t ht)|exact (radial_alive _ _ (nz t ht) Rle_0_1)].
  - split; [exact sq|]. intro n. destruct (sq n) as [sx sy].
    pose proof (wait_factor_smooth 1 Q n sx sy nz) as sw.
    exact (conj (corder_mult _ _ _ sw sx) (corder_mult _ _ _ sw sy)).
Qed.

Corollary negative_axis_smooth p (hp:(2<=p)%nat) T (P:Path)
    (smooth:forall n,Corder n (X P) /\ Corder n (Y P))
    (negative:forall t,0<t<1 -> X P t<0)
    (late:forall t,0<t<1 -> remainingB p (X P t) (Y P t) T<0) :
    let Q:=fun t=>runEnd p T (P t) in let W:=fun t=>endAfter p T (P t) in
    (forall n,Corder n (X Q) /\ Corder n (Y Q)) /\
    (forall n,Corder n (X W) /\ Corder n (Y W)).
Proof.
  assert (pos:forall t,0<t<1 -> 0<length (X P t) (Y P t)-X P t).
  { intros t ht. pose proof (proj1 (bearing_length (X P t) (Y P t))).
    specialize (negative _ ht). lra. }
  exact (proj2 (back_ordinary p hp T P smooth pos late)).
Qed.
