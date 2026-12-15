(** Smooth dependence at forward axial labels which lie beyond the
    stopping point. K is the terminal value of rho+x. The signed
    invariant H=y*(rho+x)^(p-1) avoids the fractional power chart at
    y=0. On the region b>0 the positive root stays away from zero
    locally and gives the same endpoint for both signs and the axis. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export FirstCut FrontRoot.
From Snitch Require Import InverseSmooth Bearing BackWait.
Local Open Scope R_scope.

Definition frontH (p:nat) (x y:R) := y*(length x y+x)^(p-1).
Definition frontPoint (p:nat) (H K:R) : Point :=
  ((K-H^2/K^(2*p-1))/2,H/K^(p-1)).

Lemma front_scale p (hp:(2<=p)%nat) x y (hy:y<>0) :
    frontH p x y=signY y*(scaleY p x y)^p.
Proof.
  rewrite (scaleY_power p hp _ _ hy),<-Rmult_assoc,signY_abs. reflexivity.
Qed.

Lemma front_powers p (hp:(2<=p)%nat) s A k (hs:s*s=1) (ha:0<A) (hk:0<k) :
    (A*k^(2*p-1))*(A/k)^(2*p-1)=(s*A^p)^2 /\
    (s*cy p A k)*(A/k)^(p-1)=s*A^p.
Proof.
  unfold cy. split.
  - replace ((s*A^p)^2) with (s*s*(A^p*A^p)) by ring.
    rewrite hs, Rmult_1_l, <-pow_add.
    replace (p+p)%nat with (S (2*p-1)) by lia.
    cbn [pow]. unfold Rdiv. rewrite Rpow_mult_distr,pow_inv.
    field. apply pow_nonzero. lra.
  - replace (A^p) with (A*A^(p-1)) by
      (replace p with (S (p-1)) at 2 by lia; reflexivity).
    unfold Rdiv. rewrite Rpow_mult_distr,pow_inv.
    field. apply pow_nonzero. lra.
Qed.

Lemma front_offset p (hp:(2<=p)%nat) s A b (hs:s*s=1) (ha:0<A) :
    let K:=A/Finv p (b/A) in let H:=s*A^p in
    0<K /\
    (1+normalized p)*K^(2*p-1+1)-2*b*K^(2*p-1)=(1-normalized p)*H^2 /\
    chart_offset p s A b=frontPoint p H K.
Proof.
  cbv zeta. set (k:=Finv p (b/A)).
  assert (hk:0<k) by (apply Finv_pos;exact hp).
  assert (hK:0<A/k) by (apply Rdiv_lt_0_compat;assumption).
  destruct (front_powers p hp s A k hs ha hk) as [e1 e2].
  assert (e:2*b=(1+normalized p)*(A/k)-(1-normalized p)*(A*k^(2*p-1))).
  { replace (2*b) with (2*(A*F p k)).
    - unfold F,normalized. pose proof (F_p_lower _ hp). field;lra.
    - unfold k. rewrite (Finv_right p hp). field;lra. }
  split; [exact hK|]. split.
  - rewrite <-e1,e,pow_add. cbn [pow]. ring.
  - unfold chart_offset, frontPoint. fold k. f_equal.
    + rewrite <-e1. unfold cx.
      assert (0<(A/k)^(2*p-1)) by (apply pow_lt;assumption).
      field;lra.
    + rewrite <-e2. assert (0<(A/k)^(p-1)) by (apply pow_lt;assumption).
      field;lra.
Qed.

Lemma front_axis p (hp:(2<=p)%nat) T x (hx:0<x) (hb:0<remainingB p x 0 T) :
    let K:=2*(x-(1-normalized p)*T) in let H:=frontH p x 0 in
    0<K /\
    (1+normalized p)*K^(2*p-1+1)-2*remainingB p x 0 T*K^(2*p-1)=(1-normalized p)*H^2 /\
    axisEnd (normalized p) T x=frontPoint p H K.
Proof.
  cbv zeta.
  assert (len:length x 0=x).
  { unfold length,length2. rewrite Rmult_0_r,Rplus_0_r,sqrt_square; lra. }
  assert (b:remainingB p x 0 T=(1+normalized p)*(x-(1-normalized p)*T)).
  { unfold remainingB,straightB. rewrite len. ring. }
  assert (h:frontH p x 0=0) by (unfold frontH;ring).
  rewrite h,b. rewrite b in hb. pose proof (normalized_range p hp).
  assert (pos:0<x-(1-normalized p)*T).
  { apply Rmult_lt_reg_l with (1+normalized p);lra. }
  split; [lra|]. split.
  - rewrite pow_add. cbn [pow]. ring.
  - unfold axisEnd,frontPoint. destruct Rlt_dec; [lra|].
    replace (0^2) with 0 by ring. rewrite !Rdiv_0_l. f_equal. field.
Qed.

Theorem front_formula p (hp:(2<=p)%nat) T x y (hx:0<x)
    (hb:0<remainingB p x y T) :
    exists K,0<K /\
      (1+normalized p)*K^(2*p-1+1)-2*remainingB p x y T*K^(2*p-1)=
        (1-normalized p)*(frontH p x y)^2 /\
      runEnd p T (x,y)=frontPoint p (frontH p x y) K.
Proof.
  unfold runEnd. cbn [fst snd]. destruct (Req_EM_T y 0) as [->|hy].
  - exists (2*(x-(1-normalized p)*T)). exact (front_axis p hp T x hx hb).
  - rewrite (front_scale _ hp _ _ hy).
    exists (scaleY p x y/Finv p (remainingB p x y T/scaleY p x y)).
    exact (front_offset p hp _ _ _ (signY_sq y) (scaleY_pos p x y)).
Qed.

(** Transfer smoothness without making any assertion about the
    extensions of the paths outside (0,1). *)
Lemma front_corder_ext j f g (h:Corder j f)
    (eq:forall t,0<t<1 -> f t=g t) : Corder j g.
Proof.
  assert (cg:forall t,0<t<1 -> continuity_pt g t).
  { intros t ht. apply (continuity_pt_locally_ext f g (Rmin t (1-t)) t).
    - apply Rmin_glb_lt;lra.
    - intros y hy. apply eq. unfold Rdist in hy. apply Rabs_def2 in hy.
      pose proof (Rmin_l t (1-t)). pose proof (Rmin_r t (1-t)). lra.
    - exact (corder_cont _ _ h _ ht). }
  destruct j as [|j]; split; try exact cg; [exact I|].
  destruct (proj2 h) as [d [dd hd]]. exists d. split; [|exact hd].
  intros t ht. exact (derivable_pt_lim_locally_ext f g t 0 1 _ ht eq (dd t ht)).
Qed.

Lemma front_alive p H K (hk:0<K) : frontPoint p H K<>origin.
Proof.
  unfold frontPoint,origin. intro e. injection e as eqx eqy.
  assert (0<K^(p-1)) by (apply pow_lt;assumption).
  assert (0<K^(2*p-1)) by (apply pow_lt;assumption).
  assert (zero:H=0).
  { replace H with ((H/K^(p-1))*K^(p-1)) by (field;lra).
    rewrite eqy. ring. }
  rewrite zero,Rmult_0_l,Rdiv_0_l in eqx. lra.
Qed.

Lemma front_data p T P (hx:forall t,0<t<1 -> 0<X P t)
    (smooth:forall j,Corder j (X P) /\ Corder j (Y P)) j :
    Corder j (fun t=>remainingB p (X P t) (Y P t) T) /\
    Corder j (fun t=>frontH p (X P t) (Y P t)).
Proof.
  destruct (smooth j) as [sx sy].
  pose proof (proj1 (bearing_smooth _ _ _ sx sy hx)) as len.
  split.
  - unfold remainingB,straightB. apply corder_minus; [|apply corder_const].
    apply corder_plus; [exact sx|]. apply corder_mult; [apply corder_const|exact len].
  - unfold frontH. apply corder_mult; [exact sy|]. apply corder_pow.
    exact (corder_plus _ _ _ len sx).
Qed.

Lemma front_model_smooth p H K j (hh:Corder j H) (hk:Corder j K)
    (pos:forall t,0<t<1 -> 0<K t) :
    Corder j (fun t=>fst (frontPoint p (H t) (K t))) /\
    Corder j (fun t=>snd (frontPoint p (H t) (K t))).
Proof.
  unfold frontPoint. cbn [fst snd]. split.
  - apply corder_div; [|apply corder_const|intros;lra].
    apply corder_minus; [exact hk|]. apply corder_div; [now apply corder_pow|now apply corder_pow|].
    intros t ht. apply pow_nonzero. specialize (pos t ht). lra.
  - apply corder_div; [exact hh|now apply corder_pow|].
    intros t ht. apply pow_nonzero. specialize (pos t ht). lra.
Qed.

Theorem front_chart p (hp:(2<=p)%nat) T x y (hx:0<x)
    (hb:0<remainingB p x y T) :
    runEnd p T (x,y)=frontPoint p (frontH p x y)
       (frontRoot (2*p-1) (1+normalized p) (1-normalized p)
         (remainingB p x y T) (frontH p x y)).
Proof.
  destruct (front_formula p hp T x y hx hb) as [K [hk [eq out]]].
  pose proof (normalized_range p hp).
  rewrite (frontRoot_unique (2*p-1) (1+normalized p) (1-normalized p) _ _ K
      ltac:(lia) ltac:(lra) ltac:(lra) hb hk eq).
  exact out.
Qed.

Theorem front_smooth p (hp:(2<=p)%nat) T (P:Path)
    (smooth:forall j,Corder j (X P) /\ Corder j (Y P))
    (hx:forall t,0<t<1 -> 0<X P t)
    (hb:forall t,0<t<1 -> 0<remainingB p (X P t) (Y P t) T) :
    let R:=fun t=>runEnd p T (P t) in
    let Q:=fun t=>endAfter p T (P t) in
    (forall j,Corder j (X R) /\ Corder j (Y R)) /\
    (forall j,Corder j (X Q) /\ Corder j (Y Q)) /\
    (forall t,0<t<1 -> ~struck p T (P t) /\ R t<>origin /\ Q t<>origin).
Proof.
  intros R Q.
  set (B:=fun t=>remainingB p (X P t) (Y P t) T).
  set (H:=fun t=>frontH p (X P t) (Y P t)).
  set (K:=fun t=>frontRoot (2*p-1) (1+normalized p) (1-normalized p) (B t) (H t)).
  assert (sb:forall j,Corder j B) by (intro j;exact (proj1 (front_data p T P hx smooth j))).
  assert (sh:forall j,Corder j H) by (intro j;exact (proj2 (front_data p T P hx smooth j))).
  pose proof (normalized_range p hp) as v.
  assert (sk:forall j,Corder j K).
  { apply (frontRoot_smooth (2*p-1) (1+normalized p) (1-normalized p) B H);
      try assumption; try lia; lra. }
  assert (pos:forall t,0<t<1 -> 0<K t).
  { intros t ht. apply frontRoot_pos; [lia|lra|lra|exact (hb t ht)]. }
  assert (out:forall t,0<t<1 -> R t=frontPoint p (H t) (K t)).
  { intros t ht. unfold R. rewrite (surjective_pairing (P t)).
    exact (front_chart p hp T _ _ (hx t ht) (hb t ht)). }
  assert (sr:forall j,Corder j (X R) /\ Corder j (Y R)).
  { intro j. destruct (front_model_smooth p _ _ j (sh j) (sk j) pos) as [u w].
    split.
    - apply (front_corder_ext _ _ _ u). intros t ht. unfold X. now rewrite (out t ht).
    - apply (front_corder_ext _ _ _ w). intros t ht. unfold Y. now rewrite (out t ht). }
  assert (nz:forall t,0<t<1 -> R t<>origin).
  { intros t ht. rewrite (out t ht). apply front_alive,pos,ht. }
  split; [exact sr|]. split.
  - intro j. destruct (sr j) as [u w].
    pose proof (wait_factor_smooth 1 _ _ u w nz) as h.
    exact (conj (corder_mult _ _ _ h u) (corder_mult _ _ _ h w)).
  - intros t ht. split.
    + intros [y z]. change (Y P t=0) in y.
      change (0<=X P t<=(1-normalized p)*T) in z.
      specialize (hb t ht). specialize (hx t ht).
      assert (len:length (X P t) 0=X P t).
      { unfold length,length2. rewrite Rmult_0_r,Rplus_0_r,sqrt_square;lra. }
      unfold remainingB,straightB in hb. rewrite y,len in hb.
      pose proof (Rmult_le_compat_l (1+normalized p) _ _ ltac:(lra) (proj2 z)). nra.
    + exact (conj (nz t ht) (radial_alive _ 1 (nz t ht) Rle_0_1)).
Qed.
