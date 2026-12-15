(** A regular positive inverse at an earlier hit, curves.tex (1).
    Scale K by r=(-2b/c)^(1/n) and invert H(x)=x^(n+1)-x.
    The physical right side is nonnegative. Invert on a slightly
    larger interval so differentiation remains valid even at G=0. *)
From Coq Require Import Reals Ranalysis5 Psatz Field.
From Snitch Require Export CrossingInverse StopScale.
Local Open Scope R_scope.

Definition brH (n:nat) (x:R) := x^(S n)-x.
Definition brD (n:nat) (x:R) := INR (S n)*x^n-1.
Definition brLow (n:nat) := Rpower (3/4) (1/INR n).

Lemma br_power n (hn:(1<=n)%nat) x (hx:0<x) :
    (Rpower x (1/INR n))^n=x.
Proof.
  pose proof (lt_0_INR n hn) as np.
  rewrite <-Rpower_pow by (unfold Rpower;apply exp_pos).
  rewrite Rpower_mult. replace (1/INR n*INR n) with 1 by (field;lra).
  apply Rpower_1,hx.
Qed.

Lemma brLow_pos n : 0<brLow n.
Proof. unfold brLow,Rpower. apply exp_pos. Qed.

Lemma brLow_neg n (hn:(1<=n)%nat) : brH n (brLow n)<0.
Proof.
  assert (low:brLow n ^ n=3/4) by (apply br_power; [exact hn|lra]).
  unfold brH. simpl pow. rewrite low. pose proof (brLow_pos n). lra.
Qed.

Lemma brH_D n x : derivable_pt_lim (brH n) x (brD n x).
Proof.
  exact (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_pow x (S n))
    (derivable_pt_lim_id x)).
Qed.

Lemma brD_bound n (hn:(1<=n)%nat) x (hx:brLow n<=x) : 1/2<=brD n x.
Proof.
  assert (low:brLow n ^ n=3/4) by (apply br_power; [exact hn|lra]).
  pose proof (pow_incr (brLow n) x n (conj (Rlt_le _ _ (brLow_pos n)) hx)).
  assert (two:2<=INR (S n)) by (replace 2 with (INR 2) by (simpl;ring); apply le_INR; lia).
  unfold brD. nra.
Qed.

Lemma brH_incr n (hn:(1<=n)%nat) a b (ha:brLow n<=a) (lt:a<b) :
    brH n a < brH n b /\ b-a<=2*(brH n b-brH n a).
Proof.
  destruct (MVT_cor2 (brH n) (brD n) a b lt (fun x _=>brH_D n x)) as [x [eq hx]].
  pose proof (brD_bound n hn x ltac:(lra)). split;nra.
Qed.

Lemma brH_inj n (hn:(1<=n)%nat) x y (hx:brLow n<=x) (hy:brLow n<=y)
    (eq:brH n x=brH n y) : x=y.
Proof.
  destruct (Rtotal_order x y) as [lt|[e|gt]]; [|exact e|].
  - pose proof (brH_incr _ hn x y hx lt). lra.
  - pose proof (brH_incr _ hn y x hy gt). lra.
Qed.

Lemma brH_surj n (hn:(1<=n)%nat) y (hy:brH n (brLow n)<=y) :
    { x:R | brLow n<=x /\ brH n x=y }.
Proof.
  set (a:=brLow n). fold a in hy.
  set (b:=a+2*(y-brH n a+1)).
  assert (lt:a<b) by (unfold b;lra).
  pose proof (brH_incr n hn a b (Rle_refl _) lt) as slope.
  assert (up:y<=brH n b) by (unfold b in *;lra).
  destruct (f_interv_is_interv (brH n) a b y lt (conj hy up)
    (fun x _=>derivable_continuous_pt _ _ (exist _ _ (brH_D n x)))) as [x [hx eq]].
  exists x. exact (conj (proj1 hx) eq).
Defined.

Definition brInv n y :=
  match le_dec 1 n with
  | left hn => proj1_sig (brH_surj n hn _ (Rmax_l (brH n (brLow n)) y))
  | right _ => 1
  end.
Arguments brInv : simpl never.

Lemma brInv_spec n (hn:(1<=n)%nat) y (hy:brH n (brLow n)<=y) :
    brLow n<=brInv n y /\ brH n (brInv n y)=y.
Proof.
  unfold brInv. destruct (le_dec 1 n) as [h|h]; [|lia].
  destruct (brH_surj n h _ (Rmax_l (brH n (brLow n)) y)) as [x [hx eq]].
  cbn [proj1_sig]. rewrite Rmax_right in eq by exact hy. exact (conj hx eq).
Qed.

Lemma brInv_D n (hn:(1<=n)%nat) y (hy:0<=y) :
    derivable_pt_lim (brInv n) y (1/brD n (brInv n y)).
Proof.
  pose proof (brLow_neg n hn) as neg.
  destruct (brInv_spec _ hn y ltac:(lra)) as [hx eq].
  set (a:=brLow n). set (b:=brInv n y+1).
  assert (lt:a<b) by (unfold a,b;lra).
  assert (mid:brH n a<y<brH n b).
  { pose proof (brH_incr n hn _ b hx ltac:(unfold b;lra)). unfold a. lra. }
  destruct (crossing_increasing (brH n) (brD n) a b lt (fun x _=>brH_D n x)
    (fun x hx=>Rlt_le_trans 0 (1/2) _ ltac:(apply Rdiv_lt_0_compat;lra)
      (brD_bound n hn x (proj1 hx)))) as [_ [g [back _]]].
  assert (same:forall z,brH n a<z<brH n b -> g z=brInv n z).
  { intros z hz. destruct (back z hz) as [gz [ez _]].
    destruct (brInv_spec n hn z ltac:(unfold a in hz;lra)) as [lo inv].
    exact (brH_inj n hn _ _ (proj1 gz) lo (eq_trans ez (eq_sym inv))). }
  apply (derivable_pt_lim_locally_ext g _ _ _ _ _ mid same).
  rewrite <- (same y mid). exact (proj2 (proj2 (back y mid))).
Qed.

Lemma brInv_smooth n (hn:(1<=n)%nat) f (hf:forall j,Corder j f)
    (pos:forall t,0<t<1 -> 0<=f t) :
    forall j,Corder j (fun t=>brInv n (f t)).
Proof.
  assert (cont:forall t,0<t<1 -> continuity_pt (fun x=>brInv n (f x)) t).
  { intros t ht. apply (continuity_pt_comp f (brInv n)).
    - exact (corder_cont O _ (hf O) _ ht).
    - apply derivable_continuous_pt. eexists. exact (brInv_D _ hn _ (pos _ ht)). }
  intro j. induction j; split;try exact cont;[exact I|].
  destruct (hf (S j)) as [_ [D [der sm]]].
  exists (fun t=>1/brD n (brInv n (f t))*D t). split.
  - intros t ht. exact (derivable_pt_lim_comp _ _ _ _ _ (der _ ht)
      (brInv_D _ hn _ (pos _ ht))).
  - apply corder_mult; [|exact sm]. apply corder_div; [apply corder_const| |].
    + unfold brD. apply corder_minus; [|apply corder_const].
      apply corder_mult; [apply corder_const|]. now apply corder_pow.
    + intros t ht. pose proof (pos _ ht). pose proof (brLow_neg n hn).
      pose proof (brD_bound _ hn _ (proj1 (brInv_spec _ hn (f t) ltac:(lra)))). lra.
Qed.

Definition brScale n c b := Rpower (-2*b/c) (1/INR n).
Definition brArg n v c b G := (1+v)*G^2/(c*brScale n c b^(n+1)).
Definition backRoot (n:nat) (v c b G:R) := brScale n c b * brInv n (brArg n v c b G).

Lemma brScale_pos n c b : 0<brScale n c b.
Proof. unfold brScale,Rpower. apply exp_pos. Qed.

Lemma brArg_nonneg n v c b G (hv:0<v) (hc:0<c) : 0<=brArg n v c b G.
Proof.
  unfold brArg,Rdiv. apply Rmult_le_pos.
  - apply Rmult_le_pos; [lra|nra].
  - left. apply Rinv_0_lt_compat,Rmult_lt_0_compat; [exact hc|apply pow_lt,brScale_pos].
Qed.

Theorem backRoot_pos n v c b G (hn:(1<=n)%nat) (hv:0<v) (hc:0<c) (hb:b<0) :
    0<backRoot n v c b G.
Proof.
  apply Rmult_lt_0_compat; [apply brScale_pos|].
  pose proof (brLow_neg _ hn). pose proof (brArg_nonneg n v c b G hv hc).
  exact (Rlt_le_trans _ _ _ (brLow_pos n)
    (proj1 (brInv_spec _ hn (brArg n v c b G) ltac:(lra)))).
Qed.

Theorem backRoot_eq n v c b G (hn:(1<=n)%nat) (hv:0<v) (hc:0<c) (hb:b<0) :
    c*backRoot n v c b G^(n+1)+2*b*backRoot n v c b G=(1+v)*G^2.
Proof.
  set (r:=brScale n c b). set (z:=brArg n v c b G).
  assert (hr:0<r) by apply brScale_pos.
  assert (hz:0<=z) by (apply brArg_nonneg;assumption).
  pose proof (brLow_neg n hn).
  pose proof (proj2 (brInv_spec n hn z ltac:(lra))) as inv.
  assert (scale:2*b*r= -(c*r^(n+1))).
  { assert (rn:r^n= -2*b/c) by (apply br_power; [exact hn|apply Rdiv_lt_0_compat;lra]).
    rewrite pow_add,rn. simpl pow. field. lra. }
  assert (cs:0<c*r^(n+1)) by (apply Rmult_lt_0_compat; [exact hc|apply pow_lt;exact hr]).
  unfold backRoot. fold r z. rewrite Rpow_mult_distr.
  transitivity (c*r^(n+1)*brH n (brInv n z)).
  - unfold brH. rewrite <- (Nat.add_1_r n).
    replace (2*b*(r*brInv n z)) with (2*b*r*brInv n z) by ring.
    rewrite scale. ring.
  - rewrite inv. unfold z,brArg. fold r. field. split; nra.
Qed.

Lemma brNoPair n v c b G x y (hn:(1<=n)%nat) (hv:0<v) (hc:0<c)
    (hx:0<x<y) (ex:c*x^(n+1)+2*b*x=(1+v)*G^2)
    (ey:c*y^(n+1)+2*b*y=(1+v)*G^2) : False.
Proof.
  assert (strictPow:x^n<y^n).
  { destruct (MVT_cor2 (fun z=>z^n) (fun z=>INR n*z^(Nat.pred n)) x y
      (proj2 hx) (fun z _=>derivable_pt_lim_pow z n)) as [z [eq hz]].
    assert (pd:0<INR n*z^(Nat.pred n)).
    { apply Rmult_lt_0_compat; [exact (lt_0_INR _ hn)|apply pow_lt;lra]. }
    nra. }
  assert (rhs:0<=(1+v)*G^2) by (apply Rmult_le_pos; [lra|nra]).
  rewrite pow_add in ex,ey. simpl pow in ex,ey.
  assert (a:0<=c*x^n+2*b) by (apply (Rmult_le_reg_r x);nra).
  assert (b':c*x^n+2*b<c*y^n+2*b) by nra.
  pose proof (Rmult_le_compat_l _ _ _ a (Rlt_le _ _ (proj2 hx))). nra.
Qed.

Theorem backRoot_unique n v c b G K (hn:(1<=n)%nat) (hv:0<v) (hc:0<c) (hb:b<0)
    (hk:0<K) (he:c*K^(n+1)+2*b*K=(1+v)*G^2) : backRoot n v c b G=K.
Proof.
  pose proof (backRoot_eq n v c b G hn hv hc hb) as eq.
  pose proof (backRoot_pos n v c b G hn hv hc hb) as pos.
  destruct (Rtotal_order (backRoot n v c b G) K) as [lt|[e|gt]].
  - exfalso. exact (brNoPair _ _ _ _ _ _ _ hn hv hc (conj pos lt) eq he).
  - exact e.
  - exfalso. exact (brNoPair _ _ _ _ _ _ _ hn hv hc (conj hk gt) he eq).
Qed.

Theorem backRoot_smooth n v c (b G:R->R) (hn:(1<=n)%nat) (hv:0<v) (hc:0<c)
    (hb:forall t,0<t<1 -> b t<0)
    (sb:forall j,Corder j b) (sg:forall j,Corder j G) :
    forall j,Corder j (fun t=>backRoot n v c (b t) (G t)).
Proof.
  assert (smooth_r:forall j,Corder j (fun t=>brScale n c (b t))).
  { intro j. unfold brScale. apply corder_rpower.
    - apply corder_div; [apply corder_mult; [apply corder_const|apply sb]|apply corder_const|].
      intros;lra.
    - intros t ht. specialize (hb _ ht). apply Rdiv_lt_0_compat;lra. }
  assert (smooth_z:forall j,Corder j (fun t=>brArg n v c (b t) (G t))).
  { intro j. unfold brArg. apply corder_div.
    - apply corder_mult; [apply corder_const|apply corder_pow,sg].
    - apply corder_mult; [apply corder_const|apply corder_pow,smooth_r].
    - intros t ht. pose proof (pow_lt _ (n+1) (brScale_pos n c (b t))). nra. }
  intro j. unfold backRoot. apply corder_mult; [apply smooth_r|].
  apply brInv_smooth; [exact hn|exact smooth_z|].
  intros t ht. apply brArg_nonneg;assumption.
Qed.
