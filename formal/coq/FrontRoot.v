(** Smooth solution at the front axis when the terminal b is positive.
    After dividing K by 2b/a, invert x^n*(x-1) near and above x=1.
    Inverting slightly below 1 handles H=0 by ordinary calculus. *)
From Coq Require Import Reals Ranalysis5 Psatz Field.
From Snitch Require Export CrossingInverse.
Local Open Scope R_scope.

Definition frH (n:nat) (x:R) := x^(S n)-x^n.
Definition frD (n:nat) (x:R) := INR (S n)*x^n-INR n*x^(Nat.pred n).
Definition frLow (n:nat) := (INR n+1/2)/(INR n+1).

Lemma frLow_bound n : 0<frLow n<1.
Proof.
  pose proof (pos_INR n). unfold frLow. split; [apply Rdiv_lt_0_compat;lra|].
  apply (Rmult_lt_reg_r (INR n+1));[lra|].
  replace ((INR n+1/2)/(INR n+1)*(INR n+1)) with (INR n+1/2) by (field;lra). lra.
Qed.

Lemma frLow_neg n : frH n (frLow n)<0.
Proof.
  destruct (frLow_bound n) as [hp hu]. unfold frH. simpl pow.
  pose proof (pow_lt _ n hp). nra.
Qed.

Lemma frH_D n x : derivable_pt_lim (frH n) x (frD n x).
Proof.
  exact (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_pow x (S n))
    (derivable_pt_lim_pow x n)).
Qed.

Lemma frD_pos n (hn:(1<=n)%nat) x (hx:frLow n<=x) : 0<frD n x.
Proof.
  destruct (frLow_bound n) as [hp hu].
  pose proof (pos_INR n).
  assert (low:(INR n+1)*frLow n = INR n+1/2) by (unfold frLow;field;lra).
  assert (inc:0<(INR n+1)*x-INR n) by nra.
  assert (eq:x^n=x*x^(Nat.pred n)) by (destruct n; [lia|reflexivity]).
  unfold frD. rewrite eq,S_INR.
  replace ((INR n+1)*(x*x^(Nat.pred n))-INR n*x^(Nat.pred n)) with
    (((INR n+1)*x-INR n)*x^(Nat.pred n)) by ring.
  apply Rmult_lt_0_compat; [exact inc|apply pow_lt;lra].
Qed.

Lemma frH_incr n (hn:(1<=n)%nat) a b (ha:frLow n<=a) (lt:a<b) :
    frH n a < frH n b.
Proof.
  destruct (MVT_cor2 (frH n) (frD n) a b lt (fun x _=>frH_D n x)) as [x [eq hx]].
  pose proof (frD_pos n hn x ltac:(lra)). nra.
Qed.

Lemma frH_inj n (hn:(1<=n)%nat) x y (hx:frLow n<=x) (hy:frLow n<=y)
    (eq:frH n x=frH n y) : x=y.
Proof.
  destruct (Rtotal_order x y) as [lt|[e|gt]]; [|exact e|].
  - pose proof (frH_incr _ hn x y hx lt). lra.
  - pose proof (frH_incr _ hn y x hy gt). lra.
Qed.

Lemma frH_surj n y (hy:frH n (frLow n)<=y) :
    { x:R | frLow n<=x /\ frH n x=y }.
Proof.
  set (b:=1+Rabs y).
  pose proof (Rabs_pos y). pose proof (Rle_abs y).
  assert (pb:1<=b) by (unfold b;lra).
  assert (lt:frLow n<b) by (pose proof (frLow_bound n);lra).
  assert (up:y<=frH n b).
  { pose proof (pow_incr 1 b n ltac:(lra)) as hi. rewrite pow1 in hi.
    unfold frH. simpl pow. unfold b in *. nra. }
  destruct (f_interv_is_interv (frH n) (frLow n) b y lt (conj hy up)
    (fun x _=>derivable_continuous_pt _ _ (exist _ _ (frH_D n x)))) as [x [hx eq]].
  exists x. exact (conj (proj1 hx) eq).
Defined.

Definition frInv n y :=
  proj1_sig (frH_surj n _ (Rmax_l (frH n (frLow n)) y)).
Arguments frInv : simpl never.

Lemma frInv_spec n y (hy:frH n (frLow n)<=y) :
    frLow n<=frInv n y /\ frH n (frInv n y)=y.
Proof.
  unfold frInv. destruct (frH_surj n _ (Rmax_l (frH n (frLow n)) y)) as [x [hx eq]].
  cbn [proj1_sig]. rewrite Rmax_right in eq by exact hy. exact (conj hx eq).
Qed.

Lemma frInv_D n (hn:(1<=n)%nat) y (hy:0<=y) :
    derivable_pt_lim (frInv n) y (1/frD n (frInv n y)).
Proof.
  pose proof (frLow_neg n) as neg.
  destruct (frInv_spec n y ltac:(lra)) as [hx eq].
  set (a:=frLow n). set (b:=frInv n y+1).
  assert (lt:a<b) by (unfold a,b;lra).
  assert (mid:frH n a<y<frH n b).
  { pose proof (frH_incr n hn _ b hx ltac:(unfold b;lra)). unfold a. lra. }
  destruct (crossing_increasing (frH n) (frD n) a b lt (fun x _=>frH_D n x)
    (fun x hx=>frD_pos n hn x (proj1 hx))) as [_ [g [back _]]].
  assert (same:forall z,frH n a<z<frH n b -> g z=frInv n z).
  { intros z hz. destruct (back z hz) as [gz [ez _]].
    destruct (frInv_spec n z ltac:(unfold a in hz;lra)) as [lo inv].
    exact (frH_inj n hn _ _ (proj1 gz) lo (eq_trans ez (eq_sym inv))). }
  apply (derivable_pt_lim_locally_ext g _ _ _ _ _ mid same).
  rewrite <- (same y mid). exact (proj2 (proj2 (back y mid))).
Qed.

Lemma frInv_smooth n (hn:(1<=n)%nat) f (hf:forall j,Corder j f)
    (pos:forall t,0<t<1 -> 0<=f t) :
    forall j,Corder j (fun t=>frInv n (f t)).
Proof.
  assert (cont:forall t,0<t<1 -> continuity_pt (fun x=>frInv n (f x)) t).
  { intros t ht. apply (continuity_pt_comp f (frInv n)).
    - exact (corder_cont O _ (hf O) _ ht).
    - apply derivable_continuous_pt. eexists. exact (frInv_D _ hn _ (pos _ ht)). }
  intro j. induction j; split;try exact cont;[exact I|].
  destruct (hf (S j)) as [_ [D [der sm]]].
  exists (fun t=>1/frD n (frInv n (f t))*D t). split.
  - intros t ht. exact (derivable_pt_lim_comp _ _ _ _ _ (der _ ht)
      (frInv_D _ hn _ (pos _ ht))).
  - apply corder_mult; [|exact sm]. apply corder_div; [apply corder_const| |].
    + unfold frD. apply corder_minus; apply corder_mult;
        [apply corder_const|now apply corder_pow|apply corder_const|now apply corder_pow].
    + intros t ht. pose proof (pos _ ht). pose proof (frLow_neg n).
      pose proof (frD_pos _ hn _ (proj1 (frInv_spec n (f t) ltac:(lra)))). lra.
Qed.

Definition frScale (a b:R) := 2*b/a.
Definition frArg n a c b H := c*H^2/(a*frScale a b^(n+1)).
Definition frontRoot (n:nat) (a c b H:R) := frScale a b * frInv n (frArg n a c b H).

Lemma frScale_pos a b (ha:0<a) (hb:0<b) : 0<frScale a b.
Proof. unfold frScale. apply Rdiv_lt_0_compat;lra. Qed.

Lemma frArg_nonneg n a c b H (ha:0<a) (hc:0<c) (hb:0<b) :
    0<=frArg n a c b H.
Proof.
  unfold frArg,Rdiv. apply Rmult_le_pos.
  - apply Rmult_le_pos; [lra|nra].
  - left. apply Rinv_0_lt_compat,Rmult_lt_0_compat; [exact ha|apply pow_lt,frScale_pos;assumption].
Qed.

Theorem frontRoot_pos n a c b H (hn:(1<=n)%nat) (ha:0<a) (hc:0<c) (hb:0<b) :
    0<frontRoot n a c b H.
Proof.
  apply Rmult_lt_0_compat; [apply frScale_pos;assumption|].
  pose proof (frLow_neg n). pose proof (frArg_nonneg n a c b H ha hc hb).
  exact (Rlt_le_trans _ _ _ (proj1 (frLow_bound n))
    (proj1 (frInv_spec n (frArg n a c b H) ltac:(lra)))).
Qed.

Theorem frontRoot_eq n a c b H (hn:(1<=n)%nat) (ha:0<a) (hc:0<c) (hb:0<b) :
    a*frontRoot n a c b H^(n+1)-2*b*frontRoot n a c b H^n=c*H^2.
Proof.
  set (r:=frScale a b). set (z:=frArg n a c b H).
  assert (hr:0<r) by (apply frScale_pos;assumption).
  assert (hz:0<=z) by (apply frArg_nonneg;assumption).
  pose proof (frLow_neg n).
  pose proof (proj2 (frInv_spec n z ltac:(lra))) as inv.
  assert (scale:2*b*r^n=a*r^(n+1)).
  { rewrite (pow_add r n 1). simpl pow. unfold r,frScale. field. lra. }
  assert (cs:0<a*r^(n+1)) by (apply Rmult_lt_0_compat; [exact ha|apply pow_lt;exact hr]).
  unfold frontRoot. fold r z. rewrite !Rpow_mult_distr.
  transitivity (a*r^(n+1)*frH n (frInv n z)).
  - unfold frH. rewrite <- (Nat.add_1_r n).
    replace (2*b*(r^n*frInv n z^n)) with (2*b*r^n*frInv n z^n) by ring.
    rewrite scale. ring.
  - rewrite inv. unfold z,frArg. fold r. field. split;nra.
Qed.

Lemma frNoPair n a c b H x y (ha:0<a) (hc:0<c)
    (hx:0<x<y) (ex:a*x^(n+1)-2*b*x^n=c*H^2)
    (ey:a*y^(n+1)-2*b*y^n=c*H^2) : False.
Proof.
  pose proof (pow_lt _ n (proj1 hx)) as xp.
  pose proof (pow_incr x y n ltac:(lra)) as xy.
  assert (rhs:0<=c*H^2) by (apply Rmult_le_pos; [lra|nra]).
  rewrite pow_add in ex,ey. simpl pow in ex,ey.
  assert (low:0<=a*x-2*b) by (apply (Rmult_le_reg_r (x^n));nra).
  assert (high:a*x-2*b<a*y-2*b) by nra.
  pose proof (Rmult_le_compat_l _ _ _ low xy).
  pose proof (Rmult_lt_compat_r (y^n) _ _ ltac:(lra) high). nra.
Qed.

Theorem frontRoot_unique n a c b H K (hn:(1<=n)%nat) (ha:0<a) (hc:0<c) (hb:0<b)
    (hk:0<K) (he:a*K^(n+1)-2*b*K^n=c*H^2) : frontRoot n a c b H=K.
Proof.
  pose proof (frontRoot_eq n a c b H hn ha hc hb) as eq.
  pose proof (frontRoot_pos n a c b H hn ha hc hb) as pos.
  destruct (Rtotal_order (frontRoot n a c b H) K) as [lt|[e|gt]].
  - exfalso. exact (frNoPair _ _ _ _ _ _ _ ha hc (conj pos lt) eq he).
  - exact e.
  - exfalso. exact (frNoPair _ _ _ _ _ _ _ ha hc (conj hk gt) he eq).
Qed.

Theorem frontRoot_smooth n a c (b H:R->R) (hn:(1<=n)%nat) (ha:0<a) (hc:0<c)
    (hb:forall t,0<t<1 -> 0<b t)
    (sb:forall j,Corder j b) (sh:forall j,Corder j H) :
    forall j,Corder j (fun t=>frontRoot n a c (b t) (H t)).
Proof.
  assert (smooth_r:forall j,Corder j (fun t=>frScale a (b t))).
  { intro j. unfold frScale. apply corder_div.
    - apply corder_mult; [apply corder_const|apply sb].
    - apply corder_const.
    - intros;lra. }
  assert (smooth_z:forall j,Corder j (fun t=>frArg n a c (b t) (H t))).
  { intro j. unfold frArg. apply corder_div.
    - apply corder_mult; [apply corder_const|apply corder_pow,sh].
    - apply corder_mult; [apply corder_const|apply corder_pow,smooth_r].
    - intros t ht. pose proof (pow_lt _ (n+1) (frScale_pos a (b t) ha (hb t ht))). nra. }
  intro j. unfold frontRoot. apply corder_mult; [apply smooth_r|].
  apply frInv_smooth; [exact hn|exact smooth_z|].
  intros t ht. apply frArg_nonneg;[exact ha|exact hc|apply hb;exact ht].
Qed.
