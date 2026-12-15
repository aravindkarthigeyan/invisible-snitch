(** Control of b_end / A at a transverse crossing. A local cone
    estimate follows from differentiability and a nonzero transverse
    derivative. None of these bounds uses smooth extension at the hit. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model Curved SignedChart.
Local Open Scope R_scope.

Lemma axis_distance_error x y d (hd:0<d) :
    Rabs (length x y-d)<=Rabs (x-d)+Rabs y.
Proof.
  pose proof (Rle_abs (x-d)) as xu.
  pose proof (Rle_abs (-(x-d))) as xl. rewrite Rabs_Ropp in xl.
  pose proof (Rabs_pos y) as py. pose proof (Rabs_pos x) as px.
  assert (u:length x y<=Rabs x+Rabs y).
  { unfold length,length2.
    pose proof (sqrt_def (x*x+y*y) ltac:(nra)).
    pose proof (Rsqr_abs x). pose proof (Rsqr_abs y). unfold Rsqr in *. nra. }
  assert (l:x<=length x y).
  { unfold length,length2.
    pose proof (sqrt_def (x*x+y*y) ltac:(nra)).
    pose proof (sqrt_pos (x*x+y*y)). nra. }
  apply Rabs_le. pose proof (Rabs_triang_inv x d).
  rewrite (Rabs_pos_eq d ltac:(lra)) in H. split; lra.
Qed.

Lemma straightB_error p (hp:(2<=p)%nat) x y d (hd:0<d) L
    (hl:Rabs (x-d)<=L*Rabs y) :
    Rabs (straightB p x y-(1+normalized p)*d) <= (2*L+1)*Rabs y.
Proof.
  pose proof (normalized_range _ hp) as hb.
  pose proof (axis_distance_error x y d hd) as h.
  assert (eq: straightB p x y-(1+normalized p)*d =
      (x-d)+normalized p*(length x y-d)) by (unfold straightB; ring).
  rewrite eq. eapply Rle_trans; [apply Rabs_triang|].
  rewrite Rabs_mult, (Rabs_pos_eq (normalized p)) by lra.
  pose proof (Rabs_pos (length x y-d)). nra.
Qed.

Theorem transverse_ratio p (hp:(2<=p)%nat) d (hd:0<d) (x y:nat->R)
    (hx:Un_cv x d) (hy:Un_cv y 0) (ny:forall n,y n<>0)
    L (hL:forall n,Rabs (x n-d)<=L*Rabs (y n))
    (hs:Un_cv (fun n=>Rabs(y n)/scaleY p (x n) (y n)) 0) :
    Un_cv (fun n=>(straightB p (x n) (y n)-(1+normalized p)*d)/
        scaleY p (x n) (y n)) 0.
Proof.
  assert (pl:0<=L).
  { pose proof (hL O). pose proof (Rabs_pos_lt _ (ny O)).
    pose proof (Rabs_pos (x O-d)). nra. }
  intros e he.
  destruct (hs (e/(2*L+1)) ltac:(apply Rdiv_lt_0_compat;lra)) as [N hn].
  exists N. intros n h. specialize (hn n h).
  unfold Rdist in *. rewrite Rminus_0_r in hn |- *.
  pose proof (scaleY_pos p (x n) (y n)) as ha.
  unfold Rdiv at 1. rewrite Rabs_mult, Rabs_inv by lra.
  rewrite (Rabs_pos_eq (scaleY _ _ _)) by lra.
  eapply Rle_lt_trans.
  - apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; assumption|].
    exact (straightB_error p hp _ _ d hd L (hL n)).
  - rewrite Rmult_assoc. fold (Rabs (y n)/scaleY p (x n) (y n)).
    pose proof (Rle_abs (Rabs (y n)/scaleY p (x n) (y n))).
    assert ((2*L+1)*(e/(2*L+1))=e) by (field;lra). nra.
Qed.

(** A transverse derivative gives a uniform cone containing both
    nearby sides of the curve, including the crossing itself. *)
Theorem transverse_cone (x y:R->R) t dx dy
    (hx:derivable_pt_lim x t dx) (hy:derivable_pt_lim y t dy)
    (ny:dy<>0) (yz:y t=0) :
    exists L delta, 0<L /\ 0<delta /\ forall s, Rabs (s-t)<delta ->
      Rabs (x s-x t)<=L*Rabs (y s).
Proof.
  pose proof (Rabs_pos dx) as px. pose proof (Rabs_pos_lt dy ny) as py.
  destruct (hx 1 Rlt_0_1) as [[a ha] ex]. destruct (hy (Rabs dy/2) ltac:(lra)) as [[b hb] ey].
  cbn in ex,ey.
  set (L:=(Rabs dx+1)/(Rabs dy/2)).
  assert (pl:0<L) by (apply Rdiv_lt_0_compat;lra).
  assert (idL:L*(Rabs dy/2)=Rabs dx+1) by (unfold L; field;lra).
  exists L,(Rmin a b). split; [exact pl|]. split; [unfold Rmin;destruct Rle_dec;lra|].
  intros s hs. destruct (Req_dec s t) as [->|ne].
  - rewrite yz, Rminus_diag, Rabs_R0. lra.
  - unfold Rmin in hs. specialize (ex (s-t) ltac:(lra) ltac:(destruct Rle_dec; lra)).
    specialize (ey (s-t) ltac:(lra) ltac:(destruct Rle_dec; lra)).
    replace (t+(s-t)) with s in ex,ey by ring. rewrite yz,Rminus_0_r in ey.
    assert (u:Rabs ((x s-x t)/(s-t))<=Rabs dx+1).
    { pose proof (Rabs_triang_inv ((x s-x t)/(s-t)) dx). lra. }
    assert (v:Rabs dy/2<=Rabs (y s/(s-t))).
    { pose proof (Rabs_triang_inv dy (y s/(s-t))). rewrite Rabs_minus_sym in ey. lra. }
    assert (rel:Rabs ((x s-x t)/(s-t))<=L*Rabs (y s/(s-t))) by nra.
    apply Rmult_le_reg_r with (Rabs (/ (s-t))).
    + apply Rabs_pos_lt,Rinv_neq_0_compat; lra.
    + unfold Rdiv in rel. rewrite !Rabs_mult in rel. rewrite Rmult_assoc. exact rel.
Qed.

(** A convergent sequence of off-axis points may include a finite
    number of samples outside the local cone. Enlarge L to include them. *)
Lemma extend_cone (a b:nat->R) N (nb:forall n,b n<>0)
    (tail:exists L,0<L /\ forall n,(N<=n)%nat -> Rabs (a n)<=L*Rabs (b n)) :
    exists L,0<L /\ forall n,Rabs (a n)<=L*Rabs (b n).
Proof.
  induction N as [|N ih].
  - destruct tail as [L [lp h]]. exists L. split; [exact lp|].
    intro n. apply h. lia.
  - apply ih. destruct tail as [L [lp h]].
    set (M:=Rmax L (Rabs (a N)/Rabs (b N))).
    assert (ml:L<=M) by apply Rmax_l.
    exists M. split; [lra|]. intros n hn. destruct (Nat.eq_dec n N) as [->|ne].
    + assert (pb:0<Rabs (b N)) by (apply Rabs_pos_lt,nb).
      replace (Rabs (a N)) with ((Rabs (a N)/Rabs (b N))*Rabs (b N)) by (field;lra).
      apply Rmult_le_compat_r; [lra|apply Rmax_r].
    + eapply Rle_trans; [exact (h n ltac:(lia))|].
      apply Rmult_le_compat_r; [apply Rabs_pos|exact ml].
Qed.

Theorem transverse_cone_seq (x y:R->R) t dx dy
    (hx:derivable_pt_lim x t dx) (hy:derivable_pt_lim y t dy)
    (ny:dy<>0) (yz:y t=0) (s:nat->R) (hs:Un_cv s t)
    (ns:forall n,y (s n)<>0) :
    exists L, 0<L /\ forall n,Rabs (x (s n)-x t)<=L*Rabs (y (s n)).
Proof.
  destruct (transverse_cone _ _ _ _ _ hx hy ny yz) as [L [delta [pl [pd k]]]].
  destruct (hs delta pd) as [N hn].
  apply (extend_cone (fun n=>x (s n)-x t) (fun n=>y (s n)) N ns).
  exists L. split; [exact pl|]. intros n h. exact (k _ (hn n h)).
Qed.
