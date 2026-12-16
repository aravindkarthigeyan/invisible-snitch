(** Put order p at both ends of the opened loop. The rational map
    takes the entire open unit interval into itself. In particular the
    physical portion [1/4,3/4] has room for two smooth extensions. *)
From Coq Require Import Reals Ranalysis5 Psatz Field.
From Snitch Require Export CompletedRun OrdinaryMotion.
From Snitch Require Import PowerParameters.
Local Open Scope R_scope.

Definition loopDen p t := (t-1/4)^p+(3/4-t)^p.
Definition loopClock p t := 1/4+1/2*((t-1/4)^p/loopDen p t).

Lemma loop_weight p (hp:(2<=p)%nat) a b (ha:0<3*a+b) (hab:0<a+b) :
    0<3*a^p+b^p.
Proof.
  assert (ab:forall z,-z^p<=Rabs z^p).
  { intro z. pose proof (Rle_abs (-z^p)) as m. rewrite Rabs_Ropp in m.
    assert (e:Rabs (z^p)=Rabs z^p) by
      (clear hp m; induction p; [cbn;apply Rabs_R1|cbn [pow]; rewrite Rabs_mult, IHp;reflexivity]).
    now rewrite e in m. }
  destruct (Rlt_dec a 0).
  - pose proof (ab a) as e. rewrite Rabs_left in e by lra.
    pose proof (pos_power_increasing p ltac:(lia) (3*(-a)) b ltac:(lra) ltac:(lra)) as h.
    rewrite Rpow_mult_distr in h. pose proof (Rlt_pow 3 1 p ltac:(lra) ltac:(lia)) as h3.
    rewrite pow_1 in h3. pose proof (pow_lt (-a) p ltac:(lra)). nra.
  - destruct (Rlt_dec b 0).
    + pose proof (ab b) as e. rewrite Rabs_left in e by lra.
      pose proof (pos_power_increasing p ltac:(lia) (-b) a ltac:(lra) ltac:(lra)).
      pose proof (pow_lt a p ltac:(lra)). lra.
    + pose proof (pow_le a p ltac:(lra)). pose proof (pow_le b p ltac:(lra)).
      destruct (Rlt_dec 0 a).
      * pose proof (pow_lt a p ltac:(lra)). lra.
      * pose proof (pow_lt b p ltac:(lra)). lra.
Qed.

Section Clock.
Variables (p:nat) (hp:(2<=p)%nat).

Lemma loopDen_pos t (ht:0<t<1) : 0<loopDen p t.
Proof.
  unfold loopDen. pose proof (loop_weight p hp (t-1/4) (3/4-t) ltac:(lra) ltac:(lra)).
  pose proof (loop_weight p hp (3/4-t) (t-1/4) ltac:(lra) ltac:(lra)). lra.
Qed.

Lemma loopClock_range t (ht:0<t<1) : 0<loopClock p t<1.
Proof.
  pose proof (loopDen_pos t ht) as h.
  assert (eq:loopClock p t*loopDen p t=1/4*loopDen p t+1/2*(t-1/4)^p).
  { unfold loopClock. field;lra. }
  pose proof (loop_weight p hp (t-1/4) (3/4-t) ltac:(lra) ltac:(lra)).
  pose proof (loop_weight p hp (3/4-t) (t-1/4) ltac:(lra) ltac:(lra)).
  split;apply Rmult_lt_reg_r with (loopDen p t); [exact h| |exact h|];
     rewrite eq;unfold loopDen;lra.
Qed.

Lemma loopClock_ends : loopClock p (1/4)=1/4 /\ loopClock p (3/4)=3/4.
Proof.
  unfold loopClock,loopDen. rewrite !Rminus_diag,pow_i by lia.
  pose proof (pow_lt (3/4-1/4) p ltac:(lra)). split;field;lra.
Qed.

Lemma loopDen_order n : Corder n (loopDen p).
Proof.
  unfold loopDen. apply corder_plus;apply corder_pow;apply corder_minus;
    first [apply corder_const|exact (rational_smooth n _ rat_id)].
Qed.

Lemma loopClock_order n : Corder n (loopClock p).
Proof.
  unfold loopClock. apply corder_plus; [apply corder_const|].
  apply corder_mult; [apply corder_const|]. apply corder_div.
  - apply corder_pow,corder_minus; [exact (rational_smooth n _ rat_id)|apply corder_const].
  - apply loopDen_order.
  - intros t ht. pose proof (loopDen_pos t ht). lra.
Qed.

Definition loopRate t := 1/2 *
   ((INR p*(t-1/4)^(Nat.pred p)*(3/4-t)^p+
     INR p*(3/4-t)^(Nat.pred p)*(t-1/4)^p)/(loopDen p t)^2).

Lemma loopClock_D t (ht:0<t<1) :
   derivable_pt_lim (loopClock p) t (loopRate t).
Proof.
  pose proof (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_id t)
     (derivable_pt_lim_const (1/4) t)) as l.
  pose proof (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_const (3/4) t)
     (derivable_pt_lim_id t)) as r.
  pose proof (derivable_pt_lim_comp (fun x=>x-1/4) _ _ _ _ l
     (derivable_pt_lim_pow (t-1/4) p)) as da.
  pose proof (derivable_pt_lim_comp (fun x=>3/4-x) _ _ _ _ r
     (derivable_pt_lim_pow (3/4-t) p)) as db.
  pose proof (loopDen_pos t ht) as hd.
  pose proof (derivable_pt_lim_div (fun x=>(x-1/4)^p) (loopDen p)
    _ _ _ da (derivable_pt_lim_plus _ _ _ _ _ da db) ltac:(lra)) as dq.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const (1/4) t)
      (derivable_pt_lim_scal _ (1/2) _ _ dq)) as dv.
  rewrite Rplus_0_l in dv. unfold loopRate. unfold Rsqr in dv.
  unfold loopDen in *. replace (1/2 *
       ((INR p * (t - 1 / 4) ^ Nat.pred p * (3 / 4 - t) ^ p +
       INR p * (3 / 4 - t) ^ Nat.pred p * (t - 1 / 4) ^ p) /
      ((t - 1 / 4) ^ p + (3 / 4 - t) ^ p) ^ 2)) with
   (1/2*((INR p*(t-1/4)^Nat.pred p*(1-0)*((t-1/4)^p+(3/4-t)^p) -
     (INR p*(t-1/4)^Nat.pred p*(1-0)+INR p*(3/4-t)^Nat.pred p*(0-1))*(t-1/4)^p) /
       (((t-1/4)^p+(3/4-t)^p)*((t-1/4)^p+(3/4-t)^p))))
     by (field;lra).
  exact dv.
Qed.

Lemma loopRate_pos t (ht:1/4<t<3/4) : 0<loopRate t.
Proof.
  pose proof (loopDen_pos t ltac:(lra)).
  unfold loopRate. apply Rmult_lt_0_compat; [lra|].
  apply Rdiv_lt_0_compat; [|nra].
  apply Rplus_lt_0_compat;apply Rmult_lt_0_compat;
    [apply Rmult_lt_0_compat| |apply Rmult_lt_0_compat|];
    first [apply lt_0_INR;lia|apply pow_lt;lra].
Qed.

Lemma loopRate_flat : loopRate (1/4)=0 /\ loopRate (3/4)=0.
Proof.
  unfold loopRate. rewrite !Rminus_diag,!pow_i by lia.
  unfold Rdiv. split; ring.
Qed.

Lemma loopClock_lt x y (hx:1/4<=x) (hy:y<=3/4) (xy:x<y) :
    loopClock p x<loopClock p y.
Proof.
  destruct (MVT_cor2 _ loopRate x y xy
     (fun t ht=>loopClock_D t ltac:(lra))) as (t & inc & mid).
  pose proof (loopRate_pos t ltac:(lra)). nra.
Qed.

Lemma loopClock_mapped t (ht:1/4<t<3/4) : 1/4<loopClock p t<3/4.
Proof.
  pose proof (loopClock_lt (1/4) t ltac:(lra) ltac:(lra) ltac:(lra)).
  pose proof (loopClock_lt t (3/4) ltac:(lra) ltac:(lra) ltac:(lra)).
  destruct loopClock_ends. lra.
Qed.

Lemma loopClock_onto y (hy:1/4<y<3/4) :
    exists t,1/4<t<3/4 /\ loopClock p t=y.
Proof.
  destruct loopClock_ends as [l r].
  assert (ct:forall t,1/4<=t<=3/4 -> continuity_pt (fun x=>loopClock p x-y) t).
  { intros t ht. exact (continuity_pt_minus _ _ _
      (cont_d _ _ _ (loopClock_D t ltac:(lra)))
      (cont_d _ _ _ (derivable_pt_lim_const y t))). }
  destruct (IVT_interv _ _ _ ct ltac:(lra) ltac:(lra) ltac:(lra)) as [x [hx eq]].
  exists x. destruct (Req_dec x (1/4)), (Req_dec x (3/4));subst; split; lra.
Qed.

End Clock.
