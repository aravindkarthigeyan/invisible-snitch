(** The transverse coordinate has vanishing first and second
    derivatives in the input transverse direction. This corollary
    for a single label complements the uniform estimates for arcs. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export TurnData.
Local Open Scope R_scope.

Lemma tr_zero_prod f g (fz:f 0=0) (df:derivable_pt_lim f 0 0)
    (cg:continuity_pt g 0) :
    derivable_pt_lim (fun t=>f t*g t) 0 0.
Proof.
  intros e pe. set (M:=Rabs (g 0)+1).
  assert (pm:0<M) by (unfold M;pose proof (Rabs_pos (g 0));lra).
  destruct (df (e/M) (Rdiv_lt_0_compat e M pe pm)) as [[d pd] bound].
  destruct (cg 1 Rlt_0_1) as (b & pb & close).
  exists (mkposreal _ (Rmin_pos d b pd pb)). intros h nz hi.
  change (Rabs h<Rmin d b) in hi.
  specialize (bound h nz (Rlt_le_trans _ _ _ hi (Rmin_l d b))).
  rewrite Rplus_0_l,fz,!Rminus_0_r in bound.
  specialize (close h ltac:(split;[split;[exact I|lra]|];
      change (Rabs (h-0)<b); rewrite Rminus_0_r;exact (Rlt_le_trans _ _ _ hi (Rmin_r d b)))).
  change (Rabs (g h-g 0)<1) in close.
  assert (bd:Rabs (g h)<=M) by (unfold M;pose proof (Rabs_triang_inv (g h) (g 0));lra).
  rewrite Rplus_0_l,fz,Rmult_0_l,!Rminus_0_r.
  replace (f h*g h/h) with (f h/h*g h) by (unfold Rdiv;ring).
  rewrite Rabs_mult. eapply Rle_lt_trans.
  - exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) bd).
  - apply (Rmult_lt_compat_r M _ _ pm) in bound.
    replace (e/M*M) with e in bound by (field;lra). exact bound.
Qed.

Lemma tr_slice_cont f (cf:joint_cont f 0 0) : continuity_pt (f 0) 0.
Proof.
  intros e pe. destruct (cf e pe) as (d & pd & ok).
  exists d. split;[exact pd|]. intros x [_ hx].
  apply ok; [rewrite Rminus_diag,Rabs_R0;exact pd|exact hx].
Qed.

Section Transverse.
Context {p:nat} (W:StraightTurn p).
Let A:=tA W 0.
Let U:=tU W 0.
Let E:=fun t=>tE W (U t).
Let D:=fun t=>tdE W (U t).

Definition transverse_rate t :=
    E t*tAy W 0 t+t^2*(A t*D t*tUyy W 0 t).

Lemma tr_E_der t (h:Rabs t<=tbox W) :
    derivable_pt_lim E t (D t*(t^2*tUyy W 0 t)).
Proof.
  pose proof (tbox_pos W).
  pose proof (tU_der W (fun _=>0) id t 0 1 ltac:(cbn beta;rewrite Rabs_R0;lra) h
    (derivable_pt_lim_const 0 t) (derivable_pt_lim_id t)) as du.
  unfold id in du. rewrite Rmult_0_r,Rmult_0_l,!Rplus_0_l,Rmult_1_r in du.
  exact (derivable_pt_lim_comp _ _ _ _ _ du (tE_der W (U t))).
Qed.

Lemma transverse_rate_valid t (h:Rabs t<=tbox W) :
    derivable_pt_lim (fun u=>A u*E u) t (transverse_rate t).
Proof.
  pose proof (tbox_pos W).
  pose proof (tA_der W (fun _=>0) id t 0 1 ltac:(cbn beta;rewrite Rabs_R0;lra) h
    (derivable_pt_lim_const 0 t) (derivable_pt_lim_id t)) as da.
  unfold id in da. rewrite Rmult_0_r,Rplus_0_l,Rmult_1_r in da.
  unfold transverse_rate.
  replace (E t*tAy W 0 t+t^2*(A t*D t*tUyy W 0 t))
    with (tAy W 0 t*E t+A t*(D t*(t^2*tUyy W 0 t))) by ring.
  exact (derivable_pt_lim_mult A E _ _ _ da (tr_E_der t h)).
Qed.

Theorem straight_turn_cancellation :
    let F:=fun t=>tA W 0 t*tE W (tU W 0 t) in
    derivable_pt_lim F 0 0 /\
    exists d,(forall t,Rabs t<=tbox W -> derivable_pt_lim F t (d t)) /\
      d 0=0 /\ derivable_pt_lim d 0 0.
Proof.
  intro F. assert (hz:Rabs 0<=tbox W) by (rewrite Rabs_R0;left;apply tbox_pos).
  assert (ez:E 0=0) by exact (tzero W).
  assert (dz:transverse_rate 0=0) by (unfold transverse_rate;rewrite ez;ring).
  split.
  - pose proof (transverse_rate_valid 0 hz) as der. rewrite dz in der. exact der.
  - exists transverse_rate. split;[exact transverse_rate_valid|]. split;[exact dz|].
    replace 0 with (0+0) at 2 by ring.
    unfold transverse_rate. apply derivable_pt_lim_plus.
    + apply tr_zero_prod; [exact ez| |exact (tr_slice_cont _ (tAy_cont W))].
      pose proof (tr_E_der 0 hz) as der.
      replace (D 0*(0^2*tUyy W 0 0)) with 0 in der by ring. exact der.
    + apply tr_zero_prod; [ring| |].
      * pose proof (derivable_pt_lim_pow 0 2) as der.
        replace (INR 2*0^(Nat.pred 2)) with 0 in der by (cbn;ring). exact der.
      * apply continuity_pt_mult; [apply continuity_pt_mult|].
        -- exact (tr_slice_cont _ (tA_cont W)).
        -- exact (continuity_pt_comp U (tdE W) 0
              (tr_slice_cont _ (tU_cont W)) (tdE_cont W _)).
        -- exact (tr_slice_cont _ (tUyy_cont W)).
Qed.
End Transverse.
