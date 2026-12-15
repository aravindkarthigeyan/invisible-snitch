(** Differentiating the average in space and time. The mean value
    estimates are uniform over the parameter of integration. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export AverageEuler.
Local Open Scope R_scope.

Lemma pm_deriv_uniform j (f g:R->R->R) x
    (cf : forall y, continuity (f y)) (cg : continuity (g x))
    (d : forall t y, derivable_pt_lim (fun s=>f s t) y (g y t))
    (u : forall e:R, 0<e -> exists r:R, 0<r /\
      forall y, Rabs(y-x)<r -> forall t, 0<=t<=1 ->
      Rabs(g y t-g x t)<=e) :
    derivable_pt_lim (fun y=>powerMean j (f y)) x (powerMean j (g x)).
Proof.
  apply pm_deriv; [exact cf|exact cg|].
  intros e he. destruct (u e he) as [r [rp E]]. exists r. split; [exact rp|].
  intros h hn hl t ht.
  destruct (graph_secant_mvt f g x (x+h) t (d t)) as [c [L D]].
  pose proof (graph_secant_eq f g x (x+h) t) as A.
  rewrite D in A. replace (x+h-x) with h in A,L by ring.
  replace ((f (x+h) t-f x t)/h) with (g c t).
  - exact (E c ltac:(lra) t ht).
  - rewrite <- A. field. exact hn.
Qed.

Lemma trace_deriv_x f (hf:GX f) a t x :
  derivable_pt_lim (fun y=>traceF f y a t) x (t*traceF (Dx f) x a t).
Proof.
  destruct hf as [_ [DX _]].
  assert (L : derivable_pt_lim (fun y=>a+t*(y-a)) x t).
  { pose proof (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_id x)
      (derivable_pt_lim_const a x)) as D.
    pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const a x)
      (derivable_pt_lim_scal _ t _ _ D)) as A.
    rewrite Rminus_0_r, Rmult_1_r, Rplus_0_l in A. exact A. }
  rewrite Rmult_comm.
  exact (derivable_pt_lim_comp _ _ _ _ _ L (DX _ _)).
Qed.

Theorem avg_has_x j f (hf:GX f) : HasX (avg j f) (avgDx j (Dx f)).
Proof.
  intros x a. pose proof (proj1 hf) as cf. pose proof (proj2 (proj2 hf)) as cfx.
  unfold avgDx, avg.
  rewrite <- (pm_shift j _ (trace_cont _ cfx x a)).
  eapply (pm_deriv_uniform j (fun y => traceF f y a)
      (fun y t=>t*traceF (Dx f) y a t) x).
  - intros. now apply trace_cont.
  - exact (pm_mult_c _ _ pm_id_c (trace_cont _ cfx x a)).
  - exact (trace_deriv_x _ hf a).
  - intros e he. destruct (tube_field _ cfx _ (mix_cont x a) a e he) as [r [rp E]].
    exists r. split; [assumption|]. intros y hy t ht.
    assert (ha : Rabs(a-a)<r) by (rewrite Rminus_diag_eq, Rabs_R0; lra).
    pose proof (E t ht _ _ (mix_near x a y a t r ht hy ha) ha) as B.
    rewrite <- Rmult_minus_distr_l, Rabs_mult, Rabs_right by lra.
    change (t * Rabs(Dx f (mix y a t) a - Dx f (mix x a t) a) <= e).
    nra.
Qed.

Theorem avg_dx j f (hf:GX f) x a :
    Dx (avg j f) x a = avgDx j (Dx f) x a.
Proof. exact (diff_eq _ _ _ (avg_has_x j f hf x a)). Qed.

Lemma avg_Dx_eq j f (hf:GX f) : Dx (avg j f) = avgDx j (Dx f).
Proof.
  apply functional_extensionality; intro x.
  apply functional_extensionality; intro a. now apply avg_dx.
Qed.

Theorem avg_gx j f (hf:GX f) : GX (avg j f).
Proof.
  unfold GX. rewrite avg_Dx_eq by assumption. split.
  - apply avg_joint. exact (proj1 hf).
  - split; [apply avg_has_x, hf|]. unfold avgDx.
    apply jc_scale, avg_joint. exact (proj2 (proj2 hf)).
Qed.

Theorem avg_euler j f (hf:GX f) x a :
    (x-a)*Dx (avg j f) x a = INR (S j)*(f x a-avg j f x a).
Proof.
  destruct (Req_dec x a) as [->|hn].
  - rewrite (avg_diag j _ (proj1 hf)). ring.
  - unfold Dx at 1.
    rewrite (diff_eq _ _ _ (avg_euler_cont j _ (proj1 hf) x a hn)). field. lra.
Qed.

Lemma avg_ratio j : 0 <= INR(S j)/INR(S(S j)) <= 1.
Proof.
  assert (A : 0<INR(S j)) by (apply lt_0_INR; lia).
  assert (B : 0<INR(S(S j))) by (apply lt_0_INR; lia).
  split; [left; now apply Rdiv_lt_0_compat|].
  apply Rmult_le_reg_r with (INR(S(S j))); [exact B|].
  replace (INR(S j)/INR(S(S j))*INR(S(S j))) with (INR(S j)) by (field; lra).
  rewrite Rmult_1_l. apply le_INR. lia.
Qed.

Theorem avg_reg j m f (hf:Reg m f) : Reg m (avg j f).
Proof.
  destruct hf as [g [s [d l]]].
  assert (m0:0<=m).
  { pose proof (s 0 0 ltac:(unfold window; lra)). pose proof (Rabs_pos (f 0 0)). lra. }
  pose proof (avg_ratio j) as R.
  pose proof (proj2 (proj2 g)) as cdx.
  split; [now apply avg_gx|]. split; [exact (avg_bound j m f (proj1 g) s)|].
  rewrite avg_Dx_eq by assumption. unfold avgDx. split.
  - intros x a ha. pose proof (avg_bound (S j) m _ cdx d x a ha).
    rewrite Rabs_mult, Rabs_right by lra. nra.
  - intros x y a ha. pose proof (avg_lip (S j) m _ cdx m0 l x y a ha).
    rewrite <- Rmult_minus_distr_l, Rabs_mult, Rabs_right by lra.
    pose proof (Rabs_pos (avg (S j) (Dx f) x a - avg (S j) (Dx f) y a)). nra.
Qed.

Lemma trace_deriv_a f (hx:GX f) (ht:GT f) x t a :
   derivable_pt_lim (fun b=>traceF f x b t) a
     (traceF (Dt f) x a t + traceF (Dx f) x a t*(1-t)).
Proof.
  assert (Z : derivable_pt_lim (fun b=>b+t*(x-b)) a (1-t)).
  { pose proof (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_const x a)
       (derivable_pt_lim_id a)) as D.
    pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_id a)
       (derivable_pt_lim_scal _ t _ _ D)) as L.
    replace (1+t*(0-1)) with (1-t) in L by ring. exact L. }
  exact (graph_chain f (Dx f) (Dt f) _ _ _ Z (proj1 (proj2 hx))
      (proj1 ht _ a) (proj2 (proj2 hx) _ a)).
Qed.

Lemma trace_dt_mean j f x a (hx:GX f) (ht:GT f) :
  powerMean j (fun t=>traceF (Dt f) x a t + traceF (Dx f) x a t*(1-t)) =
    avgDa j (Dx f) (Dt f) x a.
Proof.
  pose proof (trace_cont _ (proj2 ht) x a) as ct.
  pose proof (trace_cont _ (proj2 (proj2 hx)) x a) as cx.
  unfold avgDa, avgDx, avg.
  rewrite <- (pm_shift j _ cx), <- (pm_add j _ _ ct cx).
  rewrite <- (pm_sub j _ _ (pm_plus_c _ _ ct cx) (pm_mult_c _ _ pm_id_c cx)).
  apply pm_ext. intro t. ring.
Qed.

Theorem avg_has_t j f (hx:GX f) (ht:GT f) :
    HasT (avg j f) (avgDa j (Dx f) (Dt f)).
Proof.
  intros x a. rewrite <- (trace_dt_mean _ _ _ _ hx ht).
  eapply (pm_deriv_uniform j (fun b=>traceF f x b)
    (fun b t=>traceF (Dt f) x b t + traceF (Dx f) x b t*(1-t)) a).
  - intro b. exact (trace_cont _ (proj1 hx) x b).
  - exact (pm_plus_c _ _ (trace_cont _ (proj2 ht) x a)
      (pm_mult_c _ _ (trace_cont _ (proj2 (proj2 hx)) x a)
            (pm_minus_c _ _ (pm_const_c 1) pm_id_c))).
  - exact (trace_deriv_a _ hx ht x).
  - intros e he.
    destruct (tube_field _ (proj2 ht) _ (mix_cont x a) a (e/2) ltac:(lra))
      as [r [rp A]].
    destruct (tube_field _ (proj2 (proj2 hx)) _ (mix_cont x a) a (e/2) ltac:(lra))
      as [s [sp B]].
    exists (Rmin r s). split; [now apply Rmin_pos|].
    intros b hb t h. pose proof (Rmin_l r s). pose proof (Rmin_r r s).
    assert (hz : Rabs(x-x)<Rmin r s) by (rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; now apply Rmin_pos).
    pose proof (mix_near x a x b t _ h hz hb).
    specialize (A t h (mix x b t) b ltac:(lra) ltac:(lra)).
    specialize (B t h (mix x b t) b ltac:(lra) ltac:(lra)).
    change (Rabs(traceF (Dt f) x b t-traceF (Dt f) x a t)<e/2) in A.
    change (Rabs(traceF (Dx f) x b t-traceF (Dx f) x a t)<e/2) in B.
    replace (traceF (Dt f) x b t + traceF (Dx f) x b t*(1-t) -
      (traceF (Dt f) x a t + traceF (Dx f) x a t*(1-t))) with
      ((traceF (Dt f) x b t - traceF (Dt f) x a t) +
       (1-t)*(traceF (Dx f) x b t-traceF (Dx f) x a t)) by ring.
    eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult, (Rabs_right (1-t)) by lra.
    nra.
Qed.

Theorem avg_dt j f (hx:GX f) (ht:GT f) x a :
    Dt (avg j f) x a = avgDa j (Dx f) (Dt f) x a.
Proof. exact (diff_eq _ _ _ (avg_has_t _ _ hx ht x a)). Qed.

Lemma avg_Dt_eq j f (hx:GX f) (ht:GT f) :
    Dt (avg j f) = avgDa j (Dx f) (Dt f).
Proof.
  apply functional_extensionality. intro x.
  apply functional_extensionality. intro a. now apply avg_dt.
Qed.

Theorem avg_time j f (hx:GX f) (ht:GT f) : GT (avg j f).
Proof.
  unfold GT. rewrite avg_Dt_eq by assumption. split; [now apply avg_has_t|].
  unfold avgDa, avgDx. apply jc_sub.
  - apply jc_add; apply avg_joint; [exact (proj2 ht)|exact (proj2 (proj2 hx))].
  - apply jc_scale, avg_joint. exact (proj2 (proj2 hx)).
Qed.
