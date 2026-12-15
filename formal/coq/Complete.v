(** Uniform completeness of the time-clamped C^{1,1} ball.
    A value error of order 4^{-n} forces a gradient error of order 2^{-n}. *)
From Coq Require Import Reals Ranalysis5 Psatz Field FunctionalExtensionality.
From Snitch Require Export AnalysisBase Joint Flow.
Local Open Scope R_scope.

Definition clipped (f:Field) : Field := fun x a => f x (clip a).

Lemma jc_clip : JC (fun _ a => clip a).
Proof.
  intros x a e he. exists e. split; [exact he|]. intros y b _ hb.
  apply Rabs_def2 in hb. apply Rabs_def1; unfold clip,Rmin,Rmax;
    repeat destruct Rle_dec; lra.
Qed.

Lemma reg_clip f m (hf:Reg m f) : Reg m (clipped f).
Proof.
  destruct hf as [[H [D J]] [B [B' L]]]. split.
  - split; [exact (jc_map f _ _ H jc_x jc_clip)|].
    split; [intros x a; exact (D x (clip a))|].
    exact (jc_map (Dx f) _ _ J jc_x jc_clip).
  - split; [intros x a _; exact (B x _ (clip_in a))|].
    split; [intros x a _; exact (B' x _ (clip_in a))|].
    intros x y a _. exact (L x y _ (clip_in a)).
Qed.

Lemma reg_mono m k f (hf:Reg m f) (hm:m<=k) : Reg k f.
Proof.
  destruct hf as [g [b [d l]]]. split; [exact g|].
  split; [intros x a h; exact (Rle_trans _ _ _ (b x a h) hm)|].
  split; [intros x a h; exact (Rle_trans _ _ _ (d x a h) hm)|].
  intros x y a ha. eapply Rle_trans; [apply l,ha|].
  apply Rmult_le_compat_r; [apply Rabs_pos|exact hm].
Qed.

Lemma slope_interpolation (m u:R) (f g:Field)
    (hm:0<m<=1) (hu:0<u)
    (hf:Reg m f) (hg:Reg m g) (he:Close (2*u^2) f g) :
    Close (6*u) (Dx f) (Dx g).
Proof.
  intros x a ha.
  destruct hf as [[_ [df _]] [_ [_ lf]]]. destruct hg as [[_ [dg _]] [_ [_ lg]]].
  destruct (MVT_cor2 (fun y=>f y a - g y a) (fun y=>Dx f y a - Dx g y a)
      x (x+u) ltac:(lra) (fun y _=>derivable_pt_lim_minus _ _ _ _ _ (df y a) (dg y a)))
    as [y [hh hy]].
  replace (x+u-x) with u in hh by ring.
  assert (b:Rabs (Dx f y a-Dx g y a)<=4*u).
  { apply Rmult_le_reg_r with u; [lra|].
    replace (Rabs (Dx f y a-Dx g y a)*u) with
      (Rabs ((Dx f y a-Dx g y a)*u)) by (rewrite Rabs_mult,Rabs_pos_eq with u by lra; reflexivity).
    rewrite <-hh. unfold Rminus at 1.
    eapply Rle_trans; [apply Rabs_triang|].
    rewrite Rabs_Ropp. pose proof (he (x+u) a ha). pose proof (he x a ha). nra. }
  pose proof (tri (Dx f x a) (Dx f y a) (Dx g x a)).
  pose proof (tri (Dx f y a) (Dx g y a) (Dx g x a)).
  specialize (lg y x a ha). specialize (lf x y a ha).
  rewrite (Rabs_left1 (x-y)) in lf by lra. rewrite (Rabs_pos_eq (y-x)) in lg by lra.
  nra.
Qed.

Definition Unif (s:nat->Field) (h:Field) :=
 forall e:R, 0<e -> exists N:nat, forall n, (N<=n)%nat ->
    forall x a, Rabs(s n x a-h x a)<=e.

Lemma cauchy_clipped (s:nat->Field) K r (hk:0<K) (hr:0<=r<1)
    (hs:forall n, Close (K*r^n) (s (S n)) (s n)) :
    exists h:Field, Unif (fun n=>clipped (s n)) h.
Proof.
  assert (hc:forall x a,Cauchy_crit (fun n=>clipped (s n) x a)).
  { intros x a. apply (cauchy_steps _ K r hk hr).
    intros n. apply hs. apply clip_in. }
  exists (fun x a=>proj1_sig (R_complete _ (hc x a))).
  intros e he. destruct (tail_small K r e hk hr he) as [N H].
  exists N. intros n hn x a.
  pose proof (limit_tail (fun k=>clipped (s k) x a) K r _ hk hr
    (fun k =>hs k x (clip a) (clip_in a))
    (proj2_sig (R_complete _ (hc x a))) n) as L.
  apply Rmult_le_reg_l with (1-r); [lra|].
  eapply Rle_trans; [exact L|]. left. now apply H.
Qed.

Lemma unif_joint s h (cv:Unif s h) (hj:forall n, JC (s n)) : JC h.
Proof.
  intros x a e ep. destruct (cv (e/3) ltac:(lra)) as [N H].
  specialize (H N (Nat.le_refl N)).
  destruct (hj N x a (e/3) ltac:(lra)) as [r [hr L]].
  exists r. split; [exact hr|]. intros y b hy hb. specialize (L y b hy hb).
  pose proof (H x a). pose proof (H y b).
  pose proof (tri (h y b) (s N y b) (h x a)) as lr.
  pose proof (tri (s N y b) (s N x a) (h x a)).
  rewrite (Rabs_minus_sym (h y b) (s N y b)) in lr. lra.
Qed.

Lemma unif_sup s h m (cv:Unif s h) (hb:forall n,Sup m (s n)) : Sup m h.
Proof.
  intros x a ha. apply Rnot_lt_le; intros bad.
  destruct (cv ((Rabs (h x a)-m)/2) ltac:(lra)) as [N H].
  specialize (H N (Nat.le_refl N) x a). specialize (hb N x a ha).
  rewrite Rabs_minus_sym in H.
  pose proof (Rabs_triang (h x a-s N x a) (s N x a)) as tr.
  replace (h x a-s N x a+s N x a) with (h x a) in tr by ring. lra.
Qed.

Lemma unif_lip s h m (cv:Unif s h) (hb:forall n,Lip m (s n)) : Lip m h.
Proof.
  intros x y a ha. apply Rnot_lt_le; intros bad.
  destruct (cv ((Rabs (h x a-h y a)-m*Rabs(x-y))/3) ltac:(lra)) as [N H].
  specialize (H N (Nat.le_refl N)). specialize (hb N x y a ha).
  pose proof (H x a). pose proof (H y a).
  pose proof (tri (h x a) (s N x a) (h y a)) as tr.
  pose proof (tri (s N x a) (s N y a) (h y a)).
  rewrite (Rabs_minus_sym (h x a) (s N x a)) in tr. lra.
Qed.

Lemma unif_spatial s f d (cv:Unif s f) (cd:Unif (fun n=>Dx (s n)) d)
    (hd:JC d) (hs:forall n, GX (s n)) : HasX f d.
Proof.
  intros x a.
  set (r:=mkposreal 1 Rlt_0_1).
  assert (bx:Boule x r x) by (unfold Boule,r; simpl; rewrite Rminus_diag,Rabs_R0; lra).
  assert (restrict:forall S F, Unif S F ->
     CVU (fun n y=>S n y a) (fun y=>F y a) x r).
  { intros seq lim hh eps ep. destruct (hh (eps/2) ltac:(lra)) as [N H].
    exists N. intros n y hn _. rewrite Rabs_minus_sym. specialize (H n hn y a). lra. }
  apply (derivable_pt_lim_CVU (fun n y=>s n y a) (fun n y=>Dx (s n) y a)
    _ (fun y=>d y a) _ x r bx).
  - intros y n _. exact (proj1 (proj2 (hs n)) y a).
  - exact (CVU_cv _ _ _ _ (restrict s f cv)).
  - exact (restrict _ _ cd).
  - intros y _ e ep. destruct (hd y a e ep) as [del [hdp hh]].
    exists del. split; [exact hdp|]. intros z [_ hz]. apply hh; [exact hz|].
    rewrite Rminus_diag,Rabs_R0. assumption.
Qed.

Theorem reg_limit m s (hm:0<m<=1) (hs:forall n,Reg m (s n))
   (hd:forall n,Close (2*(1/4)^n) (s (S n)) (s n)) :
   exists f,Reg m f /\ Unif (fun n=>clipped (s n)) f.
Proof.
  assert (step:forall n,Close (6*(1/2)^n) (Dx (s (S n))) (Dx (s n))).
  { intros n. apply (slope_interpolation _ _ _ _ hm (pow_lt (1/2) n ltac:(lra))
      (hs (S n)) (hs n)).
    replace (((1/2)^n)^2) with ((1/4)^n).
    - apply hd.
    - rewrite <-pow_mult, Nat.mul_comm,pow_mult. f_equal. nra. }
  destruct (cauchy_clipped s 2 (1/4) ltac:(lra) ltac:(lra) hd) as [f cv].
  destruct (cauchy_clipped (fun n=>Dx (s n)) 6 (1/2) ltac:(lra) ltac:(lra) step) as [d cd].
  set (seq:=fun n=>clipped (s n)).
  assert (hr:forall n,Reg m (seq n)) by (intro n; exact (reg_clip _ _ (hs n))).
  assert (hc:JC d).
  { apply (unif_joint _ _ cd). intros n. exact (proj2 (proj2 (proj1 (hr n)))). }
  pose proof (unif_spatial seq f d cv cd hc (fun n=>proj1 (hr n))) as hdf.
  assert (E:Dx f=d).
  { apply functional_extensionality. intro x. apply functional_extensionality. intro a.
    apply diff_eq. exact (hdf x a). }
  subst d. exists f. split; [|exact cv].
  split.
  - split; [apply (unif_joint _ _ cv); intros n; exact (proj1 (proj1 (hr n)))|auto].
  - split; [apply (unif_sup _ _ _ cv); intros n; exact (proj1 (proj2 (hr n)))|].
    split; [apply (unif_sup _ _ _ cd)|apply (unif_lip _ _ _ cd)]; intros n.
    + exact (proj1 (proj2 (proj2 (hr n)))).
    + exact (proj2 (proj2 (proj2 (hr n)))).
Qed.
