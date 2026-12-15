(** Existence of each scalar label in curves.tex, lines 630--640.
    Picard iteration converges for arbitrary finite spatial Lipschitz
    constant K. We compare differences with exp((2*K+1)*a)/2^n.
    The primitive supplied by the real-analysis library extends outside
    [0,3/2] with its endpoint slopes. This makes even the derivatives at
    the endpoints two-sided. *)

From Coq Require Import Reals Psatz.
From Snitch Require Import Iteration.
Open Scope R_scope.

Definition TimePath := {f:R->R | forall a, 0 <= a <= 3/2 -> continuity_pt f a}.
Definition atTime (f:TimePath) := proj1_sig f.
Definition span_end : 0 <= 3/2.
Proof. lra. Qed.

Lemma flow_comparison (f g df dg:R->R)
    (hf:forall a, 0<=a<=3/2 -> derivable_pt_lim f a (df a))
    (hg:forall a, 0<=a<=3/2 -> derivable_pt_lim g a (dg a))
    (init:f 0 <= g 0)
    (order:forall a, 0<=a<=3/2 -> df a <= dg a) :
    forall a, 0 <= a <= 3/2 -> f a <= g a.
Proof.
  intros a ha. destruct (Req_dec a 0) as [e|ne]; [now subst|].
  destruct (MVT_cor2 (fun t => g t - f t) (fun t => dg t - df t)
             0 a ltac:(lra)) as [c [val hc]].
  - intros b hb. apply (derivable_pt_lim_minus g f); [apply hg|apply hf]; lra.
  - specialize (order c ltac:(lra)). nra.
Qed.

Lemma flow_envelope (f g df dg B dB:R->R)
    (hf:forall a, 0<=a<=3/2 -> derivable_pt_lim f a (df a))
    (hg:forall a, 0<=a<=3/2 -> derivable_pt_lim g a (dg a))
    (hb:forall a, 0<=a<=3/2 -> derivable_pt_lim B a (dB a))
    (init:f 0 = g 0) (Bp: 0 <= B 0)
    (order:forall a, 0<=a<=3/2 -> Rabs (df a - dg a) <= dB a) :
    forall a, 0 <= a <= 3/2 -> Rabs (f a - g a) <= B a.
Proof.
  assert (pos : forall a, 0 <= a <= 3/2 -> f a - g a <= B a).
  { apply (flow_comparison (fun a => f a - g a) B (fun a => df a - dg a) dB).
    - intros a ha. apply (derivable_pt_lim_minus f g); auto.
    - exact hb.
    - lra.
    - intros a ha. eapply Rle_trans; [apply Rle_abs|auto]. }
  assert (neg : forall a, 0 <= a <= 3/2 -> g a - f a <= B a).
  { apply (flow_comparison (fun a => g a - f a) B (fun a => dg a - df a) dB).
    - intros a ha. apply (derivable_pt_lim_minus g f); auto.
    - exact hb.
    - lra.
    - intros a ha. eapply Rle_trans; [apply Rle_abs|].
      rewrite Rabs_minus_sym. auto. }
  intros a ha. specialize (pos a ha). specialize (neg a ha). apply Rabs_le. lra.
Qed.

Lemma envelope_derivative (b c a:R) :
  derivable_pt_lim (fun t => b*exp(c*t)) a (b*(exp(c*a)*c)).
Proof.
  apply (derivable_pt_lim_scal (fun t=>exp(c*t))).
  apply (derivable_pt_lim_comp (fun t=>c*t) exp).
  - pose proof (derivable_pt_lim_scal id c a 1 (derivable_pt_lim_id a)) as h.
    rewrite Rmult_1_r in h. exact h.
  - apply derivable_pt_lim_exp.
Qed.

Section Flow.
Variable u:R -> R -> R.
Variable K:R.
Hypothesis hK:0 <= K.
Hypothesis hc:forall f:R->R, forall a:R, continuity_pt f a ->
             continuity_pt (fun b=>u (f b) b) a.
Hypothesis hl:forall x y a:R, 0<=a<=3/2 ->
             Rabs (u x a-u y a) <= K*Rabs (x-y).
Hypothesis hb:forall x a:R, 0<=a<=3/2 -> Rabs (u x a) <= 1/4.
Variable x0:R.

Definition velocity (f:TimePath) : R->R := fun b=>u (atTime f b) b.
Lemma velocity_cont (f:TimePath) :
    forall a, 0<=a<=3/2 -> continuity_pt (velocity f) a.
Proof.
  intros a ha. apply hc. apply (proj2_sig f). exact ha.
Qed.

Definition next (f:TimePath) :=
    fun a => x0 + primitive span_end (FTC_P1 span_end (velocity_cont f)) a.

Lemma next_deriv f a (ha:0<=a<=3/2) :
    derivable_pt_lim (next f) a (velocity f a).
Proof.
  unfold next. replace (velocity f a) with (0+velocity f a) by ring.
  apply (derivable_pt_lim_plus (fct_cte x0)
         (primitive span_end (FTC_P1 span_end (velocity_cont f)))).
  - apply derivable_pt_lim_const.
  - exact (RiemannInt_P28 span_end (velocity_cont f) ha).
Qed.

Lemma next_cont f : forall a, 0<=a<=3/2 -> continuity_pt (next f) a.
Proof.
  intros a ha. apply derivable_continuous_pt.
  exists (velocity f a). exact (next_deriv f a ha).
Qed.

Definition advance (f:TimePath) : TimePath := exist _ (next f) (next_cont f).
Lemma advance_zero f : atTime (advance f) 0 = x0.
Proof.
  change (next f 0=x0). unfold next, primitive.
  destruct (Rle_dec 0 0); [|lra].
  destruct (Rle_dec 0 (3/2)); [|lra].
  rewrite RiemannInt_P9. ring.
Qed.

Lemma advance_diff f :
    forall a, 0<=a<=3/2 -> derivable_pt_lim (atTime (advance f)) a (velocity f a).
Proof. exact (next_deriv f). Qed.

Lemma const_cont : forall a, 0<=a<=3/2 -> continuity_pt (fun _=>x0) a.
Proof.
  intros. apply derivable_continuous_pt. exists 0. apply derivable_pt_lim_const.
Qed.

Fixpoint orbit n : TimePath :=
  match n with
  | O => exist _ (fun _=>x0) const_cont
  | S m => advance (orbit m)
  end.
Definition step_fn n := atTime (orbit n).

Lemma step_initial n : step_fn n 0 = x0.
Proof. destruct n; [reflexivity|apply advance_zero]. Qed.

Lemma step_diff n : forall a, 0<=a<=3/2 ->
    derivable_pt_lim (step_fn (S n)) a (velocity (orbit n) a).
Proof. apply advance_diff. Qed.

Definition weight := 2*K+1.
Lemma weight_pos : 1 <= weight.
Proof. unfold weight; lra. Qed.

Lemma exp_lower a (ha:0<=a<=3/2) : 1 <= exp(weight*a).
Proof.
  pose proof weight_pos.
  rewrite <- exp_0 at 1. destruct (Req_dec (weight*a) 0) as [e|ne].
  - rewrite e. lra.
  - left. apply exp_increasing. nra.
Qed.

Lemma orbit_envelope n : forall a, 0<=a<=3/2 ->
     Rabs (step_fn (S n) a - step_fn n a) <= (1/2)^n*exp (weight*a).
Proof.
  induction n as [|n ih].
  - apply (flow_envelope (step_fn 1) (step_fn 0) (velocity (orbit 0))
            (fun _=>0) (fun a => (1/2)^0*exp (weight*a))
            (fun a => (1/2)^0*(exp (weight*a)*weight))).
    + apply step_diff.
    + intros. apply derivable_pt_lim_const.
    + intros. apply envelope_derivative.
    + rewrite !step_initial. reflexivity.
    + simpl pow. pose proof (exp_pos (weight*0)). lra.
    + intros a ha. rewrite Rminus_0_r. simpl pow.
      eapply Rle_trans; [unfold velocity; apply hb; assumption|].
      pose proof (exp_lower a ha). pose proof weight_pos. nra.
  - apply (flow_envelope (step_fn (S (S n))) (step_fn (S n))
            (velocity (orbit (S n))) (velocity (orbit n))
            (fun a => (1/2)^(S n)*exp (weight*a))
            (fun a => (1/2)^(S n)*(exp (weight*a)*weight))).
    + apply step_diff.
    + apply step_diff.
    + intros. apply envelope_derivative.
    + rewrite !step_initial. reflexivity.
    + apply Rmult_le_pos; [apply pow_le; lra|left; apply exp_pos].
    + intros a ha. unfold velocity.
      eapply Rle_trans; [apply hl; exact ha|].
      eapply Rle_trans; [apply Rmult_le_compat_l; [exact hK|apply ih, ha]|].
      assert (pos : 0 <= (1/2)^n * exp(weight*a))
        by (apply Rmult_le_pos; [apply pow_le; lra|left; apply exp_pos]).
      simpl pow. unfold weight in *. nra.
Qed.



Lemma orbit_decreases : forall n, near (fun _ => step_fn (S n)) (fun _ => step_fn n)
    (exp (weight*(3/2)) * (1/2)^n).
Proof.
  intros n z a [_ ha].
  eapply Rle_trans; [exact (orbit_envelope n a ha)|].
  rewrite Rmult_comm. apply Rmult_le_compat_r; [apply pow_le; lra|].
  destruct (Req_dec a (3/2)) as [e|ne]; [now subst; right|].
  left. apply exp_increasing. pose proof weight_pos. nra.
Qed.

Lemma orbit_joint n : joint (fun _ => step_fn n).
Proof.
  intros z a [_ ha] e ep.
  destruct (proj2_sig (orbit n) a ha e ep) as [r [rp close]].
  exists r. split; [exact rp|]. intros y b _ _ small.
  destruct (Req_dec a b) as [same|other].
  - subst. replace (step_fn n b-step_fn n b) with 0 by ring.
    rewrite Rabs_R0. exact ep.
  - apply close. split; [split; [exact I|exact other]|exact small].
Qed.

Definition clip (a:R) := Rmax 0 (Rmin a (3/2)).
Lemma clip_in b : 0 <= clip b <= 3/2.
Proof.
  unfold clip. split; [apply Rmax_l|].
  apply Rmax_lub; [lra|apply Rmin_r].
Qed.
Lemma clip_eq b (hb_local:0<=b<=3/2) : clip b = b.
Proof.
  unfold clip,Rmax,Rmin. destruct (Rle_dec b (3/2)); [|lra].
  destruct (Rle_dec 0 b); lra.
Qed.
Lemma clip_close a b (ha:0<=a<=3/2) : Rabs (clip b-a) <= Rabs (b-a).
Proof.
  unfold clip,Rmax,Rmin.
  destruct (Rle_dec b (3/2)); destruct (Rle_dec 0 _); try lra.
  - rewrite !Rabs_left1; lra.
  - rewrite !Rabs_pos_eq; lra.
Qed.

Lemma clipped_path (f:Field) (j:joint f) :
    forall a, 0<=a<=3/2 -> continuity_pt (fun t=> f 0 (clip t)) a.
Proof.
  intros a ha e ep.
  destruct (j 0 a ltac:(unfold box; lra) e ep) as [r [rp close]].
  exists r. split; [exact rp|].
  intros b [_ hbr]. change (Rabs (b-a) < r) in hbr.
  change (Rabs (f 0 (clip b)-f 0 (clip a)) < e).
  rewrite (clip_eq a ha).
  apply close.
  - unfold box. split; [lra|apply clip_in].
  - rewrite Rminus_0_r,Rabs_R0. exact rp.
  - apply Rle_lt_trans with (Rabs (b-a)); [apply clip_close; exact ha|exact hbr].
Qed.

Lemma orbit_limit :
   exists f:TimePath, forall e:R, 0 < e -> exists N:nat,
       forall n, (N <= n)%nat -> forall a, 0 <= a <= 3/2 ->
       Rabs (step_fn n a - atTime f a) <= e.
Proof.
  destruct (uniform_geometric_limit (fun n _ => step_fn n)
    (exp(weight*(3/2))) (1/2) (exp_pos _) ltac:(lra)
    orbit_decreases) as [f [cv _]].
  pose proof (uniform_joint _ _ cv orbit_joint) as j.
  exists (exist _ (fun t=>f 0 (clip t)) (clipped_path f j)).
  intros e ep. destruct (cv e ep) as [N H]. exists N.
  intros n hn a ha.
  change (Rabs (step_fn n a - f 0 (clip a)) <= e).
  rewrite (clip_eq a ha). exact (H n hn 0 a ltac:(unfold box; lra)).
Qed.

Lemma advance_stable (f g:TimePath) e (ep:0<e)
    (dist:forall a, 0<=a<=3/2 -> Rabs (atTime f a-atTime g a) <= e) :
    forall a, 0<=a<=3/2 ->
      Rabs (atTime (advance f) a-atTime (advance g) a) <= (K*e)*a.
Proof.
  apply (flow_envelope _ _ (velocity f) (velocity g)
          (fun t=>(K*e)*t) (fun _=>K*e)).
  - apply advance_diff.
  - apply advance_diff.
  - intros a ha.
    pose proof (derivable_pt_lim_scal id (K*e) a 1 (derivable_pt_lim_id a)) as dh.
    rewrite Rmult_1_r in dh. exact dh.
  - rewrite !advance_zero. reflexivity.
  - lra.
  - intros a ha. unfold velocity. eapply Rle_trans; [apply hl,ha|].
    apply Rmult_le_compat_l; [exact hK|apply dist,ha].
Qed.

Lemma fixed_point :
    exists f:TimePath, forall a, 0<=a<=3/2 ->
      atTime (advance f) a = atTime f a.
Proof.
  destruct orbit_limit as [f cv]. exists f. intros a ha.
  destruct (Req_dec (atTime (advance f) a) (atTime f a)) as [e|ne]; [exact e|].
  set (d := Rabs (atTime (advance f) a-atTime f a)).
  assert (dp:0<d) by (unfold d; apply Rabs_pos_lt; lra).
  set (eps:= d/(K*a+2)).
  assert (ep:0<eps) by (unfold eps; apply Rdiv_lt_0_compat; nra).
  destruct (cv eps ep) as [N H].
  pose proof (advance_stable (orbit N) f eps ep (H N (Nat.le_refl N)) a ha) as est.
  change (Rabs (step_fn (S N) a-atTime (advance f) a) <= K*eps*a) in est.
  rewrite Rabs_minus_sym in est.
  specialize (H (S N) ltac:(lia) a ha).
  pose proof (tri (atTime (advance f) a) (step_fn (S N) a) (atTime f a)) as tr.
  fold d in tr.
  assert (de : d = (K*a+2)*eps) by (unfold eps; field; nra).
  nra.
Qed.

Theorem flow_exists :
    exists z:R -> R, z 0 = x0 /\
      forall a:R, 0<=a<=3/2 -> derivable_pt_lim z a (u (z a) a).
Proof.
  destruct fixed_point as [f fixed].
  exists (atTime (advance f)). split; [apply advance_zero|].
  intros a ha. rewrite (fixed a ha). apply advance_diff,ha.
Qed.

End Flow.
