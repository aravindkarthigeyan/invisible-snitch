(** Punctured limits in the landing chart. Raising to an integer
    power avoids assumptions about the value of real powers at zero. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import SignedChart Model.
Local Open Scope R_scope.

Lemma scale_cv_pow (f:nat->R) l p (hf:Un_cv f l) :
    Un_cv (fun n=> (f n)^p) (l^p).
Proof.
  exact (continuity_seq (fun z=>z^p) f l
     (cont_d _ _ _ (derivable_pt_lim_pow l p)) hf).
Qed.

Lemma scale_cv_root_zero (f:nat->R) p (hf:forall n, 0<f n)
    (h:Un_cv (fun n=>(f n)^p) 0) : Un_cv f 0.
Proof.
  intros e he. destruct (h _ (pow_lt e p he)) as [N hn].
  exists N. intros n nN. specialize (hn n nN).
  unfold R_dist in *. rewrite Rminus_0_r in hn |- *.
  rewrite Rabs_right in hn by (pose proof (pow_lt _ p (hf n)); lra).
  rewrite Rabs_right by (pose proof (hf n); lra).
  destruct (Rlt_dec (f n) e) as [y|no]; [assumption|].
  pose proof (pow_incr e (f n) p ltac:(lra)). lra.
Qed.

Lemma scale_cv_length d (hd:0<d) (x y:nat->R) (hx:Un_cv x d) (hy:Un_cv y 0) :
    Un_cv (fun n=>length (x n) (y n)) d.
Proof.
  pose proof (CV_plus _ _ _ _ (CV_mult _ _ _ _ hx hx) (CV_mult _ _ _ _ hy hy)) as q.
  replace (d*d+0*0) with (Rsqr d) in q by (unfold Rsqr; ring).
  pose proof (continuity_seq sqrt _ _ (continuity_pt_sqrt _ (Rle_0_sqr d)) q) as r.
  rewrite sqrt_Rsqr in r by lra. exact r.
Qed.

Lemma scale_ratio p (hp:(2<=p)%nat) x y (hy:y<>0) :
   scaleY p x y ^(p-1) * / (length x y+x)^(p-1) = Rabs y/scaleY p x y.
Proof.
  pose proof (scaleY_pos p x y) as hs.
  pose proof (proj1 (off_axis_length x y hy)) as hr.
  pose proof (pow_lt _ (p-1) hr) as hrp.
  pose proof (scaleY_power p hp x y hy) as e.
  replace (scaleY p x y^p) with (scaleY p x y*scaleY p x y^(p-1)) in e by
    (replace p with (S (p-1)) at 5 by lia; reflexivity).
  field_simplify_eq; nra.
Qed.

Theorem scale_limits p (hp:(2<=p)%nat) d (hd:0<d) (x y:nat->R)
    (hx:Un_cv x d) (hy:Un_cv y 0) (ny:forall n, y n<>0) :
  Un_cv (fun n=>scaleY p (x n) (y n)) 0 /\
  Un_cv (fun n=>Rabs(y n)/scaleY p (x n) (y n)) 0.
Proof.
  pose proof (CV_plus _ _ _ _ (scale_cv_length d hd x y hx hy) hx) as hr.
  pose proof (scale_cv_pow _ _ (p-1) hr) as hrp.
  assert (hs:Un_cv (fun n=>scaleY p (x n) (y n)) 0).
  { apply (scale_cv_root_zero _ p (fun n=>scaleY_pos _ _ _)).
    pose proof (CV_mult _ _ _ _ (cv_cvabs _ _ hy) hrp) as cv.
    rewrite Rabs_R0,Rmult_0_l in cv.
    refine (Un_cv_ext _ _ _ _ cv).
    intro n. symmetry. exact (scaleY_power p hp _ _ (ny n)). }
  split; [exact hs|].
  assert (hi:continuity_pt (fun z=>/z) ((d+d)^(p-1))).
  { apply (continuity_pt_inv id).
    - apply derivable_continuous_pt, derivable_pt_id.
    - unfold id. pose proof (pow_lt (d+d) (p-1) ltac:(lra)). lra. }
  pose proof (CV_mult _ _ _ _ (scale_cv_pow _ _ (p-1) hs)
     (continuity_seq _ _ _ hi hrp)) as cv.
  rewrite (pow_i (p-1) ltac:(lia)), Rmult_0_l in cv.
  refine (Un_cv_ext _ _ _ _ cv).
  intro n. exact (scale_ratio p hp _ _ (ny n)).
Qed.
