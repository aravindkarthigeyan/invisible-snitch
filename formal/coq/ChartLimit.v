(** The two instantaneous endpoint bearings from the signed landing
    chart. Only the scale A and the ratio B/A are needed in the limit.
    This avoids differentiating a quotient at a zero of A. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model Waiting ChartMotion ChartInverse GlobalInverse
  Curved SignedChart Offset CutLimits.
Local Open Scope R_scope.

Definition unit_range p b :=
  length (cx p 1 (Finv p b)) (cy p 1 (Finv p b)).

Lemma unit_range_pos p (hp:(2<=p)%nat) b : 0<unit_range p b.
Proof.
  unfold unit_range. apply radial_positive. intro eq.
  apply (f_equal (@snd R R)) in eq.
  change (1 * (Finv p b)^(p-1)=0) in eq.
  pose proof (pow_lt (Finv p b) (p-1) (Finv_pos p hp b)). lra.
Qed.

Lemma unit_range_cont p (hp:(2<=p)%nat) b : continuity_pt (unit_range p) b.
Proof.
  pose proof (Finv_pos p hp b) as kp. pose proof (Finv_cont p hp b) as kc.
  pose proof (continuity_pt_comp _ _ _ kc
     (cont_d _ _ _ (cx_derivative p 1 _ kp))) as xc.
  pose proof (continuity_pt_comp _ _ _ kc
     (cont_d _ _ _ (cy_derivative p 1 _))) as yc.
  refine (continuity_pt_comp _ sqrt _ (continuity_pt_plus _ _ _
    (continuity_pt_mult _ _ _ xc xc) (continuity_pt_mult _ _ _ yc yc)) _).
  apply continuity_pt_sqrt. unfold plus_fct, mult_fct. nra.
Qed.

Lemma unit_ratio_cv p (hp:(2<=p)%nat) (r:nat->R) (cr:Un_cv r 0) :
    Un_cv (fun n=>r n/unit_range p (r n)) 0.
Proof.
  pose proof (unit_range_pos p hp 0) as h.
  pose proof (continuity_pt_div id _ 0 (cont_d _ _ _ (derivable_pt_lim_id _))
    (unit_range_cont p hp 0) ltac:(lra)) as cc.
  pose proof (continuity_seq _ r _ cc cr) as cv.
  unfold div_fct,id in cv. rewrite Rdiv_0_l in cv. exact cv.
Qed.

Lemma signed_range p (hp:(2<=p)%nat) s (hs:s*s=1) A (ha:0<A) b :
    length (cx p A (Finv p b)) (s*cy p A (Finv p b)) = A*unit_range p b.
Proof.
  assert (signed:forall x y, length x (s*y)=length x y).
  { intros x y. unfold length,length2.
    rewrite <- (Rmult_1_l (y*y)) at 1.
    replace (s*y*(s*y)) with (s*s*(y*y)) by ring.
    now rewrite hs. }
  unfold unit_range. rewrite signed, !chart_length by (try assumption; try apply Rlt_0_1;
     now apply Finv_pos). unfold Rdiv. ring.
Qed.

Lemma signed_ratio p (hp:(2<=p)%nat) s (hs:s*s=1) A (ha:0<A) b :
    let x:=cx p A (Finv p b) in let y:=s*cy p A (Finv p b) in
    (x+normalized p*length x y)/length x y=b/unit_range p b.
Proof.
  cbv zeta.
  pose proof (chart_B p hp 1 (Finv p b) Rlt_0_1 (Finv_pos p hp b)) as e.
  unfold straightB in e. fold (unit_range p b) in e. rewrite (Finv_right p hp), Rmult_1_l in e.
  rewrite (signed_range p hp _ hs _ ha).
  replace (cx p A (Finv p b)) with (A*cx p 1 (Finv p b)) by (unfold cx,Rdiv;ring).
  replace (A*cx p 1 (Finv p b)+normalized p*(A*unit_range p b)) with
    (A*(cx p 1 (Finv p b)+normalized p*unit_range p b)) by ring.
  rewrite e. pose proof (unit_range_pos p hp b). field. lra.
Qed.

Theorem chart_cut_limit p (hp:(2<=p)%nat) (s:R) (hs:s*s=1)
    (A B:nat->R) (ha:forall n, 0<A n) (ca:Un_cv A 0)
    (cr:Un_cv (fun n=> B n / A n) 0) :
    let P := fun n=>radial 1 (chart_offset p s (A n) (B n)) in
    Un_cv (fun n=>fst (P n)) (fst (cut_end (normalized p) s)) /\
    Un_cv (fun n=>snd (P n)) (snd (cut_end (normalized p) s)).
Proof.
  cbv zeta. unfold chart_offset. set (r:=fun n=>B n/A n) in *.
  set (k:=fun n=>Finv p (r n)).
  pose proof (continuity_seq _ _ _ (Finv_cont p hp 0) cr) as ck.
  fold k in ck. pose proof (Finv_pos p hp 0) as kp.
  apply (cut_limit _ _ (fun n=>cx p (A n) (k n)) (fun n=>s*cy p (A n) (k n))
    (normalized_range p hp) hs).
  - pose proof (continuity_seq _ _ _ (cont_d _ _ _ (cx_derivative p 1 _ kp)) ck) as cx1.
    pose proof (CV_mult _ _ _ _ ca cx1) as cv. rewrite Rmult_0_l in cv.
    refine (Un_cv_ext _ _ _ _ cv). intro n. unfold cx,Rdiv. ring.
  - pose proof (continuity_seq _ _ _ (cont_d _ _ _ (cy_derivative p 1 _)) ck) as cy1.
    pose proof (CV_mult _ _ _ _ (cut_cv_const s) (CV_mult _ _ _ _ ca cy1)) as cv.
    rewrite Rmult_0_l,Rmult_0_r in cv.
    refine (Un_cv_ext _ _ _ _ cv). intro n. unfold cy. ring.
  - intro n. unfold k. rewrite (signed_range p hp _ hs _ (ha n)).
    exact (Rmult_lt_0_compat _ _ (ha n) (unit_range_pos p hp _)).
  - refine (Un_cv_ext _ _ _ _ (unit_ratio_cv p hp r cr)).
    intro n. symmetry. exact (signed_ratio p hp s hs _ (ha n) (r n)).
  - intro n. rewrite <- Rmult_assoc, hs, Rmult_1_l.
    left. exact (Rmult_lt_0_compat _ _ (ha n)
      (pow_lt _ (p-1) (Finv_pos p hp (r n)))).
Qed.
