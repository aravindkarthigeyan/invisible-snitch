(* Physical motion and the small-slope estimates for the last sweep.
   Corresponds to curves.tex, lines 488--506 and 630--640.
   All speeds are physical unless differentiated in the clock a.
   p need only be real and greater than one in this part. *)
From Coq Require Import Reals Psatz Field.
Open Scope R_scope.

Lemma norm_graph_lower (x : R) : 1 <= sqrt (1+x*x).
Proof.
  pose proof (sqrt_pos (1+x*x)).
  pose proof (sqrt_def (1+x*x) ltac:(nra)).
  nra.
Qed.

Lemma graph_range (w M : R) (hw : 0 <= w) :
  sqrt (w*w+(w*M)*(w*M)) = w*sqrt (1+M*M).
Proof.
  replace (w*w+(w*M)*(w*M)) with (Rsqr w * (1+M*M)) by (unfold Rsqr; ring).
  rewrite sqrt_mult by (unfold Rsqr; nra).
  now rewrite sqrt_Rsqr.
Qed.

(* d is the diagonal slope q_*.  The two summands in the vertical
   velocity come from the partial time derivative and the moving label.
   Before contact the range w times the graph norm is strictly positive. *)
Theorem sweep_motion (p M q d w : R) (hp : 1 < p) (hw : 0 < w) :
  let L := sqrt (1+d*d)/sqrt (1+M*M) in
  let B := 1-L in
  let u := -(p-1)*B in
  let fa := (p-1)*M + (p-1)*B*(q-M) in
  let clock := p*sqrt (1+d*d) in
  let rho := sqrt (w*w+(w*M)*(w*M)) in
  (u+(p-1))/clock = ((p-1)/p)*w/rho /\
  (fa+q*u)/clock = ((p-1)/p)*(w*M)/rho.
Proof.
  cbv zeta.
  rewrite graph_range by lra.
  pose proof (norm_graph_lower d).
  pose proof (norm_graph_lower M).
  split; field; repeat split; lra.
Qed.

Theorem sweep_speed (p d : R) (hp : 1 < p) :
  (p/(p*sqrt (1+d*d)))^2 + ((p*d)/(p*sqrt (1+d*d)))^2 = 1.
Proof.
  pose proof (norm_graph_lower d).
  pose proof (sqrt_def (1+d*d) ltac:(nra)).
  field_simplify; try (repeat split; lra).
  replace (d^2+1) with (sqrt (1+d*d)^2) by nra. field; lra.
Qed.

Lemma norm_graph_bounds (x m : R) (hx : Rabs x <= m) :
  1 <= sqrt (1+x*x) <= 1+m^2/2.
Proof.
  pose proof (norm_graph_lower x).
  pose proof (sqrt_def (1+x*x) ltac:(nra)).
  pose proof (Rle_abs x).
  pose proof (Rle_abs (-x)) as Hneg. rewrite Rabs_Ropp in Hneg.
  assert (x*x <= m*m) by nra.
  pose proof (Rle_0_sqr (sqrt (1+x*x)-1)). unfold Rsqr in *.
  split; nra.
Qed.

(* The estimate is uniform, including at the diagonal. *)
Lemma graph_ratio_bounds (M d m : R)
    (hM : Rabs M <= m) (hd : Rabs d <= m) :
    Rabs (1-sqrt (1+d*d)/sqrt (1+M*M)) <= m^2/2.
Proof.
  pose proof (norm_graph_bounds M m hM) as [HM HM'].
  pose proof (norm_graph_bounds d m hd) as [Hd Hd'].
  assert (he : (1-sqrt (1+d*d)/sqrt (1+M*M))*sqrt (1+M*M)
               = sqrt (1+M*M)-sqrt (1+d*d)) by (field; lra).
  assert (hb : m^2/2 <= m^2/2 * sqrt (1+M*M)) by nra.
  apply Rabs_le. split; apply (Rmult_le_reg_r (sqrt (1+M*M))); nra.
Qed.

Theorem sweep_slope_sharp (p M d m : R) (hp : 1 < p)
    (hM : Rabs M <= m) (hd : Rabs d <= m) :
    Rabs (-(p-1)*(1-sqrt (1+d*d)/sqrt (1+M*M))) <= (p-1)*m^2/2 /\
    p <= p*sqrt (1+d*d) <= p*(1+m^2/2).
Proof.
  pose proof (graph_ratio_bounds M d m hM hd).
  pose proof (norm_graph_bounds d m hd).
  rewrite Rabs_mult, Rabs_Ropp, (Rabs_right (p-1)) by lra.
  split; nra.
Qed.

Theorem slope_bound (p M d m : R) (hp : 1 < p)
    (hm : 0 <= m <= 1/2) (hsmall : (p-1)*m^2 <= 1/2)
    (hM : Rabs M <= m) (hd : Rabs d <= m) :
    Rabs (-(p-1)*(1-sqrt (1+d*d)/sqrt (1+M*M))) <= 1/4 /\
    p <= p*sqrt (1+d*d) <= 4*p/3.
Proof.
  pose proof (sweep_slope_sharp p M d m hp hM hd) as [Hu [Hl Hr]].
  assert (1+m^2/2 <= 4/3) by nra.
  split; [lra|]. split; [exact Hl|]. nra.
Qed.
