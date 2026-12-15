(** Earlier hits on the same run, curves.tex lines 163-172.
    If the limiting axial label has already been caught, the two sides
    of its punctured neighborhood approach one common auxiliary point.
    No side or transversality hypothesis is needed for this continuity
    statement. The captured trajectory itself is never continued. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model ChartMotion ChartInverse Curved GlobalInverse
  SignedChart ScaleLimits Offset Waiting CutLimits.
Local Open Scope R_scope.

(** The small factor is rho+z = A/k. When B<0 we have k>1, so this
    product tends to zero even though the inverse parameter diverges. *)
Definition near_axis (p:nat) (A B:R) := A / Finv p (B/A).

Lemma near_axis_bound p (hp:(2<=p)%nat) A B (ha:0<A) (hb:B<0) :
   0<near_axis p A B<A.
Proof.
  assert (neg:B/A<0).
  { apply (Rmult_lt_reg_r A); [exact ha|]. replace (B/A*A) with B by (field;lra). lra. }
  assert (pos:0<F p 1).
  { pose proof (lt_1_INR p hp). unfold F. rewrite pow1.
    apply Rdiv_lt_0_compat; lra. }
  pose proof (Finv_decr p hp (B/A) (F p 1) ltac:(lra)) as lt.
  rewrite Finv_left in lt by (try assumption; lra).
  unfold near_axis. split; [apply Rdiv_lt_0_compat; lra|].
  apply (Rmult_lt_reg_r (Finv p (B/A))); [lra|].
  replace (A/Finv p (B/A)*Finv p (B/A)) with A by (field;lra). nra.
Qed.

Lemma near_axis_cv p (hp:(2<=p)%nat) (A B:nat->R) b
    (ha:forall n,0<A n) (ca:Un_cv A 0) (cb:Un_cv B b) (hb:b<0) :
    Un_cv (fun n=>near_axis p (A n) (B n)) 0.
Proof.
  intros e he. destruct (ca e he) as [N cn].
  destruct (cb (-b) ltac:(lra)) as [M cm].
  exists (N+M)%nat. intros n hn.
  specialize (cn n ltac:(lia)). specialize (cm n ltac:(lia)).
  unfold R_dist in *. rewrite Rminus_0_r in cn |- *.
  apply Rabs_def2 in cm. apply Rabs_def2 in cn.
  pose proof (near_axis_bound p hp (A n) (B n) (ha n) ltac:(lra)).
  apply Rabs_def1; lra.
Qed.

Lemma earlier_coordinates p (hp:(2<=p)%nat) s A B (hs:s*s=1) (ha:0<A) :
    let P:=chart_offset p s A B in
    let m:=near_axis p A B in
    fst P=(B-normalized p*m)/(1-normalized p) /\
    snd P*snd P=m*(m-2*fst P).
Proof.
  unfold chart_offset,near_axis. cbv zeta. cbn [fst snd].
  set (k:=Finv p (B/A)). assert (hk:0<k) by (apply Finv_pos,hp).
  set (x:=cx p A k). set (y:=cy p A k). set (r:=length x y).
  assert (sum:r+x=A/k).
  { unfold r,x,y. rewrite chart_length by assumption. unfold cx. field;lra. }
  assert (b:x+normalized p*r=B).
  { rewrite <- (Rmult_1_l B) at 1. replace (1*B) with (A*(B/A)) by (field;lra).
    rewrite <- (Finv_right p hp (B/A)) at 1. exact (chart_B p hp A k ha hk). }
  split.
  - pose proof (normalized_range p hp).
    rewrite <- sum. field_simplify_eq; nra.
  - assert (sq:r*r=x*x+y*y) by (apply sqrt_def; unfold length2; nra).
    replace (s*y*(s*y)) with (s*s*(y*y)) by ring.
    rewrite hs, <- sum. nra.
Qed.

Lemma earlier_square_zero (f:nat->R) (sq:Un_cv (fun n=>f n*f n) 0) : Un_cv f 0.
Proof.
  intros e he. destruct (sq (e*e) ltac:(nra)) as [N h].
  exists N. intros n hn. specialize (h n hn). unfold R_dist in *.
  rewrite Rminus_0_r in h |- *. apply Rabs_def2 in h. apply Rabs_def1; nra.
Qed.

Theorem earlier_chart_limit p (hp:(2<=p)%nat) (s A B:nat->R) b
    (hs:forall n,s n*s n=1) (ha:forall n,0<A n)
    (ca:Un_cv A 0) (cb:Un_cv B b) (hb:b<0) :
   let P:=fun n=>chart_offset p (s n) (A n) (B n) in
   Un_cv (fun n=>fst (P n)) (b/(1-normalized p)) /\ Un_cv (fun n=>snd (P n)) 0.
Proof.
  cbv zeta. set (P:=fun n=>chart_offset p (s n) (A n) (B n)).
  pose proof (near_axis_cv p hp A B b ha ca cb hb) as cv.
  assert (cx:Un_cv (fun n=>fst(P n)) (b/(1-normalized p))).
  { pose proof (CV_mult _ _ _ _ (CV_minus _ _ _ _ cb
       (CV_mult _ _ _ _ (cut_cv_const (normalized p)) cv))
       (cut_cv_const (/ (1-normalized p)))) as h.
    rewrite Rmult_0_r, Rminus_0_r in h.
    refine (Un_cv_ext _ _ _ _ h). intro n. symmetry.
    exact (proj1 (earlier_coordinates p hp _ _ _ (hs n) (ha n))). }
  split; [exact cx|]. apply earlier_square_zero.
  pose proof (CV_mult _ _ _ _ cv
      (CV_minus _ _ _ _ cv (CV_mult _ _ _ _ (cut_cv_const 2) cx))) as h.
  rewrite Rmult_0_l in h. refine (Un_cv_ext _ _ _ _ h).
  intro n. symmetry. exact (proj2 (earlier_coordinates p hp _ _ _ (hs n) (ha n))).
Qed.

Lemma earlier_negative v d T (hv:0<v<1) (ht:d/(1-v)<T) :
  (1+v)*d-(1-v^2)*T<0.
Proof.
  apply Rmult_lt_compat_r with (r:=1-v) in ht; [|lra].
  replace (d/(1-v)*(1-v)) with d in ht by (field;lra).
  apply Rmult_lt_compat_l with (r:=1+v) in ht; [nra|lra].
Qed.

Theorem earlier_limit p (hp:(2<=p)%nat) d (hd:0<d) T (hT:d/(1-normalized p)<T)
    (x y:nat->R) (hx:Un_cv x d) (hy:Un_cv y 0) (ny:forall n,y n<>0) :
  let P:=fun n=>chart_offset p (signY (y n)) (scaleY p (x n) (y n))
    (straightB p (x n) (y n)-(1-(normalized p)^2)*T) in
  Un_cv (fun n=>fst(P n)) (((1+normalized p)*d-(1-(normalized p)^2)*T)/(1-normalized p)) /\
  Un_cv (fun n=>snd(P n)) 0.
Proof.
  refine (earlier_chart_limit p hp (fun n=>signY (y n)) (fun n=>scaleY p (x n) (y n))
    (fun n=>straightB p (x n) (y n)-(1-(normalized p)^2)*T)
    _ (fun n=>signY_sq _) (fun n=>scaleY_pos _ _ _)
    (proj1 (scale_limits p hp d hd x y hx hy ny)) _
    (earlier_negative _ _ _ (normalized_range p hp) hT)).
  replace ((1+normalized p)*d) with (d+normalized p*d) by ring.
  exact (CV_minus _ _ _ _ (CV_plus _ _ _ _ hx (CV_mult _ _ _ _
     (cut_cv_const (normalized p)) (scale_cv_length d hd x y hx hy)))
     (cut_cv_const ((1-(normalized p)^2)*T))).
Qed.

(** Waiting after the run shifts the limiting negative axial position
    a further distance r to the left. In particular both approaching
    sides still have the same endpoint after a unit wait. *)
Lemma wait_negative_axial_limit (P:nat->Point) z r (hz:z<0)
    (hx:Un_cv (fun n=>fst (P n)) z) (hy:Un_cv (fun n=>snd (P n)) 0) :
    Un_cv (fun n=>fst (radial r (P n))) (z-r) /\
    Un_cv (fun n=>snd (radial r (P n))) 0.
Proof.
  assert (hl:Un_cv (fun n=>length (fst (P n)) (snd (P n))) (-z)).
  { pose proof (CV_plus _ _ _ _ (CV_mult _ _ _ _ hx hx) (CV_mult _ _ _ _ hy hy)) as cv.
    replace (z*z+0*0) with (Rsqr (-z)) in cv by (unfold Rsqr;ring).
    pose proof (continuity_seq sqrt _ _ (continuity_pt_sqrt _ (Rle_0_sqr _)) cv) as h.
    rewrite sqrt_Rsqr in h by lra. exact h. }
  assert (c:continuity_pt (fun u=>1+r/u) (-z)).
  { apply (continuity_pt_plus (fct_cte 1) (div_fct (fct_cte r) id)).
    - apply continuity_pt_const. intros a b. reflexivity.
    - apply continuity_pt_div.
      + apply continuity_pt_const. intros a b. reflexivity.
      + apply derivable_continuous_pt, derivable_pt_id.
      + unfold id. lra. }
  pose proof (continuity_seq _ _ _ c hl) as h.
  split.
  - replace (z-r) with ((1+r/(-z))*z) by (field;lra).
    exact (CV_mult _ _ _ _ h hx).
  - pose proof (CV_mult _ _ _ _ h hy) as cv. rewrite Rmult_0_r in cv. exact cv.
Qed.

Corollary earlier_wait_limit p (hp:(2<=p)%nat) d (hd:0<d) T (hT:d/(1-normalized p)<T)
    (x y:nat->R) (hx:Un_cv x d) (hy:Un_cv y 0) (ny:forall n,y n<>0) r :
  let P:=fun n=>chart_offset p (signY (y n)) (scaleY p (x n) (y n))
    (straightB p (x n) (y n)-(1-(normalized p)^2)*T) in
  Un_cv (fun n=>fst (radial r (P n)))
    (((1+normalized p)*d-(1-(normalized p)^2)*T)/(1-normalized p)-r) /\
  Un_cv (fun n=>snd (radial r (P n))) 0.
Proof.
  destruct (earlier_limit p hp d hd T hT x y hx hy ny) as [cx cy].
  refine (wait_negative_axial_limit _ _ _ _ cx cy).
  pose proof (normalized_range p hp) as hv.
  pose proof (earlier_negative _ _ _ hv hT).
  apply (Rmult_lt_reg_r (1-normalized p)); [lra|].
  field_simplify; lra.
Qed.
