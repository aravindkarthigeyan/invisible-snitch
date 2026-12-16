(** A concrete consequence of exact capture. A single trajectory
    works simultaneously on all points of all the given circles.
    Radius lists may contain repetitions and need not be sorted. *)
From Coq Require Import Reals Psatz Field List Classical_Prop.
From Snitch Require Export Capture.
From Snitch Require Import Oscillation.
Local Open Scope R_scope.

Definition circle (d:R) : Family := fun z=>sqdist z origin=d^2.
Definition concentric (radii:list R) : Family :=
  fun z=>exists d,In d radii /\ circle d z.

Definition circle_angle t := 4*PI*(t-1/2).
Definition circle_path d : Path :=
  fun t=>(d*cos (circle_angle t),d*sin (circle_angle t)).

Lemma circle_angle_der t : derivable_pt_lim circle_angle t (4*PI).
Proof.
  pose proof (derivable_pt_lim_scal _ (4*PI) t _
    (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_id t)
      (derivable_pt_lim_const (1/2) t))) as d.
  now rewrite Rminus_0_r,Rmult_1_r in d.
Qed.

Lemma circle_regular d (hd:0<d) : RegularParam (1/4) (3/4) (circle_path d).
Proof.
  split.
  - intro n.
    assert (smooth:Corder n circle_angle).
    { unfold circle_angle. apply corder_mult;[apply corder_const|].
      apply corder_minus;[apply rational_smooth,rat_id|apply corder_const]. }
    destruct (corder_sincos n _ smooth) as [sn cs].
    exact (conj (corder_mult _ _ _ (corder_const n d) cs)
                (corder_mult _ _ _ (corder_const n d) sn)).
  - intros t _. set (u:=circle_angle t).
    exists (d*(-sin u*(4*PI))),(d*(cos u*(4*PI))). split.
    + split.
      * exact (derivable_pt_lim_scal _ d _ _ (derivable_pt_lim_comp _ _ _ _ _
          (circle_angle_der t) (derivable_pt_lim_cos u))).
      * exact (derivable_pt_lim_scal _ d _ _ (derivable_pt_lim_comp _ _ _ _ _
          (circle_angle_der t) (derivable_pt_lim_sin u))).
    + pose proof (sin2_cos2 u) as unit. unfold Rsqr in unit.
      apply Rlt_le_trans with ((4*PI*d)^2).
      * apply pow_lt. pose proof PI_RGT_0. nra.
      * right. transitivity ((4*PI*d)^2*(sin u*sin u+cos u*cos u)).
        -- rewrite unit. ring.
        -- ring.
Qed.

Lemma circle_trig_unique a b (ha:-PI<=a<PI) (hb:-PI<=b<PI)
    (hc:cos a=cos b) (hs:sin a=sin b) : a=b.
Proof.
  pose proof (sin2_cos2 b) as unit. unfold Rsqr in unit.
  assert (eq:cos (a-b)=1) by (rewrite cos_minus,hc,hs;lra).
  set (t:=(a-b)/2).
  assert (zero:sin t=0).
  { assert (e:cos (t+t)=1) by (replace (t+t) with (a-b) by (unfold t;field);exact eq).
    rewrite cos_plus in e. pose proof (sin2_cos2 t). unfold Rsqr in *. nra. }
  assert (-PI<t<PI) by (unfold t;lra).
  destruct (Rtotal_order t 0) as [neg|[mid|pos]].
  - pose proof (sin_gt_0 (-t) ltac:(lra) ltac:(lra)) as sn.
    rewrite sin_neg in sn. lra.
  - unfold t in mid. lra.
  - pose proof (sin_gt_0 t pos ltac:(lra)). lra.
Qed.

Lemma circle_loop d (hd:0<d) : IsLoop (1/4) (3/4) (circle_path d).
Proof.
  split.
  - intros x y hx hy eq.
    unfold circle_path in eq. injection eq as ex ey.
    apply Rmult_eq_reg_l in ex,ey;try lra.
    pose proof PI_RGT_0.
    pose proof (circle_trig_unique (circle_angle x) (circle_angle y) ltac:(unfold circle_angle;nra)
      ltac:(unfold circle_angle;nra) ex ey) as same.
    unfold circle_angle in same. nra.
  - intros t _ _. unfold circle_path.
    replace (circle_angle (t+(3/4-1/4))) with (circle_angle t+2*INR 1*PI)
      by (change (INR 1) with 1;unfold circle_angle;field).
    rewrite cos_period,sin_period. reflexivity.
Qed.

Lemma circle_polar x y (sq:x*x+y*y=1) :
    exists a,-PI<=a<=PI /\ cos a=x /\ sin a=y.
Proof.
  assert (bound:-1<=x<=1) by nra.
  pose proof (acos_bound x) as range.
  pose proof (sin_acos x bound) as sine.
  replace (1-x²) with (Rsqr y) in sine by (unfold Rsqr;lra).
  rewrite sqrt_Rsqr_abs in sine.
  destruct (Rle_dec 0 y).
  - exists (acos x). split;[lra|]. split;[now apply cos_acos|].
    now rewrite sine,Rabs_right by lra.
  - exists (-acos x). split;[lra|]. split.
    + rewrite cos_neg. now apply cos_acos.
    + rewrite sin_neg,sine,Rabs_left;lra.
Qed.

Lemma circle_trace d (hd:0<d) z :
    circle d z <-> exists t,1/4<=t<=3/4 /\ z=circle_path d t.
Proof.
  split.
  - destruct z as [x y]. unfold circle,sqdist,length2,origin. cbn [fst snd].
    rewrite !Rminus_0_r. intro sq.
    assert (unit:x/d*(x/d)+y/d*(y/d)=1) by (field_simplify_eq;nra).
    destruct (circle_polar _ _ unit) as (a & range & cx & sy).
    exists (1/2+a/(4*PI)).
    pose proof PI_RGT_0.
    assert (scaled:a/(4*PI)*(4*PI)=a) by (field;lra).
    split;[split;nra|].
    unfold circle_path. replace (circle_angle (1/2+a/(4*PI))) with a
      by (unfold circle_angle;field;lra).
    rewrite cx,sy. f_equal;field;lra.
  - intros (t & _ & ->). unfold circle,circle_path,sqdist,length2,origin. cbn [fst snd].
    pose proof (sin2_cos2 (circle_angle t)) as unit. unfold Rsqr in unit.
    transitivity (d^2*(sin (circle_angle t)*sin (circle_angle t)+
                       cos (circle_angle t)*cos (circle_angle t))).
    + ring.
    + rewrite unit. ring.
Qed.

Theorem circle_component d (hd:0<d) : Component (circle d).
Proof.
  exists (circle_path d),(1/4),(3/4).
  split;[lra|]. split;[lra|]. split;[lra|].
  split;[now apply circle_regular|]. split;[right;now apply circle_loop|].
  exact (circle_trace d hd).
Qed.

Lemma circle_nonzero d (hd:0<d) : ~circle d origin.
Proof. unfold circle,sqdist,length2,origin. cbn [fst snd]. nra. Qed.

Lemma circle_family d (hd:0<d) : FamilyOfCurves (circle d).
Proof.
  refine (add_curve _ (fun _=>False) _ (circle_component d hd)
    (circle_nonzero d hd) _ _ _).
  - apply empty_curves. tauto.
  - tauto.
  - tauto.
Qed.

Theorem circle_exact_capture d v (hd:0<d) (hv:0<v<1) :
    exists T,ExactBy v (circle d) T.
Proof. exact (exact_capture _ _ (circle_family d hd) hv). Qed.

(** Repeated radii index the same set of labels. Skip them when
    building the disjoint decomposition, preserving the given set. *)
Lemma concentric_decompose radii (positive:forall d,In d radii -> 0<d) :
    forall A:Family,(forall z,A z <-> concentric radii z) -> FamilyOfCurves A.
Proof.
  induction radii as [|d rest ih]; intros A spec.
  - apply empty_curves. intros z hz.
    destruct (proj1 (spec z) hz) as (r & no & _). contradiction.
  - assert (pd:0<d) by (apply positive;now left).
    assert (tail:forall r,In r rest -> 0<r) by (intros r h;apply positive;now right).
    specialize (ih tail).
    destruct (classic (In d rest)) as [duplicate|fresh].
    + apply ih. intro z. rewrite spec. split.
      * intros (r & [<-|mem] & loc);[now exists d|now exists r].
      * intros (r & mem & loc). exists r. split;[now right|assumption].
    + refine (add_curve _ _ _ (circle_component d pd) (circle_nonzero d pd)
        (ih (concentric rest) (fun _=>iff_refl _)) _ _).
      * intros z one (r & mem & other).
        unfold circle in one,other. pose proof (tail r mem).
        assert (d=r) by nra. subst r. contradiction.
      * intro z. rewrite spec. split.
        -- intros (r & [<-|mem] & loc);[now left|right;now exists r].
        -- intros [loc|(r & mem & loc)].
           ++ exists d. split;[now left|assumption].
           ++ exists r. split;[now right|assumption].
Qed.

Theorem concentric_exact_capture radii v
    (positive:forall d,In d radii -> 0<d) (hv:0<v<1) :
    exists T,ExactBy v (concentric radii) T.
Proof.
  exact (exact_capture _ _ (concentric_decompose _ positive _ (fun _=>iff_refl _)) hv).
Qed.

Corollary two_circles_exact_capture d r v (hd:0<d) (hr:0<r) (hv:0<v<1) :
    exists T,ExactBy v (fun z=>circle d z \/ circle r z) T.
Proof.
  apply exact_capture;[|exact hv].
  apply (concentric_decompose (d::r::nil)).
  - intros x [<-|[<-|no]];[assumption|assumption|contradiction].
  - intro z. split.
    + intros [h|h];[exists d|exists r];split;cbn;auto.
    + intros (x & [<-|[<-|no]] & h);[now left|now right|contradiction].
Qed.
