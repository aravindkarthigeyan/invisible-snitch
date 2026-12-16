(** End-to-end axial stretch, curves.tex (3) with (alpha,beta)=(1/nu,0).
    In the scaled frame x=X/L and y=Y are bounded. The same physical
    motion serves every arc. No large-L assumption is needed. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export StretchData WordComposition.
From Snitch Require Import Bearing RadialGlue FrameBounds.
Local Open Scope R_scope.

Definition stretch_arc p r L A : FarArc :=
  let b:=fun u=>stretch_b p r L (ax A u) (ay A u) in
  let g:=fun u=>stretch_g p r L (ax A u) (ay A u) in
  let S:=stretch_range p r L in let V:=normalized p in
  {| ax:=fun u=>launchX p V S (b u) (g u);
     ay:=fun u=>launchY p V S (b u) (g u) |}.

Lemma stretch_values p (hp:(2<=p)%nat) r L x y
    (hr:1<=r) (hl:1<=L) :
    let V:=normalized p in let S:=stretch_range p r L in let T:=stretch_time p r L in
    remainingB p (-(r+x)) (-(y/L)) T=stretch_b p r L x y-(1-V)*S /\
    ordinaryG p (-(r+x)) (-(y/L))=stretch_g p r L x y.
Proof.
  intros V S T.
  assert (eq:length (-(r+x)) (-(y/L))=length (r+x) (y/L))
     by (unfold length,length2; f_equal;ring).
  split.
  - unfold remainingB,straightB. rewrite eq.
    change T with ((S-r)/(1+V)).
    unfold stretch_b,stretch_E. fold V.
    pose proof (normalized_range _ hp). fold V in H. field;lra.
  - unfold ordinaryG. rewrite eq. replace (length (r+x) (y/L)- -(r+x))
      with (stretch_D r x (y/L)) by (unfold stretch_D;ring).
    unfold stretch_g,stretch_W. rewrite (proj2 (proj2 (stretch_scale p hp r L hr hl))).
    unfold launchL. fold (stretch_nu p). rewrite Rpower_Ropp.
    field. repeat split;try lra;apply Rgt_not_eq,exp_pos.
Qed.

Lemma stretch_survivor p (hp:(2<=p)%nat) r L A u
    (hr:1<=r) (hl:1<=L) (px:0<r+ax A u)
    (neg:stretch_b p r L (ax A u) (ay A u)-(1-normalized p)*stretch_range p r L<0) :
    let B:=stretch_arc p r L A in let S:=stretch_range p r L in
    survives (normalized p) (stretch_time p r L) straight
      (-(r+ax A u),-(ay A u/L)) (-(S+ax B u),-ay B u).
Proof.
  intros B S.
  set (z:=(-(r+ax A u),-(ay A u/L))).
  set (T:=stretch_time p r L).
  assert (safe:~struck p T z) by (unfold struck,z;cbn [fst snd];lra).
  destruct (stretch_values p hp r L (ax A u) (ay A u) hr hl) as [eb eg].
  assert (late:past p T z) by (unfold past,z;cbn [fst snd];unfold T;rewrite eb;exact neg).
  pose proof (straight_survivor p hp T (proj1 (proj2 (stretch_scale p hp r L hr hl))) z safe) as s.
  rewrite (long_survivor _ hp _ _ late safe) in s.
  replace (-(S+ax B u),-ay B u) with (longEnd p T z);[exact s|].
  unfold longEnd,from_data,long_data,z. cbn [fst snd].
  change (straightB p (-(r+ax A u)) (-(ay A u/L))-(1-normalized p^2)*T)
    with (remainingB p (-(r+ax A u)) (-(ay A u/L)) (stretch_time p r L)).
  rewrite eb,eg. unfold B,stretch_arc. cbn [ax ay].
  unfold launchX,launchY,launchK,S.
  destruct (backPoint _ _ _). cbn [fst snd]. f_equal;ring.
Qed.

Lemma stretch_norms p (hp:(2<=p)%nat) r L A j
    (hl:1<=L) (fx:finite_norm j (ax A)) (fy:finite_norm j (ay A))
    (px:forall u,0<=u<=1 -> 1<=r+ax A u)
    (neg:forall u,0<=u<=1 ->
      stretch_b p r L (ax A u) (ay A u)-(1-normalized p)*stretch_range p r L<0) :
    let B:=stretch_arc p r L A in finite_norm j (ax B) /\ finite_norm j (ay B).
Proof.
  intro B.
  set (X:=fun u=>r+ax A u). set (Z:=fun u=>ay A u/L).
  assert (hx:finite_norm j X) by (apply fn_sum; [apply fn_constant|exact fx]).
  assert (hz:finite_norm j Z) by (apply launch_fn_div;[exact fy|apply fn_constant|intros;lra]).
  assert (hn:finite_norm j (fun u=>length (X u) (Z u))).
  { destruct hx as [K sx]. destruct hz as [H sz].
    set (M:=Rmax 1 (Rmax K H)). pose proof (Rmax_l 1 (Rmax K H)).
    pose proof (Rmax_r 1 (Rmax K H)). pose proof (Rmax_l K H). pose proof (Rmax_r K H).
    destruct (polar_bounds j M 1 ltac:(unfold M;lra) ltac:(lra)) as (a & _ & q).
    exists a. exact (proj1 (q X Z (small_increase _ _ M _ sx ltac:(unfold M;lra))
       (small_increase _ _ M _ sz ltac:(unfold M;lra)) px)). }
  apply (launch_fn_coordinates p hp _ (normalized_range p hp) _ j
    (fun u=>stretch_b p r L (ax A u) (ay A u))
    (fun u=>stretch_g p r L (ax A u) (ay A u)));[| |exact neg].
  - unfold stretch_b,stretch_E. apply fn_sum;apply fn_mul;try apply fn_constant.
    + exact fx.
    + apply fn_diff;assumption.
  - unfold stretch_g,stretch_W. apply launch_fn_div;[|apply fn_constant|intros; apply exp_pos].
    apply fn_mul; [apply launch_fn_opp;exact fy|].
    apply fn_mul;[apply fn_constant|]. apply launch_fn_real.
    + apply fn_sum;assumption.
    + intros u hu. specialize (px u hu). unfold stretch_D.
      pose proof (proj1 (bearing_length (r+ax A u) (ay A u/L))). lra.
Qed.

Lemma stretch_combine a b x c eps e
    (h:c<eps) (he:2*eps<=e) (ha:Rabs (a+b)<=c) (hx:Rabs (b+x)<=eps) :
    Rabs (a-x)<=e.
Proof.
  pose proof (frame_abs_sub _ _ _ _ ha hx) as k.
  replace (a+b-(b+x)) with (a-x) in k by ring. lra.
Qed.

Lemma stretch_point p (hp:(2<=p)%nat) r M L eps e
    (hm:1<=M) (hr:2*M<=r) (hl:1<=L) (he:0<eps<=1) (tol:2*eps<=e)
    (far:9*M^2/(1-normalized p)<=eps*r)
    (big:launchC (normalized p) (M+1)<=stretch_range p r L)
    (err:let S:=stretch_range p r L in let H:=launchH p S in
      let C:=launchC (normalized p) (M+1) in C/H<eps /\ 2*C*(M+1)/H^p<eps)
    A (sx:Small 1 M (ax A)) (sy:Small 1 M (ay A)) t (ht:0<=t<=1) :
    let B:=stretch_arc p r L A in
    1<=r+ax A t /\
    stretch_b p r L (ax A t) (ay A t)-(1-normalized p)*stretch_range p r L<0 /\
    Rabs (ax B t-ax A t)<=e /\ Rabs (ay B t-ay A t)<=e /\
    (forall d,derivable_pt_lim (ax A) t d ->
       exists v,derivable_pt_lim (ax B) t v /\ Rabs (v-d)<=e) /\
    (forall d,derivable_pt_lim (ay A) t d ->
       exists v,derivable_pt_lim (ay B) t v /\ Rabs (v-d)<=e).
Proof.
  intro B. destruct sx as [cx [dx [vx mx]]]. destruct sy as [cy [dy [vy my]]].
  pose proof (proj2 (cx t ht)) as hx. pose proof (proj2 (cy t ht)) as hy.
  destruct (stretch_data p hp r M L eps hm hr hl he far _ _ _ _ _
    (vx t ht) (vy t ht) hx hy (proj2 (proj1 mx t ht)) (proj2 (proj1 my t ht)))
    as (db & dg & vb & vg & x0 & y0 & x1 & y1 & hb & hg & hdb & hdg).
  pose proof (normalized_range p hp) as hv.
  assert (pm:1<=M+1) by lra.
  set (S:=stretch_range p r L) in *.
  destruct (launch_bounds p hp _ hv S _ pm big _ _ _ _ _ vb vg hb hg hdb hdg)
      as (_ & _ & _ & bx & by0 & dp & u & v & _ & vu & vv & _ & bu & bv).
  destruct err as [ex ey].
  split;[pose proof (frame_abs_le_inv _ _ hx);lra|]. split.
  - destruct (launch_size _ _ _ hv pm big) as (_ & _ & _ & low).
    pose proof (frame_abs_le_inv _ _ hb). lra.
  - split;[exact (stretch_combine _ _ _ _ _ _ ex tol bx x0)|].
    split;[exact (stretch_combine _ _ _ _ _ _ ey tol by0 y0)|]. split.
    + intros d hd. rewrite (uniqueness_limite _ _ _ _ hd (vx t ht)).
      exists u. split;[exact vu|exact (stretch_combine _ _ _ _ _ _ ex tol bu x1)].
    + intros d hd. rewrite (uniqueness_limite _ _ _ _ hd (vy t ht)).
      exists v. split;[exact vv|exact (stretch_combine _ _ _ _ _ _ ey tol bv y1)].
Qed.

(** The same threshold works for every derivative order j. Only
    the C^1 bound M is used to choose how far away to start. *)
Theorem axial_stretch p (hp:(2<=p)%nat) M (hm:1<=M) e (pe:0<e) :
    exists r0,1<=r0 /\ forall r L,r0<=r -> 1<=L ->
      forall A j, finite_norm j (ax A) -> finite_norm j (ay A) ->
        Small 1 M (ax A) -> Small 1 M (ay A) ->
        let B:=stretch_arc p r L A in let S:=stretch_range p r L in
        arc_close j e A B /\ forall u,0<=u<=1 ->
          survives (normalized p) (stretch_time p r L) straight
            (-(r+ax A u),-(ay A u/L)) (-(S+ax B u),-ay B u).
Proof.
  set (eps:=Rmin 1 (e/2)).
  assert (he:0<eps<=1 /\ 2*eps<=e) by (unfold eps,Rmin;destruct Rle_dec;lra).
  destruct (launch_decay p hp _ (normalized_range p hp) (M+1) ltac:(lra)
      eps ltac:(lra)) as (K & pk & bound).
  set (D:=9*M^2/(1-normalized p)).
  exists (Rmax (2*M) (Rmax (D/eps) K)). split;[apply Rle_trans with (2*M);[lra|apply Rmax_l]|].
  intros r L high hl A j fx fy sx sy B S.
  assert (bounds:2*M<=r /\ D/eps<=r /\ K<=r) by
    (unfold Rmax in high;repeat destruct Rle_dec;lra).
  assert (far:D<=eps*r).
  { replace D with (eps*(D/eps)) by (field;lra). apply Rmult_le_compat_l;lra. }
  assert (pr:1<=r) by lra.
  pose proof (proj1 (stretch_scale p hp _ _ pr hl)) as inc. fold S in inc.
  destruct (bound S ltac:(lra)) as (ex & ey & _).
  pose proof (stretch_point p hp r M L eps e hm ltac:(lra) hl (proj1 he) (proj2 he)
    far (Rle_trans _ _ S pk ltac:(lra)) (conj ex ey) A sx sy) as pts.
  assert (px:forall u,0<=u<=1 -> 1<=r+ax A u) by (intros u hu;exact (proj1 (pts u hu))).
  assert (neg:forall u,0<=u<=1 ->
      stretch_b p r L (ax A u) (ay A u)-(1-normalized p)*S<0)
    by (intros u hu;exact (proj1 (proj2 (pts u hu)))).
  destruct (stretch_norms p hp r L A j hl fx fy px neg) as [fx' fy'].
  split.
  - split;[exact fx'|]. split;[exact fy'|]. split; intros t ht;
      destruct (pts t ht) as (_ & _ & bx & by0 & dx & dy); split;assumption.
  - intros u hu. apply stretch_survivor;[exact hp|exact pr|exact hl| |apply neg;exact hu].
    specialize (px u hu). lra.
Qed.

(** Restore the original units and axes. The trajectory H and duration
    T are specified before the arc, so this also covers an entire list
    of arcs with a common first-derivative bound. *)
Theorem physical_axial_stretch p (hp:(2<=p)%nat) M (hm:1<=M) e (pe:0<e) :
    exists r0,1<=r0 /\ forall r L,r0<=r -> 1<=L ->
      exists H T,Admissible H T /\ (forall t,0<=t<=T -> ContinuousAt H t) /\
        forall A j, finite_norm j (ax A) -> finite_norm j (ay A) ->
          Small 1 M (ax A) -> Small 1 M (ay A) ->
          let B:=stretch_arc p r L A in let S:=stretch_range p r L in
          arc_close j e A B /\ forall u,0<=u<=1 ->
            survives (normalized p) T H (r*L+L*ax A u,ay A u)
              (similarity L 1 0 (S+ax B u,ay B u)).
Proof.
  destruct (axial_stretch p hp M hm e pe) as (r0 & pr0 & close).
  exists r0. split;[exact pr0|]. intros r L hr hl.
  pose proof (proj1 (proj2 (stretch_scale p hp r L ltac:(lra) hl))) as pt.
  assert (pl:0<L) by lra. assert (rot:(-1)*(-1)+0*0=1) by ring.
  exists (similar_path L (-1) 0 straight),(L*stretch_time p r L).
  split;[exact (similar_admissible _ _ _ pl rot _ _ (straight_admissible _ pt))|].
  split;[intros t ht;apply similar_continuity,straight_cont|].
  intros A j fx fy sx sy B S.
  destruct (close r L hr hl A j fx fy sx sy) as [arc surv].
  split;[exact arc|]. intros u hu.
  replace (r*L+L*ax A u,ay A u) with (similarity L (-1) 0 (-(r+ax A u),-(ay A u/L)))
    by (unfold similarity;cbn [fst snd];f_equal;field;lra).
  replace (similarity L 1 0 (S+ax B u,ay B u)) with
      (similarity L (-1) 0 (-(S+ax B u),-ay B u))
      by (unfold similarity;cbn [fst snd];f_equal;ring).
  exact (similar_survivor _ _ _ pl rot _ _ _ _ _ (surv _ hu)).
Qed.
