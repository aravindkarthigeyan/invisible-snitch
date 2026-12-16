(** Realize one positive quadratic kick by an equal-speed straight
    run and a swap. The scale L=sqrt(kR) is restored exactly before
    the swap. Both motions are selected before the input label, with
    a common bound for all admissible perturbations of the list. *)
From Coq Require Import Reals List Psatz Field FunctionalExtensionality.
From Snitch Require Export CriticalBounds TurnStretch.
From Snitch Require Import Initial JetBounds RadialGlue.
Local Open Scope R_scope.

Lemma kick_scales k d (hk:0<k) (pd:0<d) :
    exists N,forall r,N<=r -> turn_scales d r (critical_scale k r).
Proof.
  set (q:=Rmin (d/2) (Rmin (d*k/2) (d/(2*k)))).
  assert (pq:0<q) by (unfold q;apply Rmin_pos;[lra|apply Rmin_pos;[nra|apply Rdiv_lt_0_compat;lra]]).
  assert (small:q<=d/2 /\ q<=d*k/2 /\ q<=d/(2*k))
    by (unfold q,Rmin;repeat destruct Rle_dec;lra).
  destruct (critical_small_scalars k hk q pq) as [N sm].
  exists (Rmax N (/k)). intros r hr.
  pose proof (Rmax_l N (/k)). pose proof (Rmax_r N (/k)).
  assert (pr:0<r) by (pose proof (Rinv_0_lt_compat _ hk);lra).
  destruct (critical_scale_info _ _ hk pr ltac:(lra)) as [one [_ sl]].
  destruct (sm r ltac:(lra)) as (_ & b & _).
  set (L:=critical_scale k r) in *.
  assert (bound:L/r<=q) by (pose proof (Rle_abs (L/r));lra).
  assert (inv:/L*k=L/r) by (field_simplify_eq;lra).
  assert (cube:L^3/r^2=k*(L/r)).
  { replace (L^3) with (L*L*L) by ring. rewrite sl. field;lra. }
  split;[exact pr|]. split;[lra|]. split;[nra|]. split;[lra|].
  rewrite cube. pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ hk)
    (Rle_trans _ _ _ bound (proj2 (proj2 small)))) as le.
  replace (k*(d/(2*k))) with (d/2) in le by (field;lra). lra.
Qed.

Lemma kick_difference e f g M (small:Small 1 M f) (near:coord_close e f g) :
    first_bound e (fun x=>g x-f x).
Proof.
  intros u hu. destruct (near u hu) as [b close].
  destruct (proj2 small) as [d [hd _]].
  destruct (close _ (hd u hu)) as (v & dv & bv).
  split;[exact b|]. exists (v-d u).
  exact (conj (derivable_pt_lim_minus _ _ _ _ _ dv (hd u hu)) bv).
Qed.

Lemma kick_opp e f g M (small:Small 1 M f) (near:coord_close e f g) :
    coord_close e (fun u=> - f u) (fun u=> - g u).
Proof.
  intros u hu. destruct (near u hu) as [b close].
  destruct (proj2 small) as [d [hd _]].
  destruct (close _ (hd u hu)) as (v & dv & bv).
  split.
  - replace (- g u - - f u) with (- (g u-f u)) by ring. now rewrite Rabs_Ropp.
  - intros x dx. rewrite (uniqueness_limite _ _ _ _ dx (derivable_pt_lim_opp _ _ _ (hd u hu))).
    exists (-v). split;[exact (derivable_pt_lim_opp _ _ _ dv)|].
    replace (-v - -d u) with (- (v-d u)) by ring. now rewrite Rabs_Ropp.
Qed.

Definition kick_cost k M := 2+k*(M+1+M).
Definition kick_size k M := (M+1)+k/2*(M+1)^2.
Definition kick_delta k M e := Rmin 1 (e/(4*kick_cost k M)).

Lemma kick_tolerance k M e (hk:0<k) (hm:1<=M) (pe:0<e) :
    let d:=kick_delta k M e in
    0<d /\ d<=1 /\ d<=e/4 /\ d*kick_cost k M<=e/4.
Proof.
  intro d. assert (hi:1<=kick_cost k M) by (unfold kick_cost;nra).
  assert (pd:0<d) by (unfold d,kick_delta;apply Rmin_pos;[lra|apply Rdiv_lt_0_compat;lra]).
  assert (up:d*kick_cost k M<=e/4).
  { apply Rle_trans with (e/(4*kick_cost k M)*kick_cost k M).
    - apply Rmult_le_compat_r;[lra|apply Rmin_r].
    - right. field;lra. }
  split;[exact pd|]. split;[apply Rmin_l|]. split;[nra|exact up].
Qed.

Lemma kick_perturb k M d e A B (hk:0<k)
    (a:ArcBall M A) (b:ArcBall (M+1) B)
    (x:coord_close d (ax A) (ax B)) (y:coord_close d (ay A) (ay B))
    (cost:d*kick_cost k M<=e/4) :
    coord_close (e/4) (ay (image_arc (kick k) A))
      (fun u=> - ax (critical_ideal k B) u).
Proof.
  pose proof (kick_difference _ _ _ _ (proj1 a) x) as dx.
  pose proof (kick_difference _ _ _ _ (proj2 a) y) as dy.
  pose proof (first_plus _ _ _ _ (first_small _ _ (proj2 b)) (first_small _ _ (proj2 a))) as sy.
  pose proof (first_times _ _ _ _ (first_const (-1) 1 ltac:(rewrite Rabs_left;lra)) dx) as left.
  pose proof (first_times _ _ _ _ (first_const (k/4) (k/4) ltac:(rewrite Rabs_pos_eq;lra)) dy) as kd.
  pose proof (first_plus _ _ _ _ left (first_times _ _ _ _ kd sy)) as sum.
  apply first_difference.
  replace (fun u=> -ax (critical_ideal k B) u-ay (image_arc (kick k) A) u)
    with (fun u=> -1*(ax B u-ax A u)+k/4*(ay B u-ay A u)*(ay B u+ay A u)).
  - apply (first_increase _ _ _ sum). unfold kick_cost in cost. lra.
  - apply functional_extensionality. intro u. unfold critical_ideal,image_arc,kick.
    cbn [fst snd ax ay]. field.
Qed.

Lemma kick_ideal_size k M B (hk:0<k) (hm:1<=M) (b:ArcBall (M+1) B) :
    ArcBall (kick_size k M) (critical_ideal k B).
Proof.
  destruct b as [bx by']. split.
  - pose proof (sm_scale _ _ (k/4) _ (sm_prod _ _ _ _ _ by' by')) as square.
    rewrite Rabs_pos_eq in square by lra.
    pose proof (sm_diff _ _ _ _ _ bx square) as size.
    replace (ax (critical_ideal k B)) with
      (fun u=>ax B u-k/4*(ay B u*ay B u)).
    + apply (small_increase _ _ _ _ size). unfold kick_size. right. field.
    + apply functional_extensionality. intro u. unfold critical_ideal. cbn [ax]. field.
  - apply (small_increase _ _ _ _ by'). unfold kick_size.
    pose proof (Rmult_le_pos _ _ (Rlt_le _ _ hk) (pow_le (M+1) 2 ltac:(lra))). lra.
Qed.

Lemma kick_in_bound j M d A B (hj:(1<=j)%nat) (sd:d<=1)
    (a:ArcBall M A) (near:arc_close j d A B) :
    ArcBall (M+1) B.
Proof.
  destruct near as (fx & fy & ex & ey).
  split;[apply (small_increase _ _ _ _ (turn_bound _ _ _ _ _ hj fx (proj1 a) ex))|
         apply (small_increase _ _ _ _ (turn_bound _ _ _ _ _ hj fy (proj2 a) ey))];lra.
Qed.

Lemma kick_midpoint j k M e A B C (hj:(1<=j)%nat)
    (hk:0<k) (hm:1<=M) (pe:0<e)
    (a:ArcBall M A) (b:ArcBall (M+1) B)
    (near:arc_close j (kick_delta k M e) A B)
    (run:arc_close j (e/4) (critical_ideal k B) C) :
    ArcBall (kick_size k M+e/4) C /\
    arc_close j (e/2) (image_arc (kick k) A) (image_arc quarter C).
Proof.
  destruct (kick_tolerance _ _ _ hk hm pe) as (_ & _ & sd & cost).
  destruct (kick_ideal_size _ _ _ hk hm b) as [ix iy].
  destruct near as (_ & _ & x & y).
  destruct run as (fx & fy & rx & ry).
  split.
  - exact (conj (turn_bound _ _ _ _ _ hj fx ix rx) (turn_bound _ _ _ _ _ hj fy iy ry)).
  - split;[exact fy|]. split;[exact (launch_fn_opp _ _ fx)|].
    replace (e/4) with (e/2/2) in rx,ry,sd by field.
    split.
    + exact (coord_chain _ _ _ _ (recenter_widen _ _ _ _ y sd) ry).
    + pose proof (kick_perturb k M _ e _ _ hk a b x y cost) as approx.
      replace (e/4) with (e/2/2) in approx by field.
      exact (coord_chain _ _ _ _ approx (kick_opp _ _ _ _ ix rx)).
Qed.

Lemma kick_similarity z : similarity 1 1 0 z=z.
Proof. destruct z as [x y]. unfold similarity. cbn [fst snd]. f_equal;ring. Qed.

(** All choices in this lemma are independent of both the perturbed
    input arc and the label. The swap tolerance is fixed first. *)
Theorem kick_motion p (hp:(2<=p)%nat) (swap:SwapMotion p) k (hk:0<k)
    M (hm:1<=M) e D (pe:0<e) :
    exists N,forall r,N<=r ->
    exists R1 s a b (F:FarArc->FarArc) H t,
      D<=R1 /\ 0<s /\ a*a+b*b=1 /\ Admissible H t /\
      (forall x,0<=x<=t -> ContinuousAt H x) /\
      forall A B j,(1<=j)%nat -> ArcBall M A ->
        arc_close j (kick_delta k M e) A B ->
        arc_close j e (image_arc (kick k) A) (F B) /\
        moves_label p r R1 s a b H t B (F B).
Proof.
  set (K:=kick_size k M+e/4).
  assert (big:1<=K).
  { pose proof (Rmult_le_pos _ _ (Rlt_le _ _ hk) (pow_le (M+1) 2 ltac:(lra))).
    unfold K,kick_size. lra. }
  set (v:=normalized p). assert (hv:0<v<1) by (apply normalized_range;exact hp).
  destruct (swap K big D (e/2) ltac:(lra)) as (d & pd & turn).
  destruct (kick_scales k d hk pd) as [N scales].
  destruct (critical_close v (proj1 hv) k hk (M+1) ltac:(lra) (e/4) ltac:(lra))
      as (P & _ & crit).
  exists (Rmax N (Rmax P (M+1+1))). intros r hr.
  assert (far:N<=r /\ P<=r /\ M+1+1<=r)
    by (unfold Rmax in hr;repeat destruct Rle_dec;lra).
  destruct (turn _ _ (scales r (proj1 far))) as
    (R1 & s & a & b & F & H & t & high & ps & rot & adm & cont & act).
  destruct (crit r ltac:(lra)) as (pl & pt & run).
  destruct (critical_hunter_admissible v _ ltac:(lra) pt) as [ad ct].
  destruct (physical_compose 1 1 0 Rlt_0_1 ltac:(ring) _ _ ad ct H t adm cont)
     as (J & T & adm' & cont' & join).
  exists R1,s,a,b,(fun B=>F (critical_arc v k r B)),J,T.
  split;[exact high|]. split;[exact ps|]. split;[exact rot|].
  split;[exact adm'|]. split;[exact cont'|].
  intros A B j hj ha close.
  destruct (kick_tolerance k M e hk hm pe) as (_ & sd & _).
  pose proof (kick_in_bound _ _ _ _ _ hj sd ha close) as hb.
  pose proof (run j B (proj1 close) (proj1 (proj2 close)) (proj1 hb) (proj2 hb)) as middle.
  set (C:=critical_arc v k r B) in *.
  destruct (kick_midpoint _ _ _ _ _ _ _ hj hk hm pe ha hb close middle) as [size half].
  destruct (act C j hj (proj1 middle) (proj1 (proj2 middle)) (proj1 size) (proj2 size))
    as [second alive].
  split;[exact (arc_chain _ _ _ _ _ half second)|].
  intros u hu. pose proof (critical_arc_survives v k r B u
    (critical_positive _ _ _ (proj2 (proj2 far)) (proj1 hb) u hu) ltac:(lra)) as first.
  specialize (join v (r+ax B u,ay B u) (r+ax C u,critical_scale k r*ay C u)
    (similarity s a b (R1+ax (F C) u,ay (F C) u))).
  rewrite !kick_similarity in join. exact (join first (alive u hu)).
Qed.

Theorem swap_kicks (swap:forall p,(2<=p)%nat -> SwapMotion p) : KickMotions.
Proof.
  intros k hk p hp L regular e D pe.
  destruct (shift_reference _ _ regular) as (M & hm & bounds).
  destruct (kick_motion p hp (swap p hp) k hk M hm e D pe) as [N motion].
  exists (kick_delta k M e),N.
  split;[exact (proj1 (kick_tolerance _ _ _ hk hm pe))|].
  intros r K hr near.
  destruct (motion r hr)
    as (R1 & s & a & b & F & H & t & high & ps & rot & adm & cont & act).
  assert (pairs:Forall2 (fun A B=>
      arc_close (p+3) e (image_arc (kick k) A) (F B) /\
      moves_label p r R1 s a b H t B (F B)) L K).
  { clear -near bounds act. induction near as [|A B L K edge tail ih];constructor.
    - destruct (bounds A (or_introl eq_refl)) as [x y].
      apply (act A B (p+3)%nat);[lia| |exact edge].
      exact (conj (turn_first (p+3) _ _ ltac:(lia) x) (turn_first (p+3) _ _ ltac:(lia) y)).
    - apply ih. intros A' mem. apply bounds. now right. }
  exists R1,(map F K). split;[exact high|]. split.
  - clear -pairs. induction pairs;constructor;tauto.
  - exists s,a,b,H,t. split;[exact ps|]. split;[exact rot|].
    split;[exact adm|]. split;[exact cont|].
    clear -pairs. induction pairs;constructor;tauto.
Qed.
