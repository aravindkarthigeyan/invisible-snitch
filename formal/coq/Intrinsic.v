(** The witness of GoodFamily may use different charts than a tagged
    decomposition. Compactness transfers its transverse cone to the
    underlying set. Every other regular parametrization through the
    crossing must be transverse too, including at one-sided endpoints. *)
From Coq Require Import Reals Ranalysis5 Psatz Field Classical_Prop.
From Snitch Require Export RayFinite.
From Snitch Require Import Transverse TransverseSides CrossingInverse.
Local Open Scope R_scope.

Definition axisGap d (z:Point) := (fst z-d)^2+(snd z)^2.

Lemma axisGap_pos d z (ne:z<>(d,0)) : 0<axisGap d z.
Proof.
  destruct z as [x y]. unfold axisGap. cbn [fst snd].
  destruct (Req_dec x d), (Req_dec y 0);try nra. subst. contradiction.
Qed.

Lemma axisGap_cont d (P:Path) t (c:ContinuousAt P t) :
    continuity_pt (fun u=>axisGap d (P u)) t.
Proof.
  assert (cx:continuity_pt (fun u=>X P u-d) t).
  { apply continuity_pt_minus; [exact (proj1 c)|apply continuity_pt_const;intros x y;reflexivity]. }
  pose proof (proj2 c) as cy.
  unfold axisGap. cbn [pow].
  pose proof (continuity_pt_const (fun _=>1) t ltac:(intros x y;reflexivity)) as one.
  exact (continuity_pt_plus _ _ _
    (continuity_pt_mult _ _ _ cx (continuity_pt_mult _ _ _ cx one))
    (continuity_pt_mult _ _ _ cy (continuity_pt_mult _ _ _ cy one))).
Qed.

Lemma small_axisGap d (P:Path) t (c:ContinuousAt P t) (hit:P t=(d,0))
    e (pe:0<e) :
    exists r,0<r /\ forall u,Rabs (u-t)<r -> axisGap d (P u)<e.
Proof.
  destruct (crossing_cont _ _ _ (axisGap_cont d P t c) pe) as (r & pr & near).
  exists r. split; [exact pr|]. intros u hu. specialize (near _ hu).
  change (Rabs (axisGap d (P u)-axisGap d (P t))<e) in near.
  rewrite hit in near. apply Rabs_def2 in near.
  assert (z:axisGap d (d,0)=0) by (unfold axisGap;cbn;ring). lra.
Qed.

Lemma regular_cont l r P (reg:RegularParam l r P) t (ht:l<=t<=r) :
    ContinuousAt P t.
Proof.
  destruct (proj2 reg _ ht) as (dx & dy & (x & y) & _).
  exact (conj (cont_d _ _ _ x) (cont_d _ _ _ y)).
Qed.

(** A subinterval may be empty when the center is an endpoint. *)
Lemma axisGap_min d P l r (reg:RegularParam l r P) u v
    (bounds:l<=u /\ v<=r) (miss:forall t,u<=t<=v -> P t<>(d,0)) :
    exists e,0<e /\ forall t,u<=t<=v -> e<=axisGap d (P t).
Proof.
  destruct (Rle_dec u v) as [uv|vu]; [|exists 1;split;[lra|intros;lra]].
  destruct (continuity_ab_min (fun t=>axisGap d (P t)) u v uv
    (fun t ht=>axisGap_cont d P t (regular_cont l r P reg t ltac:(lra))))
    as (a & best & inside).
  exists (axisGap d (P a)). exact (conj (axisGap_pos _ _ (miss _ inside)) best).
Qed.

Lemma inside_chart d P l r (reg:RegularParam l r P) a
    (unique:forall t,l<=t<=r -> P t=(d,0) -> t=a) delta (pos:0<delta) :
    exists e,0<e /\ forall t,l<=t<=r -> axisGap d (P t)<e -> Rabs(t-a)<delta.
Proof.
  destruct (axisGap_min d P l r reg l (Rmin r (a-delta))
    ltac:(split;[lra|apply Rmin_l])
    ltac:(intros t ht yes;pose proof (Rmin_l r (a-delta));
      pose proof (Rmin_r r (a-delta));specialize (unique t ltac:(lra) yes);lra))
    as (x & px & low).
  destruct (axisGap_min d P l r reg (Rmax l (a+delta)) r
    ltac:(split;[apply Rmax_l|lra])
    ltac:(intros t ht yes;pose proof (Rmax_l l (a+delta));
      pose proof (Rmax_r l (a+delta));specialize (unique t ltac:(lra) yes);lra))
    as (y & py & high).
  exists (Rmin x y). split; [now apply Rmin_pos|]. intros t ht close.
  pose proof (Rmin_l x y). pose proof (Rmin_r x y). apply Rabs_def1.
  - destruct (Rle_dec (a+delta) t); [|lra].
    specialize (high t ltac:(unfold Rmax;destruct Rle_dec;lra)). lra.
  - destruct (Rle_dec t (a-delta)); [|lra].
    specialize (low t ltac:(unfold Rmin;destruct Rle_dec;lra)). lra.
Qed.

Definition FamilyCone d (C:Family) :=
  exists L e,0<L /\ 0<e /\ forall z,C z -> axisGap d z<e ->
    Rabs (fst z-d)<=L*Rabs (snd z).

Lemma chart_cone d (hd:0<d) A (h:GoodDirection A 0) : FamilyCone d A.
Proof.
  destruct h as (P & l & r & hl & lr & hr & reg & kind & cv & nl & nr & tr).
  assert (ray:OnRay 0 (d,0)) by (unfold OnRay;cbn;split;lra).
  destruct (classic (A (d,0))) as [hit|miss].
  - destruct (proj1 (cv _) hit) as (a & ha & eq).
    assert (pa:OnRay 0 (P a)) by now rewrite <-eq.
    destruct (tr a ha pa) as (dx & dy & (vx & vy) & nz).
    assert (x0:X P a=d) by (unfold X;now rewrite <-eq).
    assert (y0:Y P a=0) by (unfold Y;now rewrite <-eq).
    assert (uniq:forall t,l<=t<=r -> P t=(d,0) -> t=a).
    { intros t ht pt. destruct kind as [arc|[loop _]].
      - apply arc; [exact ht|exact ha|now rewrite <-eq].
      - assert (t<>r) by (intro b;subst t;apply nr;now rewrite pt).
        assert (a<>r) by (intro b;subst a;contradiction).
        apply loop;[lra|lra|now rewrite <-eq]. }
    destruct (transverse_cone _ _ _ _ _ vx vy ltac:(lra) y0) as (L & delta & pl & pd & cone).
    destruct (inside_chart _ _ _ _ reg _ uniq _ pd) as (e & pe & inside).
    exists L,e. split; [exact pl|]. split; [exact pe|]. intros z mem close.
    destruct (proj1 (cv z) mem) as (t & ht & ->).
    specialize (cone t (inside _ ht close)). rewrite x0 in cone. exact cone.
  - destruct (axisGap_min d P l r reg l r ltac:(lra)
      ltac:(intros t ht eq;apply miss,cv;exists t;auto)) as (e & pe & low).
    exists 1,e. split; [lra|]. split; [exact pe|]. intros z mem close.
    destruct (proj1 (cv z) mem) as (t & ht & ->).
    specialize (low _ ht). lra.
Qed.

Theorem intrinsic_cone C (good:GoodFamily 0 C) d (hd:0<d) : FamilyCone d C.
Proof.
  induction good as [C no|A B C chart _ rest ih dis un].
  - exists 1,1. split; [lra|]. split; [lra|]. intros z h. contradiction (no _ h).
  - destruct (chart_cone _ hd A chart) as (L & e & pl & pe & ca).
    destruct ih as (M & f & pm & pf & cb).
    exists (Rmax L M),(Rmin e f). split; [pose proof (Rmax_l L M);lra|].
    split; [now apply Rmin_pos|]. intros z hz near.
    destruct (proj1 (un _) hz) as [a|b].
    + eapply Rle_trans; [exact (ca z a (Rlt_le_trans _ _ _ near (Rmin_l _ _)))|].
      apply Rmult_le_compat_r;[apply Rabs_pos|apply Rmax_l].
    + eapply Rle_trans; [exact (cb z b (Rlt_le_trans _ _ _ near (Rmin_r _ _)))|].
      apply Rmult_le_compat_r;[apply Rabs_pos|apply Rmax_r].
Qed.

Lemma small_increment l r a delta (lr:l<r) (ha:l<=a<=r) (pd:0<delta) :
    exists h,h<>0 /\ Rabs h<delta /\ l<=a+h<=r.
Proof.
  destruct (Req_dec a r) as [->|ne].
  - exists (-Rmin (r-l) delta/2). unfold Rmin; destruct Rle_dec. all:
      split;[lra|split;[apply Rabs_def1;lra|lra]].
  - exists (Rmin (r-a) delta/2). unfold Rmin; destruct Rle_dec. all:
      split;[lra|split;[apply Rabs_def1;lra|lra]].
Qed.

Theorem intrinsic_transverse C (good:GoodFamily 0 C) P l r
    (lr:l<r) (reg:RegularParam l r P) (sub:forall t,l<=t<=r -> C (P t))
    a (ha:l<=a<=r) d (hd:0<d) (hit:P a=(d,0))
    dy (der:derivable_pt_lim (Y P) a dy) : dy<>0.
Proof.
  intro zero. subst dy.
  destruct (intrinsic_cone C good _ hd) as (L & e & pl & pe & cone).
  destruct (small_axisGap d P a (regular_cont _ _ _ reg a ha) hit _ pe)
    as (radius & pr & close).
  destruct (proj2 reg _ ha) as (dx & vy & (hx & hy) & speed).
  pose proof (uniqueness_limite _ _ _ _ hy der).
  assert (px:0<Rabs dx) by (apply Rabs_pos_lt; nra).
  destruct (hx (Rabs dx/2) ltac:(lra)) as [[x xp] Xlim].
  destruct (der (Rabs dx/2/L) ltac:(apply Rdiv_lt_0_compat;lra)) as [[y yp] Ylim].
  cbn in Xlim,Ylim.
  destruct (small_increment l r a (Rmin radius (Rmin x y)) lr ha
    ltac:(apply Rmin_pos;[assumption|now apply Rmin_pos])) as (h & nh & hh & hi).
  pose proof (Rmin_l radius (Rmin x y)). pose proof (Rmin_r radius (Rmin x y)).
  pose proof (Rmin_l x y). pose proof (Rmin_r x y).
  specialize (Xlim h nh ltac:(lra)). specialize (Ylim h nh ltac:(lra)).
  specialize (cone _ (sub _ hi) (close _ ltac:(replace (a+h-a) with h by ring;lra))).
  assert (x0:X P a=d) by (unfold X;now rewrite hit).
  assert (y0:Y P a=0) by (unfold Y;now rewrite hit).
  rewrite y0,!Rminus_0_r in Ylim.
  assert (bound:Rabs ((X P (a+h)-X P a)/h)<=L*Rabs (Y P (a+h)/h)).
  { rewrite x0. unfold Rdiv. rewrite !Rabs_mult,<- Rmult_assoc.
    apply Rmult_le_compat_r; [apply Rabs_pos|exact cone]. }
  pose proof (Rabs_triang_inv dx ((X P (a+h)-X P a)/h)) as gap.
  rewrite Rabs_minus_sym in gap.
  assert (id:L*(Rabs dx/2/L)=Rabs dx/2) by (field;lra).
  nra.
Qed.

(** The opposite side of a transverse ray cannot come from a different
    component accumulating at the endpoint: that component is compact. *)
From Snitch Require Import LoopCut SignedChart.

Lemma other_components_away B (fam:FamilyOfCurves B) d (miss:~B (d,0)) :
    exists e,0<e /\ forall z,B z -> e<=axisGap d z.
Proof.
  induction fam as [B no|A B C shape no rest ih dis un].
  - exists 1. split; [lra|]. intros z hz. contradiction (no _ hz).
  - destruct (ih ltac:(intro mem;apply miss,un;now right)) as (e & pe & away).
    destruct shape as (P & l & r & _ & _ & _ & reg & _ & cv).
    destruct (axisGap_min d P l r reg l r ltac:(lra)
      ltac:(intros t ht eq;apply miss,un;left;apply cv;exists t;auto))
      as (f & pf & far).
    exists (Rmin e f). split; [now apply Rmin_pos|]. intros z hz.
    destruct (proj1 (un z) hz) as [a|b].
    + destruct (proj1 (cv _) a) as (t & ht & ->).
      exact (Rle_trans _ _ _ (Rmin_r _ _) (far _ ht)).
    + exact (Rle_trans _ _ _ (Rmin_l _ _) (away _ b)).
Qed.

Lemma both_sides_intrinsic C (good:GoodFamily 0 C) d (hd:0<d) (hit:C (d,0))
    e (pe:0<e) s (hs:s*s=1) :
    exists z,C z /\ axisGap d z<e /\ 0<s*snd z.
Proof.
  destruct (axis_chart _ good _ hd hit)
    as (P & a & x & y & u & (vx & vy) & ny & x0 & y0 & pu & near).
  assert (pos:P a=(d,0)).
  { rewrite (surjective_pairing (P a)).
    change ((X P a,Y P a)=(d,0)). now rewrite x0,y0. }
  destruct (small_axisGap d P a (conj (cont_d _ _ _ vx) (cont_d _ _ _ vy)) pos _ pe)
    as (v & pv & close).
  destruct (transverse_sides_near (Y P) a y vy ny y0 s hs (Rmin u v)
      (Rmin_pos _ _ pu pv)) as (seq & _ & choose).
  destruct (choose O) as (small & nz & sig).
  exists (P (seq O)). split.
  - specialize (near _ (Rlt_le_trans _ _ _ small (Rmin_l _ _))).
    rewrite (surjective_pairing (P (seq O))). exact near.
  - split; [apply close;exact (Rlt_le_trans _ _ _ small (Rmin_r _ _))|].
    change (0<s*Y P (seq O)). rewrite <-sig. unfold signY. destruct Rlt_dec;lra.
Qed.

Lemma one_sided_sign y a dy (zero:y a=0) (der:derivable_pt_lim y a dy)
    (ny:dy<>0) v :
    exists e,0<e /\ forall t,Rabs (t-a)<e -> 0<=v*(t-a) -> 0<=v*signY dy*y t.
Proof.
  destruct (der _ (Rabs_pos_lt _ ny)) as [[e pe] small].
  exists e. split; [exact pe|]. intros t close side.
  destruct (Req_dec t a) as [->|ne]; [rewrite zero,Rmult_0_r;lra|].
  cbn in small. specialize (small (t-a) ltac:(lra) close).
  replace (a+(t-a)) with t in small by ring. rewrite zero,Rminus_0_r in small.
  apply Rabs_def2 in small.
  assert (sign:0<=signY dy*(y t/(t-a))).
  { unfold signY. destruct Rlt_dec.
    - rewrite Rabs_left in small by lra. lra.
    - rewrite Rabs_right in small by lra. lra. }
  replace (v*signY dy*y t) with ((v*(t-a))*(signY dy*(y t/(t-a)))) by (field;lra).
  apply Rmult_le_pos;assumption.
Qed.

Theorem intrinsic_interior C (good:GoodFamily 0 C) A B
    (tail:FamilyOfCurves B) (dis:forall z,A z -> ~B z)
    (un:forall z,C z <-> A z \/ B z)
    P l r (lr:l<r) (reg:RegularParam l r P) (arc:IsArc l r P)
    (trace:forall z,A z <-> exists a,l<=a<=r /\ z=P a)
    a (ha:l<=a<=r) d (hd:0<d) (hit:P a=(d,0)) : l<a<r.
Proof.
  assert (sub:forall t,l<=t<=r -> C (P t)).
  { intros t ht. apply un. left. apply trace. now exists t. }
  assert (mem:A (d,0)) by (apply trace;exists a;auto).
  destruct (proj2 reg _ ha) as (dx & dy & (vx & vy) & speed).
  pose proof (intrinsic_transverse C good P l r lr reg sub a ha d hd hit dy vy) as ny.
  apply NNPP. intro endpoint.
  assert (orient:exists v,v*v=1 /\ forall t,l<=t<=r -> 0<=v*(t-a)).
  { destruct (Req_dec a r).
    - exists (-1). split; [ring|intros;lra].
    - exists 1. split; [ring|intros;lra]. }
  destruct orient as (v & pv & side).
  assert (zero:Y P a=0) by (unfold Y;now rewrite hit).
  destruct (one_sided_sign _ a dy zero vy ny v) as (e & pe & loc).
  assert (unique:forall t,l<=t<=r -> P t=(d,0) -> t=a).
  { intros t ht atHit. apply arc;[assumption|assumption|congruence]. }
  destruct (inside_chart d _ _ _ reg a unique e pe) as (u & pu & focus).
  destruct (other_components_away B tail d (dis _ mem)) as (f & pf & away).
  assert (unit:(-v*signY dy)*(-v*signY dy)=1).
  { replace ((-v*signY dy)*(-v*signY dy)) with (v*v*(signY dy*signY dy)) by ring.
    rewrite pv,signY_sq. ring. }
  destruct (both_sides_intrinsic C good _ hd (proj2 (un _) (or_introl mem))
    _ (Rmin_pos _ _ pu pf) _ unit) as (z & cz & near & opposite).
  destruct (proj1 (un _) cz) as [az|bz].
  - destruct (proj1 (trace _) az) as (t & ht & ->).
    specialize (loc t (focus _ ht (Rlt_le_trans _ _ _ near (Rmin_l _ _))) (side _ ht)).
    unfold Y in loc. nra.
  - specialize (away _ bz). pose proof (Rmin_r u f). lra.
Qed.
