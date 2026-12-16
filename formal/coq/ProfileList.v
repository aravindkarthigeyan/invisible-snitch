(** Turn a family of disjoint smooth data arcs into one finite list of
    regular profiles on the closed unit interval. Each parametrization
    is the affine restriction of an arc with smooth open extensions. *)
From Coq Require Import Reals Psatz Field List.
From Snitch Require Export SurgeryPieces.
From Snitch Require Import Initial ArcGraph InverseSmooth.
Local Open Scope R_scope.

Definition unit_arc (P:Path) (l r:R) : FarArc :=
  {| ax:=fun t=>X P (l+(r-l)*t); ay:=fun t=>Y P (l+(r-l)*t) |}.

Definition SmoothArc (A:FarArc) :=
  exists (P:Path) l r,0<l /\ l<r /\ r<1 /\ RegularParam l r P /\
    IsArc l r P /\ A=unit_arc P l r.

Definition SmoothList (L:list FarArc) :=
  NoDup L /\
  (forall A,In A L -> SmoothArc A) /\
  (forall A B,In A L -> In B L -> A<>B ->
    forall u v,0<=u<=1 -> 0<=v<=1 -> (ax A u,ay A u)<>(ax B v,ay B v)).

Definition unit_trace (A:FarArc) (z:Point) :=
  exists t,0<=t<=1 /\ z=(ax A t,ay A t).

Lemma unit_affine_deriv l r t :
    derivable_pt_lim (fun u=>l+(r-l)*u) t (r-l).
Proof.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const l t)
    (derivable_pt_lim_scal id (r-l) t 1 (derivable_pt_lim_id t))) as dh.
  rewrite Rplus_0_l,Rmult_1_r in dh. exact dh.
Qed.

Lemma unit_affine_norm l r (hl:0<l) (lr:l<r) (hr:r<1)
    j f (smooth:Corder j f) :
    finite_norm j (fun t=>f (l+(r-l)*t)).
Proof.
  assert (range:forall t,0<=t<=1 -> 0<l+(r-l)*t<1)
    by (intros t ht;split;nra).
  revert f smooth. induction j; intros f smooth.
  - apply compact_small_zero. intros t ht.
    exact (continuity_pt_comp _ _ _ (cont_d _ _ _ (unit_affine_deriv l r t))
      (corder_cont _ _ smooth _ (range t ht))).
  - destruct (IHj f (corder_drop _ _ smooth)) as [M small].
    destruct (proj2 smooth) as [d [der order]].
    destruct (IHj d order) as [K bound].
    exists (Rmax M (Rabs (r-l)*K)). split.
    + exact (sm_head _ _ _ (small_increase _ _ _ _ small (Rmax_l _ _))).
    + exists (fun t=>(r-l)*d (l+(r-l)*t)). split.
      * intros t ht. rewrite Rmult_comm.
        exact (derivable_pt_lim_comp _ _ _ _ _ (unit_affine_deriv l r t)
          (der _ (range t ht))).
      * exact (small_increase _ _ _ _ (sm_scale _ _ _ _ bound) (Rmax_r _ _)).
Qed.

Lemma unit_arc_value P l r t :
  (ax (unit_arc P l r) t,ay (unit_arc P l r) t)=P (l+(r-l)*t).
Proof. symmetry. apply surjective_pairing. Qed.

Lemma smooth_arc_velocity A (smooth:SmoothArc A) t (ht:0<=t<=1) :
    exists dx dy,derivable_pt_lim (ax A) t dx /\
        derivable_pt_lim (ay A) t dy /\ 0<dx*dx+dy*dy.
Proof.
  destruct smooth as (P & l & r & hl & lr & hr & reg & arc & ->).
  destruct (proj2 reg (l+(r-l)*t) ltac:(split;nra))
    as (u & v & [ux vy] & pos).
  exists (u*(r-l)),(v*(r-l)).
  split; [exact (derivable_pt_lim_comp _ _ _ _ _ (unit_affine_deriv l r t) ux)|].
  split; [exact (derivable_pt_lim_comp _ _ _ _ _ (unit_affine_deriv l r t) vy)|].
  replace (u*(r-l)*(u*(r-l))+v*(r-l)*(v*(r-l)))
    with ((u*u+v*v)*(r-l)^2) by ring.
  apply Rmult_lt_0_compat; [exact pos|nra].
Qed.

Lemma smooth_arc_injective A (smooth:SmoothArc A) u v
    (hu:0<=u<=1) (hv:0<=v<=1)
    (eq:(ax A u,ay A u)=(ax A v,ay A v)) : u=v.
Proof.
  destruct smooth as (P & l & r & hl & lr & hr & reg & arc & ->).
  rewrite !unit_arc_value in eq.
  pose proof (arc (l+(r-l)*u) (l+(r-l)*v) ltac:(split;nra) ltac:(split;nra) eq). nra.
Qed.

Theorem smooth_list_frames j L (smooth:SmoothList L) : InitialFrames j L.
Proof.
  destruct smooth as (nd & arcs & disj). split;[exact nd|]. split.
  - intros A hin. pose proof (arcs A hin) as sm.
    pose proof (smooth_arc_velocity _ sm 0 ltac:(lra)) as vel.
    destruct sm as (P & l & r & hl & lr & hr & reg & arc & ->).
    destruct (proj1 reg j) as [hx hy]. split.
    + exact (unit_affine_norm _ _ hl lr hr _ _ hx).
    + split;[exact (unit_affine_norm _ _ hl lr hr _ _ hy)|exact vel].
  - intros A B ha hb ne. exact (disj A B ha hb ne 0 0 ltac:(lra) ltac:(lra)).
Qed.

Lemma trace_to_unit (A:Family) (h:ArcTrace A) :
    exists a,SmoothArc a /\ forall z,unit_trace a z <-> A z.
Proof.
  destruct h as (P & l & r & hl & lr & hr & reg & arc & trace).
  exists (unit_arc P l r). split.
  - exists P,l,r. tauto.
  - intro z. rewrite trace. split.
    + intros (t & ht & ->). exists (l+(r-l)*t). split;[split;nra|apply unit_arc_value].
    + intros (x & hx & ->). exists ((x-l)/(r-l)).
      assert (eq:l+(r-l)*((x-l)/(r-l))=x) by (field;lra).
      split;[split;nra|now rewrite unit_arc_value,eq].
Qed.

Lemma far_unit L z :
    far_family 0 L z <-> exists A,In A L /\ unit_trace A z.
Proof.
  split; intros (A & mem & u & hu & eq); exists A; split; [assumption| |assumption|];
    exists u; split; [assumption| |assumption|].
  - now rewrite Rplus_0_l in eq.
  - now rewrite Rplus_0_l.
Qed.

Lemma smooth_list_cons A L (sm:SmoothArc A) (tail:SmoothList L)
    (sep:forall z,unit_trace A z -> ~far_family 0 L z) :
    SmoothList (A::L).
Proof.
  destruct tail as (nd & arcs & distinct).
  assert (disjoint:forall B,In B L -> forall u v,0<=u<=1 -> 0<=v<=1 ->
      (ax A u,ay A u)<>(ax B v,ay B v)).
  { intros B b u v hu hv eq.
    apply (sep (ax A u,ay A u)); [now exists u|].
    apply far_unit. exists B. split;[exact b|now exists v]. }
  split.
  - constructor; [|exact nd]. intro mem.
    exact (disjoint A mem 0 0 ltac:(lra) ltac:(lra) eq_refl).
  - split; [intros B [<-|b];auto|].
    intros B C [<-|b] [<-|c] ne u v hu hv.
    + contradiction.
    + exact (disjoint C c u v hu hv).
    + intro eq. exact (disjoint B b v u hv hu (eq_sym eq)).
    + exact (distinct B C b c ne u v hu hv).
Qed.

Lemma profile_injective p (hp:(2<=p)%nat) m (hm:0<m) z w
    (eq:profile p m z=profile p m w) : long_data p z=long_data p w.
Proof.
  unfold profile in eq. destruct (long_data p z) as [x y],(long_data p w) as [s t].
  cbn [fst snd] in eq. injection eq as ey ex.
  pose proof (normalized_range p hp) as hv.
  f_equal.
  - apply Rmult_eq_reg_l with m;[|lra].
    apply Rmult_eq_reg_r with (/(1-normalized p)); [exact ex|apply Rinv_neq_0_compat;lra].
  - apply Rmult_eq_reg_l with (-m);[exact ey|lra].
Qed.

Lemma list_image_cons p (hp:(2<=p)%nat) m (hm:0<m) E A B
    (sp:SplitFamily E A B)
    (inj:forall x y,E x -> E y -> long_data p x=long_data p y -> x=y)
    (head:ArcTrace (fun w=>exists z,A z /\ w=profile p m z)) K
    (tail:Profiles p B m K) (sk:SmoothList K) :
    exists L,Profiles p E m L /\ SmoothList L.
Proof.
  destruct (trace_to_unit _ head) as (a & sm & trace).
  destruct sp as [sep union]. destruct tail as [_ tail].
  exists (a::K). split.
  - split; [exact hm|]. intro w. rewrite far_unit. split.
    + intros (x & [<-|xin] & hx).
      * apply trace in hx. destruct hx as (z & az & eq).
        exists z. split; [apply union;now left|exact eq].
      * assert (hw:far_family 0 K w) by (apply far_unit;now exists x).
        apply tail in hw. destruct hw as (z & bz & eq).
        exists z. split; [apply union;now right|exact eq].
    + intros (z & ez & eq). apply union in ez. destruct ez as [az|bz].
      * exists a. split; [now left|apply trace;now exists z].
      * assert (hw:far_family 0 K w) by (apply tail;now exists z).
        apply far_unit in hw. destruct hw as (x & xin & hx).
        exists x. split; [now right|exact hx].
  - apply smooth_list_cons; [exact sm|exact sk|].
    intros w aw bw. apply trace in aw. apply tail in bw.
    destruct aw as (z & az & ->),bw as (y & by' & eq).
    assert (z=y).
    { apply inj; [apply union;now left|apply union;now right|].
      exact (profile_injective _ hp _ hm _ _ eq). }
    subst y. exact (sep z az by').
Qed.

(** Each component may use facts about its complement. In the recursive
    call that complement includes the current head of the decomposition. *)
Theorem profile_list p (hp:(2<=p)%nat) E D (dec:Decomposition O E D) m (hm:0<m)
    (inj:forall x y,E x -> E y -> long_data p x=long_data p y -> x=y)
    (components:forall A B,FamilyOfCurves B -> SplitFamily E A B -> ArcTrace A ->
      ArcTrace (fun w=>exists z,A z /\ w=profile p m z)) :
    exists L,Profiles p E m L /\ SmoothList L /\ InitialFrames (p+3) L.
Proof.
  remember O as n eqn:hz in dec.
  induction dec as [E empty|n A B E D P l r bounds reg arc trace avoids rest ih sep union|];
    [| |discriminate].
  - assert (sm:SmoothList nil).
    { split; [constructor|]. split; [intros A h|intros A B h];contradiction. }
    exists nil. split; [|exact (conj sm (smooth_list_frames _ _ sm))].
    split; [exact hm|]. intro w. split.
    + intros (a & mem & _). contradiction.
    + intros (z & ez & _). exact (False_rect _ (empty z ez)).
  - assert (sp:SplitFamily E A B) by (split;assumption).
    assert (art:ArcTrace A) by (exists P,l,r;tauto).
    pose proof (components A B (proj1 (decomposition_facts _ _ _ rest)) sp art) as head.
    assert (injB:forall x y,B x -> B y -> long_data p x=long_data p y -> x=y).
    { intros x y bx by'. apply inj;apply union;now right. }
    assert (compB:forall X Y,FamilyOfCurves Y -> SplitFamily B X Y -> ArcTrace X ->
      ArcTrace (fun w=>exists z,X z /\ w=profile p m z)).
    { intros X Y famY [disj inner] arcX.
      assert (fam:FamilyOfCurves (fun z=>A z \/ Y z)).
      { apply (add_curve A Y); [exact (traced_arc_component A art)|exact avoids|exact famY| |intro z;tauto].
        intros z az yz. apply (sep z az),inner. now right. }
      apply (components X _ fam);[|exact arcX].
      split.
      + intros z xz [az|yz].
        * apply (sep z az),inner. now left.
        * exact (disj z xz yz).
      + intro z. rewrite union,inner. tauto. }
    destruct (ih hz injB compB) as (K & tail & sk & _).
    destruct (list_image_cons p hp m hm E A B sp inj head K tail sk)
      as (L & images & sm).
    exists L. exact (conj images (conj sm (smooth_list_frames _ _ sm))).
Qed.
