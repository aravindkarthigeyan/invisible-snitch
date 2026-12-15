(** A physical first cut for any family containing a loop. In a single
    rotated frame, every forward crossing is transverse. Stop at the
    nearest crossing belonging to the selected subfamily, then wait
    for one unit of radial expansion. *)
From Coq Require Import Reals Psatz Field List.
From Snitch Require Export AlignRay FirstCut.
From Snitch Require Import Speed Uniqueness.
Local Open Scope R_scope.

(** Recover a two-sided parameter interval. No choice of a new
    parametrization of the surviving curve is needed in this lemma. *)
Lemma axis_chart C (good:GoodFamily 0 C) r (hr:0<r) (hit:C (r,0)) :
  exists (P:Path) t dx dy delta,
      Velocity P t dx dy /\ dy<>0 /\ X P t=r /\ Y P t=0 /\
      0<delta /\ (forall u,Rabs (u-t)<delta -> C (X P u,Y P u)).
Proof.
  induction good as [C no|A B C hA ho hB ih disj un].
  - contradiction (no _ hit).
  - destruct (proj1 (un _) hit) as [inA|inB].
    + destruct hA as [P [l [b [hl [lb [hb [reg [kind [cover [nl [nb tr]]]]]]]]]]].
      destruct (proj1 (cover _) inA) as [t [ht eq]].
      assert (ray:OnRay 0 (P t)).
      { rewrite <-eq. unfold OnRay. cbn. split;lra. }
      assert (inner:l<t<b).
      { destruct (Req_dec t l), (Req_dec t b); subst; try contradiction; lra. }
      destruct (tr _ ht ray) as [dx [dy [vel nz]]].
      exists P,t,dx,dy,(Rmin (t-l) (b-t)).
      split; [exact vel|]. split; [lra|]. split; [unfold X;now rewrite <-eq|].
      split; [unfold Y;now rewrite <-eq|]. split; [apply Rmin_pos;lra|].
      intros u hu. apply un. left. apply cover. exists u.
      split.
      * apply Rabs_def2 in hu. pose proof (Rmin_l (t-l) (b-t)).
        pose proof (Rmin_r (t-l) (b-t)). lra.
      * unfold X,Y. destruct (P u). reflexivity.
    + destruct (ih inB) as [P [t [dx [dy [d [vel [nz [x [y [pos cv]]]]]]]]]].
      exists P,t,dx,dy,d. split; [exact vel|]. split; [exact nz|].
      split; [exact x|]. split; [exact y|]. split; [exact pos|].
      intros u hu. apply un. right. exact (cv _ hu).
Qed.

(** The full stage, including the wait, cannot take additional labels
    after the straight segment finishes. *)
Lemma run_wait_hit_iff p (hp:(2<=p)%nat) T (ht:0<=T) z :
    (exists S b, b<=T+1/normalized p /\
      FirstHit (normalized p) (runWait T) S z b) <-> struck p T z.
Proof.
  pose proof (normalized_range _ hp) as hv.
  assert (pt:0<1/normalized p) by (apply Rdiv_lt_0_compat;lra).
  split.
  - intros [S [b [hb hit]]]. apply Classical_Prop.NNPP. intro ns.
    destruct (run_wait_survivor _ hp _ ht _ ns) as [U [i [cu [nu [du _]]]]].
    pose proof (proj1 (run_wait_stage p hp T ht (fun _=>False))) as adm.
    exact (cannot_avoid_hit _ _ _ _ _ _ _ (Rlt_le _ _ (proj1 hv)) adm hb hit i
      (fun t h=>cu t ltac:(lra)) (fun t h=>du t ltac:(lra)) (fun t h=>nu t ltac:(lra))).
  - intro hz. destruct (proj2 (straight_hit_iff _ hp _ ht z) hz) as [S [b [hb hit]]].
    exists S,b. split; [lra|]. apply hit_in_first_stage;assumption.
Qed.

Record CutResult (p:nat) (C D:Family) (r:R) : Prop := {
  chosen_positive : 0<r;
  chosen_member : D (r,0);
  chosen_first : forall x,0<x -> D (x,0) -> r<=x;
  cut_transverse : GoodFamily 0 C;
  cut_crossings : exists L:list Point,NoDup L /\ forall z,In z L <-> C z /\ OnRay 0 z;
  cut_stage : Stage (normalized p) C (postWait p (cutTime p r) C)
    (runWait (cutTime p r)) (cutTime p r+1/normalized p);
  chosen_hit : FirstHit (normalized p) (runWait (cutTime p r))
      (flee_right (normalized p) r) (r,0) (cutTime p r);
  chosen_only : forall z,D z ->
    ((exists S b,b<=cutTime p r+1/normalized p /\
       FirstHit (normalized p) (runWait (cutTime p r)) S z b) <-> z=(r,0));
  cut_plus : CutLimit p C r 1;
  cut_minus : CutLimit p C r (-1);
  cut_distinct : cut_end (normalized p) 1<>cut_end (normalized p) (-1);
  cut_distance : sqdist (cut_end (normalized p) 1) (cut_end (normalized p) (-1))
                 =4*(1-(normalized p)^2)
}.

Theorem cut_from_axis p (hp:(2<=p)%nat) C D (sub:forall z,D z -> C z)
    (avoids:~C origin) (good:GoodFamily 0 C) r (hr:0<r)
    (member:D (r,0)) (least:forall x,0<x -> D (x,0) -> r<=x) :
    CutResult p C D r.
Proof.
  destruct (axis_chart _ good r hr (sub _ member)) as
      [P [t [dx [dy [delta [[hx hy] [ny [ex [ey [pd cv]]]]]]]]]].
  pose proof (first_cut p hp C (X P) (Y P) t dx dy hx hy ny ey
      ltac:(lra) delta pd cv) as direct.
  cbv zeta in direct. rewrite ex in direct.
  destruct direct as [stage [hit [plus [minus [ne dist]]]]].
  constructor; try assumption.
  - exact (crossings_exact _ _ good).
  - intros [x y] dz. rewrite (run_wait_hit_iff p hp _ (Rlt_le _ _ (cutTime_pos _ hp _ hr))).
    unfold struck,cutTime. cbn [fst snd]. pose proof (normalized_range _ hp).
    rewrite (retime_cancel (1-normalized p) r ltac:(lra)). split.
    + intros [-> ab].
      assert (x<>0) by (intro e;subst x;apply avoids;exact (sub _ dz)).
      specialize (least x ltac:(lra) dz). f_equal. lra.
    + intro e. injection e as ex' ey'. split;lra.
Qed.

(** Take D to be the union of the loops. Earlier hits of other components
    are allowed, and exactly one label of D is caught by this prefix. *)
Theorem first_loop_cut p (hp:(2<=p)%nat) C (hc:FamilyOfCurves C) (D:Family)
    (sub:forall z,D z -> C z) (hd:ContainsLoop D) :
    exists c d r,c*c+d*d=1 /\ CutResult p (Image 1 c d C) (Image 1 c d D) r.
Proof.
  destruct (loop_axis _ hc D sub hd) as [c [d [r [rot [good [hr [mem least]]]]]]].
  exists c,d,r. split; [exact rot|]. apply (cut_from_axis p hp); try assumption.
  - intros z [x [dx ->]]. exists x. split; [exact (sub _ dx)|reflexivity].
  - exact (curves_exclude_origin _ (rotate_family c d rot C hc)).
Qed.

(** Translate the selected prefix and first hit back to the initial
    coordinates. The same rotation applies to every survivor. *)
Theorem first_loop_stage p (hp:(2<=p)%nat) C (hc:FamilyOfCurves C) (D:Family)
    (sub:forall z,D z -> C z) (hd:ContainsLoop D) :
  exists c d r,c*c+d*d=1 /\ CutResult p (Image 1 c d C) (Image 1 c d D) r /\
    let v:=normalized p in let T:=cutTime p r in
    let H:=similar_path 1 c (-d) (runWait T) in
    Stage v C (Image 1 c (-d) (postWait p T (Image 1 c d C))) H (T+1/v) /\
    D (similarity 1 c (-d) (r,0)) /\
    FirstHit v H (similar_path 1 c (-d) (flee_right v r)) (similarity 1 c (-d) (r,0)) T.
Proof.
  destruct (first_loop_cut _ hp _ hc _ sub hd) as [c [d [r [rot cut]]]].
  exists c,d,r. split; [exact rot|]. split; [exact cut|]. cbv zeta.
  assert (back:c*c+ -d* -d=1) by nra.
  split.
  - apply (stage_rotated_preimage _ _ _ _ _ _ _ back). rewrite Ropp_involutive.
    exact (cut_stage _ _ _ _ cut).
  - split.
    + destruct (chosen_member _ _ _ _ cut) as [x [dx eq]].
      rewrite eq.
      pose proof (similarity_undo 1 c (-d) Rlt_0_1 back x) as inv.
      rewrite Rinv_1,Ropp_involutive in inv. now rewrite inv.
    + pose proof (similar_hit _ _ _ Rlt_0_1 back _ _ _ _ _ (chosen_hit _ _ _ _ cut)) as h.
      now rewrite Rmult_1_l in h.
Qed.
