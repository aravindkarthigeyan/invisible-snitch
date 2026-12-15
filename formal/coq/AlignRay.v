(** Turn a regular slope into the forward axis. The output uses one
    rotation of the original coordinates, including the preliminary
    frame used in the proof that a loop spans an interval of bearings. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export LoopRay.
Local Open Scope R_scope.

Lemma axis_frame t : exists a b,0<a /\ b= -a*t /\ a*a+b*b=1.
Proof.
  set (q:=sqrt (1+t*t)).
  assert (pq:0<q) by (apply sqrt_lt_R0;nra).
  assert (sq:q*q=1+t*t) by (apply sqrt_def;nra).
  exists (/q),(-(/q)*t). split; [apply Rinv_0_lt_compat;exact pq|].
  split; [reflexivity|]. field_simplify_eq;nra.
Qed.

Section Straightening.
Variables t a b:R.
Hypotheses (ha:0<a) (hb:b= -a*t) (rot:a*a+b*b=1).

Lemma axis_fst z (eq:snd z=t*fst z) :
    a*fst (similarity 1 a b z)=fst z.
Proof.
  unfold similarity. cbn [fst]. rewrite eq.
  replace (a*(1*(a*fst z-b*(t*fst z)))) with ((a*a+b*b)*fst z)
    by (rewrite hb;ring).
  rewrite rot. ring.
Qed.

Lemma axis_equiv z : OnRay 0 (similarity 1 a b z) <-> OnRay t z.
Proof.
  split.
  - intros [pos eq].
    assert (e:snd z=t*fst z).
    { unfold similarity in eq. cbn [fst snd] in eq.
      rewrite hb in eq. apply Rmult_eq_reg_l with a; nra. }
    split; [pose proof (axis_fst z e); nra|exact e].
  - intros [pos eq]. split; [pose proof (axis_fst z eq);nra|].
    unfold similarity. cbn [fst snd]. rewrite eq,hb. ring.
Qed.

Lemma axis_component A (h:GoodDirection A t) :
  GoodDirection (Image 1 a b A) 0.
Proof.
  destruct h as [P [l [r [hl [lr [hr [reg [kind [im [nl [nr tr]]]]]]]]]]].
  exists (fun x=>similarity 1 a b (P x)),l,r.
  split; [exact hl|]. split; [exact lr|]. split; [exact hr|].
  split; [exact (transformed_param _ _ _ Rlt_0_1 rot _ _ _ reg)|]. split.
  - destruct kind as [arc|[loop per]].
    + left. intros u v hu hv e. exact (arc _ _ hu hv
        (similarity_injective _ _ _ Rlt_0_1 rot _ _ e)).
    + right. split.
      * intros u v hu hv e. exact (loop _ _ hu hv
          (similarity_injective _ _ _ Rlt_0_1 rot _ _ e)).
      * intros x hx h' . now rewrite per.
  - split.
    + intro z. split.
      * intros [w [hw ->]]. destruct (proj1 (im _) hw) as [x [hx ->]].
        exists x. now split.
      * intros [x [hx ->]]. exists (P x). split; [apply im;now exists x|reflexivity].
    + split; [now rewrite axis_equiv|]. split; [now rewrite axis_equiv|].
      intros x hx hR. apply axis_equiv in hR.
      destruct (tr x hx hR) as [dx [dy [[dh dk] nz]]].
      exists (1*(a*dx-b*dy)),(1*(b*dx+a*dy)).
      split.
      * split.
        -- exact (derivable_pt_lim_scal _ 1 _ _ (derivable_pt_lim_minus _ _ _ _ _
                    (derivable_pt_lim_scal _ a _ _ dh) (derivable_pt_lim_scal _ b _ _ dk))).
        -- exact (derivable_pt_lim_scal _ 1 _ _ (derivable_pt_lim_plus _ _ _ _ _
                    (derivable_pt_lim_scal _ b _ _ dh) (derivable_pt_lim_scal _ a _ _ dk))).
      * rewrite hb. intro bad. apply nz. apply Rmult_eq_reg_l with a; nra.
Qed.

Lemma axis_family C (h:GoodFamily t C) : GoodFamily 0 (Image 1 a b C).
Proof.
  induction h as [C empty|A B C hA ho hB ih disj un].
  - apply empty_good. intros z [w [hw _]]. exact (empty _ hw).
  - apply (add_good 0 (Image 1 a b A) (Image 1 a b B)).
    + apply axis_component. exact hA.
    + intros [z [hz eq]]. apply ho.
      assert (e:similarity 1 a b origin=origin) by
        (unfold similarity,origin;cbn;f_equal;ring).
      replace origin with z; [exact hz|].
      apply (similarity_injective _ _ _ Rlt_0_1 rot). now rewrite e.
    + exact ih.
    + intros z [x [hx ->]] [y [hy eq]].
      apply (similarity_injective _ _ _ Rlt_0_1 rot) in eq. subst y. exact (disj _ hx hy).
    + intro z. split.
      * intros [x [hx eq]]. destruct (proj1 (un x) hx) as [h|h].
        -- left. now exists x.
        -- right. now exists x.
      * intros [[x [hx eq]]|[x [hx eq]]]; exists x;split; [apply un;now left|exact eq|apply un;now right|exact eq].
Qed.
End Straightening.

Lemma rotation_compose a b c d z :
   similarity 1 a b (similarity 1 c d z)=similarity 1 (a*c-b*d) (b*c+a*d) z.
Proof. unfold similarity. cbn. f_equal; ring. Qed.

Lemma rotation_images a b c d C z :
    Image 1 a b (Image 1 c d C) z <-> Image 1 (a*c-b*d) (b*c+a*d) C z.
Proof.
  split.
  - intros [y [[x [hx ->]] ->]]. exists x. split; [exact hx|apply rotation_compose].
  - intros [x [hx ->]]. exists (similarity 1 c d x).
    split; [now exists x|symmetry;apply rotation_compose].
Qed.

Lemma good_ext t C (D:Family) (hc:GoodFamily t C) (eq:forall z,C z <-> D z) :
    GoodFamily t D.
Proof.
  destruct hc as [C empty|A B C hA ho hB disj un].
  - apply empty_good. intro z. rewrite <-eq. apply empty.
  - apply (add_good t A B D); try assumption. intro z. rewrite <-eq. apply un.
Qed.

Theorem loop_axis C (hc:FamilyOfCurves C) (D:Family)
    (sub:forall z,D z -> C z) (hd:ContainsLoop D) :
  exists c d r,c*c+d*d=1 /\ GoodFamily 0 (Image 1 c d C) /\
    0<r /\ Image 1 c d D (r,0) /\
    forall x,0<x -> Image 1 c d D (x,0) -> r<=x.
Proof.
  destruct (loop_ray_exists _ hc _ sub hd) as [c [d [t [rot [good [z [dz [oz mn]]]]]]]].
  destruct (axis_frame t) as [a [b [ha [hb turn]]]].
  exists (a*c-b*d),(b*c+a*d),(fst (similarity 1 a b z)).
  split.
  - replace ((a*c-b*d)*(a*c-b*d)+(b*c+a*d)*(b*c+a*d))
      with ((a*a+b*b)*(c*c+d*d)) by ring.
    rewrite turn,rot. ring.
  - split.
    + exact (good_ext _ _ _ (axis_family t a b ha hb turn _ good) (rotation_images a b c d C)).
    + destruct (proj2 (axis_equiv _ _ _ ha hb turn z) oz) as [pos eq].
      split; [exact pos|]. split.
      * apply rotation_images. exists z. split; [exact dz|].
        rewrite Rmult_0_l in eq. rewrite <-eq. destruct (similarity 1 a b z). reflexivity.
      * intros x hx hx'. apply rotation_images in hx'.
        destruct hx' as [y [dy ey]].
        assert (oy:OnRay t y).
        { apply (proj1 (axis_equiv _ _ _ ha hb turn y)). rewrite <-ey.
          unfold OnRay. cbn. split;lra. }
        pose proof (proj1 (mn y dy oy)) as xy.
        pose proof (axis_fst _ _ _ hb turn z (proj2 oz)) as hz.
        pose proof (axis_fst _ _ _ hb turn y (proj2 oy)) as hy.
        rewrite <-ey in hy. cbn [fst] in hy. apply (Rmult_le_reg_l a);lra.
Qed.
