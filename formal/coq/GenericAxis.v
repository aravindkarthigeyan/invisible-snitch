(** A finite collection of nonzero vectors admits one linear
    projection bounded away from zero on all of them. Apply this
    simultaneously to initial tangents and basepoint differences,
    as needed for the shortening argument in curves.tex. *)
From Coq Require Import Reals Psatz Field List.
From Snitch Require Import Model AnalysisBase FarArcs.
Local Open Scope R_scope.

Definition ordinate (k:R) (P:Point) := snd P+k*fst P.

(** A slope larger than every excluded slope will do. The formula
    for the cutoff also works when a vector is vertical, since a
    vertical nonzero vector excludes no slope. *)
Lemma slope_threshold (L:list Point) :
    exists K:R,forall k, K<k -> forall P,In P L -> P<>origin -> ordinate k P<>0.
Proof.
  induction L as [|[x y] L ih].
  - exists 0. intros k hk P h. contradiction.
  - destruct ih as [K good].
    exists (Rmax K (-y/x)). intros k hk P h ne.
    destruct h as [<-|h].
    + unfold ordinate. cbn [fst snd]. intro eq.
      destruct (Req_dec x 0) as [same|nz].
      * subst x. apply ne. unfold origin. f_equal; nra.
      * assert (bad:k= -y/x).
        { apply Rmult_eq_reg_r with x; [|exact nz].
          replace (-y/x*x) with (-y) by (field;exact nz). lra. }
        pose proof (Rmax_r K (-y/x)). lra.
    + refine (good k _ P h ne). pose proof (Rmax_l K (-y/x)). lra.
Qed.

Lemma slope_margin k (L:list Point)
    (nonzero:forall P,In P L -> P<>origin -> ordinate k P<>0) :
    exists gap:R,0<gap /\ forall P,In P L -> P<>origin -> gap<=Rabs (ordinate k P).
Proof.
  induction L as [|P L ih].
  - exists 1. split; [lra|intros Q h;contradiction].
  - destruct (ih (fun Q h=>nonzero _ (or_intror h))) as [g [pg lower]].
    destruct (Req_dec (ordinate k P) 0) as [eq|ne].
    + exists g. split; [exact pg|].
      intros Q [<-|h] nz.
      * exfalso. exact (nonzero P (or_introl eq_refl) nz eq).
      * exact (lower _ h nz).
    + exists (Rmin g (Rabs (ordinate k P))).
      split; [apply Rmin_glb_lt; [exact pg|exact (Rabs_pos_lt _ ne)]|].
      intros Q [<-|h] nz.
      * apply Rmin_r.
      * eapply Rle_trans; [apply Rmin_l|exact (lower _ h nz)].
Qed.

Definition displacement (P Q:Point) := (fst P-fst Q,snd P-snd Q).

Theorem generic_shear {I:Type} (L:list I) (base tangent:I->Point)
    (reg:forall A,In A L -> tangent A<>origin)
    (sep:forall A B,In A L -> In B L -> A<>B -> base A<>base B) :
    exists k gap:R, 0<gap /\
      (forall A,In A L -> gap<=Rabs (ordinate k (tangent A))) /\
      (forall A B,In A L -> In B L -> A<>B ->
         gap<=Rabs (ordinate k (base A)-ordinate k (base B))).
Proof.
  set (D:=fun A=>map (fun B=>displacement (base A) (base B)) L).
  set (V:=map tangent L ++ flat_map D L).
  destruct (slope_threshold V) as [K good].
  set (k:=K+1).
  destruct (slope_margin k V (good k ltac:(unfold k;lra))) as [gap [hg safe]].
  exists k,gap. split; [exact hg|]. split.
  - intros A ha. apply safe; [|apply reg;assumption].
    unfold V. apply in_or_app. left. apply in_map. assumption.
  - intros A B ha hb ne.
    replace (ordinate k (base A)-ordinate k (base B))
       with (ordinate k (displacement (base A) (base B)))
       by (unfold ordinate,displacement;cbn [fst snd];ring).
    apply safe.
    + unfold V. apply in_or_app. right. apply in_flat_map.
      exists A. split; [exact ha|]. unfold D.
      apply in_map_iff. exists B. split; [reflexivity|exact hb].
    + intro eq. apply (sep A B ha hb ne).
      destruct (base A) as [x y],(base B) as [u v].
      unfold displacement,origin in eq. cbn [fst snd] in eq.
      inversion eq. f_equal; lra.
Qed.

(** Normalization turns the same projection into the second coordinate
    of a rotation, with the margin multiplied by a positive factor. *)
Theorem generic_axis {I:Type} (L:list I) (base tangent:I->Point)
    (reg:forall A,In A L -> tangent A<>origin)
    (sep:forall A B,In A L -> In B L -> A<>B -> base A<>base B) :
    exists c d gap:R, c*c+d*d=1 /\ 0<gap /\
      (forall A,In A L -> gap<=Rabs (d*fst (tangent A)+c*snd (tangent A))) /\
      (forall A B,In A L -> In B L -> A<>B ->
        gap<=Rabs ((d*fst (base A)+c*snd (base A))-(d*fst (base B)+c*snd (base B)))).
Proof.
  destruct (generic_shear L base tangent reg sep) as [k [g [pg [dt dp]]]].
  set (r:=sqrt (1+k*k)).
  assert (pr:0<r) by (apply sqrt_lt_R0;nra).
  assert (rr:r*r=1+k*k) by (apply sqrt_def;nra).
  set (c:=/r).
  assert (pc:0<c) by (apply Rinv_0_lt_compat; exact pr).
  exists c,(c*k),(c*g).
  split.
  - replace (c*c+c*k*(c*k)) with (c*c*(1+k*k)) by ring.
    rewrite <-rr. unfold c. field;lra.
  - split; [exact (Rmult_lt_0_compat _ _ pc pg)|].
    assert (eq:forall P,c*k*fst P+c*snd P=c*ordinate k P)
       by (intro P; unfold ordinate;ring).
    split.
    + intros A ha. rewrite eq,Rabs_mult,(Rabs_pos_eq c) by lra.
      apply Rmult_le_compat_l; [lra|now apply dt].
    + intros A B ha hb ne. rewrite !eq,<-Rmult_minus_distr_l,Rabs_mult,
        (Rabs_pos_eq c) by lra.
      apply Rmult_le_compat_l; [lra|exact (dp A B ha hb ne)].
Qed.

Definition shear_arc (k:R) (A:FarArc) : FarArc :=
  {|ax:=ax A;ay:=fun x=>ay A x+k*ax A x|}.

Theorem generic_far_shear (L:list FarArc)
    (reg:forall A,In A L -> exists dx dy,derivable_pt_lim (ax A) 0 dx /\
       derivable_pt_lim (ay A) 0 dy /\ 0<dx*dx+dy*dy)
    (sep:forall A B,In A L -> In B L -> A<>B -> (ax A 0,ay A 0)<>(ax B 0,ay B 0)) :
    exists k gap:R,0<gap /\
      (forall A,In A L -> exists dx dy,derivable_pt_lim (ax A) 0 dx /\
         derivable_pt_lim (ay A) 0 dy /\ gap<=Rabs (dy+k*dx)) /\
      (forall A B,In A L -> In B L -> A<>B ->
         gap<=Rabs ((ay A 0+k*ax A 0)-(ay B 0+k*ax B 0))).
Proof.
  set (base:=fun A=>(ax A 0,ay A 0)).
  set (tan:=fun A=>(diff (ax A) 0,diff (ay A) 0)).
  assert (nz:forall A,In A L -> tan A<>origin).
  { intros A ha. destruct (reg A ha) as [dx [dy [hx [hy hp]]]].
    unfold tan,origin. rewrite (diff_eq _ _ _ hx),(diff_eq _ _ _ hy).
    intro eq. inversion eq. nra. }
  destruct (generic_shear L base tan nz sep) as [k [g [pg [gt gp]]]].
  exists k,g. split; [exact pg|]. split; [|exact gp].
  intros A ha. destruct (reg A ha) as [dx [dy [hx [hy hp]]]].
  exists dx,dy. split; [exact hx|]. split; [exact hy|].
  specialize (gt A ha). unfold tan in gt.
  rewrite (diff_eq _ _ _ hx),(diff_eq _ _ _ hy) in gt. exact gt.
Qed.

Lemma shear_no_dup k (L:list FarArc) (nd:NoDup L)
    (sep:forall A B,In A L -> In B L -> A<>B ->
      ay (shear_arc k A) 0<>ay (shear_arc k B) 0) :
    NoDup (map (shear_arc k) L).
Proof.
  induction nd as [|A tail na _ ih].
  - constructor.
  - simpl map. constructor.
    + intro bad. apply in_map_iff in bad. destruct bad as [B [eq hb]].
      assert (ne:B<>A) by (intro id;subst B;contradiction).
      apply (sep B A (or_intror hb) (or_introl eq_refl) ne). now rewrite eq.
    + apply ih. intros B C hb hc. exact (sep B C (or_intror hb) (or_intror hc)).
Qed.

(** This is the input data needed by the subsequent shortening step.
    The intermediate arcs need not have globally monotone projections. *)
Theorem shear_projected_list j (L:list FarArc) (nd:NoDup L)
    (reg:forall A,In A L -> finite_norm j (ax A) /\ finite_norm j (ay A) /\
       exists dx dy,derivable_pt_lim (ax A) 0 dx /\
       derivable_pt_lim (ay A) 0 dy /\ 0<dx*dx+dy*dy)
    (sep:forall A B,In A L -> In B L -> A<>B -> (ax A 0,ay A 0)<>(ax B 0,ay B 0)) :
    exists k:R, let P:=map (shear_arc k) L in
      NoDup P /\
      (forall A,In A P -> finite_norm j (ax A) /\ finite_norm j (ay A) /\
           exists dy,derivable_pt_lim (ay A) 0 dy /\ dy<>0) /\
      (forall A B,In A P -> In B P -> A<>B -> ay A 0<>ay B 0).
Proof.
  destruct (generic_far_shear L (fun A h=>proj2 (proj2 (reg _ h))) sep) as
      [k [gap [pg [tan apart]]]].
  assert (pa:forall A B,In A L -> In B L -> A<>B ->
      ay (shear_arc k A) 0<>ay (shear_arc k B) 0).
  { intros A B ha hb ne eq.
    specialize (apart _ _ ha hb ne). cbn [shear_arc ay] in eq.
    rewrite eq,Rminus_diag,Rabs_R0 in apart. lra. }
  exists k. cbv zeta. split; [exact (shear_no_dup _ _ nd pa)|].
  split.
  - intros A ha. apply in_map_iff in ha. destruct ha as [B [<- hb]].
    destruct (reg B hb) as [x [y _]].
    split; [exact x|]. split.
    + exact (fn_sum _ _ _ y (fn_mul _ _ _ (fn_constant _ k) x)).
    + destruct (tan B hb) as [dx [dy [hx [hy bound]]]].
      exists (dy+k*dx). split.
      * exact (derivable_pt_lim_plus _ _ _ _ _ hy (derivable_pt_lim_scal _ _ _ _ hx)).
      * intro z. rewrite z,Rabs_R0 in bound. lra.
  - intros A B ha hb ne. apply in_map_iff in ha,hb.
    destruct ha as [U [<- hu]], hb as [V [<- hv]].
    apply pa; [assumption|assumption|]. intro eq. subst V. contradiction.
Qed.
