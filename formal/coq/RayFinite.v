(** Finite intersections with a regular ray. Endpoints are excluded
    separately in GoodDirection. Compactness and a nonzero first
    derivative suffice for the count of crossings. *)
From Coq Require Import Reals Psatz List Classical_Prop.
From Snitch Require Export RayDef.
Local Open Scope R_scope.

(** If every point of an interval has a neighborhood containing no
    possible member of E except itself, a finite list covers E. *)
Lemma isolated_on_interval (E:R->Prop) l r (hl:l<=r)
    (loc:forall x,l<=x<=r -> exists d,0<d /\
      forall y, l<=y<=r -> Rabs(y-x)<d -> E y -> y=x) :
    exists L:list R,forall y,l<=y<=r -> E y -> In y L.
Proof.
  set (G:=fun z:R=>l<=z<=r /\ exists L:list R,forall y,l<=y<=z -> E y -> In y L).
  assert (base:G l).
  { split; [lra|]. exists (l::nil). intros y hy _. left;lra. }
  assert (ub:bound G) by (exists r; intros z [[_ h] _];exact h).
  destruct (completeness G ub (ex_intro _ _ base)) as [m [hu hm]].
  assert (inside:l<=m<=r).
  { split; [exact (hu _ base)|]. apply hm. intros z [[_ h] _]. exact h. }
  destruct (loc m inside) as [d [hd local]].
  assert (near:exists z,G z /\ m-d<z).
  { apply NNPP. intro no.
    assert (m<=m-d).
    { apply hm. intros z hz. apply Rnot_lt_le. intro h. apply no. now exists z. }
    lra. }
  destruct near as [z [[hz [L cover]] hd']].
  assert (step:forall w,l<=w<=r -> w<m+d -> G w).
  { intros w hw hw'. split; [exact hw|]. exists (m::L).
    intros y hy he. destruct (Rle_dec y z).
    - right. apply cover; [lra|exact he].
    - left. symmetry. apply local; [lra|apply Rabs_def1;lra|exact he]. }
  assert (fin:r<m+d).
  { apply Rnot_le_lt. intro h.
    pose proof (hu _ (step (m+d/2) ltac:(lra) ltac:(lra))). lra. }
  exact (proj2 (step r ltac:(lra) fin)).
Qed.

Lemma simple_zero_isolated (g:R->R) x m (hg:g x=0)
    (hd:derivable_pt_lim g x m) (hm:m<>0) :
    exists d, 0<d /\ forall y, Rabs(y-x)<d -> g y=0 -> y=x.
Proof.
  destruct (hd (Rabs m) (Rabs_pos_lt _ hm)) as [d H].
  exists (pos d). split; [apply cond_pos|].
  intros y hy zero. destruct (Req_dec y x) as [eq|ne]; [exact eq|].
  specialize (H (y-x) ltac:(lra) hy).
  replace (x+(y-x)) with y in H by ring.
  rewrite zero,hg,Rminus_diag,Rdiv_0_l,Rminus_0_l,Rabs_Ropp in H. lra.
Qed.

(** At a zero of the signed height, a negative axial coordinate
    excludes nearby forward crossings. The origin must be absent. *)
Lemma ray_isolated t P x dx dy (vel:Velocity P x dx dy)
    (ho:P x<>origin) (tr:OnRay t (P x) -> dy-t*dx<>0) :
    exists d,0<d /\ forall y,Rabs(y-x)<d -> OnRay t (P y) -> y=x.
Proof.
  set (g:=fun a=>Y P a-t*X P a).
  assert (gd:derivable_pt_lim g x (dy-t*dx)).
  { exact (derivable_pt_lim_minus _ _ _ _ _ (proj2 vel)
             (derivable_pt_lim_scal _ t _ _ (proj1 vel))). }
  change (exists d,0<d /\ forall y,Rabs(y-x)<d ->
    0<X P y /\ Y P y=t*X P y -> y=x).
  destruct (Rlt_dec (X P x) 0) as [neg|nonneg].
  - pose proof (cont_d _ _ _ (proj1 vel)) as cx.
    destruct (cx (-X P x) ltac:(lra)) as [d [hd h]].
    exists d. split; [exact hd|]. intros y hy [pos _].
    destruct (Req_dec y x) as [eq|ne]; [exact eq|].
    specialize (h y ltac:(split; [split; [exact I|lra]|exact hy])).
    change (Rabs (X P y-X P x)< -X P x) in h. apply Rabs_def2 in h. lra.
  - destruct (Req_dec (g x) 0) as [hz|hn].
    + assert (ray:OnRay t (P x)).
      { change (0<X P x /\ Y P x=t*X P x). unfold g in hz.
        split; [|lra]. destruct (Req_dec (X P x) 0) as [e|e]; [|lra].
        assert (e':Y P x=0) by (rewrite e in hz;nra).
        exfalso. apply ho. unfold X,Y in *. destruct (P x). cbn in *. now subst. }
      destruct (simple_zero_isolated g x _ hz gd (tr ray)) as [d [hd iso]].
      exists d. split; [exact hd|]. intros y hy [_ he].
      apply iso; [exact hy|unfold g;lra].
    + destruct (cont_d _ _ _ gd (Rabs (g x)) (Rabs_pos_lt _ hn)) as [d [hd h]].
      exists d. split; [exact hd|]. intros y hy [_ he].
      destruct (Req_dec y x) as [eq|ne]; [exact eq|].
      specialize (h y ltac:(split; [split; [exact I|lra]|exact hy])).
      change (Rabs(g y-g x)<Rabs(g x)) in h.
      assert (ey:g y=0) by (unfold g;lra).
      rewrite ey,Rminus_0_l,Rabs_Ropp in h. lra.
Qed.

Theorem finite_component_crossings C t (h:GoodDirection C t) (ho:~C origin) :
    exists L:list Point, forall z,C z -> OnRay t z -> In z L.
Proof.
  destruct h as [P [l [r [_ [hl [_ [reg [_ [im [_ [_ tr]]]]]]]]]]].
  assert (loc:forall x,l<=x<=r -> exists d,0<d /\
       forall y,l<=y<=r -> Rabs(y-x)<d -> OnRay t (P y) -> y=x).
  { intros x hx.
    assert (ne:P x<>origin).
    { intro he. apply ho. apply im. exists x. split; [exact hx|symmetry;exact he]. }
    assert (der:exists dx dy, Velocity P x dx dy /\ (OnRay t (P x) -> dy-t*dx<>0)).
    { destruct (classic (OnRay t (P x))) as [ray|nray].
      - destruct (tr x hx ray) as [dx [dy [vel hn]]]. exists dx,dy. auto.
      - destruct (proj2 reg x hx) as [dx [dy [vel _]]]. exists dx,dy. tauto. }
    destruct der as [dx [dy [vel dn]]].
    destruct (ray_isolated _ _ _ _ _ vel ne dn) as [d [hd hd']].
    exists d. split; [exact hd|]. intros y _. exact (hd' y). }
  destruct (isolated_on_interval (fun x=>OnRay t (P x)) l r (Rlt_le _ _ hl) loc)
    as [L cov].
  exists (map P L). intros z hz. destruct (proj1 (im z) hz) as [x [hx ->]].
  intros on. exact (in_map P L x (cov _ hx on)).
Qed.

Inductive GoodFamily (t:R) : Family -> Prop :=
| empty_good : forall C:Family,(forall z,~C z) -> GoodFamily t C
| add_good : forall A B C:Family,
    GoodDirection A t -> ~A origin -> GoodFamily t B ->
    (forall z,A z -> ~B z) -> (forall z,C z <-> A z \/ B z) -> GoodFamily t C.

Theorem finite_crossings t C (h:GoodFamily t C) :
    exists L:list Point, forall z,C z -> OnRay t z -> In z L.
Proof.
  induction h as [C no|A B C h ho hb ih disj union].
  - exists nil. intros z hz. contradiction (no z hz).
  - destruct (finite_component_crossings _ _ h ho) as [L cl].
    destruct ih as [K ck]. exists (L++K). intros z hz on.
    apply in_or_app. destruct (proj1 (union z) hz); [left; apply cl|right;apply ck];assumption.
Qed.

(** A nonempty set of forward crossings has a unique nearest point.
    This allows a stopping distance to be selected before the run. *)
Lemma list_leftmost (L:list Point) (D:Family) :
    (forall x,In x L -> ~D x) \/
    exists x,In x L /\ D x /\ forall y,In y L -> D y -> fst x<=fst y.
Proof.
  induction L as [|z L ih].
  - left. intros x h. inversion h.
  - destruct ih as [none|[x [inX [dx minX]]]].
    + destruct (classic (D z)) as [dz|nz].
      * right. exists z. split; [now left|]. split; [exact dz|].
        intros y [<-|hy] dy; [lra|contradiction (none y hy dy)].
      * left. intros y [<-|hy]; [exact nz|apply none;exact hy].
    + destruct (classic (D z /\ fst z < fst x)) as [[dz lt]|n].
      * right. exists z. split; [now left|]. split; [exact dz|].
        intros y [<-|hy] dy; [lra|specialize (minX _ hy dy);lra].
      * right. exists x. split; [now right|]. split; [exact dx|].
        intros y [<-|hy] dy; [apply Rnot_lt_le;tauto|apply minX;assumption].
Qed.

Theorem nearest_forward_crossing t C (h:GoodFamily t C) (D:Family)
    (subset:forall z,D z -> C z) (hit:exists z,D z /\ OnRay t z) :
    exists z,D z /\ OnRay t z /\
      forall y,D y -> OnRay t y -> fst z<=fst y /\ (fst z=fst y -> z=y).
Proof.
  destruct (finite_crossings t C h) as [L cov].
  destruct (list_leftmost L (fun z=>D z /\ OnRay t z)) as [none|[z [_ [[dz oz] mn]]]].
  - destruct hit as [z [dz oz]]. exact (False_rect _ (none z (cov z (subset _ dz) oz) (conj dz oz))).
  - exists z. split; [exact dz|]. split; [exact oz|]. intros y dy oy.
    split; [exact (mn _ (cov _ (subset _ dy) oy) (conj dy oy))|].
    destruct z as [x a], y as [u b]. unfold OnRay in *. cbn [fst snd] in *.
    intro e. subst u. f_equal; lra.
Qed.
