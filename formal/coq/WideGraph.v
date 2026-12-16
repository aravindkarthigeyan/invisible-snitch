(** Lift the smooth unit arcs to global finite-order parametrizations,
    then represent a short segment as a graph over either axis.
    The parameter may be an endpoint. All derivatives below are
    ordinary two-sided derivatives. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export TensorHamiltonian.
From Snitch Require Import ArcGraph Initial DivideZero OffAxis LocalArc.
Local Open Scope R_scope.

Lemma graph_wide_to_unit j f (wf:wide_order j f) : finite_norm j f.
Proof.
  revert f wf. induction j; intros f wf.
  - apply compact_small_zero. intros x _. exact (proj1 wf x).
  - destruct wf as [cf [d [der wd]]].
    destruct (compact_small_zero f (fun x _=>cf x)) as [M m].
    destruct (IHj _ wd) as [N n]. exists (Rmax M N). split.
    + exact (proj1 (small_increase _ _ _ _ m (Rmax_l _ _))).
    + exists d. split; [intros x _; apply der|exact (small_increase _ _ _ _ n (Rmax_r _ _))].
Qed.

Lemma graph_unit_to_wide j f (hf:finite_norm j f) :
    exists F,wide_order j F /\ forall t,0<=t<=1 -> F t=f t.
Proof.
  revert f hf. induction j;intros f [K hf].
  - exists (fun x=>f (pin x)). split.
    + split; [|exact I]. intro x. apply (continuity_pt_comp pin f).
      * intros e he. exists e. split; [exact he|]. intros y [_ hy].
        exact (Rle_lt_trans _ _ _ (pin_contraction y x) hy).
      * exact (proj1 (sm_head _ _ _ hf _ (pin_range x))).
    + intros t ht. now rewrite pin_id.
  - destruct (proj2 hf) as (d & der & hd).
    destruct (IHj _ (ex_intro _ K hd)) as (D & wd & eq).
    pose proof (wide_cont _ _ wd) as cd.
    exists (fun t=>f 0+t*originMean O D t). split.
    + split; [intro x;exact (cont_d _ _ _ (origin_primitive D cd (f 0) x))|].
      exists D. split; [intro x;apply origin_primitive;exact cd|exact wd].
    + intros x hx. apply origin_primitive_agrees; [exact cd| |exact hx].
      intros t ht. rewrite eq by assumption. apply der;assumption.
Qed.

Lemma graph_extend j f (hf:finite_norm (S j) f) :
    exists F d, wide_order (S j) F /\ wide_order j d /\
      (forall t,derivable_pt_lim F t (d t)) /\
      forall t,0<=t<=1 -> F t=f t /\ d t=diff f t.
Proof.
  destruct hf as [K [_ [df [der hd]]]].
  destruct (graph_unit_to_wide _ _ (ex_intro _ K hd)) as (D & wd & eq).
  pose proof (wide_cont _ _ wd) as cd.
  assert (dd:forall t,derivable_pt_lim (fun x=>f 0+x*originMean O D x) t (D t))
       by (intro t;apply origin_primitive;exact cd).
  exists (fun x=>f 0+x*originMean O D x),D. split.
  - split; [intro t;exact (cont_d _ _ _ (dd t))|]. now exists D.
  - split; [exact wd|]. split; [exact dd|]. intros t ht. split.
    + apply origin_primitive_agrees; [exact cd| |exact ht].
      intros x hx. rewrite eq by assumption. apply der;assumption.
    + rewrite eq by assumption. symmetry. exact (diff_eq _ _ _ (der t ht)).
Qed.

Lemma graph_unit_inverse f g c (pf:wide_order 3 f) (pg:wide_order 3 g) (pc:0<c)
    (pos:forall x,0<=x<=1 -> exists v,derivable_pt_lim f x v /\ c<=v) :
    exists h,wide_order 3 h /\ forall t,0<=t<=1 -> h (f t)=g t.
Proof.
  destruct (graph_wide_to_unit _ _ pf) as [B hf].
  destruct (graph_wide_to_unit _ _ pg) as [C hg].
  destruct (arc_change_of_variable 2 _ _ _ hf pc pos) as
      (lt & inv & M & pm & sm & right & left).
  destruct (sm_comp 3 M pm) as (D & pd & comp).
  pose proof (comp _ _ _ hg sm (fun t ht=>proj1 (right t ht))) as bn.
  destruct (graph_unit_to_wide 3 (fun x=>g (inv x)) (ex_intro _ (D*C) bn)) as (F & wf & eq).
  set (h:= / (f 1-f 0)).
  exists (fun z=>F (-h*f 0+h*z)). split;[now apply wide_affine|].
  intros t ht. destruct (left t ht) as [range cancel].
  replace (-h*f 0+h*f t) with (arc_coord f (f t)) by (unfold h,arc_coord;ring).
  rewrite eq by assumption. now rewrite cancel.
Qed.

(** The same interval works for every C^3 observable g. A sign change
    lets us use a single increasing inverse for both orientations. *)
Lemma graph_local_inverse f d a
    (pf:wide_order 3 f) (cd:continuity d) (df:forall t,derivable_pt_lim f t (d t))
    (nz:d a<>0) :
    exists l r,l<a<r /\ forall g,wide_order 3 g ->
      exists h,wide_order 3 h /\ forall t,l<t<r -> h (f t)=g t.
Proof.
  set (s:=signY (d a)).
  assert (ds:0<s*d a).
  { unfold s,signY. destruct Rlt_dec;lra. }
  set (c:=s*d a/2).
  assert (pos:0<s*d a-c) by (unfold c;lra).
  destruct (arc_positive_near (fun t=>s*d t-c) a
      (continuity_pt_minus _ _ _ (continuity_pt_scal _ s _ (cd a))
         (continuity_pt_const (fct_cte c) a (fun x y=>eq_refl))) pos) as (h & ph & near).
  set (l:=a-h/2). set (r:=a+h/2).
  assert (inside:l<a<r) by (unfold l,r;lra).
  set (u:=fun t=>l+(r-l)*t). set (F:=fun t=>s*f (u t)).
  assert (pF:wide_order 3 F) by (apply wide_scale;now apply wide_affine).
  assert (inc:forall t,0<=t<=1 -> exists v,derivable_pt_lim F t v /\ c*(r-l)<=v).
  { intros t ht. exists (s*(d (u t)*(r-l))). split.
    - exact (derivable_pt_lim_scal _ s _ _ (derivable_pt_lim_comp _ _ _ _ _
       (unit_affine_deriv l r t) (df (u t)))).
    - assert (range:l<=u t<=r) by (unfold u;split;nra).
      specialize (near (u t) ltac:(apply Rabs_def1;unfold l,r in *;lra)). nra. }
  exists l,r. split; [exact inside|]. intros g pg.
  destruct (graph_unit_inverse F (fun t=>g (u t)) (c*(r-l)) pF
      (wide_affine 3 g l (r-l) pg) ltac:(unfold c;nra) inc) as (H & wh & eq).
  exists (fun z=>H (0+s*z)). split; [now apply wide_affine|].
  intros t ht. rewrite Rplus_0_l.
  set (x:=(t-l)/(r-l)).
  assert (ux:u x=t) by (unfold u,x;field;lra).
  assert (hx:0<=x<=1) by (unfold u in ux;split;nra).
  specialize (eq x hx). unfold F in eq. now rewrite ux in eq.
Qed.

Definition graph_chart (f g:R->R) a :=
  exists l r H,l<a<r /\ Tensor H /\ forall t,0<=t<=1 -> l<t<r ->
      H (f t) (g t)=0 /\
      partials H (f t) (g t) (-short_value g t) (short_value f t).

(** A local graph y=b(x) carries the Hamiltonian h(x)(y-b(x)),
    with h(f(t))=-t f'(t). We differentiate the graph identity in
    the extended interval before restricting to the original trace. *)
Lemma graph_horizontal f g a
    (nf:finite_norm 4 f) (ng:finite_norm 4 g) (ha:0<=a<=1) (nz:diff f a<>0) :
    graph_chart f g a.
Proof.
  destruct (graph_extend 3 _ nf) as (F & d & wf & wd & df & ef).
  destruct (graph_extend 3 _ ng) as (G & e & wg & we & dg & eg).
  destruct (graph_local_inverse F d a (wide_drop _ _ wf) (wide_cont _ _ wd)
       df ltac:(rewrite (proj2 (ef _ ha));exact nz)) as (l & r & inside & chart).
  destruct (chart G (wide_drop _ _ wg)) as (b & wb & graph).
  assert (opp:wide_order 3 (fun t=> -t)).
  { replace (fun t=> -t) with (fun t=> -1*id t) by
          (apply functional_extensionality;intro;unfold id;ring).
    apply wide_scale,wide_id. }
  destruct (chart (fun t=> -t*d t) (wide_mult _ _ _ opp wd)) as (h & wh & height).
  exists l,r,(fun x y=>h x*(y-b x)). split; [exact inside|]. split.
  - apply tensor_mult;[now apply tensor_x|].
    apply tensor_minus;[apply tensor_y,wide_id|now apply tensor_x].
  - intros t ht pt. unfold short_value. destruct (ef t ht) as [fx ft],(eg t ht) as [gy gt].
    rewrite <-fx,<-gy,<-ft,<-gt.
    pose proof (graph t pt) as eq. split;[rewrite eq;ring|].
    destruct (proj2 wb) as (db & db' & _), (proj2 wh) as (dh & dh' & _).
    assert (chain:db (F t)*d t=e t).
    { refine (uniqueness_limite G t _ _ _ (dg t)).
      exact (derivable_pt_lim_locally_ext (fun u=>b (F u)) G t l r _ pt graph
         (derivable_pt_lim_comp _ _ _ _ _ (df t) (db' (F t)))). }
    split.
    + pose proof (derivable_pt_lim_mult _ _ _ _ _ (dh' (F t))
        (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_const (G t) (F t))
           (db' (F t)))) as dx.
      unfold minus_fct,fct_cte in dx.
      match type of dx with derivable_pt_lim _ _ ?v =>
        replace (- (-t*e t)) with v by (rewrite eq,(height t pt),<-chain;ring) end.
      exact dx.
    + pose proof (derivable_pt_lim_scal _ (h (F t)) _ _
         (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_id (G t))
             (derivable_pt_lim_const (b (F t)) (G t)))) as dy.
      rewrite Rminus_0_r,Rmult_1_r in dy. rewrite <- (height t pt). exact dy.
Qed.

Lemma graph_tensor_flip F (tf:Tensor F) : Tensor (fun x y=>F y x).
Proof.
  induction tf as [f g wf wg|F G tf if' tg ig].
  - apply (tensor_ext _ _ (tensor_product _ _ wg wf));intros;ring.
  - now apply tensor_plus.
Qed.

Lemma graph_swap f g a (h:graph_chart f g a) : graph_chart g f a.
Proof.
  destruct h as (l & r & H & inside & tensor & chart).
  exists l,r,(fun x y=> - H y x). split; [exact inside|]. split.
  - apply (tensor_ext _ _ (tensor_mult _ _ (tensor_const (-1)) (graph_tensor_flip _ tensor))).
    intros;ring.
  - intros t ht pt. destruct (chart t ht pt) as [eq [dx dy]]. split;[rewrite eq;ring|].
    split; [exact (derivable_pt_lim_opp _ _ _ dy)|].
    pose proof (derivable_pt_lim_opp _ _ _ dx) as neg. now rewrite Ropp_involutive in neg.
Qed.

Theorem graph_chart_at A (sm:SmoothArc A) a (ha:0<=a<=1) : graph_chart (ax A) (ay A) a.
Proof.
  destruct (smooth_arc_velocity _ sm a ha) as (dx & dy & fx & gy & reg).
  assert (norm:finite_norm 4 (ax A) /\ finite_norm 4 (ay A)).
  { destruct sm as (P & l & r & hl & lr & hr & hp & _ & ->).
    destruct (proj1 hp 4%nat) as [px py].
    exact (conj (unit_affine_norm _ _ hl lr hr _ _ px) (unit_affine_norm _ _ hl lr hr _ _ py)). }
  destruct norm as [nx ny].
  destruct (Req_dec dx 0) as [zero|nz].
  - apply graph_swap,graph_horizontal;try assumption. rewrite (diff_eq _ _ _ gy);nra.
  - apply graph_horizontal;try assumption. now rewrite (diff_eq _ _ _ fx).
Qed.
