(** From a regular projected arc to a graph. The horizontal derivative
    can have any positive lower bound. Extend the resulting function
    through the two ends of its interval by integrating an extension
    of the top derivative. This permits finite bounds across the
    remaining gaps even before the radial pieces are glued. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model JetBounds SegmentInverse GraphInverse DivideZero.
Local Open Scope R_scope.

Lemma compact_small_zero (f:R->R)
    (hc:forall x,0<=x<=1 -> continuity_pt f x) :
    exists K, Small O K f.
Proof.
  destruct (continuity_ab_maj f _ _ Rle_0_1 hc) as [a [ma _]].
  destruct (continuity_ab_min f _ _ Rle_0_1 hc) as [b [mi _]].
  exists (Rmax (f a) (-f b)). split; [|exact I].
  intros x h. split; [apply hc;assumption|].
  apply Rabs_le. pose proof (Rmax_l (f a) (-f b)).
  pose proof (Rmax_r (f a) (-f b)). specialize (ma x h). specialize (mi x h). lra.
Qed.

(** The extension works for every affine parametrization of the
    real line. It can grow outside [0,1] because each parametrized
    interval over which bounds are requested is compact. *)
Theorem affine_extension j B f (hf:Small j B f) :
    exists g, continuity g /\ (forall z,0<=z<=1 -> g z=f z) /\
      forall (A:R->R) d, (forall x,0<=x<=1 -> derivable_pt_lim A x d) ->
         exists K, Small j K (fun x=>g (A x)).
Proof.
  revert f hf. induction j; intros f hf.
  - set (g:=fun z=>f (pin z)).
    assert (cg:continuity g).
    { intro z. apply (continuity_pt_comp pin f).
      - intros e he. exists e. split; [exact he|]. intros w [_ hw].
        change (Rabs(w-z)<e) in hw. change (Rabs(pin w-pin z)<e).
        pose proof (pin_contraction w z). lra.
      - exact (proj1 (sm_head _ _ _ hf _ (pin_range z))). }
    exists g. split; [exact cg|]. split.
    + intros z hz. unfold g. now rewrite pin_id.
    + intros A d h. apply compact_small_zero.
      intros x hx. exact (continuity_pt_comp A g x (cont_d _ _ _ (h x hx)) (cg _)).
  - destruct (proj2 hf) as [df [der bound]].
    destruct (IHj _ bound) as [D [cd [same fc]]].
    set (g:=fun z=>f 0+z*originMean O D z).
    assert (dg:forall z,derivable_pt_lim g z (D z)) by (apply origin_primitive;exact cd).
    assert (cg:continuity g) by (intro x;exact (cont_d _ _ _ (dg x))).
    exists g. split; [exact cg|]. split.
    + intros z hz. refine (origin_primitive_agrees _ _ cd _ z hz).
      intros x hx. rewrite (same _ hx). exact (der _ hx).
    + intros A d h.
      destruct (compact_small_zero (fun x=>g (A x))
        (fun x hx=>continuity_pt_comp A g x (cont_d _ _ _ (h x hx)) (cg _)))
        as [M sm].
      destruct (fc A d h) as [K sk].
      exists (Rmax M (Rabs d*K)). split.
      * exact (sm_head _ _ _ (small_increase _ _ _ _ sm (Rmax_l _ _))).
      * exists (fun x=>d*D (A x)). split.
        -- intros x hx. rewrite Rmult_comm.
           exact (derivable_pt_lim_comp _ _ _ _ _ (h x hx) (dg (A x))).
        -- exact (small_increase _ _ _ _ (sm_scale _ _ d _ sk) (Rmax_r _ _)).
Qed.

Definition arc_coord (X:R->R) t:= /(X 1-X 0)*(t-X 0).

Lemma arc_coord_deriv X x :
    derivable_pt_lim (arc_coord X) x (/ (X 1-X 0)).
Proof.
  pose proof (derivable_pt_lim_scal _ (/ (X 1-X 0)) _ _
    (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_id x)
      (derivable_pt_lim_const (X 0) x))) as h.
  rewrite Rminus_0_r,Rmult_1_r in h. exact h.
Qed.

Lemma arc_change_of_variable j B c X (hX:Small (S j) B X) (hc:0<c)
    (hd:forall x,0<=x<=1 -> exists v, derivable_pt_lim X x v /\ c<=v) :
    X 0<X 1 /\ exists g K, 0<K /\ Small (S j) K g /\
      (forall z,0<=z<=1 -> 0<=g z<=1 /\ arc_coord X (X (g z))=z) /\
      (forall x,0<=x<=1 -> 0<=arc_coord X (X x)<=1 /\ g (arc_coord X (X x))=x).
Proof.
  destruct (proj2 hX) as [d [dx sd]].
  assert (low:forall x,0<=x<=1 -> c<=d x).
  { intros x hx. destruct (hd _ hx) as [v [a b]].
    rewrite (uniqueness_limite _ _ _ _ (dx x hx) a). exact b. }
  assert (inc:X 0<X 1).
  { destruct (MVT_cor2 X d 0 1 Rlt_0_1 dx) as [t [eq ht]].
    pose proof (low t ltac:(lra)). lra. }
  split; [exact inc|].
  set (a:= /(X 1-X 0)).
  assert (pa:0<a) by (apply Rinv_0_lt_compat;lra).
  set (F:=fun x=>arc_coord X (X x)). set (D:=fun x=>a*d x).
  assert (dF:forall x,0<=x<=1 -> derivable_pt_lim F x (D x)).
  { intros x h. exact (derivable_pt_lim_comp _ _ _ _ _ (dx x h) (arc_coord_deriv X (X x))). }
  assert (lb:forall x,0<=x<=1 -> a*c<=D x).
  { intros x hx. apply Rmult_le_compat_l; [lra|apply low;assumption]. }
  assert (pos:0<a*c) by (apply Rmult_lt_0_compat; assumption).
  assert (F0:F 0=0) by (unfold F,arc_coord;ring).
  assert (F1:F 1=1) by (unfold F,arc_coord;field;lra).
  destruct (unit_inverse _ _ dF (fun x h=>Rlt_le_trans _ _ _ pos (lb x h)) F0 F1)
    as [g [hg hf]].
  pose proof (sm_scale _ _ a _ sd) as sD.
  pose proof (sm_nonneg _ _ _ sD) as nb.
  destruct (sm_recip j (Rabs a*B+1) (a*c) ltac:(lra) pos) as [M [pm rec]].
  destruct (sm_autonomous j M pm) as [K [pk solve]].
  exists g,K. split; [exact pk|]. split.
  - assert (sm:Small j (Rabs a*B+1) D) by (apply (small_increase _ _ _ _ sD);lra).
    apply (solve _ _ (rec D sm lb)).
    + intros z hz. exact (proj1 (hg _ hz)).
    + intros z hz. destruct (hg z hz) as [_ [_ dg]]. rewrite Rdiv_1_l in dg. exact dg.
  - split; [|exact hf]. intros z hz. destruct (hg _ hz) as [r [e _]]. exact (conj r e).
Qed.

Theorem arc_graph_full j B c X Y
    (hX:Small (S j) B X) (hY:Small (S j) B Y) (hc:0<c)
    (hd:forall x,0<=x<=1 -> exists v, derivable_pt_lim X x v /\ c<=v) :
    X 0<X 1 /\ exists f K, Small (S j) K f /\
      (forall x,0<=x<=1 -> X 0<=X x<=X 1 /\ f (X x)=Y x) /\
      (forall z,X 0<=z<=X 1 -> exists x,0<=x<=1 /\ X x=z /\ Y x=f z).
Proof.
  destruct (arc_change_of_variable _ _ _ _ hX hc hd)
    as [inc [g [M [pm [sm [hg hf]]]]]].
  destruct (sm_comp (S j) M pm) as [C [_ comp]].
  pose proof (comp _ _ _ hY sm (fun x h=>proj1 (hg x h))) as bn.
  destruct (affine_extension _ _ _ bn) as [G [_ [same ext]]].
  destruct (ext _ _ (fun x _=>arc_coord_deriv X x)) as [K bound].
  assert (idA:forall z,(X 1-X 0)*arc_coord X z=z-X 0).
  { intro z. unfold arc_coord. field; lra. }
  assert (range:forall z,0<=arc_coord X z<=1 <-> X 0<=z<=X 1).
  { intro z. pose proof (idA z). split; intros h; split; nra. }
  split; [exact inc|]. exists (fun z=>G (arc_coord X z)),K. split; [exact bound|]. split.
  - intros x hx. destruct (hf x hx) as [r left].
    split; [apply range;assumption|]. rewrite (same _ r),left. reflexivity.
  - intros z hz. pose proof (proj2 (range z) hz) as r.
    destruct (hg _ r) as [u eq]. exists (g (arc_coord X z)).
    split; [exact u|]. split.
    + pose proof (idA (X (g (arc_coord X z)))) as e. rewrite eq in e.
      pose proof (idA z). lra.
    + rewrite (same _ r). reflexivity.
Qed.

Theorem arc_graph j B c X Y
    (hX:Small (S j) B X) (hY:Small (S j) B Y) (hc:0<c)
    (hd:forall x,0<=x<=1 -> exists v, derivable_pt_lim X x v /\ c<=v) :
    exists f K, Small (S j) K f /\ forall x,0<=x<=1 -> f (X x)=Y x.
Proof.
  destruct (arc_graph_full _ _ _ _ _ hX hY hc hd)
     as [_ [f [K [sm [piece _]]]]].
  exists f,K. split; [assumption|]. intros x h. exact (proj2 (piece x h)).
Qed.
