(** Openness of the transverse projection conditions, curves.tex
    421--443. The tolerance is uniform over all parameters and pieces.
    The approximants require finite higher derivatives, but there
    is no common bound on these higher derivatives. *)
From Coq Require Import Reals Ranalysis5 Psatz List.
From Snitch Require Export FarArcs.
Local Open Scope R_scope.

Definition strict_arc j A :=
  finite_norm j (ax A) /\ finite_norm j (ay A) /\
  forall x,0<=x<=1 -> exists dy,derivable_pt_lim (ay A) x dy /\ 0<dy.

Definition arc_disjoint A B :=
  forall u v,0<=u<=1 -> 0<=v<=1 -> ay A u<>ay B v.

Fixpoint strict_arcs j (L:list FarArc) : Prop :=
  match L with
  | nil => True
  | A::tail => strict_arc j A /\
      (forall B,In B tail -> arc_disjoint A B) /\ strict_arcs j tail
  end.

(** A pointwise comparison of first derivatives is used only where
    the reference derivative exists. good_arc ensures that it exists
    at every point, including both ends. *)
Definition coord_close (e:R) (f g:R->R) :=
  forall x,0<=x<=1 -> Rabs (g x-f x)<=e /\
    forall d,derivable_pt_lim f x d ->
      exists v,derivable_pt_lim g x v /\ Rabs (v-d)<=e.

Definition arc_close j e A B :=
  finite_norm j (ax B) /\ finite_norm j (ay B) /\
  coord_close e (ax A) (ax B) /\ coord_close e (ay A) (ay B).

Definition arc_tolerance gap := Rmin 1 (gap/4).

Lemma arc_tolerance_pos gap (hg:0<gap) : 0<arc_tolerance gap.
Proof. apply Rmin_pos; lra. Qed.

Lemma approx_bound M gap x y (h:Rabs x<=M) (e:Rabs (y-x)<=arc_tolerance gap) :
  Rabs y<=M+1.
Proof.
  pose proof (Rabs_triang_inv y x).
  unfold arc_tolerance in e. pose proof (Rmin_l 1 (gap/4)). lra.
Qed.

Lemma good_arc_stable j M gap A B (hg:0<gap) (ha:good_arc j M gap A)
    (ab:arc_close j (arc_tolerance gap) A B) : good_arc j (M+1) (gap/2) B.
Proof.
  destruct ab as [bx [by' [cx cy]]]. split; [exact bx|]. split; [exact by'|].
  intros u hu. destruct (proj2 (proj2 ha) u hu) as [x [y [dx [dy [fx [fy [mx [my g]]]]]]]].
  destruct (cx _ hu) as [ex dex]. destruct (cy _ hu) as [ey dey].
  split; [exact (approx_bound _ _ _ _ x ex)|]. split; [exact (approx_bound _ _ _ _ y ey)|].
  destruct (dex dx fx) as [v [dv vx]]. destruct (dey dy fy) as [w [dw wy]].
  exists v,w. split; [exact dv|]. split; [exact dw|].
  split; [exact (approx_bound _ _ _ _ mx vx)|].
  split; [exact (approx_bound _ _ _ _ my wy)|].
  pose proof (Rle_abs (-(w-dy))) as h. rewrite Rabs_Ropp in h.
  unfold arc_tolerance in wy. pose proof (Rmin_r 1 (gap/4)). lra.
Qed.

Lemma arc_margin_stable j gap A B C D (sep:arc_margin gap A C)
    (ab:arc_close j (arc_tolerance gap) A B)
    (cd:arc_close j (arc_tolerance gap) C D) : arc_margin (gap/2) B D.
Proof.
  intros u v hu hv. specialize (sep u v hu hv).
  pose proof (proj1 (proj2 (proj2 (proj2 ab)) _ hu)) as ex.
  pose proof (proj1 (proj2 (proj2 (proj2 cd)) _ hv)) as ey.
  pose proof (Rabs_triang_inv (ay A u-ay C v) (ay B u-ay D v)) as h.
  replace (ay A u-ay C v-(ay B u-ay D v)) with
    ((ay D v-ay C v)+ -(ay B u-ay A u)) in h by ring.
  pose proof (Rabs_triang (ay D v-ay C v) (-(ay B u-ay A u))) as q.
  rewrite Rabs_Ropp in q. unfold arc_tolerance in ex,ey.
  pose proof (Rmin_r 1 (gap/4)). lra.
Qed.

Lemma arc_match j e L K (rel:Forall2 (arc_close j e) L K) B (inside:In B K) :
    exists A,In A L /\ arc_close j e A B.
Proof.
  induction rel as [|a b l k h tail ih]; [contradiction|].
  destruct inside as [<-|hin].
  - exists a. split; [left;reflexivity|exact h].
  - destruct (ih hin) as [c [hc close]]. exists c. split; [right|];assumption.
Qed.

Theorem good_arcs_stable j M gap L K (hg:0<gap) (h:good_arcs j M gap L)
    (rel:Forall2 (arc_close j (arc_tolerance gap)) L K) :
    good_arcs j (M+1) (gap/2) K.
Proof.
  induction rel as [|a b l k ab tail ih]; [exact I|].
  destruct h as [first [sep rest]]. split.
  - exact (good_arc_stable _ _ _ _ _ hg first ab).
  - split; [|exact (ih rest)]. intros d hd.
    destruct (arc_match _ _ _ _ tail _ hd) as [c [hc cd]].
    exact (arc_margin_stable _ _ _ _ _ _ (sep c hc) ab cd).
Qed.

(** Compactness turns pointwise positivity of the derivative into
    a strictly positive uniform lower bound on the whole interval. *)
Lemma strict_good_arc j A (h:strict_arc (S j) A) :
    exists M gap,1<=M /\ 0<gap /\ good_arc (S j) M gap A.
Proof.
  destruct h as [X [Y pos]].
  destruct X as [B hb],Y as [C hc].
  destruct (proj2 hb) as [dx [dex axb]].
  destruct (proj2 hc) as [dy [dey ayb]].
  assert (yp:forall x,0<=x<=1 -> 0<dy x).
  { intros x hx. destruct (pos x hx) as [v [dv pv]].
    rewrite (uniqueness_limite _ _ _ _ (dey x hx) dv). exact pv. }
  destruct (unit_positive_min dy (fun x hx=>proj1 (sm_head _ _ _ ayb x hx)) yp)
    as [gap [pg low]].
  set (M:=Rmax 1 (Rmax B C)).
  assert (bounds:1<=M /\ B<=M /\ C<=M).
  { unfold M. pose proof (Rmax_l 1 (Rmax B C)).
    pose proof (Rmax_r 1 (Rmax B C)). pose proof (Rmax_l B C).
    pose proof (Rmax_r B C). lra. }
  exists M,gap. split; [lra|]. split; [exact pg|]. split; [now exists B|].
  split; [now exists C|]. intros x hx.
  pose proof (proj2 (sm_head _ _ _ hb x hx)).
  pose proof (proj2 (sm_head _ _ _ hc x hx)).
  split; [lra|]. split; [lra|].
  exists (dx x),(dy x). split; [now apply dex|]. split; [now apply dey|].
  pose proof (proj2 (sm_head _ _ _ axb x hx)).
  pose proof (proj2 (sm_head _ _ _ ayb x hx)).
  specialize (low x hx). lra.
Qed.

Lemma strict_y_order j A (h:strict_arc (S j) A) x y
    (hx:0<=x) (hxy:x<=y) (hy:y<=1) : ay A x<=ay A y.
Proof.
  destruct hxy as [lt|eq]; [|subst y;lra].
  destruct h as [_ [[C hc] pos]].
  destruct (proj2 hc) as [d [der _]].
  destruct (MVT_cor2 (ay A) d x y lt (fun t ht=>der t ltac:(lra))) as [z [eq hz]].
  destruct (pos z ltac:(lra)) as [v [dv pv]].
  pose proof (uniqueness_limite _ _ _ _ (der z ltac:(lra)) dv). nra.
Qed.

Lemma strict_y_interval j A (h:strict_arc (S j) A) x (hx:0<=x<=1) :
    ay A 0<=ay A x<=ay A 1.
Proof. split; apply (strict_y_order _ _ h);lra. Qed.

(** If two disjoint projected intervals have ordered left endpoints,
    even the top of the lower interval lies below the other one. *)
Lemma strict_interval_gap j A B (h:strict_arc (S j) A) (sep:arc_disjoint A B)
    (order:ay A 0<=ay B 0) : ay A 1<ay B 0.
Proof.
  destruct (Rlt_dec (ay A 1) (ay B 0)) as [lt|ge]; [exact lt|].
  destruct (proj1 (proj2 h)) as [C hc].
  destruct (f_interv_is_interv (ay A) 0 1 (ay B 0) Rlt_0_1 ltac:(lra)
    (fun x hx=>proj1 (sm_head _ _ _ hc x hx))) as [z [hz eq]].
  exfalso. exact (sep z 0 hz ltac:(lra) eq).
Qed.

Lemma strict_pair_margin j A B (a:strict_arc (S j) A) (b:strict_arc (S j) B)
    (sep:arc_disjoint A B) : exists e,0<e /\ arc_margin e A B.
Proof.
  destruct (Rle_dec (ay A 0) (ay B 0)) as [le|gt].
  - pose proof (strict_interval_gap j A B a sep le).
    exists (ay B 0-ay A 1). split; [lra|]. intros u v hu hv.
    pose proof (strict_y_interval _ _ a _ hu). pose proof (strict_y_interval _ _ b _ hv).
    rewrite Rabs_left1 by lra. lra.
  - assert (ba:arc_disjoint B A).
    { intros u v hu hv eq. exact (sep v u hv hu (eq_sym eq)). }
    pose proof (strict_interval_gap j B A b ba ltac:(lra)).
    exists (ay A 0-ay B 1). split; [lra|]. intros u v hu hv.
    pose proof (strict_y_interval _ _ a _ hu). pose proof (strict_y_interval _ _ b _ hv).
    rewrite Rabs_pos_eq by lra. lra.
Qed.

Lemma strict_tail_margin j A L (a:strict_arc (S j) A) (h:strict_arcs (S j) L)
    (sep:forall B,In B L -> arc_disjoint A B) :
    exists e,0<e /\ forall B,In B L -> arc_margin e A B.
Proof.
  induction L as [|B L ih].
  - exists 1. split; [lra|intros C hc;contradiction].
  - destruct h as [b [_ rest]].
    destruct (strict_pair_margin j A B a b (sep _ (or_introl eq_refl))) as [d [pd hd]].
    destruct (ih rest (fun C hc=>sep C (or_intror hc))) as [e [pe he]].
    exists (Rmin d e). split; [now apply Rmin_pos|].
    intros C [<-|hc] u v hu hv.
    + exact (Rle_trans _ _ _ (Rmin_l d e) (hd u v hu hv)).
    + exact (Rle_trans _ _ _ (Rmin_r d e) (he C hc u v hu hv)).
Qed.

Lemma good_arc_weaken j M N e d A (h:good_arc j M e A) (mn:M<=N) (de:d<=e) :
    good_arc j N d A.
Proof.
  destruct h as [x [y h]]. split; [exact x|]. split; [exact y|].
  intros u hu. destruct (h u hu) as [bx [by' [dx [dy [fx [fy b]]]]]].
  split; [lra|]. split; [lra|]. exists dx,dy. split; [exact fx|]. split; [exact fy|lra].
Qed.

Lemma good_arcs_weaken j M N e d L (h:good_arcs j M e L) (mn:M<=N) (de:d<=e) :
    good_arcs j N d L.
Proof.
  induction L as [|A L ih]; [exact I|].
  destruct h as [a [sep rest]]. split; [exact (good_arc_weaken _ _ _ _ _ _ a mn de)|].
  split; [|exact (ih rest)]. intros B hb u v hu hv. exact (Rle_trans _ _ _ de (sep B hb u v hu hv)).
Qed.

Theorem strict_good_arcs j L (h:strict_arcs (S j) L) :
    exists M gap,1<=M /\ 0<gap /\ good_arcs (S j) M gap L.
Proof.
  induction L as [|A L ih].
  - exists 1,1. split; [lra|]. split; [lra|exact I].
  - destruct h as [a [sep tail]].
    destruct (strict_good_arc _ _ a) as [M [d [pm [pd hd]]]].
    destruct (strict_tail_margin _ _ _ a tail sep) as [e [pe he]].
    destruct (ih tail) as [N [g [pn [pg hg]]]].
    exists (Rmax M N),(Rmin d (Rmin e g)).
    split; [exact (Rle_trans _ _ _ pm (Rmax_l _ _))|].
    split; [repeat apply Rmin_pos;assumption|].
    split; [exact (good_arc_weaken _ _ _ _ _ _ hd (Rmax_l _ _) (Rmin_l _ _))|].
    split.
    + intros B hb u v hu hv. exact (Rle_trans _ _ _ (Rmin_r _ _)
        (Rle_trans _ _ _ (Rmin_l _ _) (he B hb u v hu hv))).
    + exact (good_arcs_weaken _ _ _ _ _ _ hg (Rmax_r _ _)
        (Rle_trans _ _ _ (Rmin_r _ _) (Rmin_r _ _))).
Qed.

(** Choose the tolerance and first-order bounds before any approximating
    arc family is specified. The same parameters may be used in
    far_projection for every approximation inside this neighborhood. *)
Theorem strict_arcs_open j L (h:strict_arcs (S j) L) :
    exists e M gap,0<e /\ 1<=M /\ 0<gap /\
      forall K,Forall2 (arc_close (S j) e) L K -> good_arcs (S j) M gap K.
Proof.
  destruct (strict_good_arcs _ _ h) as [M [gap [hm [hg good]]]].
  exists (arc_tolerance gap),(M+1),(gap/2).
  split; [exact (arc_tolerance_pos _ hg)|]. split; [lra|]. split; [lra|].
  intros K rel. exact (good_arcs_stable _ _ _ _ _ hg good rel).
Qed.
