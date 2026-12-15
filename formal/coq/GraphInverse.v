(** A graph from a near-horizontal parametrization. The derivative
    bounds on the inverse depend only on the order, even when the
    allowed size of the vertical coordinate tends to zero. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import JetBounds SegmentInverse.
Local Open Scope R_scope.

Lemma horizontal_rescale j delta X
    (hd:delta<=1/2) (hx:X 0=0) (hX:Small (S j) delta (fun x=>X x-x)) :
    0<X 1 /\ 0< / X 1<=2 /\
    (fun x=> / X 1 * X x) 0=0 /\ (fun x=> / X 1 * X x) 1=1 /\
    exists d, (forall x,0<=x<=1 ->
        derivable_pt_lim (fun u=> / X 1 * X u) x (d x)) /\
      Small j 4 d /\ (forall x,0<=x<=1 -> 1/4<=d x).
Proof.
  pose proof (proj2 (sm_head _ _ _ hX 1 ltac:(lra))) as h1.
  pose proof (Rle_abs (X 1-1)). pose proof (Rle_abs (-(X 1-1))) as hl.
  rewrite Rabs_Ropp in hl. assert (hs:1/2<=X 1<=3/2) by lra.
  assert (ht:/ X 1 * X 1=1) by (field;lra).
  assert (hS:1/2<= / X 1<=2) by (split; nra).
  split; [lra|]. split; [lra|]. split; [rewrite hx;ring|]. split; [exact ht|].
  destruct (proj2 hX) as [f [df hf]].
  exists (fun x=> / X 1*(1+f x)). split.
  - intros x h. apply (derivable_pt_lim_scal X).
    apply (derivable_pt_lim_ext (plus_fct id (fun u=>X u-u))).
    + intro z. unfold plus_fct,id. ring.
    + exact (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_id x) (df x h)).
  - split.
    + pose proof (small_constant j 1 1 ltac:(rewrite Rabs_R1; lra)) as one.
      pose proof (sm_sum _ _ _ _ _ one hf) as hg.
      apply (small_increase _ _ _ _ (sm_scale _ _ (/X 1) _ hg)).
      rewrite Rabs_pos_eq by lra. nra.
    + intros x h. pose proof (proj2 (sm_head _ _ _ hf x h)) as hf'.
      pose proof (Rle_abs (-f x)) as lo. rewrite Rabs_Ropp in lo. nra.
Qed.

Lemma sm_derivative_step j B g f
    (into:forall x,0<=x<=1 -> 0<=g x<=1)
    (hd:forall x,0<=x<=1 -> derivable_pt_lim g x (f x))
    (hf:Small j B f) : Small (S j) (Rmax 1 B) g.
Proof.
  split.
  - intros x hx. split.
    + apply derivable_continuous_pt. exists (f x). exact (hd x hx).
    + specialize (into x hx). rewrite Rabs_pos_eq by lra.
      eapply Rle_trans; [exact (proj2 into)|apply Rmax_l].
  - exists f. split; [exact hd|]. exact (small_increase _ _ _ _ hf (Rmax_r 1 B)).
Qed.

(** For g'=f(g), a bound on f through order j controls g through
    order j+1. The only other input is g([0,1]) contained in [0,1]. *)

Lemma sm_autonomous j B (hb:0<B) :
  exists K:R,0<K /\ forall f g,Small j B f ->
    (forall x,0<=x<=1 -> 0<=g x<=1) ->
    (forall x,0<=x<=1 -> derivable_pt_lim g x (f (g x))) -> Small (S j) K g.
Proof.
  induction j.
  - exists (Rmax 1 B). split; [pose proof (Rmax_l 1 B);lra|].
    intros f g hf hg hd. apply (sm_derivative_step _ _ _ _ hg hd).
    split; [|exact I]. intros x hx.
    destruct (sm_head _ _ _ hf _ (hg x hx)) as [cf bf]. split; [|exact bf].
    exact (continuity_pt_comp _ _ _ (derivable_continuous_pt _ _ (exist _ _ (hd x hx))) cf).
  - destruct IHj as [M [hm ih]]. destruct (sm_comp (S j) M hm) as [C [hc comp]].
    exists (Rmax 1 (C*B)). split; [pose proof (Rmax_l 1 (C*B));lra|].
    intros f g hf hg hd.
    exact (sm_derivative_step _ _ _ _ hg hd
        (comp _ _ _ hf (ih f g (sm_drop _ _ _ hf) hg hd) hg)).
Qed.

Lemma horizontal_inverse j :
  exists B:R, 0<B /\ forall delta X, delta<=1/2 -> X 0=0 ->
   Small (S j) delta (fun x=>X x-x) ->
   exists g,0<X 1 /\ 0< / X 1<=2 /\ g 0=0 /\ Small (S j) B g /\
   (forall z,0<=z<=1 -> 0<=g z<=1) /\
   (forall x,0<=x<=1 -> 0<= / X 1*X x<=1 /\ g (/ X 1*X x)=x).
Proof.
  destruct (sm_recip j 4 (1/4) ltac:(lra) ltac:(lra)) as [M [hm recip]].
  destruct (sm_autonomous j M hm) as [B [hb solve]].
  exists B. split; [exact hb|].
  intros delta X hd hx hX.
  destruct (horizontal_rescale _ _ _ hd hx hX) as [hp [hi [h0 [h1 [d [df [s pos]]]]]]].
  destruct (unit_inverse _ _ df (fun x h=>Rlt_le_trans 0 (1/4) (d x) ltac:(lra) (pos x h)) h0 h1)
    as [g [hg hf]].
  exists g. split; [exact hp|]. split; [exact hi|].
  split; [rewrite <- h0 at 1; exact (proj2 (hf 0 ltac:(lra)))|].
  assert (into:forall z,0<=z<=1 -> 0<=g z<=1) by
    (intros z hz; exact (proj1 (hg z hz))).
  split; [|exact (conj into hf)].
  apply (solve _ _ (recip d s pos) into). intros x h.
  specialize (hg x h). destruct hg as [_ [_ dg]]. rewrite Rdiv_1_l in dg. exact dg.
Qed.

Theorem straighten j e (he:0<e) :
  exists delta:R,0<delta /\ forall X Y:R->R, X 0=0 -> Y 0=0 ->
    Small (S j) delta (fun x=>X x-x) -> Small (S j) delta Y ->
    exists s f,0<s /\ f 0=0 /\ Small (S j) e f /\
      forall x, 0<=x<=1 -> exists z, 0<=z<=1 /\ X x=s*z /\ Y x=s*f z.
Proof.
  destruct (horizontal_inverse j) as [B [hb inv]].
  destruct (sm_comp (S j) B hb) as [C [hc comp]].
  set (delta:=Rmin (1/2) (e/(2*C))).
  assert (pd:0<delta) by (apply Rmin_glb_lt; [lra|apply Rdiv_lt_0_compat;lra]).
  exists delta. split; [exact pd|]. intros X Y hx hy hX hY.
  destruct (inv delta X (Rmin_l _ _) hx hX) as [g [hp [hi [g0 [sg [into left]]]]]].
  exists (X 1),(fun z=> /X 1 * Y (g z)).
  split; [exact hp|]. split; [rewrite g0,hy;ring|]. split.
  - pose proof (sm_scale _ _ (/X 1) _ (comp _ _ _ hY sg into)) as h.
    apply (small_increase _ _ _ _ h). rewrite Rabs_pos_eq by lra.
    assert (p:delta<=e/(2*C)) by apply Rmin_r.
    assert (b:2*C*(e/(2*C))=e) by (field;lra).
    assert (a:C*delta<=e/2) by nra. nra.
  - intros x h. destruct (left x h) as [bound eq].
    exists (/X 1*X x). split; [exact bound|].
    rewrite eq. split; field; lra.
Qed.
