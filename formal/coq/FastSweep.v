(** Quantitative refinement of the final sweep time. The estimate uses
    the actual common pursuit path, then shortens its admissibility
    interval once every first hit is known to lie in it. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model Label Chain Slopes SweepCore Flow Sweep.
Local Open Scope R_scope.

Lemma outward_x_bound x y v (hv:0<=v) :
    -v <= v*x/length x y <= v.
Proof.
  unfold length,length2. set (r:=sqrt (x*x+y*y)).
  assert (rs : r*r=x*x+y*y) by (apply sqrt_def; nra).
  assert (rp : 0<=r) by apply sqrt_pos.
  destruct (Req_dec r 0) as [eq|ne].
  - rewrite eq. unfold Rdiv. rewrite Rinv_0. split; nra.
  - assert (l:-r<=x<=r) by (split;nra).
    assert (e:v*x/r*r=v*x) by (field;exact ne).
    split; apply Rmult_le_reg_r with r; nra.
Qed.

Lemma hit_horizontal v H S x y b (hv:0<=v) (hit:FirstHit v H S (x,y) b) :
    X H b <= x+v*b.
Proof.
  destruct hit as [start [bn [hc [_ [hd finish]]]]].
  assert (bd : -v*(b-0)<= X S b - X S 0 <= v*(b-0)).
  { apply (slope_bounds (X S) 0 b (-v) v bn
            (fun a ha=>proj1 (hc a ha))).
    intros t ht. specialize (hd t ht).
    exists (v*(X S t-X H t)/length (X S t-X H t) (Y S t-Y H t)).
    split; [exact (proj1 hd)|apply outward_x_bound;exact hv]. }
  unfold X in *. rewrite finish,start in bd. simpl in bd. lra.
Qed.

Lemma fast_clock_bound (p m z:R) (d:R->R) (t k:R->R)
    (hp:1<p) (hm:0<=m<=1/2) (hc:TimeChange p d t k)
    (hd:forall a, window a -> Rabs (d a)<=m) (hz:0<=z<=t (3/2)) :
    (1-m*m/2)*z <= p*k z.
Proof.
  destruct hc as [ht0 hl hr hD _ _].
  assert (k0:k 0=0) by (specialize (hl 0 ltac:(unfold window; lra)); now rewrite ht0 in hl).
  assert (hcont:forall a, 0<=a<=z -> continuity_pt (fun b=>p*k b) a).
  { intros a ha. destruct (hr a ltac:(lra)) as [_ [_ hk]].
    exact (continuity_pt_scal k p a hk). }
  assert (hvel:forall a, 0<a<z -> exists v, derivable_pt_lim (fun b=>p*k b) a v /\
         1-m*m/2<=v<=1).
  { intros a ha. pose proof (hD a ltac:(lra)) as hka.
    exists (p*(1/rate p (d (k a)))). split; [exact (derivable_pt_lim_scal _ _ _ _ hka)|].
    destruct (hr a ltac:(lra)) as [hk _].
    set (s:=sqrt (1+d (k a)*d (k a))).
    assert (hs:1<=s<=1+m^2/2) by (apply norm_graph_bounds; auto).
    unfold rate. fold s.
    replace (p*(1/(p*s))) with (1/s) by (field; lra).
    assert (hdiv:1/s*s=1) by (field;lra).
    assert (l:0<=1-m*m/2) by nra.
    pose proof (Rmult_le_compat_l _ _ _ l (proj2 hs)).
    assert (0<=(m*m)^2) by nra.
    split; apply Rmult_le_reg_r with s; nra. }
  pose proof (proj1 (slope_bounds _ _ _ _ _ (proj1 hz) hcont hvel)).
  cbn in H. rewrite k0 in H. nra.
Qed.

(** The bound already follows from p*m^2*(1+d)/2 <= d. *)
Lemma fast_deadline (p m d b x:R) (hp:1<p) (hd:0<d)
    (hs:p*m*m*(1+d)/2<=d) (hx:x<=1)
    (hb:(1-m*m/2)*b<=x+(p-1)/p*b) : b<=p*(1+d).
Proof.
  assert (id:((p-1)/p)*p=p-1) by (field;lra).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ (Rlt_trans _ _ _ Rlt_0_1 hp)) hb).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ (Rlt_trans _ _ _ Rlt_0_1 hp)) hx).
  assert (key: (1-p*m*m/2)*b <= p).
  { pose proof (f_equal (fun y=>y*b) id) as eq. cbn in eq. nra. }
  assert (positive:0<1-p*m*m/2).
  { apply Rmult_lt_reg_r with (1+d); nra. }
  apply Rmult_le_reg_l with (1-p*m*m/2); [exact positive|].
  eapply Rle_trans; [exact key|].
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ (Rlt_trans _ _ _ Rlt_0_1 hp)) hs).
  nra.
Qed.

(** Recover the analytic label and its material trajectory. *)
Lemma fast_material p m K f0 f q r M
    (hp:1<p) (data:RegularGraph p m K f0 f q r M)
    (he:GraphEquation p q r M) x (hx0:0<x<=1) :
    exists z y:R->R, z 0=x /\ y 0=f0 x /\ Material p (diag f) (diag q) z y.
Proof.
  destruct data as [h0 hi hx ht hq hsec hm [hs hs'] hM hK hc hl].
  assert (hb:forall x a, window a -> Rabs (field_u p q M x a) <= 1/4).
  { intros x' a ha. unfold field_u. rewrite <- (hm a ha).
    exact (proj1 (slope_bound p _ _ m hp hs hs' (hM x' a ha) (hM a a ha))). }
  destruct (flow_exists (field_u p q M) K hK hc hl hb x) as [z [hz hdz]].
  exists z, (fun a=>f (z a) a). split; [exact hz|]. split; [rewrite hz; apply hi; lra|].
  assert (chain:forall a, window a ->
      derivable_pt_lim (fun t=>f (z t) t) a
        (r (z a) a+q (z a) a*field_u p q M (z a) a)).
  { intros a ha. exact (graph_chain f q r z _ _ (hdz a ha) hx
          (ht (z a) a ha) (hq (z a) a ha)). }
  constructor.
  - intros a ha. exact (conj (cont_d _ _ _ (hdz a ha)) (cont_d _ _ _ (chain a ha))).
  - intros a ha. assert (hw:window a) by (unfold window; lra).
    exact (ex_intro _ _ (conj (hdz a hw) (hb _ _ hw))).
  - intros a ha heq. unfold diag. now rewrite heq.
  - intros a ha before. assert (hw:window a) by (unfold window; lra).
    destruct (MVT_cor2 z (fun b=>field_u p q M (z b) b) 0 a (proj1 ha)
      (fun b hh=>hdz b ltac:(lra))) as [c [hval hcb]].
    pose proof (Rle_abs (field_u p q M (z c) c)).
    pose proof (hb (z c) c ltac:(unfold window; lra)).
    assert (hbox:0<=z a<=2) by nra.
    exists (M (z a) a),(q (z a) a). split; [apply hsec; assumption|].
    split; [exact (hdz _ hw)|].
    specialize (chain a hw). rewrite (he _ _ hbox hw) in chain. exact chain.
Qed.

Theorem fast_graph_sweep_sharp p m K f0 f q r M
  (hp:1<p) (data:RegularGraph p m K f0 f q r M) (he:GraphEquation p q r M)
  (d:R) (hd:0<d) (hs:p*m*m*(1+d)/2<=d) :
    exists T, 0<T<=p*(1+d) /\ WinsWithin ((p-1)/p) (Graph f0) T.
Proof.
  pose proof (fast_material _ _ _ _ _ _ _ _ hp data he) as solution.
  destruct data as [h0 hi hx ht hq hsec hm [hm0 hm1] hM hK hc hl].
  assert (small:forall a, window a -> Rabs (diag q a)<=m).
  { intros a ha. unfold diag. rewrite <-(hm a ha). now apply hM. }
  destruct (build_time p m (diag q) hp hm0 hm1
    (fun a ha=>diag_cont q a (hq a a ha)) small) as [t [k clock]].
  assert (start:diag f 0=0) by (unfold diag; rewrite hi by lra; exact h0).
  pose proof (hunter_admissible _ _ _ _ _ hp start
     (diagonal_velocity p f q r M hx ht hq hm he) clock) as adm.
  set (T:=Rmin (t (3/2)) (p*(1+d))).
  assert (Tp:0<T) by (apply Rmin_pos; [apply (proj1 (time_bound _ _ _ _ clock))|nra]).
  exists T. split; [split; [exact Tp|apply Rmin_r]|].
  exists (reparam (hunter p (diag f)) k). split.
  - destruct adm as [h00 [_ ch]]. split; [exact h00|]. split; [lra|].
    intros s b hsb hle hbt. apply ch; [exact hsb|exact hle|].
    exact (Rle_trans _ _ _ hbt (Rmin_l _ _)).
  - intros w [x [[xp xb] ->]].
    destruct xp as [positive|eq].
    + destruct (solution x (conj positive xb)) as [z [y [hz [hy mat]]]].
      destruct (material_first_hit _ _ _ _ _ _ _ hp clock mat ltac:(lra))
        as [b [hb hit]].
      rewrite hz,hy in hit.
      exists (reparam (target p z y) k),b. split; [|exact hit].
      apply Rmin_glb; [exact hb|].
      assert (vp:0<=(p-1)/p) by (left;apply Rdiv_lt_0_compat; lra).
      pose proof (hit_horizontal _ _ _ _ _ _ vp hit) as upper.
      change (p*k b<=x+(p-1)/p*b) in upper.
      apply (fast_deadline p m d b x hp hd hs xb).
      eapply Rle_trans; [|exact upper].
      exact (fast_clock_bound p m b (diag q) t k hp hm0 clock small
         (conj (proj1 (proj2 hit)) hb)).
    + subst x. rewrite h0.
      exists (fun _=>origin),0. split; [lra|apply origin_hit; exact (proj1 adm)].
Qed.

Theorem fast_graph_sweep p m K f0 f q r M
  (hp:1<p) (data:RegularGraph p m K f0 f q r M) (he:GraphEquation p q r M)
  (d:R) (hd:0<d) (hs:p*m*m*(1+d)<=d) :
    exists T, 0<T<=p*(1+d) /\ WinsWithin ((p-1)/p) (Graph f0) T.
Proof.
  exact (fast_graph_sweep_sharp _ _ _ _ _ _ _ _ hp data he d hd ltac:(lra)).
Qed.
