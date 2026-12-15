(** Conditional sweep theorem for the physical equation (8).
    The graph variables take z first and a second. The extensions
    outside the rectangle are for calculus and the scalar ODE solve.
    The PDE itself is required on [0,2]. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model Label Chain Slopes SweepCore Flow.
Open Scope R_scope.

Definition diag (f:R->R->R) := fun a => f a a.
Definition field_u (p:R) (q M:R->R->R) := fun x a => drift p (M x a) (q a a).

Record RegularGraph (p m K:R) (f0:R->R) (f q r M:R->R->R) : Prop := {
  initial_zero : f0 0 = 0;
  initial_trace : forall x, 0<=x<=1 -> f x 0 = f0 x;
  partial_z : forall x a, derivable_pt_lim (fun s=>f s a) x (q x a);
  partial_a : forall x a, window a -> derivable_pt_lim (fun s=>f x s) a (r x a);
  space_cont : forall x a, window a -> joint_cont q x a;
  secants : forall x a, 0<=x<=2 -> window a -> f x a - f a a=(x-a)*M x a;
  secant_diag : forall a, window a -> M a a = q a a;
  small_size : 0<=m<=1/2 /\ (p-1)*m^2<=1/2;
  small_secants : forall x a, window a -> Rabs (M x a)<=m;
  finite_K : 0 <= K;
  continuous_field : forall z a, continuity_pt z a ->
      continuity_pt (fun b=>field_u p q M (z b) b) a;
  field_lipschitz : forall x y a, window a ->
      Rabs (field_u p q M x a - field_u p q M y a) <= K*Rabs (x-y)
}.

Definition GraphEquation (p:R) (q r M:R->R->R) :=
  forall x a, 0<=x<=2 -> window a -> r x a = rhs p (M x a) (q x a) (q a a).

Lemma diag_cont q a (h:joint_cont q a a) : continuity_pt (diag q) a.
Proof.
  intros e he. destruct (h e he) as [delta [hd hc]].
  exists delta. split; [assumption|]. intros b [_ hb]. exact (hc b b hb hb).
Qed.

Lemma diagonal_velocity p f q r M
    (hx: forall x t:R, derivable_pt_lim (fun s=>f s t) x (q x t))
    (ht: forall x a:R, window a -> derivable_pt_lim (fun s=>f x s) a (r x a))
    (hc: forall x a:R, window a -> joint_cont q x a)
    (hm: forall a, window a -> M a a = q a a)
    (he:GraphEquation p q r M) a (ha:window a) :
    derivable_pt_lim (diag f) a (p*diag q a).
Proof.
  pose proof (graph_chain f q r id a 1 (derivable_pt_lim_id a) hx
    (ht a a ha) (hc a a ha)) as h.
  unfold id in h. rewrite (he a a ltac:(unfold window in ha; lra) ha), (hm a ha) in h.
  unfold rhs in h. unfold diag.
  replace (p*q a a) with ((p-1)*q a a + (p-1)*
    (1-sqrt (1+q a a*q a a)/sqrt (1+q a a*q a a))*
      (q a a-q a a) + q a a*1) by ring. exact h.
Qed.

(** Once a classical small solution is supplied, the labels, clock,
    pursuit path, speed bound and exact first hits are all derived. *)
Theorem exact_graph_sweep p m K f0 f q r M
    (hp:1<p) (data:RegularGraph p m K f0 f q r M)
    (he:GraphEquation p q r M) :
    exists T, 0<T<=2*p /\ WinsWithin ((p-1)/p) (Graph f0) T.
Proof.
  destruct data as [h0 hi hx ht hq hsec hm [hs hs'] hM hK hc hl].
  assert (hd:forall a, window a -> Rabs (diag q a) <= m).
  { intros a ha. unfold diag. rewrite <-(hm a ha). now apply hM. }
  assert (hb:forall x a, window a -> Rabs (field_u p q M x a) <= 1/4).
  { intros x a ha. exact (proj1 (slope_bound p _ _ m hp hs hs' (hM x a ha) (hd a ha))). }
  apply (sweep_from_material p m (diag f) (diag q) f0 hp hs hs'
      (fun a ha => diag_cont _ _ (hq a a ha)) hd
      (diagonal_velocity p f q r M hx ht hq hm he)).
  - unfold diag. rewrite hi by lra. exact h0.
  - exact h0.
  - intros x hx0.
    destruct (flow_exists (field_u p q M) K hK hc hl hb x) as [z [hz hdz]].
    exists z, (fun a=>f (z a) a). split; [exact hz|]. split.
    + rewrite hz. apply hi; lra.
    + assert (chain:forall a, window a ->
         derivable_pt_lim (fun t => f (z t) t) a
            (r (z a) a+q (z a) a*field_u p q M (z a) a)).
      { intros a ha. exact (graph_chain f q r z _ _ (hdz a ha) hx
              (ht (z a) a ha) (hq (z a) a ha)). }
      constructor.
      * intros a ha. exact (conj (cont_d _ _ _ (hdz a ha)) (cont_d _ _ _ (chain a ha))).
      * intros a ha. assert (hw:window a) by (unfold window; lra).
        exists (field_u p q M (z a) a). exact (conj (hdz _ hw) (hb _ _ hw)).
      * intros a ha heq. unfold diag. now rewrite heq.
      * intros a ha before. assert (hw:window a) by (unfold window; lra).
        destruct (MVT_cor2 z (fun b=>field_u p q M (z b) b) 0 a (proj1 ha)
          (fun b hh=>hdz b ltac:(lra))) as [c [hval hcb]].
        pose proof (Rle_abs (field_u p q M (z c) c)).
        pose proof (hb (z c) c ltac:(unfold window; lra)).
        assert (hbox:0<=z a<=2) by nra.
        exists (M (z a) a),(q (z a) a). split; [apply hsec; assumption|].
        split; [exact (hdz _ hw)|].
        specialize (chain a hw). rewrite (he _ _ hbox hw) in chain. exact chain.
Qed.
