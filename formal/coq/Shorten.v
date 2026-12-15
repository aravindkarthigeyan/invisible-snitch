(** Restrict each ideal arc to its initial subarc of length t in the
    original parameter. Orient the retained subarcs so their vertical
    projections increase. This is a geometric target for an ambient
    motion, not a physical deletion of any surviving labels. *)
From Coq Require Import Reals List Psatz Field.
From Snitch Require Import AnalysisBase JetBounds.
From Snitch Require Export FarArcs ArcStability.
Local Open Scope R_scope.

Definition short_param (t:R) (A:FarArc) (u:R) :=
  if Rlt_dec (diff (ay A) 0) 0 then t*(1-u) else t*u.
Definition short_rate (t:R) (A:FarArc) :=
  if Rlt_dec (diff (ay A) 0) 0 then -t else t.
Definition short_arc (t:R) (A:FarArc) : FarArc :=
  {| ax:=fun u=>ax A (short_param t A u);
     ay:=fun u=>ay A (short_param t A u) |}.

Lemma short_param_range t A u (ht:0<t) (hu:0<=u<=1) :
    0<=short_param t A u<=t.
Proof. unfold short_param. destruct Rlt_dec; split; nra. Qed.

Lemma short_param_onto t A x (ht:0<t) (hx:0<=x<=t) :
    exists u,0<=u<=1 /\ short_param t A u=x.
Proof.
  assert (e:x/t*t=x) by (field;lra).
  assert (b:0<=x/t<=1) by (split;nra).
  unfold short_param. destruct Rlt_dec.
  - exists (1-x/t). split; [split;lra|field;lra].
  - exists (x/t). split; [exact b|field;lra].
Qed.

Lemma short_param_deriv t A u :
    derivable_pt_lim (short_param t A) u (short_rate t A).
Proof.
  unfold short_param,short_rate. destruct Rlt_dec.
  - replace (-t) with (t*(0-1)) by ring.
    exact (derivable_pt_lim_scal _ t _ _
       (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_const 1 u) (derivable_pt_lim_id u))).
  - pose proof (derivable_pt_lim_scal id t _ _ (derivable_pt_lim_id u)) as d.
    rewrite Rmult_1_r in d. exact d.
Qed.

Lemma short_param_norm j t A : finite_norm j (short_param t A).
Proof.
  unfold short_param. destruct Rlt_dec.
  - exact (fn_mul _ _ _ (fn_constant j t)
      (fn_diff _ _ _ (fn_constant j 1) (ex_intro (fun B=>Small j B id) 1 (sm_id j)))).
  - exact (fn_mul _ _ _ (fn_constant j t) (ex_intro (fun B=>Small j B id) 1 (sm_id j))).
Qed.

Lemma short_comp j t A f (ht:0<t<=1) (hf:finite_norm j f) :
    finite_norm j (fun u=>f (short_param t A u)).
Proof.
  destruct (short_param_norm j t A) as [B hb].
  pose proof (sm_nonneg _ _ _ hb).
  destruct (sm_comp j (B+1) ltac:(lra)) as [K [hk comp]].
  destruct hf as [D hd]. exists (K*D).
  apply comp; [exact hd|eapply small_increase; [exact hb|lra]|].
  intros u hu. pose proof (short_param_range t A u (proj1 ht) hu). lra.
Qed.

(** Continuity at zero gives control on the whole closed subinterval,
    including its two endpoints. *)
Lemma shorten_cont f (hf:continuity_pt f 0) e (he:0<e) :
    exists d,0<d /\ forall u,0<=u<=d -> Rabs(f u-f 0)<e.
Proof.
  destruct (hf _ he) as [r [hr near]]. exists (r/2). split; [lra|].
  intros u hu. destruct (Req_dec u 0) as [->|hn].
  - rewrite Rminus_diag, Rabs_R0. exact he.
  - apply near. split; [split; [exact I|now intros h; apply hn; symmetry]|].
    change (Rabs(u-0)<r). rewrite Rabs_pos_eq; lra.
Qed.

(** No tangent becomes horizontal for t small, and the orientation
    depends solely on the sign of the initial tangent. *)
Lemma shorten_tangent j A (hy:finite_norm (S j) (ay A))
    (tr:exists dy,derivable_pt_lim (ay A) 0 dy /\ dy<>0) :
    exists d,0<d /\ forall t,0<t<=d -> forall u,0<=u<=1 ->
    exists v,derivable_pt_lim (ay (short_arc t A)) u v /\ 0<v.
Proof.
  destruct hy as [B [h [dy [dd bd]]]].
  destruct tr as [v [dv nv]].
  assert (d0:diff (ay A) 0=dy 0) by (apply diff_eq,dd;lra).
  assert (nz:dy 0<>0) by (rewrite <- d0, (diff_eq _ _ _ dv);exact nv).
  destruct (shorten_cont _ (proj1 (sm_head _ _ _ bd 0 ltac:(lra))) _
        (Rabs_pos_lt _ nz)) as [r [hr near]].
  exists (Rmin r 1). split; [apply Rmin_glb_lt;lra|]. intros t ht u hu.
  pose proof (short_param_range t A u (proj1 ht) hu).
  pose proof (Rmin_l r 1). pose proof (Rmin_r r 1).
  specialize (near (short_param t A u) ltac:(lra)).
  apply Rabs_def2 in near.
  exists (dy (short_param t A u)*short_rate t A). split.
  - exact (derivable_pt_lim_comp _ _ _ _ _ (short_param_deriv t A u)
             (dd (short_param t A u) ltac:(lra))).
  - unfold short_rate. rewrite d0. destruct Rlt_dec.
    + rewrite Rabs_left in near by lra. nra.
    + rewrite Rabs_pos_eq in near by lra. nra.
Qed.

Lemma shorten_pair A B (ha:continuity_pt (ay A) 0) (hb:continuity_pt (ay B) 0)
    (hne:ay A 0<>ay B 0) :
    exists d,0<d /\ forall t,0<t<=d -> arc_disjoint (short_arc t A) (short_arc t B).
Proof.
  set (e:=Rabs (ay A 0-ay B 0)/3).
  assert (he:0<e) by (unfold e; pose proof
      (Rabs_pos_lt (ay A 0-ay B 0) ltac:(lra));lra).
  destruct (shorten_cont _ ha _ he) as [a [pa ca]].
  destruct (shorten_cont _ hb _ he) as [b [pb cb]].
  exists (Rmin a b). split; [apply Rmin_glb_lt;lra|]. intros t ht u v hu hv.
  pose proof (short_param_range t A u (proj1 ht) hu).
  pose proof (short_param_range t B v (proj1 ht) hv).
  pose proof (Rmin_l a b). pose proof (Rmin_r a b).
  specialize (ca (short_param t A u) ltac:(lra)). apply Rabs_def2 in ca.
  specialize (cb (short_param t B v) ltac:(lra)). apply Rabs_def2 in cb.
  cbn [short_arc ay]. unfold e in *.
  destruct (Rle_dec (ay A 0) (ay B 0)).
  - rewrite Rabs_left1 in * by lra. lra.
  - rewrite Rabs_pos_eq in * by lra. lra.
Qed.

Lemma shorten_separate A L (ha:continuity_pt (ay A) 0)
    (hb:forall B,In B L -> continuity_pt (ay B) 0)
    (sep:forall B,In B L -> ay A 0<>ay B 0) :
    exists d,0<d /\ forall t,0<t<=d ->
      forall B, In B (map (short_arc t) L) -> arc_disjoint (short_arc t A) B.
Proof.
  induction L as [|B L ih].
  - exists 1. split; [lra|]. intros t ht C hc. contradiction.
  - destruct (ih (fun C h=>hb C (or_intror h)) (fun C h=>sep C (or_intror h)))
      as [a [pa tail]].
    destruct (shorten_pair A B ha (hb B (or_introl eq_refl)) (sep B (or_introl eq_refl)))
      as [b [pb head]].
    exists (Rmin a b). split; [apply Rmin_glb_lt;assumption|].
    intros t ht C hc. pose proof (Rmin_l a b). pose proof (Rmin_r a b).
    destruct hc as [<-|hc]; [now apply head; lra|].
    exact (tail t ltac:(lra) C hc).
Qed.

(** First prove qualitative projection using a common small t for the
    entire list. The derivative lower bound may shrink with t. *)
Theorem shorten_strict j (L:list FarArc) (nd:NoDup L)
    (reg:forall A,In A L -> finite_norm (S j) (ax A) /\ finite_norm (S j) (ay A) /\
      exists dy,derivable_pt_lim (ay A) 0 dy /\ dy<>0)
    (sep:forall A B,In A L -> In B L -> A<>B -> ay A 0<>ay B 0) :
    exists eta:R,0<eta<=1 /\ forall t:R,0<t<=eta ->
      strict_arcs (S j) (map (short_arc t) L).
Proof.
  induction L as [|A L ih].
  - exists 1. split; [lra|]. intros t ht. exact I.
  - apply NoDup_cons_iff in nd. destruct nd as [na nd].
    destruct (reg A (or_introl eq_refl)) as [hx [hy tr]].
    destruct (shorten_tangent j A hy tr) as [a [pa pos]].
    assert (c:forall B, In B (A::L) -> continuity_pt (ay B) 0).
    { intros B h. destruct (proj2 (proj2 (reg B h))) as [d [dd _]].
      exact (cont_d _ _ _ dd). }
    assert (neq:forall B,In B L -> ay A 0<>ay B 0).
    { intros B h. apply sep; [left;reflexivity|right;assumption|].
      intro eq. subst B. exact (na h). }
    destruct (shorten_separate A L (c _ (or_introl eq_refl))
      (fun B h=>c B (or_intror h)) neq) as [b [pb dis]].
    destruct (ih nd (fun B h=>reg B (or_intror h))
        (fun B C h k=>sep B C (or_intror h) (or_intror k))) as [d [pd tail]].
    pose proof (Rmin_l a b). pose proof (Rmin_r a b).
    pose proof (Rmin_l (Rmin a b) d). pose proof (Rmin_r (Rmin a b) d).
    exists (Rmin (Rmin a b) d).
    split; [split; [apply Rmin_glb_lt; [apply Rmin_glb_lt|];lra|lra]|].
    intros t ht. split.
    + split; [exact (short_comp _ t A _ ltac:(lra) hx)|].
      split; [exact (short_comp _ t A _ ltac:(lra) hy)|exact (pos t ltac:(lra))].
    + split; [exact (dis t ltac:(lra))|exact (tail t ltac:(lra))].
Qed.

Theorem shorten_arcs j (hj:(1<=j)%nat) (L:list FarArc) (nd:NoDup L)
    (reg:forall A,In A L -> finite_norm j (ax A) /\ finite_norm j (ay A) /\
      exists dy,derivable_pt_lim (ay A) 0 dy /\ dy<>0)
    (sep:forall A B,In A L -> In B L -> A<>B -> ay A 0<>ay B 0) :
    exists eta:R,0<eta /\ forall t:R,0<t<=eta ->
      exists M gap, 1<=M /\ 0<gap /\ good_arcs j M gap (map (short_arc t) L).
Proof.
  destruct j as [|j]; [lia|].
  destruct (shorten_strict j L nd reg sep) as [eta [he ok]].
  exists eta. split; [lra|]. intros t ht.
  exact (strict_good_arcs _ _ (ok _ ht)).
Qed.

(** Reversal only changes the orientation. Each parameter in [0,t]
    has a representative in the normalized interval. *)
Theorem short_family R0 L t z (ht:0<t) :
    far_family R0 (map (short_arc t) L) z <->
    exists A, In A L /\ exists x,0<=x<=t /\ z=(R0+ax A x,ay A x).
Proof.
  split.
  - intros [B [h [u [hu hz]]]]. apply in_map_iff in h.
    destruct h as [A [<- ha]]. exists A. split; [assumption|].
    exists (short_param t A u). exact (conj (short_param_range _ _ _ ht hu) hz).
  - intros [A [ha [x [hx hz]]]]. destruct (short_param_onto t A x ht hx) as [u [hu eq]].
    exists (short_arc t A). split; [now apply in_map|]. exists u. split; [exact hu|].
    cbn [short_arc ax ay]. now rewrite eq.
Qed.
