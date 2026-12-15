(** Two strengthenings. Allow a Lipschitz top derivative in the initial
    data, and get arbitrarily close to the necessary time p at V=1-1/p. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export Consequences InitialLip FastSweep.
From Snitch Require Import Slopes Similarity.
Local Open Scope R_scope.

Lemma control_lip n (hn:(2<=S n)%nat) (cap:R) (hcap:0<cap) :
  exists e:R, 0<e /\ forall f0, SmallLipGraph (S n) e f0 ->
    exists m K f q r M, 0<m<=cap /\ RegularGraph (INR (S n)) m K f0 f q r M /\
                       GraphEquation (INR (S n)) q r M.
Proof.
  destruct (transformed_data_control n hn cap hcap) as [a [ha solve]].
  destruct (initial_transform_lip n) as [C [hC init]].
  assert (he:0<a/C) by (apply Rdiv_lt_0_compat; lra).
  exists (a/C). split; [exact he|]. intros f0 hf.
  destruct (init _ _ he hf) as [i [hi hw]].
  replace (C*(a/C)) with a in hi by (field;lra).
  assert (td:TransformData n a f0).
  { destruct hf as [hz hc]. split; [exact hz|]. split.
    - intros x hx. exact (proj1 (sm_lip_head _ _ _ hc x hx)).
    - exists i. split; assumption. }
  destruct (solve _ td) as [m [K [f [q [r [M [hm [data tr]]]]]]]].
  exists m,K,f,q,r,M. split; [exact hm|]. split; [exact data|].
  exact (transport_to_graph _ _ _ _ _ _ _ _ data tr).
Qed.

(** The necessary time for the far endpoint is at least 1/(1-v). *)
Theorem graph_lower_bound v f0 T (hv:0<v<1) (hw:WinsWithin v (Graph f0) T) :
     1/(1-v)<=T.
Proof.
  destruct hw as [H [ha hits]].
  assert (hx:Graph f0 (1,f0 1)) by (exists 1; split; [lra|reflexivity]).
  destruct (hits _ hx) as [S [b [hb hit]]].
  pose proof (necessary_time v T b H S _ ha hb hit) as h.
  unfold sqdist, origin, length2 in h. cbn [fst snd] in h.
  rewrite !Rminus_0_r, Rmult_1_r in h.
  pose proof (norm_graph_lower (f0 1)).
  apply (Rmult_le_reg_r (1-v)); [lra|].
  replace (1/(1-v)*(1-v)) with 1 by (field;lra). nra.
Qed.

Theorem normalized_lower_bound p f0 T (hp:(2<=p)%nat)
    (hw:WinsWithin (normalized p) (Graph f0) T) : INR p<=T.
Proof.
  pose proof (graph_lower_bound _ _ _ (normalized_range p hp) hw) as h.
  pose proof (lt_1_INR p hp). unfold normalized in h.
  replace (1/(1-(INR p-1)/INR p)) with (INR p) in h by (field;lra). exact h.
Qed.

Definition precision (p d:R) := d/(p*(1+d)).
Lemma precision_bound p m d (hp:1<p) (hd:0<d) (hm:0<m<=precision p d) :
    p*m*m*(1+d)<=d.
Proof.
  assert (c:p*precision p d*(1+d)=d) by (unfold precision;field;lra).
  assert (a:0<p*(1+d)) by nra.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ a) (proj2 hm)) as step.
  assert (b:m<=1) by nra.
  assert (b':m*m<=m) by nra.
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ a) b'). nra.
Qed.

Theorem near_optimal_sweep p (hp:(2<=p)%nat) (d:R) (hd:0<d) :
  exists e, 0<e /\ forall f0, SmallLipGraph p e f0 ->
      exists T, INR p<=T<=INR p*(1+d) /\ WinsWithin (normalized p) (Graph f0) T.
Proof.
  pose proof (lt_1_INR p hp) as h.
  destruct p as [|n]; [lia|].
  assert (hc:0<precision (INR (S n)) d) by (apply Rdiv_lt_0_compat; nra).
  destruct (control_lip n hp _ hc) as [e [he solve]].
  exists e. split; [exact he|]. intros f0 hf.
  destruct (solve _ hf) as [m [K [f [q [r [M [hm [data eq]]]]]]]].
  destruct (fast_graph_sweep _ _ _ _ _ _ _ _ h data eq d hd
    (precision_bound _ _ _ h hd hm)) as [T [[ht hb] win]].
  exists T. split; [|exact win]. split; [|exact hb].
  exact (normalized_lower_bound _ _ _ hp win).
Qed.

Theorem sharp_limit p (hp:(2<=p)%nat) (d:R) (hd:0<d) :
  exists e, 0<e /\ forall f0, SmallGraph p e f0 ->
      exists T, INR p<=T<=INR p*(1+d) /\ ExactBy (normalized p) (Graph f0) T.
Proof.
  destruct (near_optimal_sweep p hp d hd) as [e [he solve]].
  exists e. split; [exact he|]. intros f0 hf.
  destruct (solve f0 (sm_lip_inclusion _ _ _ hf)) as [T [b w]].
  exists T. split; [exact b|]. apply exact_by; [pose proof (normalized_range p hp); lra|exact w].
Qed.

(** General real speeds. The lower bound applies to all paths. The
    upper bound uses the least possible integer in the speed reduction. *)
Theorem every_speed_lip (v d:R) (hv:0<v<1) (hd:0<d) :
  exists (p:nat) (e:R), (2<=p)%nat /\ INR p-1 < 1/(1-v)<=INR p /\
    0<e /\ forall f0, SmallLipGraph p e f0 ->
      exists t, 1/(1-v)<=t<=(1+d)*(INR p-1)/v /\ ExactBy v (Graph f0) t.
Proof.
  destruct (choose_integer_speed v hv) as [p [hp [ceil [hv' _]]]].
  destruct (near_optimal_sweep p hp d hd) as [e [he sweep]].
  exists p,e. split; [exact hp|]. split; [exact ceil|]. split; [exact he|].
  intros f0 hf. destruct (sweep f0 hf) as [T [ht win]].
  pose proof (lt_1_INR p hp).
  destruct (scaled_deadline p v (1+d) T _ hp (conj (proj1 hv) hv') ltac:(lra) win)
    as [t [[_ hi] w]].
  exists t. split; [exact (conj (graph_lower_bound _ _ _ hv w) hi)|].
  apply exact_by; [lra|exact w].
Qed.

(** A whole collection of disjoint subarcs may use the same path,
    including subarcs which exclude the left endpoint. *)
Theorem capture_subset v T f0 s c d (C:Family) (hv:0<=v) (hs:0<s) (hr:c*c+d*d=1)
    (sub:forall x,C x -> Image s c d (Graph f0) x) (w:ExactBy v (Graph f0) T) :
    ExactBy v C (s*T).
Proof.
  assert (win:WinsWithin v (Graph f0) T).
  { destruct w as [H [ha hw]]. exists H. split; [exact ha|].
    intros x hx. destruct (hw x hx) as [S [b [hb [hit _]]]]. now exists S,b. }
  destruct (similar_wins_within s c d hs hr _ _ _ win) as [H [ha hw]].
  apply exact_by; [exact hv|]. exists H. split; [exact ha|]. intros x hx. exact (hw x (sub x hx)).
Qed.
