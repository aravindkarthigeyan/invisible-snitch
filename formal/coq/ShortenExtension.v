(** Patch local graph Hamiltonians by products of univariate cutoffs.
    The current Hamiltonian vanishes on every arc. For a local graph G
    and cutoff M use H + M (G-H). Wherever M can contribute, G vanishes
    on the trace and has the requested gradient. Thus the product rule
    preserves all previously matched gradients, without a partition of
    unity or a division by a sum of products. *)
From Coq Require Import Reals Psatz List Classical_Prop.
From Snitch Require Export WideGraph TensorCutoff GraphIsolation.
Local Open Scope R_scope.

Definition patch_map (H M G:Field) : Field :=
    fun x y=>H x y+M x y*(G x y-H x y).

Lemma patch_partials F (tf:Tensor F) x y : exists a b,partials F x y a b.
Proof.
  induction tf as [f g wf wg|F G tf (a & b & [da db]) tg (c & d & [dc dd])].
  - destruct (proj2 wf) as (u & du & _),(proj2 wg) as (v & dv & _).
    exists (u x*g y),(f x*v y).
    exact (conj (derivable_pt_lim_scal_right _ _ _ _ (du x))
                (derivable_pt_lim_scal _ _ _ _ (dv y))).
  - exists (a+c),(b+d).
    exact (conj (derivable_pt_lim_plus _ _ _ _ _ da dc)
                (derivable_pt_lim_plus _ _ _ _ _ db dd)).
Qed.

Lemma patch_rule H M G x y a b c d e f
    (dh:partials H x y a b) (dm:partials M x y c d) (dg:partials G x y e f) :
    partials (patch_map H M G) x y
      (a+(c*(G x y-H x y)+M x y*(e-a)))
      (b+(d*(G x y-H x y)+M x y*(f-b))).
Proof.
  destruct dh as [u v],dm as [w z],dg as [p q].
  exact (conj
    (derivable_pt_lim_plus _ _ _ _ _ u (derivable_pt_lim_mult _ _ _ _ _ w
       (derivable_pt_lim_minus _ _ _ _ _ p u)))
    (derivable_pt_lim_plus _ _ _ _ _ v (derivable_pt_lim_mult _ _ _ _ _ z
       (derivable_pt_lim_minus _ _ _ _ _ q v)))).
Qed.

Lemma patch_point H M G (th:Tensor H) (tm:Tensor M) (tg:Tensor G)
    x y a b (hz:H x y=0)
    (support:(M x y=0 /\ partials M x y 0 0) \/ (G x y=0 /\ partials G x y a b)) :
    patch_map H M G x y=0 /\
    (partials H x y a b \/ M x y=1 -> partials (patch_map H M G) x y a b).
Proof.
  destruct support as [[mz dm]|[gz dg]].
  - split;[unfold patch_map;rewrite hz,mz;ring|]. intros [dh|eq];[|lra].
    destruct (patch_partials G tg x y) as (u & v & dg).
    pose proof (patch_rule _ _ _ _ _ _ _ _ _ _ _ dh dm dg) as dz.
    now rewrite mz,!Rmult_0_l,!Rplus_0_r in dz.
  - destruct (patch_partials M tm x y) as (u & v & dm).
    split;[unfold patch_map;rewrite hz,gz;ring|]. intros [dh|eq].
    + pose proof (patch_rule _ _ _ _ _ _ _ _ _ _ _ dh dm dg) as dz.
      now rewrite gz,hz,!Rminus_diag,!Rmult_0_r,!Rplus_0_r in dz.
    + destruct (patch_partials H th x y) as (w & z & dh).
      pose proof (patch_rule _ _ _ _ _ _ _ _ _ _ _ dh dm dg) as dz.
      rewrite gz,hz,eq,!Rminus_diag,!Rmult_0_r,!Rmult_1_l,!Rplus_0_l in dz.
      replace (w+(a-w)) with a in dz by ring.
      replace (z+(b-z)) with b in dz by ring. exact dz.
Qed.

Definition patch_zero L H :=
  Tensor H /\ forall A,In A L -> forall t,0<=t<=1 -> H (ax A t) (ay A t)=0.

Definition patch_match H A t :=
   partials H (ax A t) (ay A t) (-short_value (ay A) t) (short_value (ax A) t).

Definition patch_keeps L H J :=
  forall A,In A L -> forall t,0<=t<=1 -> patch_match H A t -> patch_match J A t.

Lemma patch_cont f a (cf:continuity_pt f a) d (pd:0<d) :
    exists k,0<k /\ forall t,Rabs (t-a)<k -> Rabs (f t-f a)<d/2.
Proof.
  destruct (cf (d/2) ltac:(lra)) as (k & pk & near).
  exists k. split; [exact pk|]. intros t ht. destruct (Req_dec t a) as [->|ne].
  - rewrite Rminus_diag,Rabs_R0. lra.
  - apply near. split; [split;[exact I|lra]|exact ht].
Qed.

Lemma patch_local L (sm:SmoothList L) A (mem:In A L) a (ha:0<=a<=1) :
    exists k,0<k /\ forall H,patch_zero L H ->
      exists J,patch_zero L J /\ patch_keeps L H J /\
          forall t,0<=t<=1 -> Rabs (t-a)<k -> patch_match J A t.
Proof.
  pose proof (proj1 (proj2 sm) A mem) as sa.
  destruct (graph_chart_at _ sa a ha) as (l & r & G & inside & tg & chart).
  destruct (graph_isolation L sm A mem a ha l r inside) as (d & pd & isolate).
  destruct (tensor_cutoff (ax A a) (ay A a) d pd) as (M & tm & one & flat).
  destruct (smooth_arc_velocity _ sa a ha) as (u & v & du & dv & _).
  destruct (patch_cont _ _ (cont_d _ _ _ du) d pd) as (k & pk & cx).
  destruct (patch_cont _ _ (cont_d _ _ _ dv) d pd) as (h & ph & cy).
  exists (Rmin k h). split; [now apply Rmin_pos|]. intros H [th zero].
  set (J:=patch_map H M G).
  assert (update:forall B,In B L -> forall t,0<=t<=1 ->
      J (ax B t) (ay B t)=0 /\
      (patch_match H B t \/ M (ax B t) (ay B t)=1 -> patch_match J B t)).
  { intros B mb t ht. apply patch_point; [exact th|exact tm|exact tg|now apply zero|].
    destruct (Rlt_dec (Rabs (ax B t-ax A a)) d) as [x|x]; [|left;apply flat;left;lra].
    destruct (Rlt_dec (Rabs (ay B t-ay A a)) d) as [y|y]; [|left;apply flat;right;lra].
    destruct (isolate _ mb t ht x y) as [-> p]. right. now apply chart. }
  exists J. split.
  - split.
    + unfold J,patch_map. apply tensor_plus; [exact th|].
      apply tensor_mult; [exact tm|now apply tensor_minus].
    + intros B mb t ht. exact (proj1 (update B mb t ht)).
  - split.
    + intros B mb t ht old. apply (proj2 (update B mb t ht)). now left.
    + intros t ht near. apply (proj2 (update A mem t ht)). right.
      pose proof (Rmin_l k h). pose proof (Rmin_r k h). apply one; [apply cx|apply cy];lra.
Qed.

(** The radius of an update depends on its centre and the original
    list only. Consequently a single update at the supremum of the
    attainable prefixes extends a sufficiently long prefix past it,
    unless the whole interval can already be covered. *)
Lemma patch_arc L (sm:SmoothList L) A (mem:In A L) H (hz:patch_zero L H) :
    exists J,patch_zero L J /\ patch_keeps L H J /\
      forall t,0<=t<=1 -> patch_match J A t.
Proof.
  set (E:=fun x=>0<=x<=1 /\ exists J,patch_zero L J /\ patch_keeps L H J /\
     forall t,0<=t<=x -> patch_match J A t).
  assert (base:E 0).
  { destruct (patch_local _ sm _ mem 0 ltac:(lra)) as (k & pk & add).
    destruct (add H hz) as (J & jz & keep & local).
    split; [lra|]. exists J. split;[exact jz|]. split;[exact keep|].
    intros t ht. apply local; [lra|apply Rabs_def1;lra]. }
  assert (ub:bound E) by (exists 1;intros x [[_ h] _];exact h).
  destruct (completeness E ub (ex_intro _ _ base)) as (m & top & least).
  assert (hm:0<=m<=1).
  { split; [exact (top _ base)|]. apply least. intros x [[_ h] _]. exact h. }
  destruct (patch_local _ sm _ mem m hm) as (k & pk & add).
  assert (approach:exists z,E z /\ m-k<z).
  { apply NNPP. intro no. assert (m<=m-k).
    { apply least. intros z ez. apply Rnot_lt_le. intro lt. apply no. now exists z. }
    lra. }
  destruct approach as (z & [range Jinfo] & close).
  destruct Jinfo as (J & jz & keep & correct).
  destruct (add J jz) as (F & fz & preserve & local).
  assert (step:forall x,0<=x<=1 -> x<m+k -> E x).
  { intros x hx near. split;[exact hx|]. exists F. split; [exact fz|]. split.
    - intros B mb t ht old. apply preserve; [exact mb|exact ht|]. now apply keep.
    - intros t ht. destruct (Rle_dec t z) as [tz|tz].
      + apply preserve;[exact mem|lra|apply correct;lra].
      + apply local;[lra|apply Rabs_def1;lra]. }
  assert (finish:1<m+k).
  { apply Rnot_le_lt. intro no.
    pose proof (top _ (step (m+k/2) ltac:(lra) ltac:(lra))). lra. }
  exact (proj2 (step 1 ltac:(lra) finish)).
Qed.

Lemma patch_sublist L (sm:SmoothList L) K (sub:forall A,In A K -> In A L) :
    exists H,patch_zero L H /\ forall A,In A K -> forall t,0<=t<=1 -> patch_match H A t.
Proof.
  induction K as [|A K ih].
  - exists (fun _ _=>0). split.
    + split; [apply tensor_const|intros;reflexivity].
    + intros B none. contradiction.
  - destruct (ih (fun B mb=>sub B (or_intror mb))) as (H & hz & done).
    destruct (patch_arc _ sm A (sub A (or_introl eq_refl)) H hz) as (J & jz & keep & head).
    exists J. split;[exact jz|]. intros B [<-|mb] t ht.
    + now apply head.
    + apply keep; [apply sub;now right|exact ht|now apply done].
Qed.

Theorem smooth_shorten_extension L (sm:SmoothList L) : ShortenExtension L.
Proof.
  destruct (patch_sublist _ sm L (fun _ mem=>mem)) as (H & [tensor _] & result).
  exists H. exact (conj tensor result).
Qed.
