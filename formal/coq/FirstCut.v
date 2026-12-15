(** The two endpoints of a transverse stop, curves.tex 137-172.
    Each endpoint is witnessed by a sequence of genuine surviving
    trajectories from the prescribed family. No trajectory starting at
    the captured label is extended after its contact. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export StraightRun ScaleLimits CutLimits ChartLimit
  Transverse TransverseSides Earlier SimilarStage.
Local Open Scope R_scope.

Definition cutTime p d := d/(1-normalized p).
Definition endAfter p T z := radial 1 (runEnd p T z).
Definition tendsPoint (u:nat->Point) (z:Point) :=
  Un_cv (fun n=>fst (u n)) (fst z) /\ Un_cv (fun n=>snd (u n)) (snd z).

Lemma cutTime_pos p (hp:(2<=p)%nat) d (hd:0<d) : 0<cutTime p d.
Proof. pose proof (normalized_range _ hp). apply Rdiv_lt_0_compat; lra. Qed.

Lemma cut_time_shift p (hp:(2<=p)%nat) d x y :
    remainingB p x y (cutTime p d)=straightB p x y-(1+normalized p)*d.
Proof.
  unfold remainingB, cutTime. pose proof (normalized_range _ hp). field; lra.
Qed.

Theorem side_limit p (hp:(2<=p)%nat) d (hd:0<d) (x y:nat->R)
    (hx:Un_cv x d) (hy:Un_cv y 0) (ny:forall n,y n<>0)
    L (hL:forall n,Rabs (x n-d)<=L*Rabs (y n)) s (hs:s*s=1)
    (hsg:forall n,signY (y n)=s) :
    tendsPoint (fun n=>endAfter p (cutTime p d) (x n,y n)) (cut_end (normalized p) s).
Proof.
  destruct (scale_limits _ hp _ hd _ _ hx hy ny) as [ha hr].
  pose proof (transverse_ratio _ hp _ hd _ _ hx hy ny L hL hr) as h.
  set (A:=fun n=>scaleY p (x n) (y n)).
  set (B:=fun n=>straightB p (x n) (y n)-(1+normalized p)*d).
  assert (e:(fun n=>endAfter p (cutTime p d) (x n,y n))=
            (fun n=>radial 1 (chart_offset p s (A n) (B n)))).
  { apply functional_extensionality. intro n. unfold endAfter,runEnd. cbn [fst snd].
    destruct (Req_EM_T (y n) 0) as [eq|ne]; [contradiction (ny n)|].
    rewrite hsg, cut_time_shift by assumption. reflexivity. }
  rewrite e. exact (chart_cut_limit _ hp s hs A B
    (fun n=>proj1 (initial_chart p hp _ _ (ny n))) ha h).
Qed.

(** A stop past the hit gives a common limit from either side. *)
Theorem earlier_side_limit p (hp:(2<=p)%nat) d (hd:0<d) T (hT:cutTime p d<T)
    (x y:nat->R) (hx:Un_cv x d) (hy:Un_cv y 0) (ny:forall n,y n<>0) :
    tendsPoint (fun n=>endAfter p T (x n,y n))
       (((1+normalized p)*d-(1-(normalized p)^2)*T)/(1-normalized p)-1,0).
Proof.
  assert (eq:(fun n=>endAfter p T (x n,y n))=(fun n=>radial 1
     (chart_offset p (signY (y n)) (scaleY p (x n) (y n)) (remainingB p (x n) (y n) T)))).
  { apply functional_extensionality. intro n. unfold endAfter,runEnd. cbn [fst snd].
    destruct (Req_EM_T (y n) 0); [contradiction (ny n)|reflexivity]. }
  rewrite eq. exact (earlier_wait_limit p hp d hd T hT x y hx hy ny 1).
Qed.

Definition CutLimit (p:nat) (C:Family) (d s:R) :=
  let T:=cutTime p d in
  let E:=cut_end (normalized p) s in
  ~postWait p T C E /\
  exists z q:nat->Point, tendsPoint z (d,0) /\
    (forall n, C (z n) /\ signY (snd (z n))=s /\
       survives (normalized p) (T+1/normalized p) (runWait T) (z n) (q n) /\
       postWait p T C (q n)) /\ tendsPoint q E.

Theorem reached_side p (hp:(2<=p)%nat) (C:Family) (x y:R->R) t dx dy
    (hx:derivable_pt_lim x t dx) (hy:derivable_pt_lim y t dy)
    (ny:dy<>0) (yz:y t=0) (hd:0<x t)
    delta (pd:0<delta) (hc:forall u, Rabs (u-t)<delta -> C (x u,y u))
    s (hs:s*s=1) : CutLimit p C (x t) s.
Proof.
  pose proof (Rlt_le _ _ (cutTime_pos _ hp _ hd)) as ht.
  destruct (transverse_sides_near y t dy hy ny yz s hs delta pd)
    as [u [hu sides]].
  assert (non:forall n,y (u n)<>0) by (intro n; exact (proj1 (proj2 (sides n)))).
  destruct (transverse_cone_seq x y t dx dy hx hy ny yz u hu non) as [L [_ cone]].
  pose proof (continuity_seq x u t (cont_d _ _ _ hx) hu) as cxu.
  pose proof (continuity_seq y u t (cont_d _ _ _ hy) hu) as cyu. rewrite yz in cyu.
  split; [apply cut_end_fresh; [exact (normalized_range p hp)|exact hs]|].
  exists (fun n=>(x (u n),y (u n))),
    (fun n=>endAfter p (cutTime p (x t)) (x (u n),y (u n))).
  split; [exact (conj cxu cyu)|]. split.
  - intro n. destruct (sides n) as [near [ne sig]].
    assert (ns:~struck p (cutTime p (x t)) (x (u n),y (u n))) by (intros [eq _];exact (ne eq)).
    split; [exact (hc _ near)|]. split; [exact sig|]. split.
    + exact (run_wait_survivor _ hp _ ht _ ns).
    + apply (proj2 (postWait_iff _ hp _ ht C _)).
      exists (x (u n),y (u n)). exact (conj (hc _ near) (conj ns eq_refl)).
  - exact (side_limit _ hp _ hd (fun n=>x (u n)) (fun n=>y (u n)) cxu cyu
      non L cone s hs (fun n=>proj2 (proj2 (sides n)))).
Qed.

Lemma endpoint_gap v (hv:0<v<1) :
    sqdist (cut_end v 1) (cut_end v (-1))=4*(1-v^2).
Proof.
  unfold sqdist,cut_end,length2. cbn [fst snd].
  pose proof (sqrt_def (1-v^2) ltac:(nra)). nra.
Qed.

From Snitch Require Import Speed.
(** The local geometric step, for a family containing a regular
    crossing. No compactness or genericity assumption on other labels
    is needed. It leaves global reparametrization as a separate task. *)
Theorem first_cut p (hp:(2<=p)%nat) (C:Family) (x y:R->R) t dx dy
    (hx:derivable_pt_lim x t dx) (hy:derivable_pt_lim y t dy)
    (ny:dy<>0) (yz:y t=0) (hd:0<x t)
    delta (pd:0<delta) (hc:forall u, Rabs (u-t)<delta -> C (x u,y u)) :
    let d:=x t in let v:=normalized p in let T:=cutTime p d in
    Stage v C (postWait p T C) (runWait T) (T+1/v) /\
    FirstHit v (runWait T) (flee_right v d) (d,0) T /\
    CutLimit p C d 1 /\ CutLimit p C d (-1) /\
    cut_end v 1<>cut_end v (-1) /\
    sqdist (cut_end v 1) (cut_end v (-1))=4*(1-v^2).
Proof.
  cbv zeta. pose proof (normalized_range _ hp) as hv.
  pose proof (reached_side _ hp C x y t dx dy hx hy ny yz hd delta pd hc) as side.
  split; [apply run_wait_stage; [exact hp|left;now apply cutTime_pos]|].
  split; [apply hit_in_first_stage; [apply Rle_refl|apply segment_hit;lra]|].
  split; [apply side;ring|]. split; [apply side;ring|].
  split; [apply cut_end_distinct|apply endpoint_gap]; exact hv.
Qed.

Corollary half_speed_gap :
  sqrt (sqdist (cut_end (normalized 2) 1) (cut_end (normalized 2) (-1)))=sqrt 3.
Proof.
  rewrite endpoint_gap by (apply normalized_range;lia).
  f_equal. unfold normalized. simpl. field.
Qed.
