(** Close the graph, retaining the source label.  A struck source can
    have several limiting images.  Two different sources, however,
    cannot share even a limiting image. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export FirstCut.
From Snitch Require Import Uniqueness.
Local Open Scope R_scope.

Definition LimitLabel (p:nat) (T:R) (C:Family) (x q:Point) :=
  exists u:nat->Point,
    (forall n,C (u n) /\ ~struck p T (u n)) /\
    tendsPoint u x /\ tendsPoint (fun n=>endAfter p T (u n)) q.

Lemma survivor_limit p T (C:Family) x (hx:C x) (nx:~struck p T x) :
    LimitLabel p T C x (endAfter p T x).
Proof.
  exists (fun _=>x). split; [now auto|].
  split; split; apply cut_cv_const.
Qed.

Lemma endAfter_expands p (hp:(2<=p)%nat) T (ht:0<=T) x y
    (nx:~struck p T x) (ny:~struck p T y) :
    sqdist x y <= sqdist (endAfter p T x) (endAfter p T y).
Proof.
  eapply Rle_trans; [exact (straight_separation p hp T ht x y nx ny)|].
  exact (radial_expands 1 _ _ Rle_0_1
    (runEnd_nonzero p hp T ht x nx) (runEnd_nonzero p hp T ht y ny)).
Qed.

Lemma tends_sqdist u v x y (hu:tendsPoint u x) (hv:tendsPoint v y) :
    Un_cv (fun n=>sqdist (u n) (v n)) (sqdist x y).
Proof.
  pose proof (CV_minus _ _ _ _ (proj1 hu) (proj1 hv)) as dx.
  pose proof (CV_minus _ _ _ _ (proj2 hu) (proj2 hv)) as dy.
  exact (CV_plus _ _ _ _ (CV_mult _ _ _ _ dx dx) (CV_mult _ _ _ _ dy dy)).
Qed.

(** The sequences need not approach from the same component, nor even
    belong to the same family. *)
Theorem completed_separation p (hp:(2<=p)%nat) T (ht:0<=T) C D x y q r
    (hx:LimitLabel p T C x q) (hy:LimitLabel p T D y r) :
    sqdist x y <= sqdist q r.
Proof.
  destruct hx as (u & live & ux & uq), hy as (v & alive & vy & vr).
  refine (@Rle_cv_lim _ _ _ _ _ (tends_sqdist _ _ _ _ ux vy)
    (tends_sqdist _ _ _ _ uq vr)).
  intro n. exact (endAfter_expands p hp T ht _ _
    (proj2 (live n)) (proj2 (alive n))).
Qed.

Theorem limit_source_unique p (hp:(2<=p)%nat) T (ht:0<=T) C D x y q
    (hx:LimitLabel p T C x q) (hy:LimitLabel p T D y q) : x=y.
Proof.
  pose proof (completed_separation p hp T ht C D x y q q hx hy) as h.
  destruct x as [a b], y as [c d]. unfold sqdist,length2 in h.
  cbn [fst snd] in h. rewrite !Rminus_diag in h.
  pose proof (Rle_0_sqr (a-c)). pose proof (Rle_0_sqr (b-d)).
  unfold Rsqr in *. f_equal; nra.
Qed.

Theorem caught_limit_fresh p (hp:(2<=p)%nat) T (ht:0<=T) C D x q
    (hit:struck p T x) (hx:LimitLabel p T C x q) : ~postWait p T D q.
Proof.
  intro mem. destruct (proj1 (postWait_iff p hp T ht D q) mem)
    as (y & dy & ny & ->).
  apply ny. rewrite <- (limit_source_unique p hp T ht C D x y _ hx
    (survivor_limit p T D y dy ny)). exact hit.
Qed.

(** The unit wait leaves every point of the completed front outside
    the open unit disk, including limits from the struck segment. *)
Theorem completed_range p (hp:(2<=p)%nat) T (ht:0<=T) C x q
    (hx:LimitLabel p T C x q) : 1<=length (fst q) (snd q).
Proof.
  destruct hx as (u & live & _ & a & b).
  pose proof (CV_plus _ _ _ _ (CV_mult _ _ _ _ a a)
    (CV_mult _ _ _ _ b b)) as H.
  refine (@Rle_cv_lim _ _ _ _ _ (cut_cv_const 1)
    (continuity_seq sqrt _ _ (continuity_pt_sqrt (fst q*fst q+snd q*snd q) ltac:(nra)) H)).
  intro n. change (1<=length (fst (endAfter p T (u n))) (snd (endAfter p T (u n)))).
  pose proof (runEnd_nonzero p hp T ht (u n) (proj2 (live n))) as nz.
  unfold endAfter. destruct (runEnd p T (u n)) as [c d].
  pose proof (radial_positive _ _ nz) as pos.
  rewrite radial_length by lra. lra.
Qed.

Lemma tends_continuous P t u (hc:ContinuousAt P t) (hu:Un_cv u t) :
    tendsPoint (fun n=>P (u n)) (P t).
Proof.
  exact (conj (continuity_seq _ _ _ (proj1 hc) hu)
    (continuity_seq _ _ _ (proj2 hc) hu)).
Qed.

(** No differentiability at the added endpoint is required. *)
Theorem limit_from_right p T (C:Family) (P Q:Path)
    (hP:ContinuousAt P (1/2)) (hQ:ContinuousAt Q (1/2))
    (living:forall t,1/2<t<1 -> C (P t) /\ ~struck p T (P t) /\
       Q t=endAfter p T (P t)) :
    LimitLabel p T C (P (1/2)) (Q (1/2)).
Proof.
  set (u:=fun n:nat=>1/2+1/4*(1/2)^n).
  assert (hu:Un_cv u (1/2)).
  { intros e pe. destruct (pow_lt_1_zero (1/2) ltac:(rewrite Rabs_pos_eq;lra)
      (4*e) ltac:(lra)) as [N near].
    exists N. intros n nn. specialize (near n nn).
    unfold Rdist,u. replace (1/2+1/4*(1/2)^n-1/2) with (1/4*(1/2)^n) by ring.
    rewrite Rabs_mult, (Rabs_pos_eq (1/4)) by lra. lra. }
  assert (inside:forall n,1/2<u n<1).
  { intro n. unfold u. pose proof (pow_lt (1/2) n ltac:(lra)).
    pose proof (pow_incr (1/2) 1 n ltac:(lra)) as h.
    rewrite pow1 in h. lra. }
  exists (fun n=>P (u n)). split.
  - intro n. destruct (living _ (inside n)) as (mem & ok & _). auto.
  - split; [exact (tends_continuous _ _ _ hP hu)|].
    destruct (tends_continuous _ _ _ hQ hu) as [a b]. split.
    + refine (Un_cv_ext _ _ _ _ a). intro n.
      now rewrite (proj2 (proj2 (living _ (inside n)))).
    + refine (Un_cv_ext _ _ _ _ b). intro n.
      now rewrite (proj2 (proj2 (living _ (inside n)))).
Qed.

(** A stage supplies a witness for each initial label. Uniqueness up to
    first contact promotes its output guarantee to every survivor. *)
Lemma stage_survivor_mem v (hv:0<=v) C D P T z q (h:Stage v C D P T)
    (hz:C z) (live:survives v T P z q) : D q.
Proof.
  destruct h as (ha & _ & choices).
  destruct live as (S & si & sc & sn & so & <-).
  destruct (choices z hz) as [(U & b & hb & hit)|(U & ui & uc & un & uo & mem)].
  - exfalso. exact (cannot_avoid_hit v P U S z T b hv ha hb hit si
      (fun t ht=>sc t ltac:(lra)) (fun t ht=>so t ltac:(lra))
      (fun t ht=>sn t ltac:(lra))).
  - pose proof (proj1 (proj2 ha)) as ht.
    pose proof (agree_until v P S U T T hv ha ltac:(lra) ltac:(congruence)
      sc uc (fun t h=>sn t ltac:(lra)) un so uo) as eq.
    unfold X,Y. rewrite eq. exact mem.
Qed.

Theorem run_wait_survivor_iff p (hp:(2<=p)%nat) T (ht:0<=T) z q :
    survives (normalized p) (T+1/normalized p) (runWait T) z q <->
    ~struck p T z /\ q=endAfter p T z.
Proof.
  split; [|intros [ns ->]; now apply run_wait_survivor].
  intro live.
  pose proof (stage_survivor_mem _ (Rlt_le _ _ (proj1 (normalized_range p hp)))
    _ _ _ _ z q (run_wait_stage p hp T ht (fun x=>x=z)) eq_refl live) as mem.
  destruct (proj1 (postWait_iff p hp T ht _ _) mem) as (y & -> & ns & eq).
  exact (conj ns eq).
Qed.

(** In particular the endpoints constructed in [first_cut] retain the
    correct label in the closed graph. *)
Theorem cut_limit_label p (hp:(2<=p)%nat) C d (hd:0<d) s (h:CutLimit p C d s) :
    LimitLabel p (cutTime p d) C (d,0) (cut_end (normalized p) s).
Proof.
  destruct h as (_ & z & q & hz & live & a & b).
  pose proof (Rlt_le _ _ (cutTime_pos p hp d hd)) as ht.
  assert (eq:forall n,~struck p (cutTime p d) (z n) /\
      q n=endAfter p (cutTime p d) (z n)).
  { intro n. apply (proj1 (run_wait_survivor_iff p hp _ ht _ _)).
    exact (proj1 (proj2 (proj2 (live n)))). }
  exists z. split; [intro n;exact (conj (proj1 (live n)) (proj1 (eq n)))|].
  split; [exact hz|]. split.
  - refine (Un_cv_ext _ _ _ _ a). intro n. now rewrite (proj2 (eq n)).
  - refine (Un_cv_ext _ _ _ _ b). intro n. now rewrite (proj2 (eq n)).
Qed.
