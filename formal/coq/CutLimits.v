(** Endpoints at a transverse cut. A pair of one-sided limits determines
    the auxiliary endpoints after waiting. We never evolve the captured
    label itself beyond its first contact. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model Waiting.
Local Open Scope R_scope.

Definition cut_end (v s:R) : Point := (-v,s*sqrt(1-v^2)).

Lemma cut_cv_const (c:R) : Un_cv (fun _=>c) c.
Proof.
  intros e he. exists O. intros n _. unfold Rdist.
  rewrite Rminus_diag, Rabs_R0. exact he.
Qed.

(** For a fixed side, the axial cosine determines the transverse sine. *)
Lemma cut_components s x y (hs:s*s=1) (hsy:0<=s*y) (hr:0<length x y) :
    s * sqrt (1-(x/length x y)^2) = y/length x y.
Proof.
  pose proof (sqrt_def (length2 x y) ltac:(unfold length2;nra)) as H.
  fold (length x y) in H. unfold length2 in H.
  set (r:=length x y) in *.
  assert (ht:0<=s*y/r).
  { unfold Rdiv. apply Rmult_le_pos; [assumption|left; apply Rinv_0_lt_compat; lra]. }
  assert (hsq:1-(x/r)^2=(s*y/r)^2).
  { transitivity ((r*r-x*x)/(r*r)); [field;lra|].
    replace (r*r-x*x) with (s*s*y*y) by (rewrite hs; nra).
    field. lra. }
  rewrite hsq, sqrt_pow2 by assumption. replace (s * (s*y/r)) with (s*s*y/r) by (unfold Rdiv;ring). rewrite hs,Rmult_1_l. reflexivity.
Qed.

Theorem cut_direction (v s:R) (x y:nat->R)
    (hv:0<v<1) (hs:s*s=1) (hr:forall n,0<length (x n) (y n))
    (hb:Un_cv (fun n=>(x n+v*length (x n) (y n))/length (x n) (y n)) 0)
    (hsy:forall n,0<=s*y n) :
    Un_cv (fun n=>x n/length (x n) (y n)) (-v) /\
    Un_cv (fun n=>y n/length (x n) (y n)) (s*sqrt(1-v^2)).
Proof.
  assert (cx:Un_cv (fun n=>x n/length (x n) (y n)) (-v)).
  { replace (-v) with (0-v) by ring.
    refine (Un_cv_ext _ _ _ _ (CV_minus _ _ _ _ hb (cut_cv_const v))).
    intro n. specialize (hr n). field. lra. }
  split; [exact cx|].
  pose proof (CV_minus _ _ _ _ (cut_cv_const 1) (CV_mult _ _ _ _ cx cx)) as c.
  replace (-v * -v) with (v^2) in c by ring.
  pose proof (continuity_seq sqrt _ _ (continuity_pt_sqrt (1-v^2) ltac:(nra)) c) as d.
  refine (Un_cv_ext _ _ _ _ (CV_mult _ _ _ _ (cut_cv_const s) d)).
  intro n. rewrite <- (cut_components s _ _ hs (hsy n) (hr n)).
  replace ((x n/length (x n) (y n))^2)
    with ((x n/length (x n) (y n))*(x n/length (x n) (y n))) by ring.
  reflexivity.
Qed.

Theorem cut_end_distinct (v:R) (hv:0<v<1) : cut_end v 1<>cut_end v (-1).
Proof.
  intro eq. apply (f_equal (@snd R R)) in eq. change (1*sqrt(1-v^2) = -1*sqrt(1-v^2)) in eq.
  pose proof (sqrt_lt_R0 (1-v^2) ltac:(nra)). nra.
Qed.

(** Waiting for any fixed increase in range scales the limiting
    directions by that increase. A positive increment separates them. *)
Lemma radial_limit_component (u r:nat->R) (a d:R)
    (hu:Un_cv u 0) (hr:forall n,0<r n)
    (h:Un_cv (fun n=>u n/r n) a) :
    Un_cv (fun n=>(1+d/r n)*u n) (d*a).
Proof.
  rewrite <- (Rplus_0_l (d*a)).
  refine (Un_cv_ext _ _ _ _ (CV_plus _ _ _ _ hu (CV_mult _ _ _ _ (cut_cv_const d) h))).
  intro n. specialize (hr n). field. lra.
Qed.

Theorem cut_limit (v s:R) (x y:nat->R)
    (hv:0<v<1) (hs:s*s=1) (hx:Un_cv x 0) (hy:Un_cv y 0)
    (hr:forall n,0<length (x n) (y n))
    (hb:Un_cv (fun n=>(x n+v*length (x n) (y n))/length (x n) (y n)) 0)
    (hsy:forall n,0<=s*y n) :
    Un_cv (fun n => fst (radial 1 (x n,y n))) (fst (cut_end v s)) /\
    Un_cv (fun n => snd (radial 1 (x n,y n))) (snd (cut_end v s)).
Proof.
  destruct (cut_direction _ _ _ _ hv hs hr hb hsy) as [cx cy].
  pose proof (radial_limit_component _ _ _ 1 hx hr cx) as X1.
  pose proof (radial_limit_component _ _ _ 1 hy hr cy) as Y1.
  rewrite Rmult_1_l in X1,Y1. exact (conj X1 Y1).
Qed.

(** Any genuine survivor is strictly farther than one after the wait.
    This excludes both new endpoints from any actual family of survivors,
    with no uniform lower bound on their pre-wait range. *)
Lemma cut_end_length v s (hv:0<v<1) (hs:s*s=1) :
    length (fst (cut_end v s)) (snd (cut_end v s))=1.
Proof.
  unfold cut_end,length,length2. cbn [fst snd].
  replace (s * sqrt (1 - v ^ 2) * (s * sqrt (1 - v ^ 2))) with
    (s*s*(sqrt (1 - v ^ 2)*sqrt (1 - v ^ 2))) by ring.
  rewrite hs, sqrt_def by nra. replace (-v * -v + 1*(1-v^2)) with 1 by ring.
  exact sqrt_1.
Qed.

Theorem cut_end_fresh v s C (hv:0<v<1) (hs:s*s=1) :
    ~expanded 1 C (cut_end v s).
Proof.
  intros [[x y] [_ [hn he]]].
  pose proof (cut_end_length v s hv hs) as h.
  pose proof (radial_positive x y hn) as hr.
  rewrite he,(radial_length 1 x y Rle_0_1 hr) in h. lra.
Qed.
