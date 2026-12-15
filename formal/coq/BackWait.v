(** Smooth completion at an earlier transverse hit.
    G is signed and K is the positive root of the terminal P coordinate.
    At G=0 the limiting point is strictly behind the pursuer. A positive
    range increment preserves the sign of its transverse derivative. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model Waiting InverseSmooth Bearing.
Local Open Scope R_scope.

Definition back_point (p:nat) (G K:R->R) : Path :=
  fun t=>((G t^2/K t-K t^(2*p-1))/2, G t*K t^(p-1)).

Definition back_wait p G K : Path := fun t=>radial 1 (back_point p G K t).

Definition back_regular (P:Path) :=
   (forall n,Corder n (X P) /\ Corder n (Y P)) /\
   (forall t,0<t<1 -> P t<>origin) /\
   exists d:R,0<d /\ derivable_pt_lim (Y P) (1/2) d.

Lemma back_point_axis p G K t (hz:G t=0) :
    back_point p G K t=(-(K t^(2*p-1))/2,0).
Proof.
  unfold back_point. rewrite hz. unfold Rdiv. f_equal; ring.
Qed.

Lemma back_wait_axis p G K t (hz:G t=0) (hk:0<K t) :
    back_wait p G K t=(-(K t^(2*p-1))/2-1,0).
Proof.
  unfold back_wait. rewrite back_point_axis by exact hz.
  set (z:=K t^(2*p-1)). assert (pos:0<z) by (apply pow_lt;exact hk).
  assert (r:length (-z/2) 0=z/2).
  { unfold length,length2. replace (-z/2*(-z/2)+0*0) with ((z/2)^2) by field.
    rewrite sqrt_pow2; lra. }
  unfold radial. cbn [fst snd]. rewrite r. f_equal; [field;lra|ring].
Qed.

Lemma back_point_alive p G K t (hk:0<K t) : back_point p G K t<>origin.
Proof.
  destruct (Req_dec (G t) 0) as [eq|neq].
  - rewrite back_point_axis by exact eq.
    intro h. apply (f_equal (@fst R R)) in h.
    change (-K t^(2*p-1)/2=0) in h.
    pose proof (pow_lt _ (2*p-1) hk). lra.
  - intro h. apply (f_equal (@snd R R)) in h.
    change (G t*K t^(p-1)=0) in h.
    pose proof (pow_lt _ (p-1) hk). apply Rmult_integral in h. lra.
Qed.

Lemma back_point_smooth p G K n (hg:Corder n G) (hk:Corder n K)
    (pos:forall t,0<t<1 -> 0<K t) :
    Corder n (X (back_point p G K)) /\ Corder n (Y (back_point p G K)).
Proof.
  unfold X,Y,back_point. cbn [fst snd]. split.
  - apply corder_div; [|apply corder_const|intros;lra].
    apply corder_minus; [|now apply corder_pow].
    apply corder_div; [now apply corder_pow|exact hk|].
    intros t ht. pose proof (pos _ ht). lra.
  - apply corder_mult; [exact hg|now apply corder_pow].
Qed.

Lemma back_tangent p G K t d (ht:0<t<1) (hz:G t=0)
    (der:derivable_pt_lim G t d) (hk:Corder 1 K) :
    derivable_pt_lim (Y (back_point p G K)) t (d*K t^(p-1)).
Proof.
  destruct (proj2 (corder_pow _ (p-1)%nat _ hk)) as [D [hd _]].
  pose proof (derivable_pt_lim_mult _ _ _ _ _ der (hd t ht)) as eq.
  rewrite hz,Rmult_0_l,Rplus_0_r in eq. exact eq.
Qed.

(** This argument works for any smooth path avoiding the origin. *)
Definition wait_factor (r:R) (P:Path) (t:R) :=
    1+r/length (X P t) (Y P t).

Lemma wait_factor_pos r P t (hr:0<=r) (hn:P t<>origin) :
    0<wait_factor r P t.
Proof.
  unfold wait_factor,Rdiv. apply Rplus_lt_le_0_compat; [lra|].
  apply Rmult_le_pos; [exact hr|]. left. apply Rinv_0_lt_compat, radial_positive.
  unfold X,Y. rewrite <- surjective_pairing. exact hn.
Qed.

Lemma wait_factor_smooth r P n (hx:Corder n (X P)) (hy:Corder n (Y P))
    (hn:forall t,0<t<1 -> P t<>origin) : Corder n (wait_factor r P).
Proof.
  unfold wait_factor. apply corder_plus; [apply corder_const|].
  assert (pos:forall t,0<t<1 -> 0<length (X P t) (Y P t)).
  { intros t ht. apply radial_positive. unfold X,Y. rewrite <-surjective_pairing.
    exact (hn t ht). }
  apply corder_div; [apply corder_const| |intros t ht; specialize (pos _ ht);lra].
  unfold length,length2. apply corder_sqrt.
  - apply corder_plus; now apply corder_mult.
  - intros t ht. specialize (pos _ ht).
    pose proof (proj2 (bearing_length (X P t) (Y P t))). nra.
Qed.

Theorem wait_keeps_transverse P r (hr:0<=r) (h:back_regular P) (hz:Y P (1/2)=0) :
    back_regular (fun t=>radial r (P t)).
Proof.
  destruct h as [smooth [nz [d [pd dd]]]].
  assert (hs:forall n,Corder n (wait_factor r P)) by
    (intro n; apply wait_factor_smooth; [apply smooth|apply smooth|exact nz]).
  split.
  - intro n. split.
    + exact (corder_mult _ _ _ (hs n) (proj1 (smooth n))).
    + exact (corder_mult _ _ _ (hs n) (proj2 (smooth n))).
  - split; [intros t ht; exact (radial_alive _ _ (nz t ht) hr)|].
    exists (wait_factor r P (1/2)*d). split.
    + apply Rmult_lt_0_compat; [apply wait_factor_pos; [exact hr|apply nz;lra]|exact pd].
    + destruct (proj2 (hs 1%nat)) as [dF [df _]].
      pose proof (derivable_pt_lim_mult _ _ _ _ _ (df (1/2) ltac:(lra)) dd) as du.
      rewrite hz,Rmult_0_r,Rplus_0_l in du. exact du.
Qed.

Theorem back_wait_regular p (hp:(2<=p)%nat) (G K:R->R)
    (hg:forall n,Corder n G) (hk:forall n,Corder n K) (pos:forall t,0<t<1 -> 0<K t)
    (hz:G (1/2)=0) (d:R) (hd:0<d) (der:derivable_pt_lim G (1/2) d) :
    back_regular (back_point p G K) /\ back_regular (back_wait p G K).
Proof.
  assert (h:back_regular (back_point p G K)).
  { split; [intro n; exact (back_point_smooth p G K n (hg n) (hk n) pos)|]. split.
    - intros t ht. exact (back_point_alive _ _ _ _ (pos t ht)).
    - exists (d*K (1/2)^(p-1)). split.
      + apply Rmult_lt_0_compat; [exact hd|apply pow_lt,pos;lra].
      + exact (back_tangent p G K (1/2) d ltac:(lra) hz der (hk _)). }
  split; [exact h|]. apply (wait_keeps_transverse _ 1 Rle_0_1 h).
  unfold Y. rewrite back_point_axis by exact hz. reflexivity.
Qed.
