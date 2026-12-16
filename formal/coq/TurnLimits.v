(** Uniform limits in the scaled input box. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export TurnLaw.
Local Open Scope R_scope.

Definition Field4 := R->R->R->R->R.
Definition near_turn M (P:R->R->R->R->Prop) :=
  exists d,0<d /\ forall r l x y,turn_scales d r l ->
    Rabs x<=M -> Rabs y<=M -> P r l x y.
Definition turn_lim M (F:Field4) a :=
  forall e,0<e -> near_turn M (fun r l x y=>Rabs (F r l x y-a)<e).

Lemma scales_mono d c r l (h:turn_scales d r l) (le:d<=c) : turn_scales c r l.
Proof. unfold turn_scales in *. intuition lra. Qed.

Lemma near_pair M P Q (hp:near_turn M P) (hq:near_turn M Q) :
    near_turn M (fun r l x y=>P r l x y /\ Q r l x y).
Proof.
  destruct hp as (d & hd & fp),hq as (c & hc & fq).
  exists (Rmin d c). split;[now apply Rmin_pos|].
  intros r l x y h a b. split.
  - exact (fp _ _ _ _ (scales_mono _ _ _ _ h (Rmin_l _ _)) a b).
  - exact (fq _ _ _ _ (scales_mono _ _ _ _ h (Rmin_r _ _)) a b).
Qed.

Lemma near_imp M P (Q:R->R->R->R->Prop) (hp:near_turn M P)
    (imp:forall r l x y,0<r -> 0<l -> Rabs x<=M -> Rabs y<=M -> P r l x y -> Q r l x y) :
    near_turn M Q.
Proof.
  destruct hp as (d & hd & fp). exists d. split;[assumption|].
  intros r l x y h a b. exact (imp _ _ _ _ (proj1 h) (proj1 (proj2 h)) a b (fp _ _ _ _ h a b)).
Qed.

Lemma tl_comp M F G a b f (hf:joint_cont f a b)
    (h:turn_lim M F a) (k:turn_lim M G b) :
    turn_lim M (fun r l x y=>f (F r l x y) (G r l x y)) (f a b).
Proof.
  intros e he. destruct (hf e he) as (d & hd & lim).
  eapply near_imp;[exact (near_pair M _ _ (h _ hd) (k _ hd))|].
  intros r l x y _ _ _ _ [u v]. exact (lim _ _ u v).
Qed.

Lemma tl_add M F G a b (h:turn_lim M F a) (k:turn_lim M G b) :
    turn_lim M (fun r l x y=>F r l x y+G r l x y) (a+b).
Proof. exact (tl_comp _ _ _ _ _ (fun s t=>s+t) (jc_add _ _ jc_x jc_a a b) h k). Qed.
Lemma tl_mul M F G a b (h:turn_lim M F a) (k:turn_lim M G b) :
    turn_lim M (fun r l x y=>F r l x y*G r l x y) (a*b).
Proof. exact (tl_comp _ _ _ _ _ (fun s t=>s*t) (jc_mul _ _ jc_x jc_a a b) h k). Qed.

Lemma tl_fun M F a f (hf:continuity f) (h:turn_lim M F a) :
    turn_lim M (fun r l x y=>f (F r l x y)) (f a).
Proof.
  exact (tl_comp M F F a a (fun s _=>f s)
    (jc_at_comp _ _ _ _ (jc_x a a) (hf a)) h h).
Qed.
Lemma tl_const M a : turn_lim M (fun _ _ _ _=>a) a.
Proof. intros e he. exists 1. split;[lra|]. intros. rewrite Rminus_diag,Rabs_R0. lra. Qed.

Lemma tl_bound M F (G:Field4) K (h:turn_lim M F 0)
    (b:forall r l x y,Rabs x<=M -> Rabs y<=M -> Rabs (G r l x y)<=K) :
    turn_lim M (fun r l x y=>F r l x y*G r l x y) 0.
Proof.
  intros e he. assert (k:0<Rabs K+1) by (pose proof (Rabs_pos K);lra).
  eapply near_imp;[exact (h (e/(Rabs K+1)) (Rdiv_lt_0_compat _ _ he k))|].
  intros r l x y _ _ hx hy small. specialize (b r l x y hx hy).
  cbv beta in small. rewrite Rminus_0_r in small |- *. rewrite Rabs_mult.
  apply (Rle_lt_trans _ (Rabs (F r l x y)*(Rabs K+1))).
  - apply Rmult_le_compat_l;[apply Rabs_pos|pose proof (Rle_abs K);lra].
  -
    apply (Rmult_lt_compat_r _ _ _ k) in small.
    replace (e/(Rabs K+1)*(Rabs K+1)) with e in small by (field;lra). exact small.
Qed.

Lemma tl_small M F (pos:forall d r l,turn_scales d r l -> 0<F r l<d) :
    turn_lim M (fun r l _ _=>F r l) 0.
Proof.
  intros e he. exists e. split;[assumption|].
  intros r l x y h _ _. rewrite Rminus_0_r. apply Rabs_def1;pose proof (pos e r l h);lra.
Qed.

Definition lowX (r l x y:R):= (/l*(l/r))*x.
Definition lowY (r l x y:R):= (l/r)*y.
Definition zoom (F:R->R->R) r l x y := F (lowX r l x y) (lowY r l x y).

Lemma tl_inv M : turn_lim M (fun r l x y=> /l) 0.
Proof.
  apply (tl_small M (fun _ l=> /l)). intros d r l (_ & pl & h & _).
  split;[now apply Rinv_0_lt_compat|assumption].
Qed.
Lemma tl_aspect M : turn_lim M (fun r l x y=>l/r) 0.
Proof.
  apply (tl_small M (fun r l=>l/r)). intros d r l (pr & pl & _ & h & _).
  split;[now apply Rdiv_lt_0_compat|assumption].
Qed.
Lemma tl_cubic M : turn_lim M (fun r l x y=>l^3/r^2) 0.
Proof.
  apply (tl_small M (fun r l=>l^3/r^2)). intros d r l (pr & pl & _ & _ & h).
  split;[apply Rdiv_lt_0_compat;now apply pow_lt|assumption].
Qed.

Lemma tl_x M : turn_lim M lowX 0.
Proof.
  apply (tl_bound M (fun r l x y=> /l*(l/r)) (fun _ _ x _=>x) M).
  - pose proof (tl_mul _ _ _ _ _ (tl_inv M) (tl_aspect M)) as h.
    now rewrite Rmult_0_l in h.
  - auto.
Qed.
Lemma tl_y M : turn_lim M lowY 0.
Proof. exact (tl_bound M _ (fun _ _ _ y=>y) M (tl_aspect M) (fun _ _ _ _ _ h=>h)). Qed.

Lemma tl_zoom M F (h:joint_cont F 0 0) : turn_lim M (zoom F) (F 0 0).
Proof. exact (tl_comp _ _ _ _ _ _ h (tl_x M) (tl_y M)). Qed.

Lemma zoom_box M b (pb:0<b) : near_turn M (fun r l x y=>
    Rabs (lowX r l x y)<=b /\ Rabs (lowY r l x y)<=b).
Proof.
  eapply near_imp;[exact (near_pair M _ _ (tl_x M b pb) (tl_y M b pb))|].
  intros r l x y _ _ _ _ [h k]. rewrite Rminus_0_r in h,k. split;lra.
Qed.

Lemma tl_linear M (pm:1<=M) (F G:Field4) a b (hf:turn_lim M F a) (hg:turn_lim M G b)
    e (pe:0<e) : near_turn M (fun r l x y=>forall i j,
    Rabs i<=M -> Rabs j<=M -> Rabs ((F r l x y*i+G r l x y*j)-(a*i+b*j))<e).
Proof.
  assert (h:0<e/2/M) by (apply Rdiv_lt_0_compat;lra).
  eapply near_imp;[exact (near_pair M _ _ (hf _ h) (hg _ h))|].
  intros r l x y _ _ _ _ [f g] i j hi hj.
  replace (F r l x y*i+G r l x y*j-(a*i+b*j))
     with ((F r l x y-a)*i+(G r l x y-b)*j) by ring.
  eapply Rle_lt_trans;[apply Rabs_triang|]. rewrite !Rabs_mult.
  assert (bd:forall u v,Rabs u<e/2/M -> Rabs v<=M -> Rabs u*Rabs v<e/2).
  { intros u v hu hv. apply (Rle_lt_trans _ (Rabs u*M));[now apply Rmult_le_compat_l;try apply Rabs_pos|].
    apply (Rmult_lt_compat_r M _ _ ltac:(lra)) in hu.
    replace (e/2/M*M) with (e/2) in hu by (field;lra). exact hu. }
  pose proof (bd _ _ f hi). pose proof (bd _ _ g hj). lra.
Qed.
