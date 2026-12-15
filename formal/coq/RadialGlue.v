(** Positive interpolation of finitely many radial pieces, as needed
    before waiting in curves.tex, lines 445-456. Each piece can use
    its own extension and its own finite derivative bounds. *)
From Coq Require Import Reals Psatz Field List.
From Snitch Require Import Model Glue Similarity JetBounds.
Local Open Scope R_scope.

Record RadialPiece := {
  rp_left:R;
  rp_right:R;
  rp_radius:R->R
}.

Definition rp_domain p x := rp_left p<=x<=rp_right p.

Definition finite_norm j f := exists B, Small j B f.
Definition rp_valid j p :=
  0<=rp_left p /\ rp_left p<=rp_right p /\ rp_right p<=1 /\
  finite_norm j (rp_radius p) /\
  (forall x,rp_domain p x -> 0<rp_radius p x).

Fixpoint radial_pieces (j:nat) (L:list RadialPiece) : Prop :=
  match L with
  | nil => True
  | p::tail =>
      rp_valid j p /\
      (forall q,In q tail -> forall x,rp_domain p x -> ~rp_domain q x) /\
      radial_pieces j tail
  end.

Lemma fn_constant j c : finite_norm j (fun _=>c).
Proof. exists (Rabs c). apply small_constant, Rle_refl. Qed.

Lemma fn_sum j f g (hf:finite_norm j f) (hg:finite_norm j g) :
    finite_norm j (fun x=>f x+g x).
Proof. destruct hf as [a ha], hg as [b hb]. exists (a+b). now apply sm_sum. Qed.

Lemma fn_mul j f g (hf:finite_norm j f) (hg:finite_norm j g) :
    finite_norm j (fun x=>f x*g x).
Proof.
  destruct hf as [a ha], hg as [b hb]. exists (2^j*a*b). now apply sm_prod.
Qed.

Lemma fn_diff j f g (hf:finite_norm j f) (hg:finite_norm j g) :
    finite_norm j (fun x=>f x-g x).
Proof. destruct hf as [a ha], hg as [b hb]. exists (a+b). now apply sm_diff. Qed.

Lemma unit_positive_min (f:R->R) (hc:forall x,0<=x<=1 -> continuity_pt f x)
    (hp:forall x,0<=x<=1 -> 0<f x) :
    exists a,0<a /\ forall x,0<=x<=1 -> a<=f x.
Proof.
  destruct (continuity_ab_min f _ _ Rle_0_1 hc) as [z [low hz]].
  exists (f z). exact (conj (hp z hz) low).
Qed.

Lemma fn_inv j f (hf:finite_norm j f) (hp:forall x,0<=x<=1 -> 0<f x) :
    finite_norm j (fun x=> / f x).
Proof.
  destruct hf as [a ha].
  destruct (unit_positive_min f (fun x hx=>proj1 (sm_head _ _ _ ha x hx)) hp)
     as [c [hc low]].
  pose proof (sm_nonneg _ _ _ ha) as h.
  destruct (sm_recip j (a+1) c ltac:(lra) hc) as [K [_ solve]].
  exists K. apply solve; [apply (small_increase _ _ _ _ ha);lra|exact low].
Qed.

(** Positive-part powers of degree j+1 have j continuous derivatives
    and vanish on precisely the closed half-line to the left of zero. *)
Definition ppow j x := (Rmax 0 x)^(S j).

Lemma ppow_zero j x (hx:x<=0) : ppow j x=0.
Proof. unfold ppow. rewrite Rmax_left by lra. cbn [pow]. ring. Qed.
Lemma ppow_pos j x (hx:0<x) : 0<ppow j x.
Proof. unfold ppow. rewrite Rmax_right by lra. now apply pow_lt. Qed.
Lemma ppow_nonneg j x : 0<=ppow j x.
Proof. apply pow_le, Rmax_l. Qed.

Lemma plus_part_cont : continuity (fun x=>Rmax 0 x).
Proof.
  intros x e he. exists e. split; [exact he|]. intros y [_ hy].
  change (Rabs (y-x)<e) in hy. apply Rabs_def2 in hy.
  change (Rabs (Rmax 0 y-Rmax 0 x)<e). apply Rabs_def1;
    unfold Rmax; repeat destruct Rle_dec; lra.
Qed.

Lemma ppow_cont j : continuity (ppow j).
Proof.
  intro x. apply (continuity_pt_comp (fun y=>Rmax 0 y) (fun y=>y^(S j))).
  - apply plus_part_cont.
  - apply derivable_continuous_pt. eexists. apply derivable_pt_lim_pow.
Qed.

Lemma ppow_deriv j x :
    derivable_pt_lim (ppow (S j)) x (INR(S(S j))*ppow j x).
Proof.
  destruct (Rtotal_order x 0) as [hl|[->|hr]].
  - rewrite ppow_zero by lra. rewrite Rmult_0_r.
    apply (derivable_pt_lim_locally_ext (fct_cte 0) _ x (x-1) 0).
    + lra.
    + intros y hy. symmetry. apply ppow_zero. lra.
    + apply derivable_pt_lim_const.
  - rewrite ppow_zero by lra. rewrite Rmult_0_r.
    intros e he. exists (mkposreal _ (Rmin_pos e 1 he Rlt_0_1)).
    intros h hn hs. change (Rabs h<Rmin e 1) in hs.
    pose proof (Rmin_l e 1). pose proof (Rmin_r e 1).
    rewrite Rplus_0_l,(ppow_zero _ 0 (Rle_refl 0)), !Rminus_0_r.
    destruct (Rlt_dec 0 h) as [hp|hp].
    + unfold ppow. rewrite Rmax_right by lra.
      replace (h^S (S j)/h) with (h*h^j) by (cbn [pow];field;lra).
      rewrite Rabs_pos_eq by (apply Rmult_le_pos;[lra|apply pow_le;lra]).
      rewrite Rabs_pos_eq in hs by lra.
      pose proof (pow_incr h 1 j ltac:(lra)). rewrite pow1 in H1. nra.
    + rewrite ppow_zero by lra. unfold Rdiv. rewrite Rmult_0_l,Rabs_R0. exact he.
  - apply (derivable_pt_lim_locally_ext (fun y=>y^S(S j)) _ x 0 (x+1)).
    + lra.
    + intros y hy. unfold ppow. rewrite Rmax_right by lra. reflexivity.
    + unfold ppow. rewrite Rmax_right by lra. exact (derivable_pt_lim_pow x (S (S j))).
Qed.

Lemma fn_ppow j f (hf:finite_norm j f) : finite_norm j (fun x=>ppow j (f x)).
Proof.
  revert f hf. induction j; intros f [a ha].
  - exists a. split; [|exact I]. intros x hx.
    destruct (sm_head _ _ _ ha x hx) as [c b]. split.
    + exact (continuity_pt_comp _ _ _ c (ppow_cont _ _)).
    + unfold ppow. cbn [pow]. rewrite Rmult_1_r.
      destruct (Rle_dec 0 (f x)) as [h|h].
      * rewrite Rmax_right by exact h. exact b.
      * rewrite Rmax_left by lra. rewrite Rabs_R0. pose proof (Rabs_pos (f x)). lra.
  - destruct (proj2 ha) as [df [hd hb]].
    assert (h:finite_norm j f) by (exists a; now apply sm_drop).
    destruct (fn_mul j _ _ (fn_mul j _ _ (fn_constant _ (INR(S(S j)))) (IHj f h))
       (ex_intro _ a hb)) as [B D].
    exists (Rmax (a^S(S j)) B). split.
    + intros x hx. destruct (sm_head _ _ _ ha x hx) as [c b]. split.
      * exact (continuity_pt_comp _ _ _ c (ppow_cont _ _)).
      * rewrite Rabs_pos_eq by apply ppow_nonneg.
        eapply Rle_trans; [|apply Rmax_l]. apply pow_incr. split; [apply Rmax_l|].
        pose proof (Rle_abs (f x)). pose proof (Rabs_pos (f x)). unfold Rmax.
        destruct Rle_dec; lra.
    + exists (fun x=>INR(S(S j))*ppow j (f x)*df x). split.
      * intros x hx. exact (derivable_pt_lim_comp _ _ _ _ _ (hd _ hx) (ppow_deriv j _)).
      * exact (small_increase _ _ _ _ D (Rmax_r _ _)).
Qed.

Definition interval_weight j p x :=
  ppow j (rp_left p-x) + ppow j (x-rp_right p).

Lemma fn_weight j p : finite_norm j (interval_weight j p).
Proof.
  assert (hid:finite_norm j id) by (exists 1;apply sm_id).
  exact (fn_sum j _ _
    (fn_ppow j _ (fn_diff j _ _ (fn_constant j (rp_left p)) hid))
    (fn_ppow j _ (fn_diff j _ _ hid (fn_constant j (rp_right p))))).
Qed.

Lemma weight_nonneg j p x : 0<=interval_weight j p x.
Proof. apply Rplus_le_le_0_compat; apply ppow_nonneg. Qed.

Lemma weight_zero j p x : interval_weight j p x=0 <-> rp_domain p x.
Proof.
  unfold interval_weight,rp_domain. split.
  - intro h. destruct (Rlt_dec x (rp_left p)) as [hl|hl].
    + pose proof (ppow_pos j (rp_left p-x) ltac:(lra)).
      pose proof (ppow_nonneg j (x-rp_right p)). lra.
    + destruct (Rlt_dec (rp_right p) x) as [hr|hr]; [|lra].
      pose proof (ppow_pos j (x-rp_right p) ltac:(lra)).
      pose proof (ppow_nonneg j (rp_left p-x)). lra.
  - intro h. rewrite !ppow_zero by lra. ring.
Qed.

(** A piece can be negative outside its own interval. Add a multiple
    of its weight to make it positive throughout, without changing
    any value on the interval. A compactness bound chooses the factor. *)
Lemma positive_piece j p (h:rp_valid j p) :
    exists f, finite_norm j f /\ (forall x,0<=x<=1 -> 0<f x) /\
      (forall x,rp_domain p x -> f x=rp_radius p x).
Proof.
  destruct h as [_ [_ [_ [[B hf] hp]]]].
  set (w:=interval_weight j p).
  destruct (fn_weight j p) as [C hc]. fold w in hc.
  pose (a:=fun x=>w x+Rmax 0 (rp_radius p x)).
  assert (ca:forall x,0<=x<=1 -> continuity_pt a x).
  { intros x hx. unfold a.
    exact (continuity_pt_plus _ _ _ (proj1 (sm_head _ _ _ hc x hx))
      (continuity_pt_comp _ _ _ (proj1 (sm_head _ _ _ hf x hx)) (plus_part_cont _))). }
  assert (pa:forall x,0<=x<=1 -> 0<a x).
  { intros x _. unfold a. destruct (Req_dec (w x) 0) as [e|e].
    - pose proof (hp x (proj1 (weight_zero j p x) e)).
      pose proof (Rmax_r 0 (rp_radius p x)). lra.
    - pose proof (weight_nonneg j p x). fold w in H.
      pose proof (Rmax_l 0 (rp_radius p x)). lra. }
  destruct (unit_positive_min a ca pa) as [d [hd low]].
  set (K:=(B+1)/d).
  pose proof (sm_nonneg _ _ _ hf).
  assert (hk:0<K) by (unfold K;apply Rdiv_lt_0_compat;lra).
  exists (fun x=>rp_radius p x+K*w x). split.
  - apply fn_sum; [now exists B|]. apply fn_mul; [apply fn_constant|now exists C].
  - split.
    + intros x hx. destruct (Rlt_dec 0 (rp_radius p x)) as [h|h].
      * pose proof (weight_nonneg j p x) as Hx. fold w in Hx. nra.
      * specialize (low x hx). unfold a in low. rewrite Rmax_left in low by lra.
        pose proof (proj2 (sm_head _ _ _ hf x hx)) as bound.
        pose proof (Rle_abs (-rp_radius p x)) as ba. rewrite Rabs_Ropp in ba.
        assert (K*d=B+1) by (unfold K;field;lra). nra.
    + intros x hx. unfold w. rewrite (proj2 (weight_zero j p x) hx). ring.
Qed.

Fixpoint gap_weight (j:nat) (L:list RadialPiece) x : R :=
  match L with
  | nil => 1
  | p::tail => interval_weight j p x * gap_weight j tail x
  end.

Lemma gap_fn j L : finite_norm j (gap_weight j L).
Proof.
  induction L as [|p L ih]; [exact (fn_constant j 1)|].
  change (finite_norm j (fun x=>interval_weight j p x*gap_weight j L x)). exact (fn_mul j _ _ (fn_weight j p) ih).
Qed.

Lemma gap_nonneg j L x : 0<=gap_weight j L x.
Proof.
  induction L as [|p L ih]; [exact Rle_0_1|].
  exact (Rmult_le_pos _ _ (weight_nonneg j p x) ih).
Qed.

Lemma gap_zero j L x :
    gap_weight j L x=0 <-> exists p,In p L /\ rp_domain p x.
Proof.
  induction L as [|p L ih]; cbn [gap_weight In].
  - split; [intros;lra|intros [q [h _]];contradiction].
  - split.
    + intro h. apply Rmult_integral in h. destruct h as [l|r].
      * exists p. split; [now left|exact (proj1 (weight_zero _ _ _) l)].
      * destruct (proj1 ih r) as [q [hq dom]]. exists q. split; [now right|exact dom].
    + intros [q [[<-|hin] hd]].
      * rewrite (proj2 (weight_zero j p x) hd). ring.
      * assert (gap_weight j L x=0) by (apply ih; now exists q). rewrite H. ring.
Qed.

(** Blend two positive extensions using the weights of the opposite
    domains. Disjointness prevents the denominator from vanishing.
    No ordering of the pieces or explicit gap width is required. *)
Theorem glue_radii j L (h:radial_pieces j L) :
  exists f B, 0<B /\ Small j B f /\ (forall x,0<=x<=1 -> 0<f x) /\
    (forall p,In p L -> forall x,rp_domain p x -> f x=rp_radius p x).
Proof.
  induction L as [|p L ih].
  - exists (fun _=>1),1. split; [lra|]. split.
    + apply small_constant. rewrite Rabs_R1. lra.
    + split; [intros;lra|intros p hp;inversion hp].
  - destruct h as [vp [disjoint ok]].
    destruct (positive_piece j p vp) as [f [hf [pf ef]]].
    destruct (ih ok) as [g [B [hb [hg [pg eg]]]]].
    set (w:=interval_weight j p). set (u:=gap_weight j L).
    assert (pos:forall x,0<w x+u x).
    { intro x. pose proof (weight_nonneg j p x) as wx. pose proof (gap_nonneg j L x) as ux.
      fold w in wx. fold u in ux.
      destruct (Req_dec (w x) 0) as [a|a]; [|lra].
      destruct (Req_dec (u x) 0) as [b|b]; [|lra].
      destruct (proj1 (gap_zero j L x) b) as [q [hq dom]].
      exfalso. exact (disjoint q hq x (proj1 (weight_zero j p x) a) dom). }
    set (r:=fun x=>(u x*f x+w x*g x)/(w x+u x)).
    assert (norm:finite_norm j r).
    { pose proof (fn_weight j p) as fw. pose proof (gap_fn j L) as fu.
      unfold r,Rdiv. apply fn_mul.
      - apply fn_sum; apply fn_mul; [exact fu|exact hf|exact fw|now exists B].
      - apply fn_inv; [exact (fn_sum _ _ _ fw fu)|intros; apply pos]. }
    destruct norm as [K hk]. pose proof (sm_nonneg _ _ _ hk).
    exists r,(K+1). split; [lra|]. split; [apply (small_increase _ _ _ _ hk);lra|].
    split.
    + intros x hx. apply Rdiv_lt_0_compat; [|apply pos].
      pose proof (weight_nonneg j p x) as wx. pose proof (gap_nonneg j L x) as ux.
      fold w in wx. fold u in ux. specialize (pf x hx). specialize (pg x hx).
      specialize (pos x). destruct (Req_dec (w x) 0); nra.
    + intros q hin x hx. unfold r. specialize (pos x).
      destruct hin as [<-|hin].
      * assert (w x=0) as wz by exact (proj2 (weight_zero j p x) hx).
        rewrite wz, (ef x hx). field; lra.
      * assert (u x=0) as uz by (apply (proj2 (gap_zero j L x)); now exists q).
        rewrite uz, (eg q hin x hx). field; lra.
Qed.

Lemma piece_range j L (h:radial_pieces j L) p (hin:In p L)
    x (hx:rp_domain p x) : 0<=x<=1.
Proof.
  induction L as [|q L ih]; [contradiction|].
  destruct h as [[hl [_ [hr _]]] [_ ok]].
  destruct hin as [<-|hin]; [unfold rp_domain in hx;lra|exact (ih ok hin)].
Qed.

Definition radial_union (angle:R->R) (L:list RadialPiece) : Family :=
  fun z=>exists p x, In p L /\ rp_domain p x /\
    z=polarPoint (angle x) (rp_radius p x).

Lemma radial_cover j L angle (h:radial_pieces j L) :
  exists f B, 0<B /\ Small j B f /\ (forall x,0<=x<=1 -> 0<f x) /\
    (forall z,radial_union angle L z -> polarFamily angle f z).
Proof.
  destruct (glue_radii j L h) as [f [B [hb [hf [hp eq]]]]].
  exists f,B. split; [exact hb|]. split; [exact hf|]. split; [exact hp|].
  intros z [p [x [hin [hx ->]]]].
  exists x. split; [exact (piece_range _ _ h _ hin _ hx)|].
  now rewrite (eq p hin x hx).
Qed.

(** Gaps are auxiliary. The actual admissible waiting path suffices
    for any subset of the original pieces. *)
Theorem flatten_pieces j L angle e v (C:Family)
    (h:radial_pieces j L) (he:0<e) (hv:0<v)
    (sub:forall z,C z -> radial_union angle L z) :
    exists t s r,0<t /\ 0<s /\ r 0=1 /\
      (forall x,0<=x<=1 -> 0<r x) /\ Small j e (fun x=>r x-1) /\
      Stage v C (Image s 1 0 (polarFamily angle r)) (fun _=>origin) t.
Proof.
  destruct (radial_cover _ _ angle h) as [f [B [_ [hf [hp hc]]]]].
  destruct (flatten_by_wait j B e v angle f C he hv hf hp
    (fun z hz=>hc z (sub z hz))) as [hw post].
  exists (2*B/e/v),(f 0+2*B/e),(waitedRadius f (2*B/e)).
  split; [now apply Rdiv_lt_0_compat|exact post].
Qed.
