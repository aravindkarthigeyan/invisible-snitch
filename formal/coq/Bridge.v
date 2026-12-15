(** From the transformed transport equation (10) to exact capture.
    Space is the first argument and time a the second. Write p = S n.
    All five weighted transforms below use ordinary derivatives on
    the open sides of the diagonal, never on the diagonal itself.
    The hypotheses specify solution data and require no pursuit path,
    contact times, or material characteristics. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model Chain SweepCore Sweep Transform.
Open Scope R_scope.

Definition graph_B (q M:R->R->R) (x a:R) :=
  1 - sqrt (1+q a a*q a a) / sqrt (1+M x a*M x a).

Definition slice (f:R->R->R) (a x:R) := f x a.

Record TransportSlice (n:nat)
    (f q r M h hz ha DM DQ DBQ:R->R->R) (a:R) : Prop := {
  (* The prescribed diagonal value fixes the kernel of D_a. *)
  trace_derivative : derivable_pt_lim (diag f) a (INR (S n)*q a a);
  time_slice_cont : continuous_on_box 0 2 (slice r a);
  slope_slice_cont : continuous_on_box 0 2 (slice M a);
  (* These two identities are the spatial and mixed derivative
     statements for the primitive W = (x-a)^n (f(x,a)-f(a,a)). *)
  transformed_f : weighted_transform 0 2 a n
    (fun x => f x a - f a a) (slice h a);
  transformed_time : weighted_transform 0 2 a n
    (fun x => r x a - INR n * M x a - INR (S n)*q a a) (slice ha a);
  transformed_M : weighted_transform 0 2 a n (slice M a) (slice DM a);
  transformed_Q : weighted_transform 0 2 a n
    (fun x => q x a - M x a) (slice DQ a);
  transformed_BQ : weighted_transform 0 2 a n
    (fun x => graph_B q M x a * (q x a - M x a)) (slice DBQ a);
  h_space : forall x, off_diagonal 0 2 a x ->
    derivable_pt_lim (slice h a) x (hz x a);
  h_time : forall x, off_diagonal 0 2 a x ->
    derivable_pt_lim (h x) a (ha x a);
  transport_equation : forall x, off_diagonal 0 2 a x ->
    ha x a - INR n * graph_B q M x a * hz x a =
    INR n * ((DBQ x a - graph_B q M x a * DQ x a) -
             INR (S n)*graph_B q M x a*DM x a)
}.

Definition Transformed (n:nat) (f q r M:R->R->R) : Prop :=
  exists h hz ha DM DQ DBQ : R->R->R,
    forall a, window a -> TransportSlice n f q r M h hz ha DM DQ DBQ a.

Lemma slice_continuous (q:R->R->R) x a (hc:joint_cont q x a) :
  continuity_pt (slice q a) x.
Proof.
  intros eps he. destruct (hc eps he) as [dt [hd hnear]].
  exists dt. split; [exact hd|].
  intros y [_ hy]. apply hnear; [exact hy|].
  rewrite Rminus_diag, Rabs_R0. exact hd.
Qed.

Lemma graph_B_continuous (q M:R->R->R) a x (hc:continuity_pt (slice M a) x) :
  continuity_pt (slice (graph_B q M) a) x.
Proof.
  set (L := fun z => 1 + M z a*M z a).
  apply (continuity_pt_minus (fct_cte 1)
    (div_fct (fct_cte (sqrt (1+q a a*q a a))) (comp sqrt L))).
  - apply continuity_pt_const. intros u v. reflexivity.
  - apply continuity_pt_div.
    + apply continuity_pt_const. intros u v. reflexivity.
    + apply continuity_pt_comp.
      * apply (continuity_pt_plus (fct_cte 1) (mult_fct (slice M a) (slice M a))).
        -- apply continuity_pt_const. intros u v. reflexivity.
        -- apply continuity_pt_mult; exact hc.
      * apply continuity_pt_sqrt. unfold L. nra.
    + apply Rgt_not_eq. apply sqrt_lt_R0. unfold L. nra.
Qed.

(** Uses the actual chain rule from Chain.v to derive the condition at
    the diagonal. All remaining equalities follow from the real-analysis
    inversion theorem and the transport equation. *)
Theorem transport_to_graph (n:nat) (m K:R) (f0:R->R) (f q r M:R->R->R)
    (data:RegularGraph (INR (S n)) m K f0 f q r M)
    (ht:Transformed n f q r M) :
  GraphEquation (INR (S n)) q r M.
Proof.
  destruct data as [_ _ hfz hfa hqc hsec hdiag _ _ _ _ _].
  destruct ht as [h [hz [ha [DM [DQ [DBQ hdata]]]]]].
  intros x a hx hw.
  destruct (hdata a hw) as [hg hrc hMc hF hW hM hQ hBQ hh _ htr].
  pose proof (graph_chain f q r id a 1 (derivable_pt_lim_id a) hfz
    (hfa a a hw) (hqc a a hw)) as hc.
  unfold id in hc. rewrite Rmult_1_r in hc.
  pose proof (uniqueness_limite _ _ _ _ hg hc) as he.
  assert (hbox:0<=a<=2) by (unfold window in hw; lra).
  pose proof (recover_graph_equation 0 2 a hbox n
    (slice f a) (slice q a) (slice r a) (slice M a) (slice (graph_B q M) a)
    (slice h a) (slice ha a) (slice hz a) (slice DM a) (slice DQ a) (slice DBQ a)
    (f a a) (INR (S n)*q a a) hF hW hM hQ hBQ hh
    (fun y _ => hfz y a)
    (fun y hy => hsec y a ltac:(unfold off_diagonal in hy; lra) hw)
    (eq_sym (hdiag a hw)) eq_refl he hrc hMc
    (fun y hy => graph_B_continuous q M a y (hMc y hy))
    (fun y _ => slice_continuous q y a (hqc y a hw)) htr x hx) as h8.
  unfold slice, graph_B in h8. unfold rhs.
  replace (INR (S n)-1) with (INR n) by (rewrite S_INR; ring).
  exact h8.
Qed.

Theorem from_transport (n:nat) (m K:R) (f0:R->R) (f q r M:R->R->R)
    (hp:1<INR (S n)) (data:RegularGraph (INR (S n)) m K f0 f q r M)
    (ht:Transformed n f q r M) :
  exists T, 0<T<=2*INR (S n) /\
    WinsWithin ((INR (S n)-1)/INR (S n)) (Graph f0) T.
Proof.
  exact (exact_graph_sweep _ _ _ _ _ _ _ _ hp data
    (transport_to_graph n m K f0 f q r M data ht)).
Qed.

(** A nonconstant example for every admissible slope b. The transform
    of b*(x-a) is b, since its weighted numerator is b*(x-a)^p. *)
Lemma falling_factorial n i (hi:(i<=n)%nat) :
  falling n i * INR (fact (n-i)) = INR (fact n).
Proof.
  induction i as [|i IH].
  - rewrite Nat.sub_0_r. cbn [falling]. ring.
  - rewrite <- (IH ltac:(lia)) at 1.
    cbn [falling].
    assert (hf:INR (n-i) * INR (fact (n-S i)) = INR (fact (n-i))).
    { replace (n-i)%nat with (S (n-S i)) by lia.
      rewrite <- mult_INR. reflexivity. }
    rewrite Rmult_assoc, hf. reflexivity.
Qed.

Lemma transform_line (n:nat) a b (F:R->R)
    (hF:forall x:R, F x=b*(x-a)) :
  weighted_transform 0 2 a n F (fun _ => b).
Proof.
  set (p:=S n).
  exists (fun i y => (b*falling p i)*(y-a)^(p-i)). split.
  - intros i y hi hy.
    change (derivable_pt_lim (mult_real_fct (b*falling p i) (fun z => (z-a)^(p-i))) y
      (b * (falling p i * INR (p-i)) * (y-a)^(p-S i))).
    replace (b * (falling p i * INR (p-i)) * (y-a)^(p-S i)) with
      (b*falling p i * (INR (p-i) * (y-a)^Nat.pred (p-i)))
      by (replace (p-S i)%nat with (Nat.pred (p-i)) by lia; ring).
    apply derivable_pt_lim_scal, shift_weight_derivative.
  - split; intros x hx.
    + rewrite hF, Nat.sub_0_r. unfold p. simpl. ring.
    + change (b * falling p p * (x-a)^(p-p) = INR (fact p)*b).
      pose proof (falling_factorial p p ltac:(lia)) as hf.
      rewrite Nat.sub_diag in hf |- *. cbn [fact INR pow] in hf |- *.
      rewrite <- hf. ring.
Qed.

Definition incline (n:nat) (b x a:R) := b*(x + INR n*a).
Definition fixed (b x a:R) := b.

Lemma regular_line (n:nat) (b:R)
    (hb:Rabs b <= 1/2) (hs:INR n*(Rabs b)^2 <= 1/2) :
  RegularGraph (INR (S n)) (Rabs b) 0 (fun x=>b*x)
    (incline n b) (fixed b) (fixed (b*INR n)) (fixed b).
Proof.
  constructor.
  - ring.
  - intros x _. unfold incline. ring.
  - intros x a. unfold incline, fixed.
    pose proof (derivable_pt_lim_scal _ b _ _ (derivable_pt_lim_plus _ _ _ _ _
         (derivable_pt_lim_id x) (derivable_pt_lim_const (INR n*a) x))) as h.
    now rewrite Rplus_0_r, Rmult_1_r in h.
  - intros x a _. unfold incline, fixed.
    pose proof (derivable_pt_lim_scal _ b _ _ (derivable_pt_lim_plus _ _ _ _ _
      (derivable_pt_lim_const x a) (scaled_id (INR n) a))) as h.
    now rewrite Rplus_0_l in h.
  - intros x a _ eps he. exists 1. split; [lra|].
    intros y t _ _. unfold fixed. rewrite Rminus_diag, Rabs_R0. exact he.
  - intros x a _ _. unfold incline, fixed. ring.
  - intros a _. reflexivity.
  - rewrite S_INR. pose proof (Rabs_pos b). split; [lra|nra].
  - intros. apply Rle_refl.
  - lra.
  - intros z a _. apply continuity_pt_const. intros u w. reflexivity.
  - intros x y a _. unfold field_u, fixed. rewrite Rminus_diag, Rabs_R0. lra.
Qed.

Lemma transformed_line (n:nat) (b:R) :
  Transformed n (incline n b) (fixed b) (fixed (b*INR n)) (fixed b).
Proof.
  exists (fixed b), (fixed 0), (fixed 0), (fixed 0), (fixed 0), (fixed 0).
  intros a _. constructor.
  - unfold diag, incline, fixed. rewrite S_INR.
    replace ((INR n + 1)*b) with (b*(1+INR n)) by ring.
    exact (derivable_pt_lim_scal _ b _ _ (derivable_pt_lim_plus _ _ _ _ _
      (derivable_pt_lim_id a) (scaled_id (INR n) a))).
  - intros x _. apply continuity_pt_const. intros u v. reflexivity.
  - intros x _. apply continuity_pt_const. intros u v. reflexivity.
  - apply (transform_line n a b). intro y. unfold incline. ring.
  - exact (weighted_const 0 2 a n (b*INR n-INR n*b-INR (S n)*b)).
  - exact (weighted_const 0 2 a n b).
  - exact (weighted_const 0 2 a n (b-b)).
  - exact (weighted_const 0 2 a n
      ((1-sqrt (1+b*b)/sqrt (1+b*b))*(b-b))).
  - intros x _. apply derivable_pt_lim_const.
  - intros x _. apply derivable_pt_lim_const.
  - intros x _. unfold slice, fixed. ring.
Qed.

Theorem transport_line_capture (n:nat) (b:R) (hp:1<INR (S n))
    (hb:Rabs b <= 1/2) (hs:INR n*(Rabs b)^2 <= 1/2) :
  exists T, 0<T<=2*INR (S n) /\
    WinsWithin ((INR (S n)-1)/INR (S n)) (Graph (fun x=>b*x)) T.
Proof.
  exact (from_transport n (Rabs b) 0 _ _ _ _ _ hp
    (regular_line n b hb hs) (transformed_line n b)).
Qed.

Example tilted_graph_half_speed :
  exists T, 0<T<=4 /\ WinsWithin (1/2) (Graph (fun x => (1/3)*x)) T.
Proof.
  pose proof (transport_line_capture 1%nat (1/3)
    ltac:(simpl; lra)
    ltac:(rewrite Rabs_pos_eq by lra; lra)
    ltac:(rewrite Rabs_pos_eq by lra; simpl; lra)) as h.
  simpl in h. replace (2*(1+1)) with 4 in h by ring.
  replace ((1+1-1)/(1+1)) with (1/2) in h by (field; lra).
  exact h.
Qed.
