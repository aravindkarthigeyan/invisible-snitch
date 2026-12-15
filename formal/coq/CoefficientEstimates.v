(** Uniform estimates on operators applied to two towers of averages.
    We use the relative error e/m in product rules to track powers
    exactly, including degree zero. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export CoefficientOrders Algebra.
Local Open Scope R_scope.

Definition opData := (nat -> Field) -> Field.
Definition admissible (p:nat) (C D:nat->Field) (m e:R) :=
  forall j, (j<=p)%nat -> Reg m (C j) /\ Reg m (D j) /\ Close e (C j) (D j) /\
    (forall a, C j a a = C O a a) /\ (forall a, D j a a = D O a a).

Definition controlled (p k:nat) (F:opData) :=
  exists A, 0<=A /\ forall C D m e, 0<m<=1 -> 0<=e -> admissible p C D m e ->
   Reg (A*m^k) (F C) /\ Reg (A*m^k) (F D) /\
   Close (A*m^k*(e/m)) (F C) (F D).

Definition anchored (p:nat) (F:opData) :=
  forall C D m e, admissible p C D m e -> Vanish (F C) /\ Vanish (F D).

Definition good (p k:nat) (F:opData) := controlled p k F /\ anchored p F.

Lemma ctrl_eq p k (F G:opData) :
   controlled p k F -> (forall C x a, F C x a = G C x a) -> controlled p k G.
Proof.
  intros A E. replace G with F; [exact A|].
  repeat (apply functional_extensionality; intro). apply E.
Qed.

Lemma ctrl_zero p k : controlled p k (fun _ _ _ => 0).
Proof.
  exists 0. split; [lra|]. intros C D m e L E T.
  rewrite !Rmult_0_l. pose proof (reg_const 0) as H. rewrite Rabs_R0 in H.
  split; [exact H|]. split; [exact H|]. intros x a W.
  rewrite Rminus_diag, Rabs_R0; lra.
Qed.

Lemma ctrl_const p c : controlled p O (fun _ _ _ => c).
Proof.
  exists (Rabs c). split; [apply Rabs_pos|]. intros C D m e L E T.
  rewrite pow_O, Rmult_1_r. split; [apply reg_const|]. split; [apply reg_const|].
  intros x a W. rewrite Rminus_diag, Rabs_R0.
  apply Rmult_le_pos; [apply Rabs_pos|]. unfold Rdiv.
  apply Rmult_le_pos; [assumption|]. apply Rlt_le, Rinv_0_lt_compat; lra.
Qed.

Lemma ctrl_add p k f g :
  controlled p k f -> controlled p k g ->
  controlled p k (fun C x a => f C x a + g C x a).
Proof.
  intros (A & HA & F) (B & HB & G).
  exists (A+B). split; [lra|]. intros C D m e L E T.
  destruct (F C D m e L E T) as [FC [FD FF]].
  destruct (G C D m e L E T) as [GC [GD GG]].
  rewrite !Rmult_plus_distr_r.
  exact (conj (reg_add _ _ _ _ FC GC) (conj (reg_add _ _ _ _ FD GD)
                   (close_add _ _ _ _ _ _ FF GG))).
Qed.

Lemma ctrl_sub p k f g :
  controlled p k f -> controlled p k g ->
  controlled p k (fun C x a => f C x a - g C x a).
Proof.
  intros (A & HA & F) (B & HB & G).
  exists (A+B). split; [lra|]. intros C D m e L E T.
  destruct (F C D m e L E T) as [FC [FD FF]].
  destruct (G C D m e L E T) as [GC [GD GG]].
  rewrite !Rmult_plus_distr_r.
  exact (conj (reg_sub _ _ _ _ FC GC) (conj (reg_sub _ _ _ _ FD GD)
                   (close_sub _ _ _ _ _ _ FF GG))).
Qed.

Lemma ctrl_scale p k c f :
  controlled p k f -> controlled p k (fun C x a => c * f C x a).
Proof.
  intros (A & HA & F). exists (Rabs c*A).
  split; [apply Rmult_le_pos; [apply Rabs_pos|exact HA]|]. intros C D m e L E T.
  destruct (F C D m e L E T) as [FC [FD FF]].
  rewrite Rmult_assoc, (Rmult_assoc (Rabs c)).
  exact (conj (reg_scale _ _ _ FC) (conj (reg_scale _ _ _ FD)
                   (close_scale _ _ _ _ FF))).
Qed.

Lemma ctrl_product_loss A B m e K i j :
  0<=A -> 0<=B -> 0<m -> 0<=e -> 2<=K ->
  A*m^i*(B*m^j*(e/m)) + A*m^i*(e/m)*(B*m^j) <= (K*A*B)*m^(i+j)*(e/m).
Proof.
  intros a b h l k.
  replace (A*m^i*(B*m^j*(e/m)) + A*m^i*(e/m)*(B*m^j)) with
          (2*A*B*m^(i+j)*(e/m)) by (rewrite pow_add; ring).
  apply Rmult_le_compat_r.
  - unfold Rdiv. apply Rmult_le_pos; [exact l|]. apply Rlt_le, Rinv_0_lt_compat; exact h.
  - apply Rmult_le_compat_r; [apply pow_le; lra|].
    apply Rmult_le_compat_r; [exact b|]. apply Rmult_le_compat_r; assumption.
Qed.

Lemma ctrl_mul p i j f g :
  controlled p i f -> controlled p j g ->
  controlled p (i+j) (fun C x a => f C x a * g C x a).
Proof.
  intros (A & HA & F) (B & HB & G).
  exists (4*A*B). split; [apply Rmult_le_pos; lra|]. intros C D m e L E T.
  destruct (F C D m e L E T) as [FC [FD FF]].
  destruct (G C D m e L E T) as [GC [GD GG]].
  assert (Z : 4*A*B*m^(i+j) = 4*(A*m^i)*(B*m^j)) by (rewrite pow_add; ring).
  split; [rewrite Z; exact (reg_mul _ _ _ _ FC GC)|].
  split; [rewrite Z; exact (reg_mul _ _ _ _ FD GD)|].
  eapply close_increase; [exact (close_mul _ _ _ _ _ _ _ _ FC GD FF GG)|].
  apply ctrl_product_loss; lra.
Qed.

Lemma coeff_pow_down m i j :
  0<m<=1 -> (j<=i)%nat -> m^i <= m^j.
Proof.
  intros H K. induction K as [|u K IHK].
  - apply Rle_refl.
  - cbn [pow]. eapply Rle_trans; [|exact IHK].
    assert (0<=m^u) by (apply pow_le; lra). nra.
Qed.

Lemma ctrl_down p i j F :
  (j<=i)%nat -> controlled p i F -> controlled p j F.
Proof.
  intros IJ (A & HA & H). exists A. split; [exact HA|].
  intros C D m e L E T. destruct (H C D m e L E T) as [S [U V]].
  assert (K : A*m^i <= A*m^j) by (apply Rmult_le_compat_l; [exact HA|apply coeff_pow_down; assumption]).
  split; [exact (reg_increase _ _ _ S K)|]. split; [exact (reg_increase _ _ _ U K)|].
  eapply close_increase; [exact V|]. apply Rmult_le_compat_r; [|exact K].
  apply Rmult_le_pos; [exact E|]. apply Rlt_le, Rinv_0_lt_compat; lra.
Qed.

Lemma ctrl_input p j : (j<=p)%nat -> controlled p 1 (fun C => C j).
Proof.
  intro J. exists 1. split; [lra|]. intros C D m e L E T.
  destruct (T j J) as (F & G & W & _).
  rewrite pow_1, Rmult_1_l. replace (m*(e/m)) with e by (field; lra).
  exact (conj F (conj G W)).
Qed.

Lemma ctrl_tower p j i : (j+i<=p)%nat ->
  controlled p 1 (fun C => towerJ C j i).
Proof.
  revert j. induction i as [|i IH]; intros j T.
  - change (controlled p 1 (fun C => C j)).
    apply ctrl_input; lia.
  - cbn [towerJ]. apply ctrl_scale. apply ctrl_sub; apply IH; lia.
Qed.

Lemma tower_diagonal (C : nat->Field) p j i a :
  (forall k, (k<=p)%nat -> C k a a = C O a a) ->
  (j+i<=p)%nat ->
  towerJ C j i a a = match i with O => C O a a | S _ => 0 end.
Proof.
  intros D. revert j. induction i as [|i I]; intros j K.
  - cbn [towerJ]. apply D; lia.
  - cbn [towerJ]. rewrite I, I by lia. ring.
Qed.

Lemma tower_diag_vanish p j i C D m e a :
  admissible p C D m e -> (j+i<=p)%nat -> (0<i)%nat ->
  towerJ C j i a a = 0 /\ towerJ D j i a a = 0.
Proof.
  intros T J I. destruct i; [lia|].
  split; rewrite (tower_diagonal _ p) by
      (try assumption; intros k K; destruct (T k K) as (_ & _ & _ & L & R0); auto); reflexivity.
Qed.

Lemma good_tower p j i : (j+i<=p)%nat -> (0<i)%nat ->
  good p 1 (fun C => towerJ C j i).
Proof.
  intros J I. split; [apply ctrl_tower; exact J|].
  intros C D m e T. split; intros a;
    destruct (tower_diag_vanish p j i C D m e a T J I); assumption.
Qed.

Definition Qfield (i:nat) (C:nat->Field) (x a:R) :=
    towerJ C 1 i x a - towerJ C O i x a.

Lemma Qfield_diag (C:nat->Field) p i a :
  (forall k, (k<=p)%nat -> C k a a=C O a a) ->
  (i<p)%nat -> Qfield i C a a=0.
Proof.
  intros H I. unfold Qfield.
  rewrite !(tower_diagonal C p _ i a H) by lia. ring.
Qed.

Lemma good_Qfield p i : (i<p)%nat -> good p 1 (Qfield i).
Proof.
  intros I. split.
  - unfold Qfield. apply ctrl_sub; apply ctrl_tower; lia.
  - intros C D m e T. split; intros a; eapply Qfield_diag; [|exact I| |exact I];
      intros k K; destruct (T k K) as (_ & _ & _ & L & R0); auto.
Qed.

Lemma ctrl_quot p i j f g :
  good p i f -> good p j g ->
  controlled p (i+j) (fun C x a => f C x a * g C x a /(x-a)).
Proof.
  intros [(A & HA & F) VF] [(B & HB & G) VG].
  exists (14*A*B). split; [apply Rmult_le_pos; lra|]. intros C D m e L E T.
  destruct (F C D m e L E T) as [FC [FD FF]].
  destruct (G C D m e L E T) as [GC [GD GG]].
  destruct (VF C D m e T) as [VC VD]. destruct (VG C D m e T) as [WC WD].
  assert (Z : 14*A*B*m^(i+j) = 14*(A*m^i)*(B*m^j)) by (rewrite pow_add; ring).
  split; [rewrite Z; exact (reg_quot _ _ _ _ FC GC VC WC)|].
  split; [rewrite Z; exact (reg_quot _ _ _ _ FD GD VD WD)|].
  eapply close_increase; [exact (close_quot _ _ _ _ _ _ _ _ FC GD VC WD FF GG)|].
  apply ctrl_product_loss; lra.
Qed.

Lemma good_add p k f g :
  good p k f -> good p k g ->
  good p k (fun C x a => f C x a + g C x a).
Proof.
  intros [F U] [G V]. split; [apply ctrl_add; assumption|].
  intros C D m e T. destruct (U _ _ _ _ T) as [UC UD].
  destruct (V _ _ _ _ T) as [VC VD].
  split; intro a; [rewrite (UC a), (VC a)|rewrite (UD a), (VD a)]; ring.
Qed.

Lemma good_scale p k c f :
  good p k f -> good p k (fun C x a => c * f C x a).
Proof.
  intros [F U]. split; [apply ctrl_scale; assumption|].
  intros C D m e T. destruct (U _ _ _ _ T) as [UC UD].
  split; intro a; [rewrite (UC a)|rewrite (UD a)]; ring.
Qed.

(** Combining the individual quotients after expansion retains the
    cancellation at x=a. The identities also hold there since Coq
    uses a total reciprocal. *)
Definition ctrl_div p k (f:opData) :=
  controlled p k (fun C x a => f C x a / (x-a)).

Lemma ctrl_div_branch p k t f g h :
  ctrl_div p k f -> ctrl_div p k g -> ctrl_div p k h ->
  ctrl_div p k (fun C x a => f C x a + t*g C x a + h C x a).
Proof.
  unfold ctrl_div. intros F G H.
  eapply ctrl_eq; [exact (ctrl_add _ _ _ _
    (ctrl_add _ _ _ _ F (ctrl_scale _ _ t _ G)) H)|].
  intros C x a. unfold Rdiv; ring.
Qed.

Definition jetOp := (nat->Field) -> R -> jetData.
Definition jetAt (J:jetOp) (i:nat) : opData := fun C x a => J C a i x.
Definition jetShift (J:jetOp) : jetOp := fun C a => shiftJ (J C a).

Lemma prodE_est p k (B Q:jetOp) :
  (forall i, (i<=k)%nat -> good p 2 (jetAt B i)) ->
  (forall i, (i<=k)%nat -> good p 1 (jetAt Q i)) ->
  ctrl_div p 3 (fun C x a => prodE k (B C a) (Q C a) x).
Proof.
  revert B Q. induction k as [|k IH]; intros B Q U V.
  - exact (ctrl_quot p 2 1 _ _ (U O ltac:(lia)) (V O ltac:(lia))).
  - cbn [prodE]. apply ctrl_div_branch.
    + apply (IH B (jetShift Q)).
      * intros i I. apply U; lia.
      * intros i I. exact (V (S i) ltac:(lia)).
    + apply (IH B Q); intros i I; [apply U|apply V]; lia.
    + apply (IH (jetShift B) Q).
      * intros i I. exact (U (S i) ltac:(lia)).
      * intros i I. apply V; lia.
Qed.

Lemma commE_est p k (B Q:jetOp) :
  (forall i, (0<i<=k)%nat -> good p 2 (jetAt B i)) ->
  (forall i, (i<k)%nat -> good p 1 (jetAt Q i)) ->
  ctrl_div p 3 (fun C x a => commE k (B C a) (Q C a) x).
Proof.
  revert B Q. induction k as [|k IH]; intros B Q U V.
  - unfold ctrl_div. eapply ctrl_eq; [exact (ctrl_zero p 3)|].
    intros C x a. cbn [commE]. unfold Rdiv; ring.
  - cbn [commE]. apply ctrl_div_branch.
    + apply (IH B (jetShift Q)).
      * intros i I. apply U; lia.
      * intros i I. exact (V (S i) ltac:(lia)).
    + apply (IH B Q); intros i I; [apply U|apply V]; lia.
    + apply (prodE_est p k (jetShift B) Q).
      * intros i I. exact (U (S i) ltac:(lia)).
      * intros i I. apply V; lia.
Qed.

Lemma raisedE_est p k (M:jetOp) :
  (forall i, (i<=k)%nat -> good p 1 (jetAt M i)) ->
  good p 1 (fun C x a => raisedE k (M C a) x).
Proof.
  revert M. induction k as [|k IH]; intros M U.
  - exact (U O ltac:(lia)).
  - cbn [raisedE]. apply good_add.
    + apply (IH (jetShift M)); intros i I. exact (U (S i) ltac:(lia)).
    + apply good_scale. apply (IH M); intros i I; apply U; lia.
Qed.


Lemma srcE_est n (B Q M:jetOp) :
  (forall i, (i<=S n)%nat -> good (S n) 2 (jetAt B i)) ->
  (forall i, (i<S n)%nat -> good (S n) 1 (jetAt Q i)) ->
  (forall i, (0<i<=S n)%nat -> good (S n) 1 (jetAt M i)) ->
  controlled (S n) 3 (fun C x a => srcE n a (B C a) (Q C a) (M C a) x).
Proof.
  intros U V W.
  pose proof (commE_est (S n) (S n) B Q (fun i h=>U i (proj2 h)) V) as H.
  assert (L : good (S n) 1 (fun C x a=>raisedE n (shiftJ (M C a)) x)).
  { apply (raisedE_est (S n) n (jetShift M)).
    intros i I. exact (W (S i) ltac:(lia)). }
  pose proof (ctrl_quot _ _ _ _ _ (U O ltac:(lia)) L) as T.
  unfold ctrl_div in H.
  pose proof (ctrl_scale _ _ (INR (S n)) _ T) as G.
  pose proof (ctrl_sub _ _ _ _ H G) as D.
  eapply ctrl_eq; [exact (ctrl_scale _ _ (INR n / INR (fact (S n))) _ D)|].
  intros C x a. unfold srcE, jetAt. rewrite polyE_succ.
  unfold Rdiv. rewrite Rinv_mult. ring.
Qed.

Definition Mop : jetOp := fun C a=>towerArray C O a.
Definition Qop : jetOp := fun C a i x=>Qfield i C x a.
Definition Bop : jetOp := fun C a=>Bjet a (Mop C a).
Definition exprOp (u:eTerm) : opData := fun C x a=>evalE a (Mop C a) u x.

Lemma expr_est p :
  controlled p O (exprOp eV) -> controlled p 2 (exprOp eB) ->
  forall n k t, (n<=p)%nat -> Grade n k t -> controlled p k (exprOp t).
Proof.
  intros V B n k t N G. induction G.
  - exact (ctrl_const p c).
  - exact (ctrl_zero p k).
  - exact V.
  - exact B.
  - exact (ctrl_tower p O i ltac:(lia)).
  - exact (ctrl_add p _ _ _ IHG1 IHG2).
  - exact (ctrl_mul p _ _ _ _ IHG1 IHG2).
  - eapply ctrl_down; eassumption.
Qed.

Lemma Bjet_est p :
  controlled p O (exprOp eV) -> controlled p 2 (exprOp eB) ->
  forall i, (i<=p)%nat -> good p 2 (jetAt Bop i).
Proof.
  intros V B i I. split.
  - exact (expr_est p V B i 2 (Bterm i) I (Bterm_grade i)).
  - intros C D m e T. split; intro a; apply Bjet_anchor; intros k K.
    + exact (proj1 (tower_diag_vanish p O k C D m e a T ltac:(lia) ltac:(lia))).
    + exact (proj2 (tower_diag_vanish p O k C D m e a T ltac:(lia) ltac:(lia))).
Qed.

Lemma ctrl_coefficients n :
  controlled (S n) O (exprOp eV) -> controlled (S n) 2 (exprOp eB) ->
  controlled (S n) 2 (coefU n) /\ controlled (S n) 3 (coefG n).
Proof.
  intros V B. split.
  - exact (ctrl_scale _ _ (-INR n) _ B).
  - apply (srcE_est n Bop Qop Mop).
    + exact (Bjet_est _ V B).
    + exact (good_Qfield _).
    + intros i I. exact (good_tower (S n) O i ltac:(lia) ltac:(lia)).
Qed.

Definition coefficient_estimate (n:nat) :=
  exists K, 1<=K /\ forall (C D:nat->Field) (m e:R), 0<m<=1 -> 0<=e ->
   (forall j, (j<=S n)%nat -> Reg m (C j) /\ Reg m (D j) /\
     Close e (C j) (D j) /\ (forall a, C j a a = C O a a) /\
                             (forall a, D j a a = D O a a)) ->
   Reg (K*m*m) (coefU n C) /\ Reg (K*m*m*m) (coefG n C) /\
   Close (K*m*e) (coefU n C) (coefU n D) /\
   Close (K*m*m*e) (coefG n C) (coefG n D).

Theorem combine_estimates n :
  controlled (S n) O (exprOp eV) -> controlled (S n) 2 (exprOp eB) ->
  coefficient_estimate n.
Proof.
  intros V B. destruct (ctrl_coefficients n V B) as
    [(A & HA & U) (H & HH & G)].
  set (K:=1+A+H). exists K. split; [unfold K; lra|].
  intros C D m e h E T.
  destruct (U C D m e h E T) as [C1 [_ C2]].
  destruct (G C D m e h E T) as [D1 [_ D2]].
  assert (A1:A<=K) by (unfold K; lra). assert (H1:H<=K) by (unfold K; lra).
  replace (A*m^2*(e/m)) with (A*m*e) in C2 by (field; lra).
  replace (H*m^3*(e/m)) with (H*m*m*e) in D2 by (field; lra).
  replace (A*m^2) with (A*m*m) in C1 by ring.
  replace (H*m^3) with (H*m*m*m) in D1 by ring.
  split; [eapply reg_increase; [exact C1|repeat apply Rmult_le_compat_r; lra]|].
  split; [eapply reg_increase; [exact D1|repeat apply Rmult_le_compat_r; lra]|].
  split; eapply close_increase; [exact C2| |exact D2|]; repeat apply Rmult_le_compat_r; lra.
Qed.
