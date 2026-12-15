(** Exact turn cancellation and ideal polynomial shears.
    This file works over Coq's standard real numbers.
    Source: curves.tex, lines 298--327 and 351--366. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
Local Open Scope R_scope.

Definition omega : R := sqrt 3 / 2.
Definition turnTime : R := 4 * PI / (3 * sqrt 3).
Definition gain : R := exp (turnTime / 2).
Definition a (s:R) := sin (omega * s) / omega.
Definition b (s:R) := cos (omega * s) + a s / 2.

Lemma omega_pos : 0 < omega.
Proof. unfold omega. pose proof Rlt_sqrt3_0. lra. Qed.

Lemma omega_squared : omega * omega = 3/4.
Proof.
  unfold omega.
  replace (sqrt 3 / 2 * (sqrt 3 / 2)) with (sqrt 3 * sqrt 3 / 4) by field.
  rewrite sqrt_def by lra. reflexivity.
Qed.

Lemma turnTime_pos : 0 < turnTime.
Proof.
  unfold turnTime; apply Rdiv_lt_0_compat.
  - pose proof PI_RGT_0; lra.
  - pose proof Rlt_sqrt3_0; lra.
Qed.

Lemma turn_angle : omega * turnTime = 2 * (PI/3).
Proof. unfold omega, turnTime; field; pose proof Rlt_sqrt3_0; lra. Qed.

Lemma turn_endpoints : a 0 = 0 /\ a turnTime = 1 /\ b turnTime = 0.
Proof.
  assert (Ha : a turnTime = 1).
  { unfold a; rewrite turn_angle, sin_2PI3; unfold omega.
    field; pose proof Rlt_sqrt3_0; lra. }
  split.
  - unfold a; rewrite Rmult_0_r, sin_0. unfold Rdiv; ring.
  - split; [exact Ha|]. unfold b; rewrite Ha, turn_angle, cos_2PI3; field.
Qed.

(** We spell out the chain rules to make the sign of each term visible. *)
Lemma scaled_sine k s :
  derivable_pt_lim (fun x => sin (k*x)) s (cos (k*s)*k).
Proof.
  apply (derivable_pt_lim_comp (fun x => k*x) sin s k (cos (k*s))).
  - pose proof (derivable_pt_lim_scal id k s 1 (derivable_pt_lim_id s)) as H.
    rewrite Rmult_1_r in H. exact H.
  - apply derivable_pt_lim_sin.
Qed.

Lemma scaled_cosine k s :
  derivable_pt_lim (fun x => cos (k*x)) s (-sin (k*s)*k).
Proof.
  apply (derivable_pt_lim_comp (fun x => k*x) cos s k (-sin (k*s))).
  - pose proof (derivable_pt_lim_scal id k s 1 (derivable_pt_lim_id s)) as H.
    rewrite Rmult_1_r in H. exact H.
  - apply derivable_pt_lim_cos.
Qed.

Lemma da s : derivable_pt_lim a s (b s - a s / 2).
Proof.
  replace (b s - a s / 2) with (cos (omega*s)*omega / omega).
  - apply derivable_pt_lim_div_scal. apply scaled_sine.
  - unfold b; field; pose proof omega_pos; lra.
Qed.

Lemma db s : derivable_pt_lim b s (b s / 2 - a s).
Proof.
  replace (b s / 2 - a s) with (-sin (omega*s)*omega + (b s-a s/2)/2).
  - apply (derivable_pt_lim_plus (fun x => cos (omega*x)) (fun x => a x/2)).
    + apply scaled_cosine.
    + apply derivable_pt_lim_div_scal, da.
  - assert (H : sin (omega*s) = a s * omega).
    { unfold a; field; pose proof omega_pos; lra. }
    unfold b. rewrite H.
    replace (- (a s * omega) * omega) with (- a s * (omega*omega)) by ring.
    rewrite omega_squared. field.
Qed.

Definition decay (s:R) := exp (-s/2).
Lemma ddecay s : derivable_pt_lim decay s (decay s * (-1/2)).
Proof.
  apply (derivable_pt_lim_comp (fun z => -z/2) exp s (-1/2) (decay s)).
  - apply derivable_pt_lim_div_scal, (derivable_pt_lim_opp id), derivable_pt_lim_id.
  - apply derivable_pt_lim_exp.
Qed.

Definition rawDensity (s:R) := decay s * ((b s)^3/2 - (a s)^2*b s).
Definition anti (s:R) := decay s * a s * (b s * b s) / 2.

Lemma danti s : derivable_pt_lim anti s (rawDensity s).
Proof.
  pose proof (derivable_pt_lim_mult decay a _ _ _ (ddecay s) (da s)) as H.
  pose proof (derivable_pt_lim_mult b b _ _ _ (db s) (db s)) as G.
  pose proof (derivable_pt_lim_mult _ _ _ _ _ H G) as P.
  pose proof (derivable_pt_lim_div_scal _ _ _ 2 P) as D.
  unfold mult_fct in D. unfold rawDensity, anti.
  match type of D with
  | derivable_pt_lim _ _ ?v => replace (decay s * (b s ^ 3 / 2 - a s ^ 2 * b s)) with v by field
  end. exact D.
Qed.

(** The closed form for the linear turn. No matrix exponential primitive
    is needed. These functions satisfy the initial value problem directly. *)
Definition linX (x y s:R) := exp (s/2) * ((b s - a s)*x + a s*y).
Definition linY (x y s:R) := exp (s/2) * (-a s*x + b s*y).
Lemma dgrowth s : derivable_pt_lim (fun t => exp (t/2)) s (exp (s/2)*(1/2)).
Proof.
  apply (derivable_pt_lim_comp (fun t => t/2) exp s (1/2) (exp (s/2))).
  - apply (derivable_pt_lim_div_scal id), derivable_pt_lim_id.
  - apply derivable_pt_lim_exp.
Qed.

Lemma linX_deriv x y s :
  derivable_pt_lim (linX x y) s (linY x y s).
Proof.
  pose proof (derivable_pt_lim_minus _ _ _ _ _ (db s) (da s)) as H.
  pose proof (derivable_pt_lim_scal_right _ _ _ x H) as J.
  pose proof (derivable_pt_lim_scal_right _ _ _ y (da s)) as K.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ J K) as G.
  pose proof (derivable_pt_lim_mult _ _ _ _ _ (dgrowth s) G) as D.
  unfold minus_fct, plus_fct, mult_fct in D.
  match type of D with
  | derivable_pt_lim _ _ ?v => replace (linY x y s) with v by (unfold linY; field)
  end. exact D.
Qed.

Lemma linY_deriv x y s :
  derivable_pt_lim (linY x y) s (linY x y s - linX x y s).
Proof.
  pose proof (derivable_pt_lim_opp _ _ _ (da s)) as H.
  pose proof (derivable_pt_lim_scal_right _ _ _ x H) as J.
  pose proof (derivable_pt_lim_scal_right _ _ _ y (db s)) as K.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ J K) as G.
  pose proof (derivable_pt_lim_mult _ _ _ _ _ (dgrowth s) G) as D.
  unfold opp_fct, plus_fct, mult_fct in D.
  match type of D with
  | derivable_pt_lim _ _ ?v => replace (linY x y s - linX x y s) with v
                              by (unfold linX, linY; field)
  end. exact D.
Qed.

Theorem linear_turn x y :
  linX x y 0 = x /\ linY x y 0 = y /\
  linX x y turnTime = gain * (-x + y) /\ linY x y turnTime = -gain * x.
Proof.
  destruct turn_endpoints as [H0 [H1 H2]].
  assert (Hb : b 0 = 1) by (unfold b; rewrite H0, Rmult_0_r, cos_0; field).
  unfold linX, linY, gain.
  rewrite H0, Hb, H1, H2. replace (0/2) with 0 by field. rewrite exp_0.
  repeat split; ring.
Qed.

Lemma reverse_turn_a s : a (turnTime-s) = b s.
Proof.
  unfold b, a. rewrite Rmult_minus_distr_l, turn_angle, sin_minus,
    sin_2PI3, cos_2PI3. unfold omega. field; pose proof Rlt_sqrt3_0; lra.
Qed.

Lemma reverse_turn_b s : b (turnTime-s) = a s.
Proof.
  unfold b at 1. rewrite reverse_turn_a.
  rewrite Rmult_minus_distr_l, turn_angle, cos_minus, sin_2PI3, cos_2PI3.
  change (-(1)/2 * cos (omega*s) + omega * sin (omega*s) + b s/2 = a s).
  assert (H : sin (omega*s) = a s * omega).
  { unfold a; field; pose proof omega_pos; lra. }
  rewrite H. unfold b. replace (omega * (a s * omega)) with
      (a s * (omega*omega)) by ring.
  rewrite omega_squared; field.
Qed.

(** The second component of the actual integrand of (6), including
    the factor exp(-s) and both linear turns. *)
Definition turnDensity (s:R) :=
  let X := linX 0 1 s in
  let Y := linY 0 1 s in
  linY (exp (-s) * (-Y^2 / 2)) (exp (-s) * (-X*Y)) (turnTime - s).

Lemma density_identity s : turnDensity s = gain * rawDensity s.
Proof.
  assert (E : exp (-s) * exp (s/2) * exp (s/2) = 1).
  { rewrite <- !exp_plus. replace (-s+s/2+s/2) with 0 by field. apply exp_0. }
  unfold turnDensity, linX, linY, rawDensity, gain, decay.
  rewrite reverse_turn_a, reverse_turn_b.
  replace ((turnTime-s)/2) with (turnTime/2 + -s/2) by field.
  rewrite exp_plus.
  transitivity ((exp (-s) * exp (s/2) * exp (s/2)) *
      (exp (turnTime/2) * (exp (-s/2) * (b s^3/2 - a s^2*b s)))).
  - field.
  - rewrite E. ring.
Qed.

Lemma density_continuous : continuity turnDensity.
Proof.
  intros x. apply (continuity_pt_locally_ext (fun s => gain * rawDensity s) _ 1); [lra| |].
  - intros t _. symmetry. apply density_identity.
  - unfold rawDensity, decay, b, a. reg; pose proof omega_pos; lra.
Qed.

Definition turnIntegralExists : Riemann_integrable turnDensity 0 turnTime.
Proof.
  apply continuity_implies_RiemannInt.
  - exact (Rlt_le _ _ turnTime_pos).
  - intros x _. apply density_continuous.
Defined.

Theorem exact_quadratic_cancellation
  (pr : Riemann_integrable turnDensity 0 turnTime) : RiemannInt pr = 0.
Proof.
  pose proof (Rlt_le _ _ turnTime_pos) as ht.
  assert (C : forall x, 0 <= x <= turnTime -> continuity_pt turnDensity x)
      by (intros x _; apply density_continuous).
  assert (D : antiderivative turnDensity (fun s => gain * anti s) 0 turnTime).
  { split; [| exact ht]. intros s _.
    pose proof (derivable_pt_lim_scal _ gain _ _ (danti s)) as H.
    exists (exist _ _ H). symmetry; apply derive_pt_eq_0.
    rewrite density_identity. exact H. }
  destruct (antiderivative_Ucte _ _ _ _ _ (RiemannInt_P29 ht C) D) as [c hc].
  rewrite (RiemannInt_P20 ht (FTC_P1 ht C) pr).
  rewrite (hc turnTime (conj ht (Rle_refl _))), (hc 0 (conj (Rle_refl _) ht)).
  destruct turn_endpoints as [H0 [_ H1]]. unfold anti. rewrite H0, H1. field.
Qed.

Corollary turn_I2_zero : RiemannInt turnIntegralExists = 0.
Proof. apply exact_quadratic_cancellation. Qed.

(** Polynomial families carry explicit uniform first-order estimates.
    The variables e,x,y are a small parameter and two spatial coordinates.
    Using real e=1/N removes divisions from the limiting formula. *)
Definition ScalarFamily := R -> R -> R -> R.
Inductive Poly : ScalarFamily -> Prop :=
| pk (k:R) : Poly (fun _ _ _ => k)
| pe : Poly (fun e _ _ => e)
| px : Poly (fun _ x _ => x)
| py : Poly (fun _ _ y => y)
| pneg f : Poly f -> Poly (fun e x y => - f e x y)
| padd f g : Poly f -> Poly g ->
    Poly (fun e x y => f e x y + g e x y)
| pmul f g : Poly f -> Poly g ->
    Poly (fun e x y => f e x y * g e x y).

Lemma ppow (f:ScalarFamily) (n:nat) : Poly f ->
   Poly (fun e x y => f e x y ^ n).
Proof.
  intro H; induction n.
  - apply (pk 1).
  - apply pmul; assumption.
Qed.

Lemma pminus (f g:ScalarFamily) : Poly f -> Poly g ->
    Poly (fun e x y => f e x y - g e x y).
Proof.
  intros F G.
  apply padd; [assumption|].
  apply pneg. assumption.
Qed.

Definition partials (f:R -> R -> R) (x y dx dy:R) :=
  derivable_pt_lim (fun t => f t y) x dx /\
  derivable_pt_lim (fun t => f x t) y dy.

Lemma poly_diff f : Poly f ->
  exists fx fy, Poly fx /\ Poly fy /\
    forall e x y, partials (f e) x y (fx e x y) (fy e x y).
Proof.
  intro H; induction H.
  - exists (fun _ _ _ => 0), (fun _ _ _ => 0).
    split; [apply pk|]. split; [apply pk|]. intros. split; apply derivable_pt_lim_const.
  - exists (fun _ _ _ => 0), (fun _ _ _ => 0).
    split; [apply pk|]. split; [apply pk|]. intros. split; apply derivable_pt_lim_const.
  - exists (fun _ _ _ => 1), (fun _ _ _ => 0).
    split; [apply pk|]. split; [apply pk|]. intros. split.
    + apply derivable_pt_lim_id.
    + apply derivable_pt_lim_const.
  - exists (fun _ _ _ => 0), (fun _ _ _ => 1).
    split; [apply pk|]. split; [apply pk|]. intros. split.
    + apply derivable_pt_lim_const.
    + apply derivable_pt_lim_id.
  - destruct IHPoly as (fx & fy & FX & FY & F).
    exists (fun e x y => -fx e x y), (fun e x y => -fy e x y).
    split; [apply pneg; assumption|]. split; [apply pneg; assumption|].
    intros e x y. destruct (F e x y) as [D E].
    split; [exact (derivable_pt_lim_opp _ _ _ D)
           |exact (derivable_pt_lim_opp _ _ _ E)].
  - destruct IHPoly1 as (fx & fy & FX & FY & F).
    destruct IHPoly2 as (gx & gy & GX & GY & G).
    exists (fun e x y => fx e x y + gx e x y), (fun e x y => fy e x y + gy e x y).
    split; [apply padd; assumption|]. split; [apply padd; assumption|].
    intros e x y. destruct (F e x y) as [D E]. destruct (G e x y) as [I J].
    split; [exact (derivable_pt_lim_plus _ _ _ _ _ D I)
           |exact (derivable_pt_lim_plus _ _ _ _ _ E J)].
  - destruct IHPoly1 as (fx & fy & FX & FY & F).
    destruct IHPoly2 as (gx & gy & GX & GY & G).
    exists (fun e x y => fx e x y * g e x y + f e x y * gx e x y),
           (fun e x y => fy e x y * g e x y + f e x y * gy e x y).
    split; [apply padd; apply pmul; assumption|].
    split; [apply padd; apply pmul; assumption|].
    intros e x y. destruct (F e x y) as [D E]. destruct (G e x y) as [I J].
    split; [exact (derivable_pt_lim_mult _ _ _ _ _ D I)
           |exact (derivable_pt_lim_mult _ _ _ _ _ E J)].
Qed.


Lemma poly_bounds f M : Poly f -> 0 <= M ->
  exists C, 0 <= C /\ forall e x y, Rabs e <= 1 -> Rabs x <= M -> Rabs y <= M ->
    Rabs (f e x y) <= C /\ Rabs (f e x y - f 0 x y) <= Rabs e * C.
Proof.
  intros P HM; induction P.
  - exists (Rabs k). split; [apply Rabs_pos|]. intros.
    rewrite Rminus_diag_eq, Rabs_R0 by reflexivity.
    split; [apply Rle_refl| apply Rmult_le_pos; apply Rabs_pos].
  - exists 1. split; [lra|]. intros. rewrite Rminus_0_r; split; lra.
  - exists M. split; [assumption|]. intros.
    rewrite Rminus_diag_eq, Rabs_R0 by reflexivity.
    split; [assumption|apply Rmult_le_pos; [apply Rabs_pos|assumption]].
  - exists M. split; [assumption|]. intros.
    rewrite Rminus_diag_eq, Rabs_R0 by reflexivity.
    split; [assumption|apply Rmult_le_pos; [apply Rabs_pos|assumption]].
  - destruct IHP as (C & HC & H). exists C. split; [assumption|].
    intros e x y A B D. replace (- f e x y - - f 0 x y) with
      (- (f e x y - f 0 x y)) by ring.
    rewrite !Rabs_Ropp. auto.
  - destruct IHP1 as (C & HC & H). destruct IHP2 as (D & HD & G).
    exists (C+D). split; [lra|]. intros e x y E X Y.
    destruct (H e x y E X Y) as [H1 H2]. destruct (G e x y E X Y) as [G1 G2].
    split.
    + eapply Rle_trans; [apply Rabs_triang|]. lra.
    + replace (f e x y + g e x y - (f 0 x y + g 0 x y))
        with ((f e x y - f 0 x y) + (g e x y - g 0 x y)) by ring.
      eapply Rle_trans; [apply Rabs_triang|]. lra.
  - destruct IHP1 as (C & HC & H). destruct IHP2 as (D & HD & G).
    exists (2*C*D). pose proof (Rmult_le_pos _ _ HC HD) as CD.
    split; [lra|]. intros e x y E X Y.
    destruct (H e x y E X Y) as [H1 H2]. destruct (G e x y E X Y) as [G1 G2].
    pose proof (proj1 (H 0 x y ltac:(rewrite Rabs_R0; lra) X Y)) as H0.
    split.
    + rewrite Rabs_mult. apply Rle_trans with (C*D).
      * apply Rmult_le_compat; [apply Rabs_pos|apply Rabs_pos|exact H1|exact G1].
      * lra.
    + replace (f e x y * g e x y - f 0 x y * g 0 x y)
        with ((f e x y - f 0 x y)*g e x y + f 0 x y*(g e x y - g 0 x y)) by ring.
      eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult.
      replace (Rabs e * (2*C*D)) with (Rabs e*C*D + C*(Rabs e*D)) by ring.
      apply Rplus_le_compat; apply Rmult_le_compat; try apply Rabs_pos; assumption.
Qed.

Definition within (r u v : R) := Rabs (u-v) <= r.
Definition close1 (r M:R) (f g:R -> R -> R) :=
  forall x y, Rabs x <= M -> Rabs y <= M ->
    within r (f x y) (g x y) /\
    exists dx dy ux uy, partials f x y dx dy /\ partials g x y ux uy /\
                     within r dx ux /\ within r dy uy.

Lemma uniform_poly_C1 f M : Poly f -> 0 <= M ->
  exists C, 0 <= C /\ forall e, Rabs e <= 1 -> close1 (Rabs e*C) M (f e) (f 0).
Proof.
  intros P HM. destruct (poly_diff f P) as (fx & fy & X & Y & D).
  destruct (poly_bounds f M P HM) as (C & HC & F).
  destruct (poly_bounds fx M X HM) as (A & HA & DX).
  destruct (poly_bounds fy M Y HM) as (B & HB & DY).
  exists (C+A+B). split; [lra|]. intros e E x y U V.
  pose proof (Rabs_pos e) as HE. split.
  - unfold within. eapply Rle_trans; [exact (proj2 (F e x y E U V))|].
    apply Rmult_le_compat_l; lra.
  - exists (fx e x y), (fy e x y), (fx 0 x y), (fy 0 x y).
    split; [apply D|]. split; [apply D|]. unfold within. split.
    + eapply Rle_trans; [exact (proj2 (DX e x y E U V))|]. apply Rmult_le_compat_l; lra.
    + eapply Rle_trans; [exact (proj2 (DY e x y E U V))|]. apply Rmult_le_compat_l; lra.
Qed.

(** The ideal map class is the least class generated by the stated
    positive-k maneuvers, translations, composition, and C^1 closure along polynomial parameters.
    This definition keeps the physical realization question separate. *)
Definition Map2 := R -> R -> R * R.
Definition bundle (u v:R -> R -> R) : Map2 := fun x y => (u x y, v x y).
Definition after (F G:Map2) : Map2 := fun x y => F (fst (G x y)) (snd (G x y)).
Definition kick (k:R) : Map2 := fun x y => (y,-x+k*y^2/4).
Definition shift (r s:R) : Map2 := fun x y => (x+r,y+s).
Definition quarter : Map2 := fun x y => (y,-x).
Definition back : Map2 := fun x y => (-y,x).
Definition half : Map2 := fun x y => (-x,-y).
Definition vertical (f:R -> R) : Map2 := fun x y => (x,y+f x).
Definition horizontal (f:R -> R) : Map2 := fun x y => (x+f y,y).
Definition V (j:nat) (t:R) := vertical (fun x => t*x^j).
Definition H (j:nat) (t:R) := horizontal (fun y => t*y^j).

Inductive Available : Map2 -> Prop :=
| base_kick k : 0 < k -> Available (kick k)
| base_shift r s : Available (shift r s)
| combine F G : Available F -> Available G -> Available (after F G)
| agree F G : Available F -> (forall x y, F x y = G x y) -> Available G
| c1_limit (f g:ScalarFamily) : Poly f -> Poly g ->
    (forall e, 0 < e -> Available (bundle (f e) (g e))) ->
    (forall M, 0 <= M -> exists C D, 0 <= C /\ 0 <= D /\
       forall e, 0 < e <= 1 ->
          close1 (e*C) M (f e) (f 0) /\ close1 (e*D) M (g e) (g 0)) ->
    Available (bundle (f 0) (g 0)).

Lemma poly_limit (f g:ScalarFamily) : Poly f -> Poly g ->
  (forall e, 0 < e -> Available (bundle (f e) (g e))) ->
  Available (bundle (f 0) (g 0)).
Proof.
  intros P Q A. apply c1_limit; [exact P|exact Q|exact A|]. intros M HM.
  destruct (uniform_poly_C1 f M P HM) as (C & HC & F).
  destruct (uniform_poly_C1 g M Q HM) as (D & HD & G).
  exists C,D. split; [exact HC|]. split; [exact HD|].
  intros e E. assert (L : Rabs e <= 1) by (rewrite Rabs_right; lra).
  specialize (F e L). specialize (G e L).
  rewrite Rabs_right in F,G by lra. tauto.
Qed.

Ltac certify_composition :=
  intros x y; unfold after, quarter, back, half, kick, shift, V, H, horizontal,
     vertical, bundle; cbn [fst snd]; f_equal; field.

Lemma can_quarter : Available quarter.
Proof.
  pose (f := fun (_ x y:R) => y).
  pose (g := fun (e x y:R) => -x+e*y^2*(/4)).
  eapply agree with (F:=bundle (f 0) (g 0)).
  - apply poly_limit.
    + apply py.
    + unfold g. apply padd; [apply pneg, px|].
      apply pmul; [apply pmul; [apply pe|apply ppow, py]|apply pk].
    + intros e E. exact (base_kick e E).
  - unfold f,g. certify_composition.
Qed.

Lemma can_half : Available half.
Proof.
  eapply agree; [exact (combine _ _ can_quarter can_quarter)|]. certify_composition.
Qed.

Lemma can_back : Available back.
Proof.
  eapply agree; [exact (combine _ _ can_quarter can_half)|]. certify_composition.
Qed.

Lemma can_conjugate (f:R -> R) : Available (vertical f) ->
    Available (horizontal (fun x => -f x)).
Proof.
  intro A. eapply agree; [exact (combine _ _ can_back (combine _ _ A can_quarter))|].
  certify_composition.
Qed.

Lemma can_vertical_opposite (f:R -> R) : Available (vertical f) ->
    Available (vertical (fun x => -f (-x))).
Proof.
  intro A. eapply agree; [exact (combine _ _ can_half (combine _ _ A can_half))|].
  certify_composition.
Qed.

Lemma positive_square t : 0 < t -> Available (V 2 t).
Proof.
  intro T. eapply agree;
    [exact (combine _ _ (base_kick (4*t) ltac:(lra)) can_back)|].
  certify_composition.
Qed.

Theorem can_square t : Available (V 2 t).
Proof.
  destruct (Rtotal_order t 0) as [T|[T|T]].
  - eapply agree; [exact (can_vertical_opposite _ (positive_square (-t) ltac:(lra)))|].
    certify_composition.
  - subst t. eapply agree; [exact (base_shift 0 0)|]. certify_composition.
  - apply positive_square; assumption.
Qed.

Lemma v_to_h j : (forall t, Available (V j t)) -> forall t, Available (H j t).
Proof.
  intros A t. eapply agree; [exact (can_conjugate _ (A (-t)))|].
  certify_composition.
Qed.

Theorem can_square_horizontal t : Available (H 2 t).
Proof. exact (v_to_h _ can_square t). Qed.


(** Degree raising by three shears with e=1/N. *)
Definition three (j:nat) (t e:R) : Map2 :=
  after (V 2 (- /e)) (after (H j (t*e*e^j)) (V 2 (/e))).
Definition riseP (j:nat) (e x y:R) := (x^2 + e*y)^j.
Definition riseX (j:nat) (t e x y:R) := x + t*e*riseP j e x y.
Definition riseY (j:nat) (t e x y:R) :=
  y - 2*t*x*riseP j e x y - t^2*e*(riseP j e x y)^2.

Lemma three_formula j t e : e <> 0 -> forall x y,
    three j t e x y = bundle (riseX j t e) (riseY j t e) x y.
Proof.
  intros E x y.
  assert (W : t*e*e^j * (y + /e*x^2)^j = t*e*riseP j e x y).
  { rewrite Rmult_assoc, <- Rpow_mult_distr.
    replace (e*(y + /e*x^2)) with (x^2 + e*y) by (field; exact E).
    reflexivity. }
  unfold three, after, H, V, horizontal, vertical; cbn [fst snd].
  rewrite W. unfold bundle, riseX, riseY. f_equal; field; exact E.
Qed.

Lemma riseX_poly j t : Poly (riseX j t).
Proof.
  unfold riseX, riseP. apply padd; [apply px|]. apply pmul.
  - apply pmul; [apply pk|apply pe].
  - apply ppow, padd; [apply ppow, px|apply pmul; [apply pe|apply py]].
Qed.

Lemma riseY_poly j t : Poly (riseY j t).
Proof.
  assert (P : Poly (riseP j)).
  { unfold riseP. apply ppow, padd; [apply ppow, px|apply pmul; [apply pe|apply py]]. }
  unfold riseY. apply pminus.
  - apply pminus; [apply py|].
    apply pmul; [apply pmul; [apply pk|apply px]|exact P].
  - apply pmul; [apply pmul; [apply pk|apply pe]|apply ppow; exact P].
Qed.

Lemma three_limit j t : forall x y,
  bundle (riseX j t 0) (riseY j t 0) x y = V (S (2*j)) (-2*t) x y.
Proof.
  intros x y. unfold bundle, riseX, riseY, riseP, V, vertical.
  replace (x^2 + 0*y) with (x^2) by ring.
  replace (x ^ S (2*j)) with (x * (x^2)^j) by (rewrite <- pow_mult; reflexivity).
  f_equal; ring.
Qed.

Theorem degree_raise j : (forall t, Available (V j t)) ->
    forall t, Available (V (S (2*j)) t).
Proof.
  intros A r. set (t := -r/2).
  replace r with (-2*t) by (unfold t; field).
  eapply agree; [|apply three_limit]. apply poly_limit.
  - apply riseX_poly.
  - apply riseY_poly.
  - intros e E. eapply agree; [|apply three_formula; lra].
    apply combine; [apply can_square|]. apply combine.
    + apply v_to_h, A.
    + apply can_square.
Qed.

(** We can lower the degree using translated finite differences. This
    bypasses the Vandermonde determinant and only needs the same C^1 limit
    rule. The recursive quotient extends polynomially through e = 0. *)
Fixpoint divided (n:nat) (e x:R) : R :=
  match n with
  | O => 0
  | S m => (x+e)^m + x * divided m e x
  end.

Lemma divided_mul n e x :
  e * divided n e x = (x+e)^n - x^n.
Proof.
  induction n.
  - simpl; ring.
  - cbn [divided pow].
    replace (e*((x+e)^n+x*divided n e x)) with (e*(x+e)^n+x*(e*divided n e x)) by ring.
    rewrite IHn. ring.
Qed.

Lemma divided_limit n x : divided (S n) 0 x = INR (S n) * x^n.
Proof.
  induction n.
  - simpl; ring.
  - change ((x+0)^(S n) + x*divided (S n) 0 x = INR (S (S n))*x^(S n)).
    rewrite IHn, Rplus_0_r, (S_INR (S n)).
    cbn [pow]. ring.
Qed.

Lemma divided_poly n : Poly (fun e x _ => divided n e x).
Proof.
  induction n.
  - exact (pk 0).
  - cbn [divided]. apply padd.
    + apply ppow. apply padd; [apply px|apply pe].
    + apply pmul; [apply px|exact IHn].
Qed.

Lemma vertical_add f g : Available (vertical f) -> Available (vertical g) ->
    Available (vertical (fun x => f x + g x)).
Proof.
  intros F G. eapply agree; [exact (combine _ _ G F)|]. certify_composition.
Qed.

Lemma shift_vertical f e : Available (vertical f) ->
    Available (vertical (fun x => f (x+e))).
Proof.
  intro F. eapply agree;
    [exact (combine _ _ (base_shift (-e) 0) (combine _ _ F (base_shift e 0)))|].
  intros x y. unfold after, shift, vertical. cbn [fst snd].
  f_equal; ring.
Qed.

Lemma can_divided n : (forall t, Available (V n t)) -> forall u,
   Available (vertical (fun x => u*divided n 0 x)).
Proof.
  intros A u.
  apply (poly_limit (fun _ x _ => x) (fun e x y => y + u*divided n e x)).
  - exact px.
  - apply padd; [apply py|]. apply pmul; [apply pk|apply divided_poly].
  - intros e E.
    pose proof (vertical_add _ _
      (shift_vertical _ e (A (u/e))) (A (-u/e))) as H0.
    eapply agree; [exact H0|].
    intros x y. unfold bundle, vertical. f_equal.
    replace (divided n e x) with (((x+e)^n - x^n)/e) by
      (rewrite <- divided_mul; field; lra).
    field; lra.
Qed.

Theorem degree_lower n : (forall t, Available (V (S n) t)) ->
    forall t, Available (V n t).
Proof.
  intros A t.
  eapply agree; [exact (can_divided _ A (t / INR (S n)))|].
  intros x y. unfold V, vertical. rewrite divided_limit.
  pose proof (lt_0_INR (S n) ltac:(lia)) as P. f_equal; field; lra.
Qed.

Lemma lower_to j k : (k <= j)%nat ->
   (forall t, Available (V j t)) -> forall t, Available (V k t).
Proof.
  intro K. induction K; [trivial|].
  intro A. apply IHK, degree_lower, A.
Qed.

Theorem can_monomial j : forall t, Available (V j t).
Proof.
  induction j as [|j IH].
  - apply (lower_to 2 0); [lia|exact can_square].
  - apply (lower_to (S (2*j)) (S j)); [lia|]. apply degree_raise, IH.
Qed.

Fixpoint polynomial (c:list R) (n:nat) (x:R) : R :=
  match c with
  | nil => 0
  | cons t rest => t*x^n + polynomial rest (S n) x
  end.

Theorem can_polynomial_vertical (c:list R) n :
    Available (vertical (polynomial c n)).
Proof.
  revert n. induction c as [|t rest IH]; intro n.
  - eapply agree; [exact (base_shift 0 0)|].
    intros x y. unfold vertical, shift. cbn [polynomial]. f_equal; ring.
  - change (Available (vertical (fun x => t*x^n + polynomial rest (S n) x))).
    apply vertical_add; [exact (can_monomial n t)|apply IH].
Qed.

Lemma horizontal_add f g : Available (horizontal f) -> Available (horizontal g) ->
    Available (horizontal (fun y => f y + g y)).
Proof.
  intros F G. eapply agree; [exact (combine _ _ G F)|]. certify_composition.
Qed.

Theorem can_polynomial_horizontal (c:list R) n :
    Available (horizontal (polynomial c n)).
Proof.
  revert n. induction c as [|t rest IH]; intro n.
  - eapply agree; [exact (base_shift 0 0)|].
    intros x y. unfold horizontal, shift. cbn [polynomial]. f_equal; ring.
  - change (Available (horizontal (fun y => t*y^n + polynomial rest (S n) y))).
    apply horizontal_add; [exact (v_to_h n (can_monomial n) t)|apply IH].
Qed.

Theorem polynomial_shears c :
  Available (vertical (polynomial c 0)) /\ Available (horizontal (polynomial c 0)).
Proof. split; [apply can_polynomial_vertical|apply can_polynomial_horizontal]. Qed.

(** Removing nested limits. A finite expression here contains only
    positive-k transformations and translations. It contains no C^1
    limit, even when the target map uses many nested limits. *)
Inductive Word : Map2 -> Prop :=
| wk k : 0 < k -> Word (kick k)
| ws r s : Word (shift r s)
| wc F G : Word F -> Word G -> Word (after F G).

Definition PolyMap (F:Map2) :=
  Poly (fun _ x y => fst (F x y)) /\ Poly (fun _ x y => snd (F x y)).

Lemma poly_subst f : Poly f -> forall h u v, Poly h -> Poly u -> Poly v ->
    Poly (fun e x y => f (h e x y) (u e x y) (v e x y)).
Proof.
  intro P; induction P; intros h u v A B C.
  - apply pk.
  - exact A.
  - exact B.
  - exact C.
  - apply pneg. apply IHP; assumption.
  - apply padd; [apply IHP1|apply IHP2]; assumption.
  - apply pmul; [apply IHP1|apply IHP2]; assumption.
Qed.

Lemma polymap_after F G : PolyMap F -> PolyMap G -> PolyMap (after F G).
Proof.
  intros [FX FY] [GX GY].
  split; [exact (poly_subst _ FX _ _ _ pe GX GY)
         |exact (poly_subst _ FY _ _ _ pe GX GY)].
Qed.

Lemma map_eq (F G:Map2) : (forall x y, F x y = G x y) -> F = G.
Proof.
  intros E. apply functional_extensionality; intro x.
  apply functional_extensionality; intro y. apply E.
Qed.

Lemma available_poly F : Available F -> PolyMap F.
Proof.
  intro A; induction A.
  - unfold PolyMap, kick. cbn [fst snd]. split; [apply py|].
    unfold Rdiv. apply padd; [apply pneg, px|].
    apply pmul; [apply pmul; [apply pk|apply ppow, py]|apply pk].
  - unfold PolyMap, shift. cbn [fst snd]. split; apply padd;
       [apply px|apply pk|apply py|apply pk].
  - apply polymap_after; assumption.
  - rewrite <- (map_eq F G ltac:(assumption)). assumption.
  - split; [exact (poly_subst f ltac:(assumption) _ _ _ (pk 0) px py)
           |exact (poly_subst g ltac:(assumption) _ _ _ (pk 0) px py)].
Qed.

Lemma word_poly F : Word F -> PolyMap F.
Proof.
  intro W; apply available_poly. induction W.
  - apply base_kick; assumption.
  - apply base_shift.
  - apply combine; assumption.
Qed.

Lemma within_add a b x y z :
  within a x y -> within b y z -> within (a+b) x z.
Proof.
  unfold within. intros X Y. replace (x-z) with ((x-y)+(y-z)) by ring.
  eapply Rle_trans; [apply Rabs_triang|]. lra.
Qed.

Lemma close1_add a b M f g h :
  close1 a M f g -> close1 b M g h -> close1 (a+b) M f h.
Proof.
  intros U V0 x y X Y.
  destruct (U x y X Y) as [F (dx & dy & ux & uy & D & [I J] & L & N)].
  destruct (V0 x y X Y) as [G (vx & vy & wx & wy & [K O] & E & P & Q)].
  pose proof (uniqueness_limite _ _ _ _ I K). pose proof (uniqueness_limite _ _ _ _ J O).
  subst vx vy. split; [eapply within_add; eassumption|].
  exists dx,dy,wx,wy. split; [assumption|]. split; [assumption|].
  split; eapply within_add; eassumption.
Qed.

Lemma close1_widen a b M f g :
  close1 a M f g -> a <= b -> close1 b M f g.
Proof.
  intros U B0 x y X Y.
  destruct (U x y X Y) as [F (dx & dy & ux & uy & D & G & L & N)].
  unfold within in *. split; [lra|]. exists dx,dy,ux,uy.
  split; [assumption|]. split; [assumption|]. split; lra.
Qed.

Definition near (r M:R) (F G:Map2) :=
  close1 r M (fun x y => fst (F x y)) (fun x y => fst (G x y)) /\
  close1 r M (fun x y => snd (F x y)) (fun x y => snd (G x y)).

Lemma near_halves r M F G J :
  near (r/2) M F G -> near (r/2) M G J -> near r M F J.
Proof.
  intros [A B] [C D]. replace r with (r/2+r/2) by field.
  split; eapply close1_add; eassumption.
Qed.

Lemma near_self r M F : PolyMap F -> 0 <= r -> 0 <= M -> near r M F F.
Proof.
  intros [U W] R0 M0.
  destruct (uniform_poly_C1 _ M U M0) as (C & HC & P).
  destruct (uniform_poly_C1 _ M W M0) as (D & HD & Q).
  assert (Z : Rabs 0 <= 1) by (rewrite Rabs_R0; lra).
  split; [eapply close1_widen; [exact (P 0 Z)|]
         |eapply close1_widen; [exact (Q 0 Z)|]]; rewrite Rabs_R0; lra.
Qed.


Definition PolyFamily (T:R -> Map2) :=
  Poly (fun e x y => fst (T e x y)) /\ Poly (fun e x y => snd (T e x y)).

Lemma poly_near T r M : PolyFamily T -> 0 < r -> 0 <= M ->
  exists e, 0 < e /\ near r M (T e) (T 0).
Proof.
  intros [U W] R0 M0.
  destruct (uniform_poly_C1 _ M U M0) as (C & HC & P).
  destruct (uniform_poly_C1 _ M W M0) as (D & HD & Q).
  set (d := 1+C+D).
  assert (Hd : 0 < d) by (unfold d; lra).
  set (e := Rmin 1 (r/d)).
  assert (E : 0 < e) by (apply Rmin_pos; [lra|apply Rdiv_lt_0_compat;assumption]).
  assert (E1 : Rabs e <= 1) by (rewrite Rabs_right by lra; apply Rmin_l).
  assert (E2 : Rabs e * d <= r).
  { rewrite Rabs_right by lra.
    apply Rle_trans with ((r/d)*d).
    - apply Rmult_le_compat_r; [lra|apply Rmin_r].
    - right. field; lra. }
  exists e. split; [assumption|]. split.
  - eapply close1_widen; [exact (P e E1)|].
    eapply Rle_trans; [|exact E2]. apply Rmult_le_compat_l; [apply Rabs_pos|].
    unfold d; lra.
  - eapply close1_widen; [exact (Q e E1)|].
    eapply Rle_trans; [|exact E2]. apply Rmult_le_compat_l; [apply Rabs_pos|].
    unfold d; lra.
Qed.

Definition context (L F K:Map2) := after L (after F K).

Lemma poly_context L K f g :
  PolyMap L -> PolyMap K -> Poly f -> Poly g ->
  PolyFamily (fun e => context L (bundle (f e) (g e)) K).
Proof.
  intros [A B] [X Y] P Q.
  pose proof (poly_subst _ P _ _ _ pe X Y) as J.
  pose proof (poly_subst _ Q _ _ _ pe X Y) as H0.
  split; [exact (poly_subst _ A _ _ _ pe J H0)
         |exact (poly_subst _ B _ _ _ pe J H0)].
Qed.

(** Insert the map into arbitrary fixed polynomial maps on its left and
    right. This stronger inductive invariant controls derivatives when
    replacing one factor of a composition at a time. *)
Theorem finite_in_context F : Available F ->
  forall L K r M, PolyMap L -> PolyMap K -> 0 < r -> 0 <= M ->
    exists W, Word W /\ near r M (context L W K) (context L F K).
Proof.
  intro A. induction A as
    [k Hk | u v | F G AF IHf AG IHg | F G AF IH E | f g P Q family IH _];
    intros L K r M Lp Kp R0 M0.
  - exists (kick k). split; [apply wk; exact Hk|].
    apply near_self; [|lra|lra].
    apply polymap_after; [exact Lp|]. apply polymap_after;
      [apply word_poly, wk; exact Hk|exact Kp].
  - exists (shift u v). split; [apply ws|].
    apply near_self; [|lra|lra].
    apply polymap_after; [exact Lp|]. apply polymap_after;
      [apply word_poly, ws|exact Kp].
  - assert (D : 0 < r/2) by lra.
    destruct (IHg (after L F) K (r/2) M
      (polymap_after _ _ Lp (available_poly _ AF)) Kp D M0)
       as (Y & Yw & Yc).
    destruct (IHf L (after Y K) (r/2) M Lp
      (polymap_after _ _ (word_poly _ Yw) Kp) D M0)
       as (X & Xw & Xc).
    exists (after X Y). split; [apply wc; assumption|].
    eapply near_halves; [exact Xc|exact Yc].
  - rewrite <- (map_eq F G E). apply IH; assumption.
  - assert (D : 0 < r/2) by lra.
    destruct (poly_near _ _ _ (poly_context L K f g Lp Kp P Q) D M0)
      as (e & E & B).
    destruct (IH e E L K (r/2) M Lp Kp D M0) as (W & HW & C).
    exists W. split; [assumption|]. eapply near_halves; [exact C|exact B].
Qed.

Definition ident : Map2 := fun x y => (x,y).

Theorem finite_word F : Available F -> forall r M, 0 < r -> 0 <= M ->
    exists W, Word W /\ near r M W F.
Proof.
  intros A r M R0 M0. assert (I : PolyMap ident) by (split; [exact px|exact py]).
  exact (finite_in_context F A ident ident r M I I R0 M0).
Qed.

Theorem finite_polynomial_shears c r M : 0 < r -> 0 <= M ->
    (exists W, Word W /\ near r M W (vertical (polynomial c 0))) /\
    (exists W, Word W /\ near r M W (horizontal (polynomial c 0))).
Proof.
  intros R0 M0. destruct (polynomial_shears c) as [A B].
  split; apply finite_word; assumption.
Qed.

(** From ideal shears to split polynomial Hamiltonian flows (lines 410--412).
    Each term is c*(x+b*y)^(S j). We verify the gradient and flow before
    applying the finite approximation theorem to any list of these flows. *)
Definition ham (c h:R) (j:nat) (x y:R) := c*(x+h*y)^(S j).
Definition slope (c h:R) (j:nat) (x y:R) := c*INR (S j)*(x+h*y)^j.

Lemma affine_power (c m u x:R) (j:nat) :
  derivable_pt_lim (fun z => c*(m*z+u)^(S j)) x
                   (c*INR (S j)*(m*x+u)^j*m).
Proof.
  pose proof (derivable_pt_lim_scal id m x _ (derivable_pt_lim_id x)) as Hm.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ Hm (derivable_pt_lim_const u x)) as Hu.
  pose proof (derivable_pt_lim_comp _ _ _ _ _ Hu
    (derivable_pt_lim_pow _ (S j))) as Hp.
  pose proof (derivable_pt_lim_scal _ c _ _ Hp) as D.
  unfold plus_fct, mult_real_fct, fct_cte, id in D.
  match type of D with
  | derivable_pt_lim _ _ ?v => replace (c*INR (S j)*(m*x+u)^j*m) with v
                                by (cbn [Nat.pred]; ring)
  end. exact D.
Qed.

Theorem ham_partials c h j x y :
    partials (ham c h j) x y (slope c h j x y) (h*slope c h j x y).
Proof.
  unfold ham, slope. split.
  - pose proof (affine_power c 1 (h*y) x j) as D.
    rewrite Rmult_1_l, Rmult_1_r in D.
    eapply derivable_pt_lim_ext; [|exact D]. intro z; cbn beta; try rewrite Rmult_1_l. reflexivity.
  - pose proof (affine_power c h x y j) as D.
    rewrite (Rplus_comm (h*y) x), Rmult_comm in D.
    eapply derivable_pt_lim_ext; [|exact D]. intro z; cbn beta; try rewrite (Rplus_comm (h*z) x).
    reflexivity.
Qed.

Definition flow (c h:R) (j:nat) (t:R) : Map2 :=
  fun x y => (x + t*(h*slope c h j x y), y + t*(-slope c h j x y)).

Lemma slope_constant c h j t x y :
    slope c h j (fst (flow c h j t x y)) (snd (flow c h j t x y)) =
    slope c h j x y.
Proof.
  unfold flow. cbn [fst snd]. unfold slope at 1 4.
  replace (x + t * (h * slope c h j x y) + h*(y+t*(-slope c h j x y)))
    with (x+h*y) by ring. reflexivity.
Qed.

Lemma affine_velocity x v t :
   derivable_pt_lim (fun u => x + u*v) t v.
Proof.
  pose proof (derivable_pt_lim_scal_right id t _ v (derivable_pt_lim_id t)) as D.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const x t) D) as W.
  rewrite Rplus_0_l, Rmult_1_l in W. exact W.
Qed.

Theorem flow_equation c h j t x y :
    let X := fun u => fst (flow c h j u x y) in
    let Y := fun u => snd (flow c h j u x y) in
    X 0 = x /\ Y 0 = y /\
    exists dx dy, partials (ham c h j) (X t) (Y t) dx dy /\
        derivable_pt_lim X t dy /\ derivable_pt_lim Y t (-dx).
Proof.
  intros X Y. split; [unfold X, flow; cbn [fst]; ring|].
  split; [unfold Y, flow; cbn [snd]; ring|].
  exists (slope c h j (X t) (Y t)), (h*slope c h j (X t) (Y t)).
  split; [apply ham_partials|]. unfold X, Y. rewrite slope_constant.
  split; apply affine_velocity.
Qed.

Lemma flow_available c h j t : Available (flow c h j t).
Proof.
  eapply agree; [exact (combine _ _ (v_to_h _ (can_monomial 1) (-h))
    (combine _ _ (can_monomial j (-t*c*INR (S j)))
      (v_to_h _ (can_monomial 1) h)))|].
  intros x y. unfold after, V, H, vertical, horizontal, flow, slope.
  cbn [fst snd]. rewrite !pow_1. f_equal; ring.
Qed.

Inductive SplitFlow : Map2 -> Prop :=
| one_term c h j t : SplitFlow (flow c h j t)
| split_step F G : SplitFlow F -> SplitFlow G -> SplitFlow (after F G).

Theorem finite_split_flow F : SplitFlow F ->
  forall r M, 0 < r -> 0 <= M -> exists W, Word W /\ near r M W F.
Proof.
  intro S0. apply finite_word. induction S0;
    [apply flow_available|apply combine; assumption].
Qed.
