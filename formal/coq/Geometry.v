(** Geometric identities for the pursuit ODE, corresponding to the
    straight-run part of the smooth-curves manuscript.
    Only properties of trajectories while the target is alive are used.
    The pursuer need not be differentiable for the separation result. *)
From Coq Require Import Reals Psatz Field.
Open Scope R_scope.

Definition norm2 (x y : R) := x^2 + y^2.
Definition range (x y : R) := sqrt (norm2 x y).

Lemma range_sq x y : (range x y)^2 = norm2 x y.
Proof. apply pow2_sqrt. unfold norm2. nra. Qed.

Lemma norm2_D (x y : R -> R) (t dx dy : R)
      (X : derivable_pt_lim x t dx) (Y : derivable_pt_lim y t dy) :
  derivable_pt_lim (fun s => norm2 (x s) (y s)) t
                   (2 * (x t * dx + y t * dy)).
Proof.
  replace (2 * (x t * dx + y t * dy)) with
      (dx*x t+x t*dx + (dy*y t+y t*dy)) by ring.
  eapply (derivable_pt_lim_ext (fun s => x s*x s + y s*y s)).
  { intro s. unfold norm2. ring. } 
  exact (derivable_pt_lim_plus _ _ _ _ _
    (derivable_pt_lim_mult x x _ _ _ X X)
    (derivable_pt_lim_mult y y _ _ _ Y Y)).
Qed.

Lemma range_D (x y : R -> R) (t dx dy : R)
      (r : 0 < range (x t) (y t))
      (X : derivable_pt_lim x t dx) (Y : derivable_pt_lim y t dy) :
  derivable_pt_lim (fun s => range (x s) (y s)) t
                   ((x t * dx + y t * dy) / range (x t) (y t)).
Proof.
  assert (H : 0 < norm2 (x t) (y t)) by (rewrite <- range_sq; nra).
  replace ((x t * dx + y t * dy) / range (x t) (y t)) with
      (/ (2 * range (x t) (y t)) * (2 * (x t * dx + y t * dy)))
      by (field; lra).
  exact (derivable_pt_lim_comp _ _ _ _ _ (norm2_D _ _ _ _ _ X Y)
    (derivable_pt_lim_sqrt _ H)).
Qed.

(** Mean value theorem with no derivative assumption at contact. *)
Lemma interval_slope (f df : R -> R) (a b : R) (ab : a < b)
      (C : forall t, a <= t <= b -> continuity_pt f t)
      (D : forall t, a < t < b -> derivable_pt_lim f t (df t)) :
  exists t, a < t < b /\ f b - f a = df t * (b-a).
Proof.
  assert (P : forall t, a < t < b -> derivable_pt f t)
      by (intros t H; exists (df t); now apply D).
  destruct (MVT f id a b P (fun t _ => derivable_pt_id t) ab C
      (fun t _ => derivable_continuous_pt _ _ (derivable_pt_id t)))
    as [t [Ht E]].
  exists t. split; auto.
  rewrite (derive_pt_eq_0 f t _ _ (D t Ht)),
          (derive_pt_eq_0 id t _ _ (derivable_pt_lim_id t)) in E.
  unfold id in E. nra.
Qed.

(** A displacement written as a positive multiple of a unit vector. *)
Lemma normalize x y r (hr : 0 < r) (he : r^2 = norm2 x y) :
  x = r * (x/r) /\ y = r * (y/r) /\ norm2 (x/r) (y/r) = 1.
Proof.
  unfold norm2 in *. split; [field; lra|].
  split; [field; lra|]. replace (1:R) with (r^2/r^2) by (field; lra). rewrite he at 1. field; lra.
Qed.

Lemma dot_bound x y u v (A : norm2 x y = 1) (B : norm2 u v <= 1) :
  0 <= 1 - (x*u + y*v).
Proof.
  unfold norm2 in *. pose proof (Rle_0_sqr (x-u)). pose proof (Rle_0_sqr (y-v)). unfold Rsqr in *. nra.
Qed.

Definition targetAt (V : R) (hx hy x y : R -> R) (t : R) : Prop :=
  let r := range (x t - hx t) (y t - hy t) in
  0 < r /\ derivable_pt_lim x t (V*((x t - hx t)/r)) /\
           derivable_pt_lim y t (V*((y t - hy t)/r)).

Definition distSq (x y u v : R -> R) (t : R) :=
  norm2 (x t - u t) (y t - v t).

Definition sepRate (V : R) (hx hy x y u v : R -> R) (t : R) :=
  let r := range (x t - hx t) (y t - hy t) in
  let s := range (u t - hx t) (v t - hy t) in
  2*V*(r+s)*(1 - ((x t-hx t)/r*((u t-hx t)/s)
                 + (y t-hy t)/r*((v t-hy t)/s))).

Theorem separation_D V hx hy x y u v t (hV : 0 <= V)
      (A : targetAt V hx hy x y t) (B : targetAt V hx hy u v t) :
  derivable_pt_lim (distSq x y u v) t (sepRate V hx hy x y u v t)
  /\ 0 <= sepRate V hx hy x y u v t.
Proof.
  unfold targetAt in A, B. unfold sepRate. cbv zeta in *.
  set (r := range (x t-hx t) (y t-hy t)) in *.
  set (s := range (u t-hx t) (v t-hy t)) in *.
  destruct A as [hr [dx dy]]. destruct B as [hs [du dv]].
  destruct (normalize _ _ _ hr (range_sq _ _)) as [Ex [Ey Nx]].
  destruct (normalize _ _ _ hs (range_sq _ _)) as [Eu [Ev Nu]].
  set (a := (x t-hx t)/r) in *. set (b := (y t-hy t)/r) in *.
  set (c := (u t-hx t)/s) in *. set (d := (v t-hy t)/s) in *.
  split.
  - replace (2*V*(r+s)*(1-(a*c+b*d))) with
        (2*((x t-u t)*(V*a-V*c)+(y t-v t)*(V*b-V*d))).
    + exact (norm2_D _ _ _ _ _ (derivable_pt_lim_minus _ _ _ _ _ dx du)
                               (derivable_pt_lim_minus _ _ _ _ _ dy dv)).
    + replace (x t-u t) with (r*a-s*c) by lra.
      replace (y t-v t) with (r*b-s*d) by lra.
      unfold norm2 in Nx, Nu.
      replace (2*((r*a-s*c)*(V*a-V*c)+(r*b-s*d)*(V*b-V*d))) with
        (2*V*(r*(a^2+b^2)+s*(c^2+d^2)-(r+s)*(a*c+b*d))) by ring.
      rewrite Nx, Nu. ring.
  - apply Rmult_le_pos. nra. apply dot_bound; lra.
Qed.

Theorem separation V hx hy x y u v a b (hV : 0 <= V) (ab : a <= b)
    (A : forall t, a < t < b -> targetAt V hx hy x y t)
    (B : forall t, a < t < b -> targetAt V hx hy u v t)
    (C : forall t, a <= t <= b -> continuity_pt (distSq x y u v) t) :
  distSq x y u v a <= distSq x y u v b.
Proof.
  destruct ab as [ab| ->]; [|lra].
  pose proof (fun t H => separation_D _ _ _ _ _ _ _ _ hV (A t H) (B t H)) as S.
  destruct (interval_slope _ _ _ _ ab C (fun t H => proj1 (S t H)))
    as [t [Ht E]].
  pose proof (proj2 (S t Ht)). nra.
Qed.

(** Straight runs. rho, b_coord, p_coord and g_coord are rho, b, P, G.
    Rpower is only used at strictly positive P in these results. *)
Definition rho (z y : R -> R) (t : R) := range (z t) (y t).
Definition b_coord V (z y : R -> R) t := z t + V * rho z y t.
Definition p_coord (z y : R -> R) t := rho z y t - z t.
Definition g_coord V (z y : R -> R) t :=
  y t / Rpower (p_coord z y t) (V/(1+V)).

Definition straightAt V (z y : R -> R) t :=
  0 < rho z y t /\
  derivable_pt_lim z t (V*z t/rho z y t - 1) /\
  derivable_pt_lim y t (V*y t/rho z y t).

Theorem straight_D V z y t (h : straightAt V z y t) :
  derivable_pt_lim (rho z y) t (V-z t/rho z y t) /\
  derivable_pt_lim (b_coord V z y) t (-(1-V^2)) /\
  derivable_pt_lim (p_coord z y) t ((1+V)*p_coord z y t/rho z y t).
Proof.
  destruct h as [r [dz dy]].
  assert (dr : derivable_pt_lim (rho z y) t (V-z t/rho z y t)).
  { pose proof (range_D _ _ _ _ _ r dz dy) as H.
    fold (rho z y t) in H.
    replace (V-z t/rho z y t) with
        ((z t * (V*z t/rho z y t - 1) + y t*(V*y t/rho z y t))/rho z y t).
    - exact H.
    - replace (z t * (V*z t/rho z y t - 1) + y t*(V*y t/rho z y t)) with
        (V*norm2 (z t) (y t)/rho z y t - z t) by (unfold norm2; field; lra).
      rewrite <- range_sq. fold (rho z y t). field; lra. }
  split; [exact dr|]. split.
  - replace (-(1-V^2)) with (V*z t/rho z y t - 1 + V*(V-z t/rho z y t))
        by (field; lra).
    exact (derivable_pt_lim_plus _ _ _ _ _ dz (derivable_pt_lim_scal _ V _ _ dr)).
  - replace ((1+V)*p_coord z y t/rho z y t) with
        ((V-z t/rho z y t) - (V*z t/rho z y t-1))
        by (unfold p_coord; field; lra).
    exact (derivable_pt_lim_minus _ _ _ _ _ dr dz).
Qed.

Theorem straight_G_D V z y t (v : 0 < V) (h : straightAt V z y t)
      (p : 0 < p_coord z y t) : derivable_pt_lim (g_coord V z y) t 0.
Proof.
  destruct (straight_D _ _ _ _ h) as [_ [_ dP]].
  destruct h as [r [_ dy]].
  set (n := V/(1+V)).
  pose proof (derivable_pt_lim_comp _ _ _ _ _ dP
    (derivable_pt_lim_power _ n p)) as D.
  replace (n * Rpower (p_coord z y t) (n-1) *
     ((1+V)*p_coord z y t/rho z y t)) with
     (V * Rpower (p_coord z y t) n / rho z y t) in D.
  2: { unfold Rminus at 1. rewrite Rpower_plus, Rpower_Ropp, Rpower_1 by exact p.
       unfold n. field; repeat split; lra. }
  assert (N : Rpower (p_coord z y t) n <> 0) by apply exp_neq_0.
  pose proof (derivable_pt_lim_div _ _ _ _ _ dy D N) as E.
  unfold comp in E.
  replace (V*y t/rho z y t*Rpower (p_coord z y t) n -
           V*Rpower (p_coord z y t) n/rho z y t*y t) with 0 in E by (field; lra).
  rewrite Rdiv_0_l in E. exact E.
Qed.

Theorem straight_invariants V z y a b (v : 0 < V) (ab : a < b)
    (H : forall t, a < t < b -> straightAt V z y t)
    (Hp : forall t, a < t < b -> 0 < p_coord z y t)
    (Cb : forall t, a <= t <= b -> continuity_pt (b_coord V z y) t)
    (Cg : forall t, a <= t <= b -> continuity_pt (g_coord V z y) t) :
   b_coord V z y b = b_coord V z y a - (1-V^2)*(b-a) /\
   g_coord V z y b = g_coord V z y a.
Proof.
  destruct (interval_slope _ (fun _ => -(1-V^2)) _ _ ab Cb
      (fun t ht => proj1 (proj2 (straight_D _ _ _ _ (H t ht))))) as [s [_ L]].
  destruct (interval_slope _ (fun _ => 0) _ _ ab Cg
      (fun t ht => straight_G_D _ _ _ _ v (H t ht) (Hp t ht))) as [t [_ G]].
  split; nra.
Qed.

(** Equation (1), including the genuine non-integer powers.
    The parameter n = (1+V)/(1-V) equals 2p-1 when V=1-1/p. *)
Theorem straight_inverse V z y t n
    (v : 0 < V < 1) (hn : n = (1+V)/(1-V)) (h : 0 < p_coord z y t) :
  let P := p_coord z y t in let G := g_coord V z y t in
  let b := b_coord V z y t in let c := 1-V in
  2*b = (1+V)*G^2*Rpower P (-1/n) - c*P /\
  y t = G*Rpower P (V/(1+V)) /\
  z t = b/c - (V/c)*G^2*Rpower P (-1/n).
Proof.
  cbv zeta.
  set (P := p_coord z y t) in *.
  set (m := V/(1+V)).
  assert (N : Rpower P m <> 0) by apply exp_neq_0.
  assert (A : -1/n = m+m+ Ropp 1).
  { unfold m. subst n. field; repeat split; lra. }
  assert (B : g_coord V z y t^2 * Rpower P (-1/n) = rho z y t + z t).
  { rewrite A, !Rpower_plus, Rpower_Ropp, Rpower_1 by exact h.
    replace (g_coord V z y t^2 * (Rpower P m * Rpower P m * / P))
       with ((y t)^2/P).
    - apply Rmult_eq_reg_r with P; [|lra]. replace (y t^2/P*P) with (y t^2) by (field; lra).
      unfold P, p_coord, rho. pose proof (range_sq (z t) (y t)).
      unfold norm2 in *. nra.
    - unfold g_coord. fold P m. field; split; lra. }
  split; [|split].
  - rewrite Rmult_assoc, B. unfold b_coord, P, p_coord. ring.
  - unfold g_coord. fold P m. field; lra.
  - rewrite (Rmult_assoc (V/(1-V))), B. unfold b_coord. field; lra.
Qed.

(** Distinct positive values of P cannot yield the same first coordinate
    at fixed G. This also works for G=0 on its actual domain. *)
Theorem inverse_strict V G n P Q (v : 0 < V < 1) (hn : 0 < n)
    (h : 0 < P < Q) :
  (1+V)*G^2*Rpower Q (-1/n) - (1-V)*Q <
  (1+V)*G^2*Rpower P (-1/n) - (1-V)*P.
Proof.
  assert (H : Rpower Q (-1/n) < Rpower P (-1/n)).
  { unfold Rpower. apply exp_increasing.
    pose proof (ln_increasing _ _ (proj1 h) (proj2 h)).
    assert (N : -1/n < 0).
    { replace (-1/n) with (- / n) by (field; lra). pose proof (Rinv_0_lt_compat n hn). lra. }
    nra. }
  assert (A : 0 <= (1+V)*G^2) by (apply Rmult_le_pos; nra).
  pose proof (Rmult_le_compat_l _ _ _ A (Rlt_le _ _ H)). nra.
Qed.
