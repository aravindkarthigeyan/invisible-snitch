(** In the scaled second invariant the transverse derivative costs
    L/R and L^3/R^2. A linear term in the unscaled transverse
    variable would cost L^2/R, which need not vanish for a kick. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export TurnMean.
Local Open Scope R_scope.
Section Turn.
Context {p:nat} (W:StraightTurn p).

Definition turnV r l x y :=
  ((l/r)*x)*zoom (tUyx W) r l x y + ((l^3/r^2)*y^2)*zoom (tUyy W) r l x y.
Definition turnZ r l x y := l*tE W (zoom (tU W) r l x y).
Definition zX r l x y := (l/r)*tdE W (zoom (tU W) r l x y)*zoom (tUx W) r l x y.
Definition zY r l x y := (l/r)*tdE W (zoom (tU W) r l x y)*turnV r l x y.

Definition xX r l x y :=
  /tm W* /l*(zoom (tAx W) r l x y*tD W (zoom (tU W) r l x y) +
    zoom (tA W) r l x y*tdD W (zoom (tU W) r l x y)*zoom (tUx W) r l x y).
Definition xY r l x y :=
  /tm W*(zoom (tAy W) r l x y*tD W (zoom (tU W) r l x y) +
    /l*zoom (tA W) r l x y*tdD W (zoom (tU W) r l x y)*turnV r l x y).
Definition yX r l x y :=
  /tn W*(zoom (tAx W) r l x y*tE W (zoom (tU W) r l x y) +
    zoom (tA W) r l x y*tdE W (zoom (tU W) r l x y)*zoom (tUx W) r l x y).
Definition yY r l x y :=
  /tn W*(zoom (tAy W) r l x y*turnZ r l x y +
    zoom (tA W) r l x y*tdE W (zoom (tU W) r l x y)*turnV r l x y).

Section Label.
Variables (r l:R) (x y:R->R) (t i j:R).
Hypotheses (pr:0<r) (pl:0<l)
  (hx:Rabs (lowX r l (x t) (y t))<=tbox W) (hy:Rabs (lowY r l (x t) (y t))<=tbox W)
  (dx:derivable_pt_lim x t i) (dy:derivable_pt_lim y t j).
Local Notation A := (fun u=>zoom (tA W) r l (x u) (y u)).
Local Notation U := (fun u=>zoom (tU W) r l (x u) (y u)).
Local Notation fx := (fun u=>lowX r l (x u) (y u)).
Local Notation fy := (fun u=>lowY r l (x u) (y u)).
Let ux:=zoom (tUx W) r l (x t) (y t).
Let v:=turnV r l (x t) (y t).
Let axx:=zoom (tAx W) r l (x t) (y t).
Let ayy:=zoom (tAy W) r l (x t) (y t).

Lemma zoom_A_der : derivable_pt_lim A t ((axx*i+ayy*l*j)/r).
Proof.
  pose proof (tA_der W fx fy t _ _ hx hy
    (derivable_pt_lim_scal _ (/l*(l/r)) _ _ dx) (derivable_pt_lim_scal _ (l/r) _ _ dy)) as da.
  replace ((axx*i+ayy*l*j)/r) with (axx*(/l*(l/r)*i)+ayy*(l/r*j)) by (field;lra).
  exact da.
Qed.

Lemma zoom_U_der : derivable_pt_lim U t ((ux*i+v*j)/r).
Proof.
  pose proof (tU_der W fx fy t _ _ hx hy
    (derivable_pt_lim_scal _ (/l*(l/r)) _ _ dx) (derivable_pt_lim_scal _ (l/r) _ _ dy)) as du.
  replace ((ux*i+v*j)/r) with
    (ux*(/l*(l/r)*i)+(fx t*zoom (tUyx W) r l (x t) (y t)+
       (fy t)^2*zoom (tUyy W) r l (x t) (y t))*(l/r*j)).
  - exact du.
  - unfold v,turnV. cbv beta. unfold lowX,lowY. field;lra.
Qed.
End Label.

Ltac convert_velocity H :=
  lazymatch type of H with
  | derivable_pt_lim ?f ?t ?vel =>
    lazymatch goal with
    | |- derivable_pt_lim _ _ ?rhs =>
      replace rhs with vel; [exact H|]
    end
  end.

Lemma z_jac : TurnJac (tbox W) turnZ zX zY.
Proof.
  intros r l x y t i j pr pl hx hy dx dy.
  pose proof (zoom_U_der r l x y t i j pr pl hx hy dx dy) as du.
  pose proof (derivable_pt_lim_comp _ (tE W) _ _ _ du (tE_der W _)) as de.
  pose proof (derivable_pt_lim_scal _ l _ _ de) as dz.
  convert_velocity dz. unfold zX,zY. cbv beta. field;lra.
Qed.

Lemma x_jac : TurnJac (tbox W) (turnX W) xX xY.
Proof.
  intros r l x y t i j pr pl hx hy dx dy.
  pose proof (zoom_U_der r l x y t i j pr pl hx hy dx dy) as du.
  pose proof (zoom_A_der r l x y t i j pr pl hx hy dx dy) as da.
  pose proof (derivable_pt_lim_comp _ (tD W) _ _ _ du (tD_der W _)) as dd.
  pose proof (derivable_pt_lim_mult _ _ _ _ _ da dd) as dp.
  pose proof (derivable_pt_lim_minus _ _ _ _ _ dp (derivable_pt_lim_const (th W) t)) as dc.
  pose proof (derivable_pt_lim_scal _ (r/(tm W*l)) _ _ dc) as dz.
  convert_velocity dz. unfold xX,xY,comp. cbv beta. pose proof (tm_pos W). field;lra.
Qed.

Lemma y_jac : TurnJac (tbox W) (turnY W) yX yY.
Proof.
  intros r l x y t i j pr pl hx hy dx dy.
  pose proof (zoom_U_der r l x y t i j pr pl hx hy dx dy) as du.
  pose proof (zoom_A_der r l x y t i j pr pl hx hy dx dy) as da.
  pose proof (derivable_pt_lim_comp _ (tE W) _ _ _ du (tE_der W _)) as de.
  pose proof (derivable_pt_lim_mult _ _ _ _ _ da de) as dp.
  pose proof (derivable_pt_lim_scal _ (r/tn W) _ _ dp) as dz.
  convert_velocity dz. unfold yX,yY,turnZ,comp. cbv beta. pose proof (tn_pos W). field;lra.
Qed.
End Turn.
