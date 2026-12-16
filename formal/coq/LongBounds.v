(** Uniform C^1 estimates at the end of the long straight run.
    Write n=2p-1, c=1-v, R=(1+v)T, H=R^(1/n), L=(2R)^((p-1)/n).
    For offset data of size M including their first derivatives,
    C=6M^2/c suffices for the bounds on P-2R. The longitudinal error
    is at most C/H and the transverse error at most 2CM/H^p, both
    including one parameter derivative. No derivative of order two
    is needed here, and the estimates include G=0. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export LongRun.
Local Open Scope R_scope.

Definition launchK (p:nat) v R0 b g :=
  backRoot (2*p-1) v (1-v) (b-(1-v)*R0) g.
Definition launchP p v R0 b g := (launchK p v R0 b g)^(2*p-1).
Definition launchX p v R0 b g :=
  - fst (backPoint p g (launchK p v R0 b g)) - R0.
Definition launchY p v R0 b g :=
  - snd (backPoint p g (launchK p v R0 b g)).
Definition launchH p R0 := Rpower R0 (1/INR (2*p-1)).
Definition launchL p R0 := Rpower (2*R0) (INR (p-1)/INR (2*p-1)).
Definition launchC v M := 6*M^2/(1-v).

Theorem launch_coordinates p T (z:Point) :
   let v:=normalized p in let R0:=(1+v)*T in
   let b:=fst (long_data p z) in let g:=snd (long_data p z) in
   longEnd p T z=(-(R0+launchX p v R0 b g),-launchY p v R0 b g).
Proof.
  cbv zeta. unfold longEnd,from_data,launchX,launchY,launchK.
  replace ((1-(normalized p)^2)*T) with
    ((1-normalized p)*((1+normalized p)*T)) by ring.
  destruct (backPoint _ _ _) as [x y]. cbn [fst snd]. f_equal;ring.
Qed.

Lemma launch_root_deriv n v c b g t
    (hn:(1<=n)%nat) (hv:0<v) (hc:0<c) (neg:b t<0)
    (db:derivable_pt b t) (dg:derivable_pt g t) :
  derivable_pt (fun u=>backRoot n v c (b u) (g u)) t.
Proof.
  assert (ds:derivable_pt (fun u=>brScale n c (b u)) t).
  { unfold brScale. apply (derivable_pt_comp (fun u=> -2*b u/c) (fun x=>Rpower x (1/INR n))).
    - apply derivable_pt_div;[apply derivable_pt_mult; [apply derivable_pt_const|exact db]
        |apply derivable_pt_const|lra].
    - eexists. apply derivable_pt_lim_power,Rdiv_lt_0_compat;lra. }
  assert (da:derivable_pt (fun u=>brArg n v c (b u) (g u)) t).
  { unfold brArg. apply derivable_pt_div.
    - apply derivable_pt_mult;[apply derivable_pt_const|].
      apply (derivable_pt_comp g (fun x=>x^2));[exact dg|apply derivable_pt_pow].
    - apply derivable_pt_mult;[apply derivable_pt_const|].
      apply (derivable_pt_comp (fun u=>brScale n c (b u)) (fun x=>x^(n+1)));
        [exact ds|apply derivable_pt_pow].
    - apply Rgt_not_eq,Rmult_lt_0_compat;[exact hc|apply pow_lt,brScale_pos]. }
  unfold backRoot. apply derivable_pt_mult; [exact ds|].
  apply (derivable_pt_comp (fun u=>brArg n v c (b u) (g u)) (brInv n));[exact da|].
  eexists. exact (brInv_D n hn _ (brArg_nonneg _ _ _ _ _ hv hc)).
Qed.

Lemma launch_relation n v c R0 b g K (hn:(1<=n)%nat)
    (hv:0<v) (hc:0<c) (neg:b-c*R0<0)
    (eq:K=backRoot n v c (b-c*R0) g) :
   c*(K^n-2*R0)+2*b=(1+v)*(g^2/K).
Proof.
  pose proof (backRoot_eq n v c (b-c*R0) g hn hv hc neg) as E.
  pose proof (backRoot_pos n v c (b-c*R0) g hn hv hc neg) as pos.
  rewrite <-eq,pow_add,pow_1 in E. rewrite <-eq in pos.
  field_simplify_eq;nra.
Qed.

Lemma launch_incr n x y (hn:(1<=n)%nat) (px:0<x) (py:0<y) (le:x^n<=y^n) :
    x<=y.
Proof.
  apply Rnot_lt_le. intro bad.
  destruct n as [|n]; [lia|]. cbn [pow] in le.
  pose proof (pow_incr y x n ltac:(lra)).
  pose proof (pow_lt y n py). nra.
Qed.

Lemma launch_size v M R0 (hv:0<v<1) (hm:1<=M) (hr:launchC v M<=R0) :
    0<1-v /\ 1<=launchC v M /\ (1-v)*launchC v M=6*M^2 /\ 2*M<=(1-v)*R0.
Proof.
  assert (id:(1-v)*launchC v M=6*M^2) by (unfold launchC;field;lra).
  split; [lra|]. split; [apply Rmult_le_reg_l with (1-v);nra|].
  split;[exact id|nra].
Qed.

Lemma launch_data n v R0 M b g K (hn:(1<=n)%nat)
    (hv:0<v<1) (hm:1<=M) (hr:launchC v M<=R0)
    (hb:Rabs b<=M) (hg:Rabs g<=M)
    (eq:K=backRoot n v (1-v) (b-(1-v)*R0) g) :
    R0<=K^n /\ 1<=K /\ Rabs (K^n-2*R0)<=launchC v M /\
    0<=g^2/K /\ K*(g^2/K)<=M^2.
Proof.
  destruct (launch_size v M R0 hv hm hr) as (pc & c1 & id & two).
  pose proof (Rle_abs b). pose proof (Rle_abs (-b)) as mb. rewrite Rabs_Ropp in mb.
  pose proof (Rle_abs g). pose proof (Rle_abs (-g)) as mg. rewrite Rabs_Ropp in mg.
  assert (neg:b-(1-v)*R0<0) by lra.
  assert (pk:0<K) by (rewrite eq;exact (backRoot_pos _ _ _ _ _ hn (proj1 hv) pc neg)).
  pose proof (launch_relation _ _ _ _ _ _ _ hn (proj1 hv) pc neg eq) as form.
  assert (low:0<=g^2/K).
  { unfold Rdiv. apply Rmult_le_pos; [nra|left;apply Rinv_0_lt_compat;exact pk]. }
  assert (p:R0<=K^n).
  { apply Rmult_le_reg_l with (1-v);[exact pc|].
    assert (u:0<=1+v) by lra. pose proof (Rmult_le_pos _ _ u low). nra. }
  assert (k1:1<=K).
  { apply (launch_incr n);[assumption|lra|assumption|rewrite pow1;lra]. }
  assert (cancel:K*(g^2/K)=g^2) by (field;lra).
  assert (sq:g^2<=M^2) by nra.
  assert (hi:g^2/K<=M^2) by nra.
  split; [exact p|]. split; [exact k1|]. split.
  - apply Rabs_le. split;apply Rmult_le_reg_l with (1-v);nra.
  - split;[exact low|lra].
Qed.

Lemma launch_height n R0 K (hn:(1<=n)%nat) (hr:1<=R0)
    (hk:1<=K) (lk:R0<=K^n) :
    1<=Rpower R0 (1/INR n)<=K.
Proof.
  pose proof (br_power n hn R0 ltac:(lra)) as id.
  assert (pos:0<Rpower R0 (1/INR n)) by (unfold Rpower;apply exp_pos).
  split;apply (launch_incr n);try assumption;try lra.
  - rewrite pow1. lra.
Qed.

Lemma launch_split p K (hp:(2<=p)%nat) : K^(2*p-1) = K * K^(p-1) * K^(p-1).
Proof.
  replace (2*p-1)%nat with (1+(p-1)+(p-1))%nat by lia.
  rewrite !pow_add,pow_1. ring.
Qed.

Lemma launch_D_relation n v c R0 (b g K:R->R) t db dg dk dp
    (hn:(1<=n)%nat) (hv:0<v) (hc:0<c) (neg:b t-c*R0<0)
    (eq:forall u,K u=backRoot n v c (b u-c*R0) (g u))
    (vb:derivable_pt_lim b t db) (vg:derivable_pt_lim g t dg)
    (vk:derivable_pt_lim K t dk) (vp:derivable_pt_lim (fun u=>K u^n) t dp) :
    exists de,derivable_pt_lim (fun u=>g u^2/K u) t de /\
       c*dp+2*db=(1+v)*de /\ K t*de+dk*(g t^2/K t)=2*g t*dg.
Proof.
  assert (pos:0<K t) by (rewrite eq; now apply backRoot_pos).
  assert (d2:derivable_pt_lim (fun u=>g u^2) t (2*g t*dg)).
  { replace (2*g t*dg) with (dg*g t+g t*dg) by ring.
    eapply (derivable_pt_lim_ext (fun u=>g u*g u)); [intro u;ring|].
    exact (derivable_pt_lim_mult _ _ _ _ _ vg vg). }
  set (de:=(2*g t*dg*K t-dk*g t^2)/(K t)^2).
  assert (ve:derivable_pt_lim (fun u=>g u^2/K u) t de).
  { unfold de. replace ((K t)^2) with (Rsqr (K t)) by (unfold Rsqr;ring).
    exact (derivable_pt_lim_div _ _ _ _ _ d2 vk ltac:(lra)). }
  exists de. split;[exact ve|]. split; [|unfold de;field;lra].
  destruct (crossing_cont _ t (c*R0-b t) (cont_d _ _ _ vb) ltac:(lra))
    as (d & pd & near).
  pose proof (derivable_pt_lim_minus _ _ _ _ _ vp (derivable_pt_lim_const (2*R0) t)) as dsub.
  pose proof (derivable_pt_lim_plus _ _ _ _ _
    (derivable_pt_lim_scal _ c _ _ dsub)
    (derivable_pt_lim_scal _ 2 _ _ vb)) as lhs.
  rewrite Rminus_0_r in lhs.
  apply (uniqueness_limite _ t _ _ lhs).
  apply (derivable_pt_lim_locally_ext (fun u=>(1+v)*(g u^2/K u)) _ _ (t-d) (t+d));
     [lra| |exact (derivable_pt_lim_scal _ (1+v) _ _ ve)].
  intros u hu. symmetry.
  specialize (near u ltac:(apply Rabs_def1;lra)). apply Rabs_def2 in near.
  exact (launch_relation n v c R0 (b u) (g u) _ hn hv hc ltac:(lra) (eq u)).
Qed.

Lemma launch_D_power p (hp:(2<=p)%nat) K t dk
    (pos:0<K t) (vk:derivable_pt_lim K t dk) :
    let U:=fun u=>K u^(p-1) in
    exists du dp,derivable_pt_lim U t du /\
      derivable_pt_lim (fun u=>K u^(2*p-1)) t dp /\
      dp=dk*(U t)^2+2*K t*U t*du /\ 0<=dk*du.
Proof.
  intro U. set (a:=INR (p-1)*K t^(Nat.pred (p-1))).
  assert (vu:derivable_pt_lim U t (a*dk))
    by exact (derivable_pt_lim_comp _ _ _ _ _ vk (derivable_pt_lim_pow (K t) (p-1))).
  pose proof (derivable_pt_lim_mult _ _ _ _ _ (derivable_pt_lim_mult _ _ _ _ _ vk vu) vu) as vp.
  exists (a*dk),((dk*U t+K t*(a*dk))*U t+K t*U t*(a*dk)).
  split; [exact vu|]. split.
  - eapply (derivable_pt_lim_ext (fun u=>K u*U u*U u)); [|exact vp].
    intro u. symmetry. exact (launch_split p (K u) hp).
  - split; [ring|]. assert (pa:0<a).
    { unfold a. apply Rmult_lt_0_compat;[apply lt_0_INR;lia|apply pow_lt;exact pos]. }
    replace (dk*(a*dk)) with (a*(dk^2)) by ring. apply Rmult_le_pos; nra.
Qed.

Lemma launch_abs_sum x y (sign:0<=x*y) :
    Rabs (x+y)=Rabs x+Rabs y.
Proof.
  destruct (Rle_dec 0 x), (Rle_dec 0 y).
  - rewrite !Rabs_pos_eq by lra. reflexivity.
  - assert (z:x=0) by nra. now rewrite z,Rabs_R0,!Rplus_0_l.
  - assert (z:y=0) by nra. now rewrite z,Rabs_R0,!Rplus_0_r.
  - rewrite !Rabs_left by lra. ring.
Qed.

Lemma launch_product M x y (hx:Rabs x<=M) (hy:Rabs y<=M) :
    Rabs (x*y)<=M^2.
Proof.
  rewrite Rabs_mult. replace (M^2) with (M*M) by ring.
  apply Rmult_le_compat;try apply Rabs_pos;assumption.
Qed.

Lemma launch_transport K U dk du dp
    (k1:1<=K) (pu:0<U)
    (pform:dp=dk*U^2+2*K*U*du) (sign:0<=dk*du) :
    Rabs dk*U^2+2*K*U*Rabs du=Rabs dp /\ 0<=dp*dk.
Proof.
  assert (pd:0<2*K*U) by (apply Rmult_lt_0_compat;lra).
  assert (s:0<=(dk*U^2)*(2*K*U*du)).
  { replace ((dk*U^2)*(2*K*U*du)) with ((dk*du)*(U^2*(2*K*U))) by ring.
    apply Rmult_le_pos;[exact sign|apply Rmult_le_pos;nra]. }
  split.
  - rewrite pform,(launch_abs_sum _ _ s),Rabs_mult,(Rabs_mult (2*K*U)).
    rewrite (Rabs_pos_eq (U^2)),(Rabs_pos_eq (2*K*U)) by nra. reflexivity.
  - rewrite pform. replace ((dk*U^2+2*K*U*du)*dk) with
      ((dk*U)^2+(2*K*U)*(dk*du)) by ring. nra.
Qed.

Lemma launch_dp v M K E g db dg dk de dp
    (hv:0<v<1) (hm:1<=M) (k1:1<=K) (pe:0<=E)
    (hg:Rabs g<=M) (hb:Rabs db<=M) (hd:Rabs dg<=M)
    (sign:0<=dp*dk) (eq:(1-v)*dp+2*db=(1+v)*de)
    (rel:K*de+dk*E=2*g*dg) :
    Rabs dp<=launchC v M.
Proof.
  assert (a:0<1-v) by lra. assert (b:0<1+v) by lra.
  assert (id:(1-v)*launchC v M=6*M^2) by (unfold launchC;field;lra).
  assert (v0:0<=(K*(1-v)*dp)*((1+v)*E*dk)).
  { replace ((K*(1-v)*dp)*((1+v)*E*dk)) with ((dp*dk)*(K*(1-v)*((1+v)*E))) by ring.
    apply Rmult_le_pos; [exact sign|apply Rmult_le_pos;apply Rmult_le_pos;lra]. }
  assert (e:K*(1-v)*dp+(1+v)*E*dk=2*(1+v)*(g*dg)+(-(2*K))*db).
  { pose proof (f_equal (Rmult K) eq) as q. pose proof (f_equal (Rmult (1+v)) rel) as w. lra. }
  pose proof (Rabs_triang (2*(1+v)*(g*dg)) ((-(2*K))*db)) as bound.
  rewrite <-e,(launch_abs_sum _ _ v0),Rabs_mult,
      (Rabs_mult (2*(1+v))), (Rabs_mult (-(2*K))),Rabs_Ropp in bound.
  rewrite (Rabs_pos_eq (K*(1-v))),(Rabs_pos_eq (2*(1+v))),
      (Rabs_pos_eq (2*K)) in bound by nra.
  pose proof (Rabs_pos ((1+v)*E*dk)).
  pose proof (launch_product _ _ _ hg hd) as gg.
  assert (std:2*(1+v)*Rabs (g*dg)<=4*M^2).
  { apply (Rle_trans _ (2*(1+v)*M^2)); [apply Rmult_le_compat_l;lra|].
    apply Rmult_le_compat_r;nra. }
  apply Rmult_le_reg_l with (K*(1-v));[nra|].
  rewrite (Rmult_assoc K _ (launchC v M)),id. assert (M^2<=K*M^2) by nra.
  assert (Rabs db<=M^2) by nra. nra.
Qed.

Lemma launch_de M K U E g dg dk de C
    (k1:1<=K) (pu:0<U) (pe:0<=E) (ke:K*E<=M^2)
    (hg:Rabs g<=M) (hd:Rabs dg<=M)
    (rel:K*de+dk*E=2*g*dg)
    (small:Rabs dk*U^2<=C) (big:C<=K*U*U) :
    K*Rabs de<=3*M^2.
Proof.
  assert (ld:Rabs dk<=K).
  { apply Rmult_le_reg_r with (U^2); nra. }
  pose proof (Rabs_triang (2*(g*dg)) (-(dk*E))) as bound.
  replace (2*(g*dg)+ -(dk*E)) with (K*de) in bound by lra.
  rewrite Rabs_mult, (Rabs_mult 2),Rabs_Ropp, (Rabs_mult dk),
          (Rabs_pos_eq K),(Rabs_pos_eq 2),(Rabs_pos_eq E) in bound by lra.
  pose proof (launch_product _ _ _ hg hd). nra.
Qed.

Lemma launch_div H x B (ph:0<H) (hx:H*Rabs x<=B) :
    Rabs x<=B/H.
Proof.
  apply Rmult_le_reg_l with H; [exact ph|].
  replace (H*(B/H)) with B by (field;lra). exact hx.
Qed.

Lemma launch_x_error v M H K D b E
    (hv:0<v<1) (hk:1<=H<=K)
    (rel:(1-v)*D+2*b=(1+v)*E) (bound:K*Rabs E<=3*M^2) :
    Rabs ((D-E)/2+b/(1-v))<=launchC v M/H.
Proof.
  assert (id:(1-v)*launchC v M=6*M^2) by (unfold launchC;field;lra).
  assert (fit:(1-v)*((D-E)/2+b/(1-v))=v*E) by (field_simplify_eq;lra).
  apply launch_div;[lra|]. apply Rmult_le_reg_l with (1-v);[lra|].
  rewrite id,<-Rmult_assoc,(Rmult_comm (1-v) H),Rmult_assoc.
  rewrite <-(Rabs_pos_eq (1-v) ltac:(lra)) at 1.
  rewrite <-Rabs_mult,fit,Rabs_mult,(Rabs_pos_eq v) by lra.
  pose proof (Rabs_pos E). rewrite <-Rmult_assoc.
  assert (H*v<=K) by nra. nra.
Qed.

Lemma launch_hpow p (hp:(2<=p)%nat) H K (h:1<=H<=K) :
    H^p<=K*K^(p-1).
Proof.
  assert (id:H^p=H*H^(p-1)).
  { rewrite <- (pow_1 H) at 2. rewrite <-pow_add. f_equal; lia. }
  rewrite id. apply Rmult_le_compat;[lra|left;apply pow_lt;lra|lra|apply pow_incr;lra].
Qed.

(* Estimate the transverse difference by factoring powers. This avoids
   any mean-value argument on an interval with varying endpoints. *)
Lemma launch_monotone_gap p (hp:(2<=p)%nat) H a b
    (h:1<=H<=b) (ab:b<=a) :
    H^p*Rabs (a^(p-1)-b^(p-1))<=Rabs (a^(2*p-1)-b^(2*p-1)).
Proof.
  pose proof (pow_incr b a (p-1) ltac:(lra)) as inc.
  pose proof (pow_incr b a (2*p-1) ltac:(lra)) as inc'.
  rewrite !Rabs_pos_eq by lra.
  rewrite (launch_split p a hp),(launch_split p b hp).
  apply (Rle_trans _ (a*a^(p-1)*(a^(p-1)-b^(p-1)))).
  - apply Rmult_le_compat_r;[lra|apply launch_hpow;[exact hp|lra]].
  - assert (pb:0<=b^(p-1)) by (left;apply pow_lt;lra).
    assert (ba:b*b^(p-1)<=a*a^(p-1)) by (apply Rmult_le_compat;lra).
    pose proof (Rmult_le_compat_r _ _ _ pb ba). lra.
Qed.

Lemma launch_gap p (hp:(2<=p)%nat) R0 K
    (pr:1<=R0) (hk:1<=launchH p R0<=K) :
    (launchH p R0)^p*Rabs (K^(p-1)-launchL p R0)<=Rabs (K^(2*p-1)-2*R0).
Proof.
  set (J:=Rpower (2*R0) (1/INR (2*p-1))).
  assert (pj:0<J) by (unfold J,Rpower;apply exp_pos).
  assert (id:J^(2*p-1)=2*R0) by (unfold J;apply br_power;[lia|lra]).
  assert (hj:launchH p R0<=J).
  { apply (launch_incr (2*p-1)); [lia|lra|exact pj|].
    unfold launchH. rewrite id,br_power;[lra|lia|lra]. }
  assert (lv:launchL p R0=J^(p-1)).
  { rewrite <-Rpower_pow by exact pj. unfold launchL,J. rewrite Rpower_mult.
    f_equal. unfold Rdiv. ring. }
  rewrite lv,<-id. destruct (Rle_dec J K).
  - apply launch_monotone_gap;[exact hp|lra|lra].
  - rewrite (Rabs_minus_sym _ (J^(p-1))),(Rabs_minus_sym _ (J^(2*p-1))).
    apply launch_monotone_gap;[exact hp|exact hk|lra].
Qed.

Lemma launch_y_error M W C L U du g dg
    (pw:0<W) (hg:Rabs g<=M) (hd:Rabs dg<=M)
    (diff:W*Rabs (U-L)<=C) (vel:W*Rabs du<=C) :
    Rabs (- (g*U)+L*g)<=2*C*M/W /\
    Rabs (- (dg*U+g*du)+L*dg)<=2*C*M/W.
Proof.
  assert (term:forall a b, Rabs a<=M -> W*Rabs b<=C -> W*Rabs (a*b)<=C*M).
  { intros a b ha hb. rewrite Rabs_mult,(Rmult_comm (Rabs a)),<-Rmult_assoc.
    apply Rmult_le_compat; [apply Rmult_le_pos;[lra|apply Rabs_pos]|apply Rabs_pos|exact hb|exact ha]. }
  pose proof (term _ _ hg diff) as first.
  split;apply launch_div;try exact pw.
  - replace (- (g*U)+L*g) with (- (g*(U-L))) by ring. rewrite Rabs_Ropp.
    pose proof (Rmult_le_pos _ _ (Rlt_le _ _ pw) (Rabs_pos (g*(U-L)))). lra.
  - replace (- (dg*U+g*du)+L*dg) with (- (dg*(U-L)+g*du)) by ring. rewrite Rabs_Ropp.
    apply (Rle_trans _ (W*(Rabs (dg*(U-L))+Rabs (g*du)))).
    + apply Rmult_le_compat_l;[lra|apply Rabs_triang].
    + pose proof (term _ _ hd diff). pose proof (term _ _ hg vel). lra.
Qed.

Lemma launch_coordinate_D p v R0 b g t dg dp de du
    (vg:derivable_pt_lim g t dg)
    (vp:derivable_pt_lim (fun u=>launchP p v R0 (b u) (g u)) t dp)
    (ve:derivable_pt_lim (fun u=>g u^2/launchK p v R0 (b u) (g u)) t de)
    (vu:derivable_pt_lim (fun u=>launchK p v R0 (b u) (g u)^(p-1)) t du) :
    derivable_pt_lim (fun u=>launchX p v R0 (b u) (g u)) t ((dp-de)/2) /\
    derivable_pt_lim (fun u=>launchY p v R0 (b u) (g u)) t
      (- (dg*launchK p v R0 (b t) (g t)^(p-1)+g t*du)).
Proof.
  split.
  - pose proof (derivable_pt_lim_div _ _ _ _ _ (derivable_pt_lim_minus _ _ _ _ _ ve vp)
      (derivable_pt_lim_const 2 t) ltac:(change (2<>0);lra)) as d.
    pose proof (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_opp _ _ _ d)
      (derivable_pt_lim_const R0 t)) as d'.
    unfold Rsqr in d'. rewrite Rminus_0_r, Rmult_0_l, Rminus_0_r in d'.
    replace ((dp-de)/2) with (- ((de-dp)*2/(2*2))) by field. exact d'.
  - exact (derivable_pt_lim_opp _ _ _ (derivable_pt_lim_mult _ _ _ _ _ vg vu)).
Qed.

(** Uniform C^1 estimates for the three coordinates, pointwise in the
    parameter. The same R0 and M work simultaneously on any family
    of parameter intervals on which the four data bounds hold. *)
Theorem launch_bounds p (hp:(2<=p)%nat) v (hv:0<v<1) R0 M
    (hm:1<=M) (hr:launchC v M<=R0) (b g:R->R) t db dg
    (vb:derivable_pt_lim b t db) (vg:derivable_pt_lim g t dg)
    (hb:Rabs (b t)<=M) (hg:Rabs (g t)<=M)
    (hdb:Rabs db<=M) (hdg:Rabs dg<=M) :
    let H:=launchH p R0 in let L:=launchL p R0 in let C:=launchC v M in
    let P:=fun u=>launchP p v R0 (b u) (g u) in
    let X:=fun u=>launchX p v R0 (b u) (g u) in
    let Y:=fun u=>launchY p v R0 (b u) (g u) in
    1<=H /\ R0<=P t /\ Rabs (P t-2*R0)<=C /\
    Rabs (X t+b t/(1-v))<=C/H /\ Rabs (Y t+L*g t)<=2*C*M/H^p /\
    exists dp dx dy, derivable_pt_lim P t dp /\
       derivable_pt_lim X t dx /\ derivable_pt_lim Y t dy /\
       Rabs dp<=C /\ Rabs (dx+db/(1-v))<=C/H /\
       Rabs (dy+L*dg)<=2*C*M/H^p.
Proof.
  intros H L C P X Y.
  set (K:=fun u=>launchK p v R0 (b u) (g u)).
  set (U:=K t^(p-1)). set (E:=g t^2/K t).
  assert (hn:(1<=2*p-1)%nat) by lia.
  destruct (launch_size _ _ _ hv hm hr) as (pc & c1 & _ & two).
  assert (neg:b t-(1-v)*R0<0) by (pose proof (Rle_abs (b t));lra).
  assert (pr:1<=R0) by lra.
  destruct (launch_data _ _ _ _ _ _ (K t) hn hv hm hr hb hg eq_refl)
    as (low & k1 & bound & pe & ke).
  pose proof (launch_height _ _ _ hn pr k1 low) as hk.
  change (1<=H<=K t) in hk.
  assert (pu:0<U) by (unfold U;apply pow_lt;lra).
  assert (db':derivable_pt (fun u=>b u-(1-v)*R0) t).
  { apply derivable_pt_minus;[exists db;exact vb|apply derivable_pt_const]. }
  destruct (launch_root_deriv _ _ _ (fun u=>b u-(1-v)*R0) g t hn (proj1 hv) pc neg db' (exist _ _ vg))
    as (dk & vk).
  change (derivable_pt_lim K t dk) in vk.
  destruct (launch_D_power p hp K t dk ltac:(lra) vk)
    as (du & dp & vu & vp & pform & sign).
  destruct (launch_D_relation _ _ _ _ b g K _ _ _ _ _ hn (proj1 hv) pc neg
    (fun _=>eq_refl) vb vg vk vp) as (de & ve & eq & rel).
  destruct (launch_transport (K t) U dk du dp k1 pu pform sign) as [transport nonneg].
  pose proof (launch_dp _ _ _ _ _ _ _ _ _ _ hv hm k1 pe hg hdb hdg nonneg eq rel) as dP.
  assert (tv:Rabs dk*U^2<=C /\ K t*U*Rabs du<=C).
  { change (Rabs dp<=C) in dP. clear -transport dP k1 pu.
    assert (0<=K t*U*Rabs du)
      by (apply Rmult_le_pos;[apply Rmult_le_pos;lra|apply Rabs_pos]).
    assert (0<=Rabs dk*U^2) by (apply Rmult_le_pos;[apply Rabs_pos|nra]).
    split; lra. }
  destruct tv as [small speed].
  assert (big:C<=K t*U*U).
  { unfold U. rewrite <-launch_split by exact hp. exact (Rle_trans _ _ _ hr low). }
  pose proof (launch_de _ _ _ _ _ _ _ _ _ k1 pu pe ke hg hdg rel small big) as dE.
  assert (vel:H^p*Rabs du<=C).
  { eapply Rle_trans;[|exact speed]. apply Rmult_le_compat_r;
      [apply Rabs_pos|apply launch_hpow;assumption]. }
  pose proof (Rle_trans _ _ _ (launch_gap p hp R0 _ pr hk) bound) as diff.
  destruct (launch_y_error M (H^p) C L U du (g t) dg ltac:(apply pow_lt;lra) hg hdg diff vel)
    as [y0 y1].
  pose proof (launch_relation _ _ _ _ _ _ (K t) hn (proj1 hv) pc neg eq_refl) as formula.
  assert (e0:K t*Rabs E<=3*M^2).
  { unfold E. rewrite Rabs_pos_eq by exact pe. nra. }
  pose proof (launch_x_error _ _ _ _ _ _ _ hv hk formula e0) as x0.
  pose proof (launch_x_error _ _ _ _ _ _ _ hv hk eq dE) as x1.
  destruct (launch_coordinate_D p v R0 b g t _ _ _ _ vg vp ve vu) as [vx vy].
  split; [exact (proj1 hk)|]. split; [exact low|]. split; [exact bound|]. split.
  - change (Rabs (- ((E-K t^(2*p-1))/2)-R0+b t/(1-v))<=C/H).
    replace (- ((E-K t^(2*p-1))/2)-R0) with ((K t^(2*p-1)-2*R0-E)/2) by field.
    exact x0.
  - split; [exact y0|].
    exists dp,((dp-de)/2),(- (dg*U+g t*du)).
    split; [exact vp|]. split; [exact vx|]. split; [exact vy|].
    split; [exact dP|]. split; [exact x1|exact y1].
Qed.

(** The transverse scale is unbounded, but sub-square-root. In particular
    its square divided by R vanishes, as needed for the rotating frame. *)
Lemma launch_scales p (hp:(2<=p)%nat) R0 (pr:1<=R0) :
    let H:=launchH p R0 in let L:=launchL p R0 in
    1<=H /\ H<=L /\ L^2/R0<=2/H.
Proof.
  intros H L. set (J:=Rpower (2*R0) (1/INR (2*p-1))).
  assert (pj:0<J) by (unfold J,Rpower;apply exp_pos).
  assert (id:J^(2*p-1)=2*R0) by (unfold J;apply br_power;[lia|lra]).
  assert (hj:1<=H<=J).
  { apply launch_height; [lia|exact pr| |lra].
    apply (launch_incr (2*p-1));[lia|lra|exact pj|rewrite pow1;lra]. }
  assert (lv:L=J^(p-1)).
  { rewrite <-Rpower_pow by exact pj. unfold L,launchL,J. rewrite Rpower_mult.
    f_equal. unfold Rdiv. ring. }
  split;[lra|]. split.
  - rewrite lv. replace (p-1)%nat with (1+(p-2))%nat by lia.
    rewrite pow_add,pow_1.
    pose proof (pow_incr 1 J (p-2) ltac:(lra)) as bound. rewrite pow1 in bound. nra.
  - rewrite (launch_split p J hp),<-lv in id.
    assert (q:L^2/R0=2/J) by (field_simplify_eq;lra).
    rewrite q. unfold Rdiv. apply Rmult_le_compat_l;[lra|apply Rinv_le_contravar;lra].
Qed.

Lemma launch_shrink x H eps (ph:0<H) (pe:0<eps) (lt:x/eps<H) : x/H<eps.
Proof.
  apply Rmult_lt_reg_r with H;[exact ph|].
  replace (x/H*H) with x by (field;lra).
  replace x with (x/eps*eps) by (field;lra).
  rewrite (Rmult_comm eps). apply Rmult_lt_compat_r;assumption.
Qed.

Theorem launch_decay p (hp:(2<=p)%nat) v (hv:0<v<1) M (hm:1<=M)
    eps (pe:0<eps) :
    exists Rmin, launchC v M<=Rmin /\ forall R0, Rmin<=R0 ->
      let H:=launchH p R0 in let L:=launchL p R0 in let C:=launchC v M in
      C/H<eps /\ 2*C*M/H^p<eps /\ L^2/R0<eps /\ 1/eps<L.
Proof.
  set (C:=launchC v M).
  assert (c1:1<=C) by exact (proj1 (proj2 (launch_size _ _ C hv hm (Rle_refl C)))).
  set (B:=1+2*C*M/eps).
  assert (pb:0<2*C*M/eps) by (apply Rdiv_lt_0_compat;[nra|lra]).
  exists (Rmax C (B^(2*p-1))). split; [apply Rmax_l|].
  intros R0 hr H L C'.
  assert (pr:1<=R0) by (pose proof (Rmax_l C (B^(2*p-1)));lra).
  destruct (launch_scales p hp R0 pr) as (ph & hl & small).
  fold H L in ph,hl,small.
  assert (bh:B<=H).
  { apply (launch_incr (2*p-1));[lia|unfold B;lra|lra|].
    unfold H,launchH. rewrite br_power;[|lia|lra].
    eapply Rle_trans;[apply Rmax_r|exact hr]. }
  assert (lt:forall x,x<=2*C*M -> x/eps<H).
  { intros x hx. apply Rle_lt_trans with (2*C*M/eps).
    - unfold Rdiv. apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat|];assumption.
    - unfold B in bh. lra. }
  split;[apply launch_shrink;[lra|lra|apply lt;unfold C';fold C;nra]|].
  split.
  - apply launch_shrink;[apply pow_lt;lra|lra|].
    apply Rlt_le_trans with H;[exact (lt _ (Rle_refl _))|].
    apply (Rle_trans _ (H*H^(p-1))).
    + pose proof (pow_incr 1 H (p-1) ltac:(lra)) as b. rewrite pow1 in b. nra.
    + right. rewrite <- (pow_1 H) at 1. rewrite <-pow_add. f_equal;lia.
  - split.
    + apply (Rle_lt_trans _ _ _ small). apply launch_shrink;[lra|lra|apply lt;nra].
    + eapply Rlt_le_trans; [|exact hl]. apply lt. nra.
Qed.
