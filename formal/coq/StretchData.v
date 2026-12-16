(** Data for a straight axial stretch. In units of L the initial
    range is r=R/L, with physical offsets (L*x,y). Write D for the
    initial value of rho minus the abscissa in the running frame.
    The ratio W=(2r/D)^nu controls the transverse error before applying
    the uniform estimates of LongBounds at the new range. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export ProfileLaunch.
From Snitch Require Import Bearing Geometry FrameBounds RadialGlue.
Local Open Scope R_scope.

Definition stretch_nu (p:nat) := INR (p-1)/INR (2*p-1).
Definition stretch_range p r L := r*Rpower L (/stretch_nu p).
Definition stretch_time p r L := (stretch_range p r L-r)/(1+normalized p).
Definition stretch_E r x z := length (r+x) z-(r+x).
Definition stretch_D r x z := length (r+x) z+(r+x).
Definition stretch_W p r D :=
  Rpower (2*r) (stretch_nu p)*Rpower D (-stretch_nu p).
Definition stretch_b p r L x y :=
  -(1-normalized p)*x + normalized p*stretch_E r x (y/L).
Definition stretch_g p r L x y :=
  (-y*stretch_W p r (stretch_D r x (y/L)))/launchL p (stretch_range p r L).

Lemma stretch_exponent p (hp:(2<=p)%nat) : 0<stretch_nu p<1.
Proof.
  unfold stretch_nu. assert (h:0<INR (2*p-1)) by (apply lt_0_INR;lia).
  split; [apply Rdiv_lt_0_compat;[apply lt_0_INR;lia|exact h]|].
  apply Rmult_lt_reg_r with (INR (2*p-1));[exact h|].
  replace (INR (p-1)/INR (2*p-1)*INR (2*p-1)) with (INR (p-1)) by (field;lra).
  rewrite Rmult_1_l. apply lt_INR;lia.
Qed.

Lemma stretch_scale p (hp:(2<=p)%nat) r L (hr:1<=r) (hl:1<=L) :
    r<=stretch_range p r L /\ 0<=stretch_time p r L /\
    launchL p (stretch_range p r L)=launchL p r*L.
Proof.
  pose proof (stretch_exponent p hp) as he.
  assert (inc:r<=stretch_range p r L).
  { pose proof (Rle_Rpower L 0 (/stretch_nu p) hl
       (Rlt_le _ _ (Rinv_0_lt_compat _ (proj1 he)))) as h.
    rewrite Rpower_O in h by lra. unfold stretch_range. nra. }
  split;[exact inc|]. split.
  - unfold stretch_time,Rdiv. apply Rmult_le_pos;[lra|].
    left. apply Rinv_0_lt_compat. pose proof (normalized_range _ hp). lra.
  - unfold launchL,stretch_range. fold (stretch_nu p).
    rewrite <-Rmult_assoc,<-Rpower_mult_distr by (try lra;apply exp_pos).
    rewrite Rpower_mult,Rinv_l,Rpower_1 by lra. reflexivity.
Qed.

Lemma stretch_ratio p (hp:(2<=p)%nat) r D M
    (hr:0<r) (low:r<=D) (gap:Rabs (2*r-D)<=3*M) :
    0<stretch_W p r D<=2 /\ Rabs (stretch_W p r D-1)*r<=3*M.
Proof.
  set (a:=stretch_nu p). set (W:=stretch_W p r D).
  assert (ha:0<a<1) by (apply stretch_exponent;assumption).
  assert (pw:0<W) by (unfold W,stretch_W; apply Rmult_lt_0_compat;apply exp_pos).
  assert (e:W*Rpower D a=Rpower (2*r) a).
  { unfold W,stretch_W. fold a. rewrite Rpower_Ropp. field;apply Rgt_not_eq,exp_pos. }
  assert (e':W*D*Rpower (2*r) (1-a)=2*r*Rpower D (1-a)).
  { apply Rmult_eq_reg_r with (Rpower D a); [|apply Rgt_not_eq,exp_pos].
    replace (W*D*Rpower (2*r) (1-a)*Rpower D a) with
      (D*((W*Rpower D a)*Rpower (2*r) (1-a))) by ring.
    rewrite e,Rmult_assoc with (r1:=2*r) (r2:=Rpower D (1-a)) (r3:=Rpower D a).
    rewrite <-Rpower_plus;rewrite <-Rpower_plus.
    replace (a+(1-a)) with 1 by ring. replace (1-a+a) with 1 by ring.
    rewrite !Rpower_1 by lra. ring. }
  assert (bounds: (1<=W /\ W*D<=2*r) \/ (W<=1 /\ 2*r<=W*D)).
  { destruct (Rle_dec D (2*r)).
    - left. split.
      + apply Rmult_le_reg_r with (Rpower D a);[apply exp_pos|].
        rewrite Rmult_1_l,e. apply Rle_Rpower_l;lra.
      + apply Rmult_le_reg_r with (Rpower (2*r) (1-a));[apply exp_pos|].
        rewrite e'. apply Rmult_le_compat_l;[lra|apply Rle_Rpower_l;lra].
    - right. split.
      + apply Rmult_le_reg_r with (Rpower D a);[apply exp_pos|].
        rewrite Rmult_1_l,e. apply Rle_Rpower_l;lra.
      + apply Rmult_le_reg_r with (Rpower (2*r) (1-a));[apply exp_pos|].
        rewrite e'. apply Rmult_le_compat_l;[lra|apply Rle_Rpower_l;lra]. }
  pose proof (frame_abs_le_inv _ _ gap).
  destruct bounds as [[h k]|[h k]];split;[split;nra| |split;nra|].
  - rewrite Rabs_pos_eq by lra. nra.
  - replace (W-1) with (-(1-W)) by ring. rewrite Rabs_Ropp,Rabs_pos_eq by lra. nra.
Qed.

Lemma stretch_radial r M x z dx dz
    (hm:1<=M) (hr:2*M<=r)
    (hx:Rabs x<=M) (hz:Rabs z<=M) (hdx:Rabs dx<=M) (hdz:Rabs dz<=M) :
    let N:=length (r+x) z in let D:=stretch_D r x z in let E:=stretch_E r x z in
    let dN:=((r+x)*dx+z*dz)/N in
    0<N /\ r<=D /\ Rabs (2*r-D)<=3*M /\ Rabs (dN+dx)<=3*M /\
    Rabs E*r<=4*M^2 /\ Rabs (dN-dx)*r<=4*M^2.
Proof.
  intros N D E dN.
  destruct (bearing_denom r M x z hm hr hx hz) as (pos & lo & bound & pd & gap).
  fold N in lo,bound. change (r<=D) in pd.
  assert (sx:0<=E<=M).
  { destruct (bearing_length (r+x) z) as [_ H]. fold N in H.
    pose proof (frame_abs_le_inv _ _ hz). unfold E,stretch_E;fold N. split; nra. }
  assert (en:E*D=z*z).
  { unfold E,D,stretch_E,stretch_D. destruct (bearing_length (r+x) z); nra. }
  assert (de:(dN-dx)*N=z*dz-E*dx).
  { unfold dN,E,stretch_E. fold N. field;lra. }
  pose proof (frame_abs_le_inv _ _ hx). split;[lra|]. split;[exact pd|].
  split;[exact gap|]. split.
  - apply bearing_rate;assumption.
  - split.
    + rewrite Rabs_pos_eq by lra. pose proof (frame_abs_le_inv _ _ hz). nra.
    + pose proof (frame_abs_sub _ _ _ _ (frame_abs_mult _ _ _ _ hz hdz)
        (frame_abs_mult E _ M _ ltac:(rewrite Rabs_pos_eq;lra) hdx)) as b.
      rewrite <-de,Rabs_mult,(Rabs_pos_eq N) in b by lra.
      pose proof (Rabs_pos (dN-dx)). nra.
Qed.

Lemma stretch_geometry p (hp:(2<=p)%nat) r M (x z:R->R) t dx dz
    (hm:1<=M) (hr:2*M<=r) (vx:derivable_pt_lim x t dx) (vz:derivable_pt_lim z t dz)
    (hx:Rabs (x t)<=M) (hz:Rabs (z t)<=M) (hdx:Rabs dx<=M) (hdz:Rabs dz<=M) :
    let E:=fun u=>stretch_E r (x u) (z u) in
    let W:=fun u=>stretch_W p r (stretch_D r (x u) (z u)) in
    exists de dw,derivable_pt_lim E t de /\ derivable_pt_lim W t dw /\
      Rabs (E t)*r<=4*M^2 /\ Rabs de*r<=4*M^2 /\
      0<W t<=2 /\ Rabs (W t-1)*r<=3*M /\ Rabs dw*r<=6*M.
Proof.
  intros E W.
  set (U:=fun s=>r+x s). set (N:=fun s=>length (U s) (z s)).
  set (D:=fun s=>stretch_D r (x s) (z s)).
  set (dN:=(U t*dx+z t*dz)/N t).
  destruct (stretch_radial r M _ _ _ _ hm hr hx hz hdx hdz)
    as (pn & pd & gap & bd & b0 & b1).
  change (0<N t) in pn. change (r<=D t) in pd.
  change (Rabs (dN+dx)<=3*M) in bd.
  destruct (stretch_ratio p hp r (D t) M ltac:(lra) pd gap) as [bw diff].
  change (0<W t<=2) in bw.
  assert (du:derivable_pt_lim U t dx).
  { pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const r t) vx) as h.
    now rewrite Rplus_0_l in h. }
  assert (ident:forall s,range (U s) (z s)=N s)
    by (intro s;unfold N,range,length,norm2,length2;f_equal;ring).
  assert (dn:derivable_pt_lim N t dN).
  { eapply (derivable_pt_lim_ext (fun s=>range (U s) (z s)));[exact ident|].
    unfold dN. rewrite <-ident. apply range_D;[rewrite ident| |];assumption. }
  assert (dd:derivable_pt_lim D t (dN+dx))
    by exact (derivable_pt_lim_plus _ _ _ _ _ dn du).
  set (a:=stretch_nu p).
  set (dw:=Rpower (2*r) a * (-a*Rpower (D t) (-a-1)*(dN+dx))).
  exists (dN-dx),dw. split;[exact (derivable_pt_lim_minus _ _ _ _ _ dn du)|].
  split.
  - exact (derivable_pt_lim_scal _ (Rpower (2*r) a) _ _
       (derivable_pt_lim_comp _ _ _ _ _ dd (derivable_pt_lim_power (D t) (-a) ltac:(lra)))).
  - split;[exact b0|]. split;[exact b1|]. split;[exact bw|]. split;[exact diff|].
    assert (id:dw*D t= -a*W t*(dN+dx)).
    { unfold dw. replace (Rpower (D t) (-a-1)) with (Rpower (D t) (-a)/D t).
      - change (W t) with (Rpower (2*r) a*Rpower (D t) (-a)). field;lra.
      - unfold Rminus. rewrite Rpower_plus,Rpower_Ropp,Rpower_Ropp,Rpower_1 by lra.
        reflexivity. }
    assert (ra:Rabs (-a*W t)<=2).
    { rewrite Rabs_mult,Rabs_Ropp,!Rabs_pos_eq;pose proof (stretch_exponent p hp);
        unfold a; nra. }
    pose proof (frame_abs_mult _ _ _ _ ra bd) as b.
    rewrite <-id,Rabs_mult,(Rabs_pos_eq (D t)) in b by lra.
    pose proof (Rabs_pos dw). nra.
Qed.

Lemma stretch_divide L y M (hl:1<=L) (hy:Rabs y<=M) : Rabs (y/L)<=M.
Proof.
  apply Rmult_le_reg_r with L;[lra|].
  rewrite <- (Rabs_pos_eq L ltac:(lra)) at 2. rewrite <-Rabs_mult.
  replace (y/L*L) with y by (field;lra). pose proof (Rabs_pos y). nra.
Qed.

Lemma stretch_prepare c V r M eps x y b g E L
    (hv:0<V<1) (hc:c=1-V) (hm:1<=M) (he:0<eps<=1)
    (far:9*M^2/c<=eps*r) (hl:1<=L) (hx:Rabs x<=M) (hy:Rabs y<=M)
    (id:b= -c*x+V*E) (be:Rabs E*r<=4*M^2) (bg:Rabs (L*g+y)*r<=9*M^2) :
    Rabs (b/c+x)<=eps /\ Rabs (L*g+y)<=eps /\ Rabs b<=M+1 /\ Rabs g<=M+1.
Proof.
  assert (pc:0<c) by lra.
  assert (size:9*M^2<=eps*r*c).
  { apply (Rmult_le_compat_r c _ _ (Rlt_le _ _ pc)) in far.
    now replace (9*M^2/c*c) with (9*M^2) in far by (field;lra). }
  assert (pr:0<r).
  { apply Rmult_lt_reg_l with (eps*c);nra. }
  assert (xb:Rabs (b/c+x)<=eps).
  { apply Rmult_le_reg_r with (r*c); [nra|].
    rewrite <- (Rabs_pos_eq (r*c) ltac:(nra)) at 1. rewrite <-Rabs_mult.
    replace ((b/c+x)*(r*c)) with (V*E*r) by (rewrite id;field;lra).
    rewrite !Rabs_mult,(Rabs_pos_eq V),(Rabs_pos_eq r) by lra.
    pose proof (Rabs_pos E). nra. }
  assert (yg:Rabs (L*g+y)<=eps).
  { apply Rmult_le_reg_r with r;[lra|]. nra. }
  split;[exact xb|]. split;[exact yg|]. split.
  - pose proof (frame_abs_sub _ _ _ _ xb hx) as h.
    replace (b/c+x-x) with (b/c) in h by ring.
    replace b with ((b/c)*c) by (field;lra). rewrite Rabs_mult,(Rabs_pos_eq c) by lra.
    pose proof (Rabs_pos (b/c)). nra.
  - pose proof (frame_abs_sub _ _ _ _ yg hy) as h.
    replace (L*g+y-y) with (L*g) in h by ring.
    rewrite Rabs_mult,(Rabs_pos_eq L) in h by lra. pose proof (Rabs_pos g). nra.
Qed.

Lemma stretch_product r M y dy W dw L
    (pr:0<r) (hm:1<=M) (pl:1<=L) (hy:Rabs y<=M) (hdy:Rabs dy<=M)
    (small:Rabs (W-1)*r<=3*M) (vel:Rabs dw*r<=6*M) :
    Rabs (L*((-y*W)/L)+y)*r<=9*M^2 /\
    Rabs (L*((-dy*W+ -y*dw)/L)+dy)*r<=9*M^2.
Proof.
  assert (b0:Rabs ((-y)*(W-1)*r)<=M*(3*M)).
  { rewrite Rmult_assoc. apply frame_abs_mult;[now rewrite Rabs_Ropp|].
    now rewrite Rabs_mult,(Rabs_pos_eq r) by lra. }
  assert (b1:Rabs ((-dy)*(W-1)*r)<=M*(3*M)).
  { rewrite Rmult_assoc. apply frame_abs_mult;[now rewrite Rabs_Ropp|].
    now rewrite Rabs_mult,(Rabs_pos_eq r) by lra. }
  assert (b2:Rabs ((-y)*dw*r)<=M*(6*M)).
  { rewrite Rmult_assoc. apply frame_abs_mult;[now rewrite Rabs_Ropp|].
    now rewrite Rabs_mult,(Rabs_pos_eq r) by lra. }
  split;rewrite <- (Rabs_pos_eq r ltac:(lra)) at 1;rewrite <-Rabs_mult.
  - replace ((L*(-y*W/L)+y)*r) with ((-y)*(W-1)*r) by (field;lra). nra.
  - replace ((L*((-dy*W+ -y*dw)/L)+dy)*r)
      with ((-dy)*(W-1)*r+(-y)*dw*r) by (field;lra).
    pose proof (frame_abs_add _ _ _ _ b1 b2). lra.
Qed.

Theorem stretch_data p (hp:(2<=p)%nat) r M L eps
    (hm:1<=M) (hr:2*M<=r) (hl:1<=L) (he:0<eps<=1)
    (far:9*M^2/(1-normalized p)<=eps*r)
    (x y:R->R) t dx dy (vx:derivable_pt_lim x t dx) (vy:derivable_pt_lim y t dy)
    (hx:Rabs (x t)<=M) (hy:Rabs (y t)<=M) (hdx:Rabs dx<=M) (hdy:Rabs dy<=M) :
    let b:=fun u=>stretch_b p r L (x u) (y u) in
    let g:=fun u=>stretch_g p r L (x u) (y u) in
    let J:=launchL p (stretch_range p r L) in let c:=1-normalized p in
    exists db dg,derivable_pt_lim b t db /\ derivable_pt_lim g t dg /\
        Rabs (b t/c+x t)<=eps /\ Rabs (J*g t+y t)<=eps /\
        Rabs (db/c+dx)<=eps /\ Rabs (J*dg+dy)<=eps /\
        Rabs (b t)<=M+1 /\ Rabs (g t)<=M+1 /\ Rabs db<=M+1 /\ Rabs dg<=M+1.
Proof.
  intros b g J c.
  pose proof (normalized_range _ hp) as hv.
  assert (js:1<=J).
  { destruct (stretch_scale _ hp r L ltac:(lra) hl) as [low _].
    destruct (launch_scales p hp (stretch_range p r L) ltac:(lra)) as [u [v _]]. unfold J. lra. }
  destruct (stretch_geometry p hp r M x (fun u=>y u/L) t _ _ hm hr vx
      (derivable_pt_lim_div_scal _ _ _ L vy) hx (stretch_divide _ _ _ hl hy)
      hdx (stretch_divide _ _ _ hl hdy)) as (de & dw & ve & vw & e0 & e1 & _ & w0 & w1).
  set (W:=fun u=>stretch_W p r (stretch_D r (x u) (y u/L))) in *.
  set (db:= -c*dx+normalized p*de). set (dg:=(-dy*W t+ -y t*dw)/J).
  exists db,dg. split.
  - exact (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_scal _ (-c) _ _ vx)
          (derivable_pt_lim_scal _ (normalized p) _ _ ve)).
  - split.
    + exact (derivable_pt_lim_div_scal _ _ _ J
        (derivable_pt_lim_mult _ _ _ _ _ (derivable_pt_lim_opp _ _ _ vy) vw)).
    + destruct (stretch_product r M (y t) dy (W t) dw J ltac:(lra) hm js hy hdy w0 w1)
        as [y0 y1].
      destruct (stretch_prepare c _ _ _ _ _ _ (b t) (g t) _ _ hv eq_refl hm he far
          js hx hy eq_refl e0 y0) as (a0 & b0 & c0 & d0).
      destruct (stretch_prepare c _ _ _ _ _ _ db dg _ _ hv eq_refl hm he far
          js hdx hdy eq_refl e1 y1) as (a1 & b1 & c1 & d1).
      tauto.
Qed.
