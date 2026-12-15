(** Invert an increasing change of coordinate on a closed segment.
    Attach the two endpoint tangents before applying the inverse
    function theorem. Thus the inverse has ordinary two-sided
    derivatives at 0 and 1 as required by SmallGraph. *)
From Coq Require Import Reals Ranalysis5 Psatz Field.
Local Open Scope R_scope.

Definition seg_extend (f df:R->R) x :=
  if Rlt_dec x 0 then f 0+df 0*(x-0)
  else if Rlt_dec 1 x then f 1+df 1*(x-1)
  else f x.

Definition seg_slope (df:R->R) x :=
  if Rlt_dec x 0 then df 0
  else if Rlt_dec 1 x then df 1
  else df x.

Lemma seg_same f df x (hx:0<=x<=1) :
    seg_extend f df x=f x /\ seg_slope df x=df x.
Proof.
  unfold seg_extend,seg_slope. repeat destruct Rlt_dec; try lra.
Qed.

Lemma seg_affine a b c x : derivable_pt_lim (fun z=>a+b*(z-c)) x b.
Proof.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const a x)
    (derivable_pt_lim_scal _ b _ _ (derivable_pt_lim_minus _ _ _ _ _
       (derivable_pt_lim_id x) (derivable_pt_lim_const c x)))) as D.
  replace (0+b*(1-0)) with b in D by ring. exact D.
Qed.

Lemma seg_extension_D f df
    (hf:forall x,0<=x<=1 -> derivable_pt_lim f x (df x)) x :
    derivable_pt_lim (seg_extend f df) x (seg_slope df x).
Proof.
  unfold seg_slope. destruct (Rlt_dec x 0) as [xl|xl].
  - apply (derivable_pt_lim_locally_ext (fun z=>f 0+df 0*(z-0)) _ x (x-1) 0);
      [lra| |apply seg_affine].
    intros z hz. unfold seg_extend. destruct Rlt_dec; [reflexivity|lra].
  - destruct (Rlt_dec 1 x) as [xr|xr].
    + apply (derivable_pt_lim_locally_ext (fun z=>f 1+df 1*(z-1)) _ x 1 (x+1));
        [lra| |apply seg_affine].
      intros z hz. unfold seg_extend. repeat destruct Rlt_dec; try lra.
    + assert (hx:0<=x<=1) by lra.
      intros eps he. destruct (hf x hx eps he) as [d hd].
      set (radius:=if Req_EM_T x 0 then 1 else
                  if Req_EM_T x 1 then 1 else Rmin x (1-x)).
      assert (safe:0<radius /\ (x=0 \/ radius<=x) /\ (x=1 \/ radius<=1-x)).
      { unfold radius,Rmin. repeat destruct Req_EM_T; try destruct Rle_dec; lra. }
      exists (mkposreal (Rmin d radius) (Rmin_pos _ _ (cond_pos d) (proj1 safe))).
      intros h hn hh. change (Rabs h < Rmin d radius) in hh.
      pose proof (Rmin_l d radius). pose proof (Rmin_r d radius).
      pose proof (Rabs_def2 h radius ltac:(lra)).
      rewrite (proj1 (seg_same f df x hx)).
      unfold seg_extend. destruct (Rlt_dec (x+h) 0).
      * assert (x=0) by lra. subst x.
        replace ((f 0+df 0*(0+h-0)-f 0)/h-df 0) with 0 by (field;lra).
        rewrite Rabs_R0. exact he.
      * destruct (Rlt_dec 1 (x+h)).
        -- assert (x=1) by lra. subst x.
           replace ((f 1+df 1*(1+h-1)-f 1)/h-df 1) with 0 by (field;lra).
           rewrite Rabs_R0. exact he.
        -- exact (hd h hn ltac:(lra)).
Qed.

Theorem unit_inverse (f df:R->R)
    (hf:forall x,0<=x<=1 -> derivable_pt_lim f x (df x))
    (hd:forall x,0<=x<=1 -> 0<df x) (h0:f 0=0) (h1:f 1=1) :
    exists g, (forall x,0<=x<=1 -> 0<=g x<=1 /\ f(g x)=x /\
      derivable_pt_lim g x (1/df (g x))) /\
      (forall x,0<=x<=1 -> 0<=f x<=1 /\ g(f x)=x).
Proof.
  set (F:=seg_extend f df). set (D:=seg_slope df).
  assert (pos:forall x,0<D x).
  { intro x. unfold D,seg_slope. repeat destruct Rlt_dec; apply hd;lra. }
  assert (der:forall x,derivable_pt_lim F x (D x)) by exact (seg_extension_D f df hf).
  assert (inc:forall x y,x<y -> F x<F y).
  { intros x y h. destruct (MVT_cor2 F D x y h (fun z _=>der z)) as [z [eq _]].
    pose proof (pos z). nra. }
  assert (mono:forall x y,x<=y -> F x<=F y).
  { intros x y [h|h]; [exact (Rlt_le _ _ (inc _ _ h))|rewrite h;lra]. }
  assert (z:F 0=0) by (unfold F;rewrite (proj1 (seg_same f df 0 ltac:(lra)));exact h0).
  assert (u:F 1=1) by (unfold F;rewrite (proj1 (seg_same f df 1 ltac:(lra)));exact h1).
  assert (endpts:F (-1)<0 /\ 1<F 2).
  { pose proof (inc (-1) 0 ltac:(lra)). pose proof (inc 1 2 ltac:(lra)). lra. }
  assert (reg:forall x,-1<=x<=2 -> derivable_pt F x).
  { intros x _. exists (D x). apply der. }
  assert (ct:forall x,-1<=x<=2 -> continuity_pt F x)
    by (intros x hx;apply derivable_continuous_pt;apply reg;exact hx).
  set (cl:=fun x=>Rmin (Rmax x (F (-1))) (F 2)).
  assert (inbox:forall y,F (-1)<=cl y<=F 2).
  { intro y. unfold cl. split; [apply Rmin_glb; [apply Rmax_r|lra]|apply Rmin_r]. }
  pose (pre:=fun y=>f_interv_is_interv F (-1) 2 (cl y) ltac:(lra) (inbox y) ct).
  pose (g:=fun y=>proj1_sig (pre y)).
  assert (ok:forall y,F (-1)<=y -> y<=F 2 -> -1<=g y<=2).
  { intros y _ _. exact (proj1 (proj2_sig (pre y))). }
  assert (inv:forall y,F (-1)<=y -> y<=F 2 -> comp F g y=id y).
  { intros y hy hy'. change (F (proj1_sig (pre y))=y).
    rewrite (proj2 (proj2_sig (pre y))). unfold cl.
    rewrite Rmax_left,Rmin_left; lra. }
  assert (inc':forall x y,-1<=x -> x<y -> y<=2 -> F x<F y)
    by (intros;apply inc;assumption).
  exists g. split.
  - intros x hx. assert (eq:F (g x)=x) by (apply (inv x);lra).
    assert (gx:0<=g x<=1).
    { split.
      - destruct (Rle_dec 0 (g x)) as [h|h]; [exact h|].
        pose proof (inc (g x) 0 ltac:(lra)). lra.
      - destruct (Rle_dec (g x) 1) as [h|h]; [exact h|].
        pose proof (inc 1 (g x) ltac:(lra)). lra. }
    destruct (seg_same f df (g x) gx) as [same dsame].
    fold F in same. fold D in dsame. split; [exact gx|]. split; [lra|].
    assert (dd:forall h:derivable_pt F (g x),derive_pt F (g x) h=D (g x)).
    { intro h. apply derive_pt_eq. apply der. }
    assert (lr:(-1:R)<2) by lra. assert (inside:F (-1)<x<F 2) by lra.
    pose proof (derive_pt_recip_interv F g (-1) 2 x lr inside
      inc' ok reg inv ltac:(rewrite dd;pose proof (pos (g x));lra)) as de.
    rewrite (dd (reg (g x) (derive_pt_recip_interv_prelim1_1 F g (-1) 2 x lr inside inc' ok inv))) in de.
    rewrite <- dsame. exact (derive_pt_eq_1 _ _ _ _ de).
  - intros x hx. pose proof (proj1 (seg_same f df x hx)) as same. fold F in same.
    pose proof (mono 0 _ (proj1 hx)). pose proof (mono _ 1 (proj2 hx)).
    split; [lra|]. assert (eq:F (g (f x))=f x) by (apply (inv (f x));lra).
    destruct (Rtotal_order (g (f x)) x) as [lt|[e|gt]].
    + pose proof (inc _ _ lt). lra.
    + exact e.
    + pose proof (inc _ _ gt). lra.
Qed.
