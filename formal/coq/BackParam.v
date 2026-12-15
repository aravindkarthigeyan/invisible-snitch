(** One signed coordinate across a transverse label hit strictly before
    the straight run ends, curves.tex lines 168--181. Shrinking the
    original chart preserves the strict sign of the terminal b. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export StopParam StopScale FirstCut BackDef.
Local Open Scope R_scope.

Lemma back_power_odd p (hp:(2<=p)%nat) u :
    (-u)^(2*p-1) = -u^(2*p-1).
Proof.
  replace (2*p-1)%nat with (S (2*(p-1))) by lia.
  change (-u*(-u)^(2*(p-1)) = -(u*u^(2*(p-1)))).
  rewrite !pow_mult. replace ((-u)^2) with (u^2) by ring. ring.
Qed.

Lemma back_side_cover p (hp:(2<=p)%nat) e (he:0<e) y
    (hy:Rabs y<e*(1/2)^(2*p-1)) (ny:y<>0) :
    exists t,0<t<1 /\ t<>1/2 /\ side_arg (2*p-1) 1 t=1/2+y/e.
Proof.
  assert (hn:(2<=2*p-1)%nat) by lia.
  destruct (Rlt_dec y 0) as [lt|gt].
  - destruct (side_cover _ hn e he y hy (-1) ltac:(ring) ltac:(lra)) as [t [ht eq]].
    exists (1-t). split; [lra|]. split; [lra|].
    unfold side_arg in *. replace (1-t-1/2) with (-(t-1/2)) by lra.
    rewrite back_power_odd by exact hp. lra.
  - destruct (side_cover _ hn e he y hy 1 ltac:(ring) ltac:(lra)) as [t [ht eq]].
    exists t. split; [lra|]. split; [lra|exact eq].
Qed.

Lemma back_remaining_neg p (hp:(2<=p)%nat) r (hr:0<r) T (late:cutTime p r<T) :
    remainingB p r 0 T<0.
Proof.
  pose proof (normalized_range p hp) as hv.
  assert (len:length r 0=r).
  { unfold length,length2. replace (r*r+0*0) with (Rsqr r) by (unfold Rsqr;ring).
    apply sqrt_Rsqr; lra. }
  assert (eq:remainingB p r 0 (cutTime p r)=0)
     by (rewrite cut_time_shift by exact hp; unfold straightB;rewrite len;ring).
  unfold remainingB in *. assert (0<1-normalized p^2) by nra. nra.
Qed.

Lemma back_window p (hp:(2<=p)%nat) r (hr:0<r) T (late:cutTime p r<T) (P:Path)
    l a b (ha:l<a<b) (eq:P a=(r,0)) (ct:ContinuousAt P a) :
    exists L U,l<L /\ L<a<U /\ U<b /\
      forall x,L<=x<=U -> remainingB p (X P x) (Y P x) T<0.
Proof.
  set (B:=fun t=>remainingB p (X P t) (Y P t) T).
  assert (neg:B a<0) by (unfold B,X,Y;rewrite eq;apply back_remaining_neg;assumption).
  destruct ct as [cx cy].
  assert (cl:continuity_pt (fun t=>length (X P t) (Y P t)) a).
  { apply (continuity_pt_comp (fun t=>length2 (X P t) (Y P t)) sqrt).
    - exact (continuity_pt_plus _ _ _ (continuity_pt_mult _ _ _ cx cx)
            (continuity_pt_mult _ _ _ cy cy)).
    - apply continuity_pt_sqrt. unfold length2; nra. }
  assert (cb:continuity_pt B a).
  { exact (continuity_pt_minus _ _ _
      (continuity_pt_plus _ _ _ cx (continuity_pt_scal _ (normalized p) _ cl))
      (cont_d _ _ _ (derivable_pt_lim_const ((1-normalized p^2)*T) a))). }
  destruct (crossing_cont B a (-B a) cb ltac:(lra)) as [D [pos near]].
  set (h:=Rmin D (Rmin (a-l) (b-a))/2).
  assert (hs:0<h /\ h<D /\ h<a-l /\ h<b-a).
  { unfold h, Rmin. repeat destruct Rle_dec; lra. }
  exists (a-h),(a+h). split; [lra|]. split; [lra|]. split; [lra|].
  intros x hx. specialize (near x ltac:(apply Rabs_def1;lra)). apply Rabs_def2 in near.
  change (B x<0). lra.
Qed.

(** The odd power gives one parameter for both signs. All labels in
    a punctured neighborhood are covered, and each has strictly
    negative remaining b on the final time slice. *)
Theorem back_param C (good:GoodFamily 0 C) r (hr:0<r) (hit:C (r,0))
    p (hp:(2<=p)%nat) T (late:cutTime p r<T) :
    exists (P:Path) (a e delta:R) (q:R->R),
       0<a<1 /\ 0<e /\ 0<delta /\ P a=(r,0) /\ q (1/2)=a /\
       derivable_pt_lim (fun t=>X P (q t)) (1/2) 0 /\
       derivable_pt_lim (fun t=>Y P (q t)) (1/2) 0 /\
       (forall n,Corder n q /\ Corder n (fun t=>X P (q t)) /\
          Corder n (fun t=>Y P (q t))) /\
       (forall t,0<t<1 -> 0<q t<1 /\ C (P (q t)) /\
          0<X P (q t) /\ Y P (q t)=e*(t-1/2)^(2*p-1) /\
          remainingB p (X P (q t)) (Y P (q t)) T<0) /\
       (forall x,Rabs(x-a)<delta -> x<>a -> exists t,0<t<1 /\ t<>1/2 /\ q t=x).
Proof.
  destruct (smooth_axis_chart _ good _ hr hit) as
     [P [l [a [b [d [hl [ha [hb [sm [eq [der [nz cp]]]]]]]]]]]].
  assert (hz:Y P a=0) by (unfold Y;now rewrite eq).
  assert (ct:ContinuousAt P a).
  { split; [exact (corder_cont _ _ (proj1 (sm O)) a ltac:(lra))|exact (cont_d _ _ _ der)]. }
  destruct (back_window p hp r hr T late P l a b ha eq ct)
    as [L [U [ll [mid uu]]]]. destruct uu as [ub neg].
  destruct (crossing_inverse (X P) (Y P) L a U d (fun n=>proj1 (sm n))
      (fun n=>proj2 (sm n)) ltac:(lra) mid ltac:(lra) hz der nz) as
    [e [D [Q [pe [pd [range [smooth [smooth_x [center [ord inv]]]]]]]]]].
  set (n:=(2*p-1)%nat).
  assert (hn:(2<=n)%nat) by (unfold n;lia).
  destruct (small_ordinates _ _ _ pd hz (cont_d _ _ _ der) (e*(1/2)^n)
      (Rmult_lt_0_compat _ _ pe (pow_lt (1/2) n ltac:(lra)))) as [delta [pdelta close]].
  assert (smooth_y:forall m,Corder m (fun u=>Y P (Q u))).
  { intro m. apply corder_comp; [apply sm|apply smooth|].
    intros u hu. specialize (range _ hu). lra. }
  pose proof (side_arg_in _ hn 1 ltac:(ring)) as inside.
  exists P,a,e,delta,(fun t=>Q (side_arg n 1 t)).
  split; [lra|]. split; [exact pe|]. split; [exact pdelta|]. split; [exact eq|].
  split; [rewrite (side_arg_mid _ hn);exact center|].
  split; [exact (side_comp_flat n hn 1 _ (smooth_x 1%nat))|].
  split; [exact (side_comp_flat n hn 1 _ (smooth_y 1%nat))|]. split.
  - intro m. split; [exact (corder_comp _ _ _ (smooth m) (side_arg_smooth _ _ _) inside)|].
    split.
    + exact (corder_comp _ _ _ (smooth_x m) (side_arg_smooth _ _ _) inside).
    + exact (corder_comp _ _ _ (smooth_y m) (side_arg_smooth _ _ _) inside).
  - split.
    + intros t ht. pose proof (range _ (inside t ht)) as qrange.
      set (z:=Q (side_arg n 1 t)) in *.
      destruct (cp z ltac:(lra)) as [mem px].
      split; [lra|]. split; [exact mem|]. split; [exact px|]. split.
      * unfold z. rewrite ord by now apply inside. unfold n,side_arg. ring.
      * apply neg; lra.
    + intros x hx ne. destruct (close _ hx) as [hD small].
      pose proof (proj2 (inv _ hD)) as back.
      assert (ny:Y P x<>0).
      { intro zero. rewrite zero,Rdiv_0_l,Rplus_0_r,center in back. contradiction (ne (eq_sym back)). }
      destruct (back_side_cover p hp _ pe _ small ny) as [t [ht [nh val]]].
      exists t. split; [exact ht|]. split; [exact nh|]. unfold n. now rewrite val.
Qed.

Lemma back_scaled_root p (hp:(2<=p)%nat) e w (he:0<e) (nw:w<>0) :
    signY (e*w^(2*p-1))*Rpower (Rabs (e*w^(2*p-1))) (1/INR (2*p-1)) =
       w*Rpower e (1/INR (2*p-1)).
Proof.
  assert (hn:(2<=2*p-1)%nat) by lia.
  destruct (Rlt_dec w 0) as [lt|gt].
  - destruct (powered_side_root _ hn (-1) e (-w) ltac:(ring) he ltac:(lra)) as [eq sg].
    rewrite (back_power_odd p hp w) in eq,sg.
    replace (-1*e* (-w^(2*p-1))) with (e*w^(2*p-1)) in eq,sg by ring.
    rewrite sg,eq. ring.
  - destruct (powered_side_root _ hn 1 e w ltac:(ring) he ltac:(lra)) as [eq sg].
    rewrite Rmult_1_l in eq,sg. rewrite sg,eq. ring.
Qed.

(** Replace the sign times a fractional power by a linear factor in
    the new parameter. At the center G is defined by smooth extension,
    independently of the value of the physical formula on the axis. *)
Theorem back_G_smooth p (hp:(2<=p)%nat) e (he:0<e) x y
    (hx:forall n,Corder n x) (hy:forall n,Corder n y)
    (px:forall t,0<t<1 -> 0<x t)
    (form:forall t,0<t<1 -> y t=e*(t-1/2)^(2*p-1)) :
    exists G:R->R,(forall n,Corder n G) /\ G (1/2)=0 /\
      (exists v,0<v /\ derivable_pt_lim G (1/2) v) /\
      (forall t,0<t<1 -> t<>1/2 -> y t<>0 /\ G t=backG p (x t) (y t)).
Proof.
  set (m:=1/INR (2*p-1)). set (nu:=INR (p-1)/INR (2*p-1)).
  set (f:=fun t=>length (x t) (y t)+x t).
  assert (pos:forall t,0<t<1 -> 0<f t).
  { intros t ht. unfold f,length. pose proof (sqrt_pos (length2 (x t) (y t))).
    specialize (px _ ht). lra. }
  assert (cf:forall n,Corder n f).
  { intro n. exact (corder_plus _ _ _ (corder_length _ _ _ (hx n) (hy n) px) (hx n)). }
  set (a:=fun t=>Rpower e m*Rpower (f t) nu).
  assert (ca:forall n,Corder n a).
  { intro n. exact (corder_mult _ _ _ (corder_const n _) (corder_rpower n nu f (cf n) pos)). }
  exists (fun t=>(t-1/2)*a t). split.
  - intro n. exact (corder_mult _ _ _
       (corder_minus n _ _ (rational_smooth n _ rat_id) (corder_const n (1/2))) (ca n)).
  - split; [ring|]. split.
    + exists (a (1/2)). split; [unfold a,Rpower;apply Rmult_lt_0_compat;apply exp_pos|].
      destruct (ca 1%nat) as [_ [da [d _]]].
      pose proof (derivable_pt_lim_mult _ _ _ _ _
          (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_id (1/2))
           (derivable_pt_lim_const (1/2) (1/2))) (d (1/2) ltac:(lra))) as h.
      unfold minus_fct, id, fct_cte in h.
      replace ((1-0)*a (1/2)+(1/2-1/2)*da (1/2)) with (a (1/2)) in h by ring.
      exact h.
    + intros t ht ne. split.
      * rewrite (form t ht). apply Rmult_integral_contrapositive. split; [lra|apply pow_nonzero;lra].
      * unfold a,m,f,nu,backG. rewrite (form t ht), (back_scaled_root p hp e (t-1/2) he ltac:(lra)). ring.
Qed.
