(** Uniform balancing of launch data from arbitrary finite-norm
    arcs. The swap acts on the first offset and the transverse offset
    divided by L, both of which stay bounded independently of range. *)
From Coq Require Import Reals Psatz Field List FunctionalExtensionality.
From Snitch Require Export TurnStretch.
From Snitch Require Import Initial RadialGlue.
Local Open Scope R_scope.

Definition balance_arc p R0 A : FarArc :=
  let B:=launch_arc p 1 R0 A in
  {| ax:=ax B; ay:=fun u=>ay B u/launchL p R0 |}.

Lemma balance_recover c L x y u v eps h k
    (pc:0<c) (hl:1<=L) (sx:h<=eps) (sy:k<=eps)
    (bx:Rabs (u+(c/1*y)/c)<=h) (by0:Rabs (v+L*(-1/1*x))<=k) :
    Rabs (v/L-x)<=eps /\ Rabs (-u-y)<=eps.
Proof.
  split.
  - replace (v/L-x) with ((v+L*(-1/1*x))/L) by (field;lra).
    exact (stretch_divide _ _ _ hl (Rle_trans _ _ _ by0 sy)).
  - replace (-u-y) with (- (u+(c/1*y)/c)) by (field;lra).
    rewrite Rabs_Ropp. lra.
Qed.

Lemma balance_norm p (hp:(2<=p)%nat) R0 M A j
    (hm:1<=M) (hr:launchC (normalized p) M<=R0)
    (fx:finite_norm j (ax A)) (fy:finite_norm j (ay A))
    (bound:LaunchBound p 1 M A) :
    let B:=balance_arc p R0 A in finite_norm j (ax B) /\ finite_norm j (ay B).
Proof.
  intro B.
  pose proof (normalized_range p hp) as hv.
  assert (neg:forall u,0<=u<=1 -> launch_b p 1 A u-(1-normalized p)*R0<0).
  { intros u hu. destruct (launch_size _ _ _ hv hm hr) as (_ & _ & _ & big).
    pose proof (proj2 (sm_head _ _ _ (proj1 bound) _ hu)).
    pose proof (Rle_abs (launch_b p 1 A u)). lra. }
  assert (hb:finite_norm j (launch_b p 1 A)) by (apply fn_mul;[apply fn_constant|exact fy]).
  assert (hg:finite_norm j (launch_g 1 A)) by (apply fn_mul;[apply fn_constant|exact fx]).
  destruct (launch_fn_coordinates _ hp _ hv R0 _ _ _ hb hg neg) as [x y].
  split;[exact x|]. exact (launch_fn_div _ _ _ y (fn_constant j (launchL p R0))
    (fun _ _=>exp_pos _)).
Qed.

Lemma balance_data p (hp:(2<=p)%nat) M A (sx:Small 1 M (ax A)) (sy:Small 1 M (ay A)) :
    LaunchBound p 1 M A.
Proof.
  pose proof (normalized_range _ hp). pose proof (sm_nonneg _ _ _ sx).
  split.
  - apply (small_increase _ _ _ _ (sm_scale _ _ ((1-normalized p)/1) _ sy)).
    rewrite Rdiv_1_r,Rabs_pos_eq by lra. nra.
  - apply (small_increase _ _ _ _ (sm_scale _ _ (-1/1) _ sx)).
    rewrite Rdiv_1_r,Rabs_left by lra. lra.
Qed.

Lemma balance_close p (hp:(2<=p)%nat) R0 M A j e
    (hm:1<=M) (hr:launchC (normalized p) M<=R0) (hl:1<=launchL p R0)
    (ex:launchC (normalized p) M/launchH p R0<=e)
    (ey:2*launchC (normalized p) M*M/(launchH p R0)^p<=e)
    (fx:finite_norm j (ax A)) (fy:finite_norm j (ay A))
    (sx:Small 1 M (ax A)) (sy:Small 1 M (ay A)) :
    let B:=balance_arc p R0 A in
    finite_norm j (ax B) /\ finite_norm j (ay B) /\
    arc_close j e A (image_arc quarter B).
Proof.
  intro B. set (L:=launchL p R0) in *.
  pose proof (normalized_range _ hp) as hv.
  pose proof (balance_data _ hp _ _ sx sy) as bound.
  destruct (balance_norm _ hp _ _ _ _ hm hr fx fy bound) as [nx ny].
  split;[exact nx|]. split;[exact ny|]. split;[exact ny|].
  split;[exact (launch_fn_opp _ _ nx)|].
  destruct sx as [cx [dx [vx bx]]]. destruct sy as [cy [dy [vy by0]]].
  assert (pt:forall u,0<=u<=1 ->
      Rabs (ay B u-ax A u)<=e /\ Rabs (-ax B u-ay A u)<=e /\
      exists a b,derivable_pt_lim (ay B) u a /\
        derivable_pt_lim (fun t=> -ax B t) u b /\
        Rabs (a-dx u)<=e /\ Rabs (b-dy u)<=e).
  { intros u hu.
    set (c:=1-normalized p).
    pose proof (derivable_pt_lim_scal _ (c/1) _ _ (vy u hu)) as vb.
    pose proof (derivable_pt_lim_scal _ (-1/1) _ _ (vx u hu)) as vg.
    destruct bound as [sb sg].
    assert (db:Rabs (c/1*dy u)<=M).
    { pose proof (proj2 (proj1 by0 u hu)). pose proof (Rabs_pos (dy u)).
      rewrite Rdiv_1_r,Rabs_mult,(Rabs_pos_eq c) by (unfold c;lra). unfold c;nra. }
    assert (dg:Rabs (-1/1*dx u)<=M).
    { rewrite Rdiv_1_r,Rabs_mult,(Rabs_left (-1)) by lra.
      pose proof (proj2 (proj1 bx u hu)). lra. }
    destruct (launch_bounds _ hp _ hv R0 _ hm hr (launch_b p 1 A) (launch_g 1 A)
        u _ _ vb vg (proj2 (proj1 sb u hu)) (proj2 (proj1 sg u hu)) db dg)
      as (_ & _ & _ & ux & uy & dp & a & b & _ & va & vb' & _ & dx' & dy').
    destruct (balance_recover c L (ax A u) (ay A u) _ _ _ _ _
      ltac:(unfold c;lra) hl ex ey ux uy) as [x y].
    destruct (balance_recover c L (dx u) (dy u) _ _ _ _ _
      ltac:(unfold c;lra) hl ex ey dx' dy') as [x' y'].
    split;[exact x|]. split;[exact y|].
    exists (b/L),(-a). split; [exact (derivable_pt_lim_div_scal _ _ _ L vb')|].
    split; [exact (derivable_pt_lim_opp _ _ _ va)|exact (conj x' y')]. }
  split; intros u hu;destruct (pt u hu) as (x & y & a & b & da & db & x' & y').
  - split;[exact x|]. intros d hd. rewrite (uniqueness_limite _ _ _ _ hd (vx _ hu)).
    exists a. exact (conj da x').
  - split;[exact y|]. intros d hd. rewrite (uniqueness_limite _ _ _ _ hd (vy _ hu)).
    exists b. exact (conj db y').
Qed.

Lemma balance_input p (hp:(2<=p)%nat) R0 M A j e
    (hj:(1<=j)%nat) (hm:1<=M) (hr:launchC (normalized p) M<=R0)
    (hl:1<=launchL p R0)
    (ex:launchC (normalized p) M/launchH p R0<=e)
    (ey:2*launchC (normalized p) M*M/(launchH p R0)^p<=e)
    (sx:Small j M (ax A)) (sy:Small j M (ay A)) :
    let B:=balance_arc p R0 A in
    finite_norm j (ax B) /\ finite_norm j (ay B) /\
    Small 1 (M+e) (ax B) /\ Small 1 (M+e) (ay B) /\
    arc_close j e A (image_arc quarter B).
Proof.
  intro B. pose proof (turn_first _ _ _ hj sx) as x.
  pose proof (turn_first _ _ _ hj sy) as y.
  destruct (balance_close p hp R0 M A j e hm hr hl ex ey
     (ex_intro (fun z=>Small j z (ax A)) M sx) (ex_intro (fun z=>Small j z (ay A)) M sy) x y) as (nx & ny & good).
  split;[exact nx|]. split;[exact ny|].
  destruct good as (fx & fy & cx & cy).
  assert (neg:Small 1 (M+e) (fun t=> -ax B t)) by exact (turn_bound _ _ _ _ _ hj fy y cy).
  split.
  - replace (ax B) with (fun t=> - -ax B t) by
      (apply functional_extensionality;intro t;apply Ropp_involutive).
    exact (turn_neg _ _ neg).
  - split;[exact (turn_bound _ _ _ _ _ hj fx x cx)|].
    exact (conj fx (conj fy (conj cx cy))).
Qed.

Lemma balance_scales eps d L R0 (he:0<eps<=1) (hd:eps<=d) (pr:0<R0)
   (sub:L^2/R0<eps) (big:1/eps<L) : 1<=L /\ turn_scales d R0 L.
Proof.
  assert (h:1<eps*L).
  { apply (Rmult_lt_compat_l eps) in big;[|lra].
    replace (eps*(1/eps)) with 1 in big by (field;lra). exact big. }
  assert (pl:0<L) by (apply Rmult_lt_reg_l with eps;nra).
  assert (hl:1<=L) by nra.
  assert (bl:L^2<eps*R0).
  { apply (Rmult_lt_compat_r R0) in sub; [|lra].
    now replace (L^2/R0*R0) with (L^2) in sub by (field;lra). }
  assert (lr:L/R0<eps).
  { apply Rmult_lt_reg_r with R0;[lra|]. replace (L/R0*R0) with L by (field;lra). nra. }
  split;[exact hl|]. unfold turn_scales. split;[exact pr|]. split;[exact pl|]. split.
  - apply Rmult_lt_reg_r with L;[lra|]. rewrite Rinv_l by lra. nra.
  - split;[lra|]. replace (L^3/R0^2) with ((L^2/R0)*(L/R0)) by (field;lra).
    assert (0<L^2/R0) by (apply Rdiv_lt_0_compat;nra).
    pose proof (Rmult_lt_compat_l _ _ _ H lr). nra.
Qed.

Lemma balance_time p (hp:(2<=p)%nat) M T0 d e (hm:1<=M) (pd:0<d) (pe:0<e) :
    exists T,T0<T /\ let R0:=(1+normalized p)*T in
      let W:=launchL p R0 in
      1<=W /\ turn_scales d R0 W /\ launchC (normalized p) M<=R0 /\
      launchC (normalized p) M/launchH p R0<=e /\
      2*launchC (normalized p) M*M/(launchH p R0)^p<=e.
Proof.
  set (eps:=Rmin (Rmin 1 d) e).
  assert (t:0<eps<=1 /\ eps<=d /\ eps<=e) by
    (unfold eps,Rmin;repeat destruct Rle_dec;lra).
  pose proof (normalized_range _ hp) as hv.
  destruct (launch_decay _ hp _ hv M hm eps ltac:(lra)) as (N & pn & bound).
  destruct (launch_size _ _ _ hv hm pn) as (_ & pc & _).
  set (T:=Rmax N (T0+1)).
  assert (late:N<=T /\ T0<T) by (unfold T,Rmax;destruct Rle_dec;lra).
  exists T. split;[lra|]. intros R0 W.
  assert (hr:N<=R0) by (unfold R0;nra).
  destruct (bound R0 hr) as (x & y & sub & big).
  destruct (balance_scales eps d W R0 (proj1 t) ltac:(lra) ltac:(lra) sub big) as [l s].
  split;[exact l|]. split;[exact s|]. split;[lra|]. split;lra.
Qed.

Lemma balance_label p T R1 s a b H t A B
    (move:forall u,0<=u<=1 ->
      let R0:=(1+normalized p)*T in let C:=balance_arc p R0 A in
      survives (normalized p) t H (R0+ax C u,launchL p R0*ay C u)
        (similarity s a b (R1+ax B u,ay B u))) :
    launch_pair p T R1 s (-a) (-b) (similar_path 1 (-1) 0 H) (1*t) A B.
Proof.
  intros u hu.
  set (R0:=(1+normalized p)*T). set (C:=balance_arc p R0 A).
  pose proof (similar_survivor 1 (-1) 0 Rlt_0_1 ltac:(ring) _ _ _ _ _ (move u hu)) as surv.
  replace (launch_position p 1 T A u) with
     (similarity 1 (-1) 0 (R0+ax C u,launchL p R0*ay C u)).
  - replace (similarity s (-a) (-b) (R1+ax B u,ay B u)) with
        (similarity 1 (-1) 0 (similarity s a b (R1+ax B u,ay B u)))
        by (unfold similarity;cbn [fst snd];f_equal;ring).
    exact surv.
  - unfold launch_position,C,balance_arc,similarity. fold R0. cbn [ax ay fst snd].
    f_equal;[ring|field;apply Rgt_not_eq,exp_pos].
Qed.

Theorem swap_balancing (swap:forall p,(2<=p)%nat -> SwapMotion p) : Balancing.
Proof.
  intros p hp L reg T0 D e pe.
  destruct (shift_reference _ _ reg) as (M & hm & box).
  destruct (swap p hp (M+e/2) ltac:(lra) D (e/2) ltac:(lra)) as (d & pd & act).
  destruct (balance_time p hp M T0 d (e/2) hm pd ltac:(lra))
      as (T & late & hl & scales & hr & ex & ey).
  set (R0:=(1+normalized p)*T) in *.
  destruct (act R0 (launchL p R0) scales)
      as (R1 & s & a & b & F & H & t & high & ps & unit & adm & cont & move).
  set (K:=fun A=>F (balance_arc p R0 A)).
  exists T,R1,(map K L),s,(-a),(-b),(similar_path 1 (-1) 0 H),(1*t).
  split;[exact late|]. split;[exact high|]. split;[exact ps|]. split;[nra|].
  split;[exact (similar_admissible 1 (-1) 0 Rlt_0_1 ltac:(ring) _ _ adm)|]. split.
  - intros x hx. apply similar_continuity,cont. rewrite Rdiv_1_r. lra.
  - assert (matchA:forall A,In A L ->
        arc_close (p+3) e A (K A) /\
        launch_pair p T R1 s (-a) (-b) (similar_path 1 (-1) 0 H) (1*t) A (K A)).
    { intros A ha. destruct (box A ha) as [sx sy].
      destruct (balance_input p hp _ _ A (p+3) (e/2) ltac:(lia) hm hr hl ex ey sx sy)
        as (fx & fy & bx & by0 & near).
      destruct (move _ (p+3)%nat ltac:(lia) fx fy bx by0) as [land surv].
      split;[exact (arc_chain _ _ _ _ _ near land)|].
      apply balance_label. exact surv. }
    clear -matchA. induction L as [|A L ih];[split;constructor|].
    destruct (matchA A (or_introl eq_refl)) as [arc label].
    destruct (ih (fun B h=>matchA B (or_intror h))) as [arcs labels].
    split;constructor;assumption.
Qed.
