(** The smooth completion after the unit range increment, on one side
    of a cut. The parameter t may cross an auxiliary value t0 where
    A(t0)=0. The physical formula is used only where A>0. As inputs
    we require a smooth scale A and an extension r of the ratio B/A. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Import Model Waiting Geometry Offset ChartLimit
  InverseSmooth CutLimits Curved SignedChart.
Local Open Scope R_scope.

Definition wait_land p s A r : Point :=
  let a := A + 1/unit_range p r in let k := Finv p r in
  (cx p a k, s*cy p a k).

Lemma wait_land_physical p (hp:(2<=p)%nat) s (hs:s*s=1) A B (ha:0<A) :
  radial 1 (chart_offset p s A B) = wait_land p s A (B/A).
Proof.
  pose proof (unit_range_pos p hp (B/A)) as h.
  unfold radial, chart_offset, wait_land. cbn [fst snd].
  rewrite (signed_range p hp _ hs _ ha).
  assert (e:(1+1/(A*unit_range p (B/A)))*A = A+1/unit_range p (B/A))
    by (field;lra).
  rewrite <- e. unfold cx,cy,Rdiv. f_equal; ring.
Qed.

Lemma wait_land_end p (hp:(2<=p)%nat) s (hs:s*s=1) :
  wait_land p s 0 0 = cut_end (normalized p) s.
Proof.
  set (k:=Finv p 0). set (N:=unit_range p 0).
  set (x:=cx p 1 k). set (y:=s*cy p 1 k).
  pose proof (unit_range_pos p hp 0) as hn. fold N in hn.
  pose proof (Finv_pos p hp 0) as hk. fold k in hk.
  assert (norm:length x y=N).
  { unfold x,y,k. rewrite (signed_range p hp _ hs _ Rlt_0_1). unfold N. ring. }
  assert (eqx:x/N= -normalized p).
  { pose proof (chart_B p hp 1 k Rlt_0_1 hk) as b.
    unfold straightB in b. unfold k in b. rewrite Finv_right in b by exact hp.
    change (x+normalized p*N=1*0) in b.
    replace x with (-normalized p*N) by lra. field. lra. }
  assert (sy:0<=s*y).
  { unfold y,cy. rewrite <- Rmult_assoc,hs. pose proof (pow_lt k (p-1) hk). lra. }
  pose proof (cut_components s x y hs sy ltac:(lra)) as eqy.
  rewrite norm,eqx in eqy. replace ((-normalized p)^2) with (normalized p^2) in eqy by ring.
  unfold cut_end. rewrite eqy,<-eqx.
  unfold wait_land. fold N k. unfold x,y,cx,cy,Rdiv. f_equal;ring.
Qed.

Lemma unit_range_smooth p (hp:(2<=p)%nat) n r (hr:Corder n r) :
    Corder n (fun t=>unit_range p (r t)).
Proof.
  pose proof (Finv_comp_smooth _ hp _ _ hr) as hk.
  assert (form:(fun t=>unit_range p (r t))=
     fun t=>1*(1/Finv p (r t)+(Finv p (r t))^(2*p-1))/2).
  { apply functional_extensionality. intro t. unfold unit_range.
    exact (chart_length p _ _ hp Rlt_0_1 (Finv_pos p hp _)). }
  rewrite form. apply corder_div; [|apply corder_const|intros;lra].
  apply corder_mult; [apply corder_const|].
  apply corder_plus; [|now apply corder_pow].
  apply corder_div; [apply corder_const|exact hk|].
  intros t _. pose proof (Finv_pos p hp (r t)). lra.
Qed.

Definition waiting_chart p s (A r:R->R) : Path := fun t=>wait_land p s (A t) (r t).

Theorem waiting_chart_smooth p (hp:(2<=p)%nat) s n A r (ha:Corder n A) (hr:Corder n r) :
    Corder n (X (waiting_chart p s A r)) /\ Corder n (Y (waiting_chart p s A r)).
Proof.
  assert (hs:Corder n (fun t=>A t+1/unit_range p (r t))).
  { apply corder_plus; [exact ha|]. apply corder_div; [apply corder_const|now apply unit_range_smooth|].
    intros t _. pose proof (unit_range_pos p hp (r t)). lra. }
  destruct (landing_smooth p hp _ _ _ hs hr) as [hx hy].
  exact (conj hx (corder_mult _ _ _ (corder_const n s) hy)).
Qed.

(** Squaring the radius gives a global identity even on the artificial
    continuation to negative values of A. *)
Lemma wait_land_norm2 p (hp:(2<=p)%nat) s (hs:s*s=1) A r :
    norm2 (fst (wait_land p s A r)) (snd (wait_land p s A r)) =
       (A*unit_range p r+1)^2.
Proof.
  set (N:=unit_range p r). set (k:=Finv p r).
  pose proof (unit_range_pos p hp r) as hn. fold N in hn.
  assert (norm:norm2 (cx p 1 k) (s*cy p 1 k)=N^2).
  { rewrite <-range_sq.
    replace (range (cx p 1 k) (s*cy p 1 k)) with
      (length (cx p 1 k) (s*cy p 1 k)) by
       (unfold range,length,length2,norm2;f_equal;ring).
    unfold k. rewrite (signed_range p hp _ hs _ Rlt_0_1),Rmult_1_l. reflexivity. }
  unfold wait_land. cbn [fst snd]. fold N k.
  transitivity ((A+1/N)^2*norm2 (cx p 1 k) (s*cy p 1 k)).
  - unfold cx,cy,norm2,Rdiv. ring.
  - rewrite norm. field. lra.
Qed.

(** The completed curve has positive radial derivative at the
    contact parameter, hence its tangent cannot vanish there. *)
Theorem waiting_chart_regular p (hp:(2<=p)%nat) s (hs:s*s=1) A r
    (ha:Corder 1 A) (hr:Corder 1 r) t (ht:0<t<1)
    (h0:A t=0) (d:R) (hd:0<d) (da:derivable_pt_lim A t d) :
    let P:=waiting_chart p s A r in
    derivable_pt_lim (fun u=>length (X P u) (Y P u)) t (d*unit_range p (r t)) /\
    0<d*unit_range p (r t) /\
    exists x y, Velocity P t x y /\ 0<x*x+y*y.
Proof.
  cbv zeta. set (P:=waiting_chart p s A r).
  destruct (waiting_chart_smooth p hp s 1 A r ha hr)
    as [[_ [x [hx _]]] [_ [y [hy _]]]].
  specialize (hx t ht). specialize (hy t ht).
  change (derivable_pt_lim (X P) t (x t)) in hx.
  change (derivable_pt_lim (Y P) t (y t)) in hy.
  pose proof (unit_range_pos p hp (r t)) as hn.
  assert (pos:0<d*unit_range p (r t)) by nra.
  set (q:=fun u=>A u*unit_range p (r u)+1).
  assert (e:forall u,norm2 (X P u) (Y P u)=(q u)^2).
  { intro u. exact (wait_land_norm2 _ hp _ hs _ _). }
  assert (qt:q t=1) by (unfold q;rewrite h0;ring).
  assert (one:range (X P t) (Y P t)=1).
  { unfold range. rewrite e,qt,sqrt_pow2; lra. }
  assert (dq:derivable_pt_lim q t (d*unit_range p (r t))).
  { destruct (unit_range_smooth p hp _ _ hr) as [_ [dr [dd _]]].
    pose proof (derivable_pt_lim_plus _ _ _ _ _
      (derivable_pt_lim_mult _ _ _ _ _ da (dd t ht))
      (derivable_pt_lim_const 1 t)) as D.
    rewrite h0,Rmult_0_l,!Rplus_0_r in D. exact D. }
  assert (dsq:derivable_pt_lim (fun u=>norm2 (X P u) (Y P u)) t
      (2*(d*unit_range p (r t)))).
  { eapply (derivable_pt_lim_ext (fun u=>q u*q u)).
    - intro u. rewrite e. ring.
    - pose proof (derivable_pt_lim_mult _ _ _ _ _ dq dq) as D. rewrite qt in D.
      replace (2*(d*unit_range p (r t))) with
        (d*unit_range p (r t)*1+1*(d*unit_range p (r t))) by ring. exact D. }
  pose proof (uniqueness_limite _ _ _ _ dsq (norm2_D _ _ _ _ _ hx hy)) as eq.
  split.
  - eapply (derivable_pt_lim_ext (fun u=>range (X P u) (Y P u))).
    + intro u. unfold range,length,norm2,length2. f_equal. ring.
    + pose proof (range_D _ _ _ _ _ ltac:(rewrite one;lra) hx hy) as D.
      rewrite one in D. unfold Rdiv in D. rewrite Rinv_1,Rmult_1_r in D. replace (d*unit_range p (r t)) with
         (X P t*x t+Y P t*y t) by lra. exact D.
  - split; [exact pos|]. exists (x t),(y t). split; [exact (conj hx hy)|].
    destruct (Req_dec (x t) 0), (Req_dec (y t) 0); nra.
Qed.
