(** A variable transverse factor and either inward orientation at a
    stopped endpoint. Positive order-p contact supplies a regular
    endpoint chart on a two-sided open neighborhood. Only the inner
    side of this chart represents surviving trajectories. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export OrdinaryMotion StopChart.
From Snitch Require Import SegmentInverse.
Local Open Scope R_scope.

Lemma variable_scale p (hp:(2<=p)%nat) s e (hs:s*s=1)
    (he:forall t,0<t<1 -> 0<e t) (ce:forall n,Corder n e) X Y
    (hx:forall n,Corder n X) (hy:forall n,Corder n Y)
    (px:forall t,0<t<1 -> 0<X t)
    (form:forall t,1/2<t<1 -> Y t=s*e t*(t-1/2)^p) :
    exists a A:R->R, (forall n,Corder n a) /\
      (forall t,0<t<1 -> 0<a t) /\
      (forall t,A t=(t-1/2)*a t) /\ (forall n,Corder n A) /\
      A (1/2)=0 /\ derivable_pt_lim A (1/2) (a (1/2)) /\
      (forall t,1/2<t<1 -> A t=scaleY p (X t) (Y t) /\ signY (Y t)=s).
Proof.
  set (r:=fun t=>length (X t) (Y t)+X t).
  assert (pos:forall t,0<t<1 -> 0<r t).
  { intros t ht. unfold r,length. pose proof (sqrt_pos (length2 (X t) (Y t))).
    specialize (px t ht). lra. }
  assert (cr:forall n,Corder n r).
  { intro n. exact (corder_plus _ _ _ (corder_length _ _ _ (hx n) (hy n) px) (hx n)). }
  set (a:=fun t=>Rpower (e t) (1/INR p)*Rpower (r t) (normalized p)).
  assert (ca:forall n,Corder n a).
  { intro n. exact (corder_mult _ _ _ (corder_rpower n _ _ (ce n) he)
       (corder_rpower n (normalized p) r (cr n) pos)). }
  set (A:=fun t=>(t-1/2)*a t).
  exists a,A. split; [exact ca|]. split.
  - intros t _. unfold a,Rpower. apply Rmult_lt_0_compat;apply exp_pos.
  - split; [intro t;reflexivity|]. split.
    + intro n. exact (corder_mult _ _ _
        (corder_minus n _ _ (rational_smooth n _ rat_id) (corder_const n (1/2))) (ca n)).
    + split; [unfold A;ring|]. split.
      * destruct (ca 1%nat) as [_ [da [d _]]].
        pose proof (derivable_pt_lim_mult _ _ _ _ _
          (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_id (1/2))
             (derivable_pt_lim_const (1/2) (1/2))) (d (1/2) ltac:(lra))) as h.
        unfold minus_fct, id, fct_cte in h.
        replace ((1-0)*a (1/2)+(1/2-1/2)*da (1/2)) with (a (1/2)) in h by ring.
        exact h.
      * intros t ht.
        destruct (powered_side_root p hp s (e t) (t-1/2) hs
          (he t ltac:(lra)) ltac:(lra)) as [root sg].
        split.
        -- unfold A,a,r,scaleY. rewrite (form t ht),root. ring.
        -- now rewrite (form t ht).
Qed.

Lemma variable_stop_chart p (hp:(2<=p)%nat) s e (hs:s*s=1)
    (he:forall t,0<t<1 -> 0<e t) (ce:forall n,Corder n e)
    (P:Path) (hx:forall n,Corder n (X P)) (hy:forall n,Corder n (Y P))
    (px:forall t,0<t<1 -> 0<X P t) (yz:Y P (1/2)=0)
    (dx:derivable_pt_lim (X P) (1/2) 0) (dy:derivable_pt_lim (Y P) (1/2) 0)
    (form:forall t,1/2<t<1 -> Y P t=s*e t*(t-1/2)^p) :
  exists Q,SmoothEnd p s P Q.
Proof.
  destruct (variable_scale p hp s e hs he ce _ _ hx hy px form)
    as [a [A [ca [pa [eA [cA [zA [dA phys]]]]]]]].
  destruct (stop_B p hp _ _ hx hy px yz dx dy) as [g [cg [zg eq]]].
  set (u:=fun t=>g t/a t).
  assert (cu:forall n,Corder n u).
  { intro n. apply corder_div; [apply cg|apply ca|].
    intros t ht. specialize (pa t ht). lra. }
  assert (zu:u (1/2)=0) by (unfold u; rewrite zg;unfold Rdiv;ring).
  exists (waiting_chart p s A u).
  split; [unfold waiting_chart; rewrite zA,zu; exact (wait_land_end p hp s hs)|].
  split; [intro n; apply waiting_chart_smooth;auto|]. split.
  - exact (proj2 (proj2 (waiting_chart_regular p hp s hs A u (cA 1%nat)
      (cu 1%nat) (1/2) ltac:(lra) zA (a (1/2)) (pa (1/2) ltac:(lra)) dA))).
  - intros t ht. assert (nz:Y P t<>0).
    { rewrite (form t ht). pose proof (pow_lt (t-1/2) p ltac:(lra)).
      specialize (he t ltac:(lra)).
      apply Rmult_integral_contrapositive. split; nra. }
    split; [exact nz|]. destruct (phys t ht) as [scale sign].
    unfold endAfter,runEnd,waiting_chart. change (fst (P t)) with (X P t).
    change (snd (P t)) with (Y P t).
    destruct (Req_EM_T (Y P t) 0);[contradiction|].
    rewrite sign,<-scale,wait_land_physical by
      (try assumption;rewrite scale;apply scaleY_pos).
    rewrite eq,eA by lra. unfold u. f_equal. field.
    specialize (pa t ltac:(lra)). split;lra.
Qed.

Lemma signed_center_around P h s a j
    (ha:0<a<1) (hj:j*j=1)
    (sm:forall n,Corder n (X P) /\ Corder n (Y P))
    (px:0<X P a) (sh:forall n,Corder n h) (ph:0<s*h a) :
    exists k,0<k /\ forall t,0<t<1 ->
      let z:=centered_label a (j*k) t in
      0<z<1 /\ 0<X P z /\ 0<s*h z.
Proof.
  assert (cf:continuity_pt (fun t=>s*h t) a)
    by exact (continuity_pt_scal _ s _ (corder_cont _ _ (sh O) _ ha)).
  destruct (centered_positive_pair (X P) (fun t=>s*h t) a ha
      (corder_cont _ _ (proj1 (sm O)) _ ha) cf px ph) as [k [pk ok]].
  exists k. split;[exact pk|]. intros t ht. cbv zeta.
  assert (j=1 \/ j= -1) by nra. destruct H;subst.
  - rewrite Rmult_1_l. exact (ok t ht).
  - replace (centered_label a (-1*k) t) with (centered_label a k (1-t))
      by (unfold centered_label;field).
    apply ok; lra.
Qed.

Lemma local_inverse_chart F (a j k:R) (ph:0<k) (hj:j*j=1)
    (sm:forall n,Corder n (X F) /\ Corder n (Y F))
    (reg:exists u v,Velocity F (1/2) u v /\ 0<u*u+v*v) :
  let Q:=fun t=>F (1/2+(j/k)*(t-a)) in
  (exists u v,Velocity Q a u v /\ 0<u*u+v*v) /\
  (forall t,Rabs(t-a)<k/4 -> forall n,exists b,0<b /\ path_extension n Q t b).
Proof.
  intro Q. split.
  - destruct reg as [u [v [[vx vy] pos]]].
    assert (ev:Velocity F (1/2+(j/k)*(a-a)) u v).
    { rewrite Rminus_diag,Rmult_0_r,Rplus_0_r. exact (conj vx vy). }
    exists (u*(j/k)),(v*(j/k)).
    split.
    + pose proof (seg_affine (1/2) (j/k) a a) as d.
      split; [exact (derivable_pt_lim_comp _ _ _ _ _ d (proj1 ev))
             |exact (derivable_pt_lim_comp _ _ _ _ _ d (proj2 ev))].
    + replace (u*(j/k)*(u*(j/k))+v*(j/k)*(v*(j/k))) with
        ((u*u+v*v)*((j/k)^2)) by ring.
      apply Rmult_lt_0_compat; [exact pos|].
      replace ((j/k)^2) with (1/(k*k)) by (field_simplify_eq;nra).
      apply Rdiv_lt_0_compat;nra.
  - intros t ht n.
    destruct (wide_extension n _ (1/4) (3/4) (proj1 (sm n)) ltac:(lra) ltac:(lra) ltac:(lra))
      as [G [cg eg]].
    destruct (wide_extension n _ (1/4) (3/4) (proj2 (sm n)) ltac:(lra) ltac:(lra) ltac:(lra))
      as [H [ch eh]].
    exists (k/4-Rabs(t-a)). split; [lra|].
    exists (fun x=>(G (1/2-j/k*a+j/k*x),H (1/2-j/k*a+j/k*x))).
    split; [exact (wide_affine _ _ _ _ cg)|]. split; [exact (wide_affine _ _ _ _ ch)|].
    intros x hx.
    assert (near:Rabs(x-a)<k/4).
    { replace (x-a) with ((x-t)+(t-a)) by ring.
      pose proof (Rabs_triang (x-t) (t-a)). lra. }
    assert (bounds:1/4<=1/2-j/k*a+j/k*x<=3/4).
    { apply Rabs_def2 in near.
      split; apply (Rmult_le_reg_l k); try exact ph;
        replace (k*(1/2-j/k*a+j/k*x)) with (k/2+j*(x-a)) by (field;lra);
        assert (j=1 \/ j= -1) by nra; destruct H0;subst;lra. }
    rewrite eg,eh by exact bounds.
    replace (1/2-j/k*a+j/k*x) with (1/2+j/k*(x-a)) by ring.
    unfold X,Y,Q. symmetry. apply surjective_pairing.
Qed.

(** s is the transverse sign on the inner side, j the inward
    orientation in parameter space. No requirement is made on the
    sign of the factor h away from the endpoint. *)
Theorem endpoint_chart p (hp:(2<=p)%nat) (P:Path) a (ha:0<a<1) s j
    (hs:s*s=1) (hj:j*j=1)
    (sm:forall n,Corder n (X P) /\ Corder n (Y P))
    (px:0<X P a) (yz:Y P a=0) (vel:Velocity P a 0 0)
    h (sh:forall n,Corder n h) (ph:0<s*h a)
    (fact:forall t,0<t<1 -> Y P t=(j*(t-a))^p*h t) :
    exists (Q:Path) d,0<d /\ Q a=cut_end (normalized p) s /\
      (exists u v,Velocity Q a u v /\ 0<u*u+v*v) /\
      (forall t,0<j*(t-a)<d -> Q t=endAfter p (cutTime p (X P a)) (P t)) /\
      (forall t,Rabs(t-a)<d -> forall n,exists b,0<b /\ path_extension n Q t b).
Proof.
  destruct (signed_center_around P h s a j ha hj sm px sh ph) as (k & pk & range).
  set (f:=centered_label a (j*k)).
  assert (inside:forall t,0<t<1 -> 0<f t<1)
     by (intros t ht;exact (proj1 (range t ht))).
  assert (mid:f (1/2)=a) by (unfold f,centered_label;ring).
  assert (cf:forall n,Corder n f).
  { intro n. unfold f,centered_label. apply corder_plus;[apply corder_const|].
    apply corder_mult;[apply corder_const|].
    apply corder_minus; [apply rational_smooth,rat_id|apply corder_const]. }
  set (U:=fun t=>P (f t)).
  pose proof (centered_path_smooth P a (j*k) sm inside) as cu.
  assert (pu:forall t,0<t<1 -> 0<X U t)
    by (intros t ht;exact (proj1 (proj2 (range t ht)))).
  assert (zy:Y U (1/2)=0) by (change (Y P (f (1/2))=0); now rewrite mid).
  assert (base:Velocity P (centered_label a (j*k) (1/2)) 0 0)
    by (fold f; now rewrite mid).
  pose proof (centered_velocity _ _ _ _ _ _ base) as flat.
  rewrite Rmult_0_l in flat.
  set (e:=fun t=>k^p*(s*h (f t))).
  assert (pos:forall t,0<t<1 -> 0<e t).
  { intros t ht. apply Rmult_lt_0_compat; [now apply pow_lt|].
    exact (proj2 (proj2 (range t ht))). }
  assert (ce:forall n,Corder n e).
  { intro n. unfold e. apply corder_mult; [apply corder_const|].
    apply corder_mult; [apply corder_const|].
    exact (corder_comp _ h f (sh n) (cf n) inside). }
  assert (form:forall t,1/2<t<1 -> Y U t=s*e t*(t-1/2)^p).
  { intros t ht. change (Y P (f t)=s*e t*(t-1/2)^p). rewrite (fact _ (inside t ltac:(lra))).
    replace (j*(f t-a)) with (k*(t-1/2)).
    - unfold e. rewrite Rpow_mult_distr.
      replace (s*(k^p*(s*h (f t)))*(t-1/2)^p) with
        (s*s*(k^p*(t-1/2)^p*h (f t))) by ring. rewrite hs. ring.
    - unfold f,centered_label. replace (j*(a+j*k*(t-1/2)-a)) with
        (j*j*(k*(t-1/2))) by ring. rewrite hj. ring. }
  destruct (variable_stop_chart p hp s e hs pos ce U (fun n=>proj1 (cu n))
      (fun n=>proj2 (cu n)) pu zy (proj1 flat) (proj2 flat) form)
    as (F & endpt & smooth & reg & agree).
  destruct (local_inverse_chart F a j k pk hj smooth reg) as [speed ext].
  exists (fun t=>F (1/2+j/k*(t-a))),(k/4).
  split; [lra|]. split; [now rewrite Rminus_diag,Rmult_0_r,Rplus_0_r|].
  split; [exact speed|]. split; [|exact ext].
  intros t ht.
  assert (centered:1/2<1/2+j/k*(t-a)<1).
  { split;apply (Rmult_lt_reg_l k);try exact pk;
      replace (k*(1/2+j/k*(t-a))) with (k/2+j*(t-a)) by (field;lra);lra. }
  replace (X P a) with (X U (1/2)) by
     (change (X P (f (1/2))=X P a);now rewrite mid).
  rewrite (proj2 (agree _ centered)).
  assert (inv:f (1/2+j/k*(t-a))=t).
  { unfold f,centered_label. replace (a+j*k*(1/2+j/k*(t-a)-1/2))
      with (a+j*j*(t-a)) by (field;lra). rewrite hj. ring. }
  unfold U at 2. now rewrite inv.
Qed.
