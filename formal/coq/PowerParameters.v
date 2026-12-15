(** A single increasing change of parameter for a finite list of
    earlier hits. At the preimage of each prescribed parameter the
    order is exactly 2p-1. Everywhere else it is one. *)
From Coq Require Import Reals List Psatz Field Classical_Prop.
From Snitch Require Import BackParam BackRoot Shear.
Local Open Scope R_scope.

Definition smooth_substitution (f:R->R) :=
  forall j u,Corder j u -> Corder j (fun t=>f (u t)).

Definition order_at (f:R->R) a (n:nat) :=
  exists g:R->R,smooth_substitution g /\ 0<g a /\
    forall x,f x-f a=(x-a)^n*g x.

Definition increasing_onto (f:R->R) :=
  (forall x y,x<y -> f x<f y) /\ forall y,exists x,f x=y.

Lemma pos_power_increasing n (hn:(1<=n)%nat) x y (hx:0<=x) (xy:x<y) :
    x^n<y^n.
Proof.
  destruct n as [|n];[lia|]. cbn [pow].
  pose proof (pow_incr x y n ltac:(lra)). pose proof (pow_lt y n ltac:(lra)).
  nra.
Qed.

Definition insert_power p b (x:R) := b+x^(2*p-1).

Lemma power_bijection p (hp:(2<=p)%nat) b : increasing_onto (insert_power p b).
Proof.
  assert (hn:(1<=2*p-1)%nat) by lia. unfold increasing_onto,insert_power. split.
  - intros x y xy. apply Rplus_lt_compat_l.
    destruct (Rle_dec 0 x);[now apply pos_power_increasing|].
    assert (neg:x^(2*p-1)<0).
    { pose proof (pow_lt (-x) (2*p-1) ltac:(lra)).
      rewrite (back_power_odd p hp x) in H. lra. }
    destruct (Rle_dec 0 y);[pose proof (pow_le _ (2*p-1) r);lra|].
    pose proof (pos_power_increasing _ hn (-y) (-x) ltac:(lra) ltac:(lra)).
    rewrite !back_power_odd in H by lia. lra.
  - intro y. destruct (Rtotal_order y b) as [lt|[eq|gt]].
    + exists (-Rpower (b-y) (1/INR (2*p-1))).
      rewrite (back_power_odd p hp), (br_power _ hn) by lra. lra.
    + exists 0. rewrite pow_i by lia. lra.
    + exists (Rpower (y-b) (1/INR (2*p-1))). rewrite (br_power _ hn) by lra. lra.
Qed.

Lemma subst_insert p b : smooth_substitution (insert_power p b).
Proof.
  intros j u hu. unfold insert_power. apply corder_plus;[apply corder_const|].
  apply corder_pow;exact hu.
Qed.

Lemma subst_divided n a : smooth_substitution (fun t=>divided n (t-a) a).
Proof.
  intros j u hu. induction n;[exact (corder_const _ 0)|].
  cbn [divided]. apply corder_plus.
  - apply corder_pow,corder_plus; [apply corder_const|].
    apply corder_minus; [exact hu|apply corder_const].
  - apply corder_mult;[apply corder_const|exact IHn].
Qed.

Lemma divided_strict p (hp:(2<=p)%nat) a (ha:a<>0) :
    0<divided (2*p-1) (a-a) a.
Proof.
  replace (2*p-1)%nat with (S (2*(p-1))) by lia.
  rewrite Rminus_diag,divided_limit,pow_mult.
  apply Rmult_lt_0_compat; [apply lt_0_INR;lia|apply pow_lt;nra].
Qed.

Lemma order_inherited p (hp:(2<=p)%nat) b f u k (hu:u<>0)
    (old:order_at f (insert_power p b u) k) :
    order_at (fun x=>f (insert_power p b x)) u k.
Proof.
  destruct old as (g & sm & pos & exact_order).
  exists (fun x=>divided (2*p-1) (x-u) u ^ k * g (insert_power p b x)).
  split.
  - intros j w hw. apply corder_mult.
    + apply corder_pow. exact (subst_divided _ _ j _ hw).
    + exact (sm j _ (subst_insert p b j w hw)).
  - split;[apply Rmult_lt_0_compat;[apply pow_lt;now apply divided_strict|exact pos]|].
    intro x. rewrite exact_order.
    replace (insert_power p b x-insert_power p b u) with
      ((x-u)*divided (2*p-1) (x-u) u).
    + rewrite Rpow_mult_distr. ring.
    + rewrite divided_mul. replace (u+(x-u)) with x by ring. unfold insert_power. ring.
Qed.

Lemma order_new p (hp:(2<=p)%nat) b f (old:order_at f b 1) :
    order_at (fun x=>f (insert_power p b x)) 0 (2*p-1).
Proof.
  destruct old as (g & sm & pos & exact_order).
  exists (fun x=>g (insert_power p b x)).
  split; [intros j w hw;exact (sm j _ (subst_insert p b j w hw))|].
  assert (e:insert_power p b 0=b) by (unfold insert_power;rewrite pow_i by lia;ring).
  rewrite e. split; [exact pos|].
  intro x. rewrite exact_order,pow_1,Rminus_0_r. unfold insert_power.
  replace (b+x^(2*p-1)-b) with (x^(2*p-1)) by ring. reflexivity.
Qed.

Theorem simultaneous_powers p (hp:(2<=p)%nat) (hits:list R) :
  exists q:R->R, smooth_substitution q /\ increasing_onto q /\
    forall t,(In (q t) hits -> order_at q t (2*p-1)) /\
             (~In (q t) hits -> order_at q t 1).
Proof.
  induction hits as [|a L ih].
  - exists id. split; [intros j u hu;exact hu|].
    split; [split;[intros;assumption|intro y;now exists y]|].
    intro t. split; [contradiction|]. intros _. exists (fun _=>1).
    split; [intros j u hu;apply corder_const|]. split;[lra|intro x;unfold id;ring].
  - destruct ih as (f & sf & (mono & onto) & orders).
    destruct (classic (In a L)) as [again|fresh].
    + exists f. split; [exact sf|]. split; [now split|].
      intro t. destruct (orders t) as [yes no]. split.
      * intros [e|mem]; apply yes;[now rewrite <-e|exact mem].
      * intro h. apply no. intro mem. apply h. now right.
    + destruct (onto a) as [b fb].
      set (h:=insert_power p b).
      destruct (power_bijection p hp b) as [up all].
      exists (fun x=>f (h x)). split.
      * intros j w hw. exact (sf j _ (subst_insert p b j w hw)).
      * split.
        -- split; [intros x y xy;apply mono,up,xy|].
           intro z. destruct (onto z) as [y fy]. destruct (all y) as [x hx].
           exists x. unfold h. now rewrite hx.
        -- intro t. destruct (Req_dec t 0) as [->|nz].
           ++ assert (e:h 0=b) by (unfold h,insert_power;rewrite pow_i by lia;ring).
              split.
              ** intros _. apply (order_new p hp b f). apply (proj2 (orders b)).
                 now rewrite fb.
              ** intro bad. exfalso. apply bad. left. now rewrite e.
           ++ assert (ne:a<>f (h t)).
              { assert (z:h 0=b) by (unfold h,insert_power;rewrite pow_i by lia;ring).
                rewrite <-fb,<-z. destruct (Rtotal_order t 0) as [lt|[eq|gt]].
                - pose proof (mono (h t) (h 0) (up _ _ lt)). lra.
                - contradiction.
                - pose proof (mono (h 0) (h t) (up _ _ gt)). lra. }
              split.
              ** intros [bad|mem]; [contradiction|].
                 apply (order_inherited p hp b f t _ nz). now apply (proj1 (orders (h t))).
              ** intro bad. apply (order_inherited p hp b f t _ nz).
                 apply (proj2 (orders (h t))). intro mem. apply bad. now right.
Qed.

From Snitch Require Import DivideInterior.

Lemma order_linear q t (ht:0<t<1) (h:order_at q t 1) :
    exists d,0<d /\ derivable_pt_lim q t d.
Proof.
  destruct h as (g & sm & pos & formula).
  assert (cg:Corder 1 g) by exact (sm 1%nat id (rational_smooth _ _ rat_id)).
  destruct (proj2 cg) as [d [der _]].
  exists (g t). split;[exact pos|].
  eapply (derivable_pt_lim_ext (fun x=>q t+(x-t)*g x)).
  - intro x. specialize (formula x). rewrite pow_1 in formula. lra.
  - pose proof (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_id t)
      (derivable_pt_lim_const t t)) as sub.
    pose proof (derivable_pt_lim_mult (fun x=>x-t) g _ _ _ sub (der _ ht)) as mul.
    pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const (q t) t) mul) as D.
    cbv beta in D. rewrite Rminus_diag,Rminus_0_r,Rmult_0_l,Rmult_1_l,Rplus_0_r,Rplus_0_l in D.
    exact D.
Qed.

Lemma affine_order q a h t k (ph:0<h) (ok:order_at q (a+h*t) k) :
    order_at (fun x=>q (a+h*x)) t k.
Proof.
  destruct ok as (g & sm & pos & fact).
  exists (fun x=>h^k*g (a+h*x)). split.
  - intros j u hu. apply corder_mult;[apply corder_const|].
    apply sm. apply corder_plus; [apply corder_const|].
    apply corder_mult;[apply corder_const|exact hu].
  - split;[apply Rmult_lt_0_compat;[now apply pow_lt|assumption]|].
    intro x. rewrite fact. replace (a+h*x-(a+h*t)) with (h*(x-t)) by ring.
    rewrite Rpow_mult_distr. ring.
Qed.

Theorem power_interval p (hp:(2<=p)%nat) hits l r (hl:0<l) (lr:l<r) (hr:r<1) :
  exists q:R->R,(forall n,Corder n q) /\ increasing_onto q /\
    q 0=l /\ q 1=r /\
    (forall t,0<t<1 -> 0<q t<1) /\
    (forall x,l<=x<=r -> exists t,0<=t<=1 /\ q t=x) /\
    (forall t,0<t<1 -> ~In (q t) hits -> exists d,0<d /\ derivable_pt_lim q t d) /\
    forall t,In (q t) hits -> order_at q t (2*p-1).
Proof.
  destruct (simultaneous_powers p hp hits) as (f & sm & (up & onto) & ord).
  destruct (onto l) as (a & al), (onto r) as (b & br).
  assert (ab:a<b).
  { destruct (Rtotal_order a b) as [lt|[eq|gt]];[exact lt|subst;lra|].
    pose proof (up b a gt). lra. }
  set (h:=b-a). assert (ph:0<h) by (unfold h;lra).
  set (q:=fun x=>f (a+h*x)).
  assert (first:q 0=l) by (unfold q;now rewrite Rmult_0_r,Rplus_0_r).
  assert (last:q 1=r) by (unfold q,h;replace (a+(b-a)*1) with b by ring;exact br).
  assert (mono:forall x y,x<y -> q x<q y).
  { intros x y xy. apply up. nra. }
  assert (all:forall y,exists x,q x=y).
  { intro y. destruct (onto y) as [x eq]. exists ((x-a)/h).
    unfold q. replace (a+h*((x-a)/h)) with x by (field;lra). exact eq. }
  exists q. split.
  - intro j. apply sm. apply corder_plus; [apply corder_const|].
    apply corder_mult; [apply corder_const|exact (rational_smooth _ _ rat_id)].
  - split;[now split|]. split;[exact first|]. split;[exact last|]. split.
    + intros t [lo hi]. pose proof (mono _ _ lo). pose proof (mono _ _ hi). lra.
    + split.
      * intros x hx. destruct (all x) as [t eq]. exists t. split; [|exact eq].
        split;apply Rnot_lt_le; intro bad; pose proof (mono _ _ bad);lra.
      * split.
        -- intros t ht out. apply (order_linear _ _ ht),affine_order; [exact ph|].
           apply (proj2 (ord _)). exact out.
        -- intros t atHit. apply affine_order; [exact ph|]. now apply (proj1 (ord _)).
Qed.

(** At a transverse hit, the signed ordinate after the common change
    of parameter is an odd power times a smooth nonvanishing factor. *)
Theorem transverse_power q t k y d
    (smooth:forall j,Corder j q) (inside:forall u,0<u<1 -> 0<q u<1)
    (order:order_at q t k) (ht:0<t<1) (sy:forall j,Corder j y)
    (zero:y (q t)=0) (der:derivable_pt_lim y (q t) d) (nz:d<>0) :
    exists g, (forall j,Corder j g) /\ 0<d*g t /\
        forall u,0<u<1 -> y (q u)=(u-t)^k*g u.
Proof.
  destruct order as (h & sh & ph & eq).
  destruct (divide_interior y (q t) sy (inside t ht)) as (a & sa & fact & da).
  exists (fun u=>h u*a (q u)). split.
  - intro j. apply corder_mult.
    + exact (sh j id (rational_smooth _ _ rat_id)).
    + exact (corder_comp j a q (sa j) (smooth j) inside).
  - split.
    + rewrite (uniqueness_limite _ _ _ _ da der).
      replace (d*(h t*d)) with (h t*(d*d)) by ring.
      apply Rmult_lt_0_compat; [exact ph|nra].
    + intros u hu. specialize (fact (q u) (inside u hu)).
      rewrite zero,Rminus_0_r,eq in fact. rewrite fact. ring.
Qed.
