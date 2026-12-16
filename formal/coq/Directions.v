(** The original circle game expressed using only real coordinates,
    elementary functions and derivatives in the statement. The path
    and finite deadline are fixed before the initial angle. The
    outward equation is imposed only while the separation is positive. *)
From Coq Require Import Reals Psatz.
From Snitch Require Import Circle.
Local Open Scope R_scope.

Theorem all_directions (d v:R) (hd:0<d) (hv:0<v<1) :
  exists (T:R) (H:R->R*R),0<=T /\ H 0=(0,0) /\
    (forall s t,0<=s<=t -> t<=T ->
      (fst (H t)-fst (H s))^2+(snd (H t)-snd (H s))^2 <=(t-s)^2) /\
    forall a:R,exists (S:R->R*R) (b:R),0<b<=T /\
      S 0=(d*cos a,d*sin a) /\ S b=H b /\
      (forall t,0<=t<b -> S t<>H t) /\
      (forall t,0<=t<=b -> continuity_pt (fun u=>fst (S u)) t /\
                              continuity_pt (fun u=>snd (S u)) t) /\
      (forall t,0<t<b ->
         let x:=fst (S t)-fst (H t) in
         let y:=snd (S t)-snd (H t) in
         let r:=sqrt (x*x+y*y) in
         0<r /\ derivable_pt_lim (fun u=>fst (S u)) t (v*x/r) /\
                derivable_pt_lim (fun u=>snd (S u)) t (v*y/r)).
Proof.
  destruct (circle_exact_capture _ _ hd hv) as (T & H & (start & tpos & speed) & hit).
  exists T,H. refine (conj tpos (conj start (conj _ _))).
  - intros s t [hs st] ht. specialize (speed s t hs st ht).
    unfold sqdist,length2 in speed. nra.
  - intro a. assert (mem:circle d (d*cos a,d*sin a)).
    { unfold circle,sqdist,length2,origin. cbn [fst snd]. rewrite !Rminus_0_r.
      pose proof (sin2_cos2 a) as eq. unfold Rsqr in eq.
      replace (d*cos a*(d*cos a)+d*sin a*(d*sin a)) with
        (d^2*(sin a*sin a+cos a*cos a)) by ring. rewrite eq. ring. }
    destruct (hit _ mem) as (S & b & le & (ini & pb & ct & ne & eq & endp) & rest).
    assert (pos:0<b).
    { destruct (Req_dec b 0) as [->|nz];[|lra].
      apply False_rect. apply (circle_nonzero d hd).
      change (circle d origin). rewrite <-start,<-endp,ini. exact mem. }
    exists S,b. refine (conj (conj pos le) (conj ini (conj endp (conj ne (conj ct _))))).
    intros t ht x y r. split;[|exact (eq t ht)].
    unfold r. apply sqrt_lt_R0.
    destruct (Req_dec x 0) as [zx|nx];[|nra].
    assert (ny:y<>0).
    { intro zy. apply (ne t ltac:(lra)). unfold x in zx. unfold y in zy.
      destruct (S t), (H t). cbn [fst snd] in *. f_equal; lra. }
    nra.
Qed.
