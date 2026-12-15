(** Smooth, regular charts on the two sides of a transverse stop, with
    all auxiliary points distinguished from genuine surviving labels. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export StopParam StopChart.
Local Open Scope R_scope.

Definition StopCompletion (p:nat) (C:Family) (r:R) :=
  exists (P:Path) a delta,0<a<1 /\ 0<delta /\ P a=(r,0) /\
    (forall x,Rabs(x-a)<delta -> x<>a -> Y P x<>0) /\
    forall s,s*s=1 -> exists (q:R->R) (Q:Path),
      q (1/2)=a /\ (forall n,Corder n q) /\
      SmoothEnd p s (fun t=>P (q t)) Q /\
      (forall t,1/2<t<1 -> C (P (q t)) /\
         Q t=endAfter p (cutTime p r) (P (q t)) /\
         postWait p (cutTime p r) C (Q t)) /\
      (forall x,Rabs(x-a)<delta -> 0<s*Y P x -> exists t,1/2<t<1 /\ q t=x).

Theorem smooth_stop p (hp:(2<=p)%nat) C (good:GoodFamily 0 C) r
    (hr:0<r) (hit:C (r,0)) : StopCompletion p C r.
Proof.
  destruct (stop_param _ good _ hr hit p hp)
    as [P [a [e [delta [q [ha [he [hd [at0 [side cov]]]]]]]]]].
  exists P,a,delta. split; [exact ha|]. split; [exact hd|]. split; [exact at0|].
  split; [intros x hx; exact (proj1 (cov x hx))|].
  intros s hs. destruct (side s hs) as [mid [dx [dy [sm ok]]]].
  set (A:=fun t=>P (q s t)).
  assert (az:A (1/2)=(r,0)) by (unfold A;now rewrite mid).
  assert (endpt:X A (1/2)=r) by (unfold X; now rewrite az).
  assert (yz:Y A (1/2)=0) by (unfold Y; now rewrite az).
  destruct (stop_chart p hp s e hs he A (fun n=>proj1 (proj2 (sm n)))
    (fun n=>proj2 (proj2 (sm n))) (fun t ht=>proj1 (proj2 (proj2 (ok t ht))))
    yz dx dy (fun t ht=>proj2 (proj2 (proj2 (ok t ltac:(lra))))))
      as [Q smooth].
  exists (q s),Q. split; [exact mid|]. split; [intro n;exact (proj1 (sm n))|].
  split; [exact smooth|]. split; [|intros x hx;exact (proj2 (cov _ hx) s hs)].
  intros t ht. destruct (proj2 (proj2 (proj2 smooth)) t ht) as [nz eq].
  rewrite endpt in eq. pose proof (proj1 (proj2 (ok t ltac:(lra)))) as mem.
  split; [exact mem|]. split; [exact eq|].
  apply (proj2 (postWait_iff _ hp _ (Rlt_le _ _ (cutTime_pos _ hp _ hr)) C _)).
  exists (A t). split; [exact mem|]. split; [intros [contra _];exact (nz contra)|exact eq].
Qed.
