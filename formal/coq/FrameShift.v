(** Approximate translation by (u,v) by changing the reference centre
    from (r,0) to (r-u,-v), then expressing offsets in its radial frame.
    Physical positions and time do not change. The same frame and
    tolerance work for every piece and every label in the input list. *)
From Coq Require Import Reals Psatz Field List.
From Snitch Require Export WordMotion.
From Snitch Require Import Initial Flatten.
Local Open Scope R_scope.

Definition recenter (u v c d:R) : Map2 :=
  fun x y=>(c*(x+u)+d*(y+v),c*(y+v)+(-d)*(x+u)).

Lemma recenter_exact u v c d r rho
    (unit:c*c+d*d=1) (radius:c*rho=r-u) (height:d*rho= -v) x y :
    (r+x,y)=similarity 1 c d
      (rho+fst (recenter u v c d x y),snd (recenter u v c d x y)).
Proof.
  unfold recenter,similarity. cbn [fst snd]. f_equal.
  - transitivity (c*rho+(c*c+d*d)*(x+u)); [rewrite radius,unit|];ring.
  - transitivity (d*rho+(c*c+d*d)*(y+v)); [rewrite height,unit|];ring.
Qed.

Lemma recenter_coeff c d (unit:c*c+d*d=1) (forward:0<=c) : Rabs (c-1)<=Rabs d.
Proof.
  assert (c<=1) by nra. rewrite Rabs_left1 by lra.
  pose proof (Rabs_pos d). pose proof (Rsqr_abs d). unfold Rsqr in *. nra.
Qed.

Lemma shift_reference j L (reg:regular_data j L) :
    exists M,1<=M /\ forall A,In A L -> Small j M (ax A) /\ Small j M (ay A).
Proof.
  induction L as [|A L ih].
  - exists 1. split; [lra|intros B h;contradiction].
  - destruct (reg A (or_introl eq_refl)) as [[x hx] [y hy]].
    destruct (ih (fun B h=>reg B (or_intror h))) as (M & m & rest).
    pose proof (sm_nonneg _ _ _ hx). pose proof (sm_nonneg _ _ _ hy).
    exists (M+x+y). split; [lra|]. intros B [<-|inside].
    + split; [apply (small_increase _ _ _ _ hx)|apply (small_increase _ _ _ _ hy)];lra.
    + destruct (rest B inside) as [bx by'].
      split; [apply (small_increase _ _ _ _ bx)|apply (small_increase _ _ _ _ by')];lra.
Qed.

Lemma recenter_value M delta c d x y z
    (cx:Rabs (c-1)<=Rabs d) (a:Rabs x<=M) (b:Rabs y<=M) (xz:Rabs (x-z)<=delta) :
    Rabs (c*x+d*y-z)<=delta+Rabs d*(M+M).
Proof.
  replace (c*x+d*y-z) with ((x-z)+((c-1)*x+d*y)) by ring.
  rewrite Rmult_plus_distr_l. eapply Rle_trans; [apply Rabs_triang|].
  apply Rplus_le_compat; [exact xz|].
  eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult.
  apply Rplus_le_compat;apply Rmult_le_compat;try apply Rabs_pos;try apply Rle_refl;assumption.
Qed.

Lemma recenter_norm j f g u v c d (a:finite_norm j f) (b:finite_norm j g) :
    finite_norm j (fun t=>c*(f t+u)+d*(g t+v)).
Proof.
  apply fn_sum;apply fn_mul;try apply fn_constant;apply fn_sum;try apply fn_constant;assumption.
Qed.

Lemma recenter_deriv f u t dx (d:derivable_pt_lim f t dx) :
    derivable_pt_lim (fun z=>f z+u) t dx.
Proof.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ d (derivable_pt_lim_const u t)) as h.
  rewrite Rplus_0_r in h. exact h.
Qed.

Lemma recenter_near j M K delta c d u v f g F G
    (ff:Small (S j) M f) (gg:Small (S j) M g)
    (fa:coord_close delta f F) (ga:coord_close delta g G)
    (cx:Rabs (c-1)<=Rabs d)
    (h: M+delta+Rabs u<=K) (k:M+delta+Rabs v<=K) :
    coord_close (delta+Rabs d*(K+K))
      (fun t=>f t+u) (fun t=>c*(F t+u)+d*(G t+v)).
Proof.
  intros t ht. destruct (fa t ht) as [fx dfx]. destruct (ga t ht) as [gy dgy].
  pose proof (Rabs_pos u). pose proof (Rabs_pos v). split.
  - apply recenter_value; [exact cx| | |].
    + pose proof (proj2 (sm_head _ _ _ ff t ht)).
      pose proof (Rabs_triang_inv (F t) (f t)).
      pose proof (Rabs_triang (F t) u). lra.
    + pose proof (proj2 (sm_head _ _ _ gg t ht)).
      pose proof (Rabs_triang_inv (G t) (g t)).
      pose proof (Rabs_triang (G t) v). lra.
    + replace (F t+u-(f t+u)) with (F t-f t) by ring. exact fx.
  - intros q dq.
    destruct (proj2 ff) as (dx & df & bx), (proj2 gg) as (dy & dg & by').
    rewrite (uniqueness_limite _ _ _ _ dq (recenter_deriv _ u _ _ (df t ht))).
    destruct (dfx _ (df t ht)) as (a & da & ha).
    destruct (dgy _ (dg t ht)) as (b & db & hb).
    exists (c*a+d*b). split.
    + exact (derivable_pt_lim_plus _ _ _ _ _
        (derivable_pt_lim_scal _ _ _ _ (recenter_deriv _ u _ _ da))
        (derivable_pt_lim_scal _ _ _ _ (recenter_deriv _ v _ _ db))).
    + apply recenter_value; [exact cx| | |exact ha].
      * pose proof (proj2 (sm_head _ _ _ bx t ht)).
        pose proof (Rabs_triang_inv a (dx t)). lra.
      * pose proof (proj2 (sm_head _ _ _ by' t ht)).
        pose proof (Rabs_triang_inv b (dy t)). lra.
Qed.

Lemma recenter_arc j M K delta c d u v A B
    (ref:Small (S j) M (ax A) /\ Small (S j) M (ay A))
    (input:arc_close (S j) delta A B) (cx:Rabs (c-1)<=Rabs d)
    (h:M+delta+Rabs u<=K) (k:M+delta+Rabs v<=K) :
    arc_close (S j) (delta+Rabs d*(K+K))
      (image_arc (shift u v) A) (image_arc (recenter u v c d) B).
Proof.
  destruct input as (nbx & nby & bx & by'). destruct ref as [ff gg].
  unfold arc_close,image_arc,recenter,shift. cbn [ax ay fst snd].
  split; [now apply recenter_norm|]. split; [now apply recenter_norm|]. split.
  - exact (recenter_near _ _ _ _ _ _ _ _ _ _ _ _ ff gg bx by' cx h k).
  - rewrite <- Rabs_Ropp at 1.
    exact (recenter_near j M K delta c (-d) _ _ _ _ _ _ gg ff by' bx
        ltac:(now rewrite Rabs_Ropp) k h).
Qed.

Lemma recenter_range u v D delta K (pd:0<delta) :
    exists N,forall r,N<=r ->
    exists rho c d,D<=rho /\ c*c+d*d=1 /\ c*rho=r-u /\ d*rho= -v /\
      Rabs (c-1)<=Rabs d /\ Rabs d*(K+K)<=delta.
Proof.
  exists (u+Rmax D (1+Rabs v*Rabs (K+K)/delta)).
  intros r hr.
  pose proof (Rmax_l D (1+Rabs v*Rabs (K+K)/delta)).
  pose proof (Rmax_r D (1+Rabs v*Rabs (K+K)/delta)).
  assert (pr:0<r-u).
  { assert (0<=Rabs v*Rabs (K+K)/delta).
    { apply Rmult_le_pos; [apply Rmult_le_pos;apply Rabs_pos|left; now apply Rinv_0_lt_compat]. }
    lra. }
  set (rho:=sqrt ((r-u)^2+v^2)).
  assert (sq:rho*rho=(r-u)^2+v^2) by (apply sqrt_def;nra).
  assert (lb:r-u<=rho) by (unfold rho in *;pose proof (sqrt_pos ((r-u)^2+v^2));nra).
  set (c:=(r-u)/rho). set (d:= -v/rho).
  assert (cx:c*rho=r-u) by (unfold c;field;lra).
  assert (dy:d*rho= -v) by (unfold d;field;lra).
  assert (rot:c*c+d*d=1).
  { apply Rmult_eq_reg_r with (rho*rho); [|nra].
    rewrite Rmult_1_l. rewrite (Rmult_plus_distr_r _ _ (rho*rho)).
    replace (c*c*(rho*rho)) with ((c*rho)^2) by ring.
    replace (d*d*(rho*rho)) with ((d*rho)^2) by ring.
    rewrite cx,dy. nra. }
  exists rho,c,d. split; [lra|]. split;[exact rot|].
  split;[exact cx|]. split;[exact dy|]. split.
  - apply recenter_coeff; [exact rot|nra].
  - assert (p:Rabs d*rho=Rabs v).
    { rewrite <- (Rabs_pos_eq rho ltac:(lra)) at 1.
      rewrite <- Rabs_mult,dy,Rabs_Ropp. reflexivity. }
    apply Rmult_le_reg_r with rho; [lra|].
    replace (Rabs d*(K+K)*rho) with (Rabs d*rho*(K+K)) by ring.
    rewrite p. assert (q:Rabs v*Rabs (K+K)<=delta*rho).
    { replace (Rabs v*Rabs (K+K)) with (delta*(Rabs v*Rabs (K+K)/delta)) at 1
          by (field;lra).
      apply Rmult_le_compat_l;lra. }
    eapply Rle_trans; [|exact q]. apply Rmult_le_compat_l;[apply Rabs_pos|apply Rle_abs].
Qed.

Lemma recenter_zero p u v c d r rho B
    (unit:c*c+d*d=1) (radius:c*rho=r-u) (height:d*rho= -v)
    (safe:forall A,In A B -> forall t,0<=t<=1 -> 0<r+ax A t) :
    moves_list p r rho B (map (image_arc (recenter u v c d)) B).
Proof.
  exists 1,c,d,(fun _=>origin),0. split; [lra|]. split; [exact unit|]. split.
  - split; [reflexivity|]. split; [lra|].
    intros s t hs hst ht. unfold sqdist,length2,origin. cbn [fst snd]. nra.
  - split; [intros t _; split; apply continuity_pt_const;intros x y;reflexivity|].
    induction B as [|A B ih]; [constructor|]. constructor.
    + intros t ht. unfold image_arc. cbn [ax ay].
      rewrite <- (recenter_exact u v c d r rho unit radius height).
      exists (fun _=>(r+ax A t,ay A t)). split;[reflexivity|]. split.
      * intros x _. split;apply continuity_pt_const;intros a b;reflexivity.
      * split.
        -- intros x _ eq. injection eq as ex ey. specialize (safe A (or_introl eq_refl) t ht). lra.
        -- split; [intros;lra|]. unfold X,Y,origin. cbn [fst snd]. now rewrite !Rminus_0_r.
    + apply ih. intros a h. apply safe. now right.
Qed.

Lemma recenter_widen f g a b (near:coord_close a f g) (le:a<=b) : coord_close b f g.
Proof.
  intros x hx. destruct (near x hx) as [e d]. split;[lra|].
  intros z dz. destruct (d _ dz) as (u & du & u0). exists u. split; [exact du|lra].
Qed.

Theorem shift_realized r s : Realizes (shift r s).
Proof.
  intros p hp L reg e D pe.
  destruct (shift_reference _ _ reg) as (M & pm & ref).
  replace (p+3)%nat with (S (p+2)) in ref |- * by lia.
  set (delta:=e/2). assert (pd:0<delta) by (unfold delta;lra).
  set (K:=M+delta+Rabs r+Rabs s).
  destruct (recenter_range r s D delta K pd) as [N bound].
  exists delta,(Rmax N (M+delta+1)). split;[exact pd|].
  intros R0 B big near.
  pose proof (Rmax_l N (M+delta+1)). pose proof (Rmax_r N (M+delta+1)).
  destruct (bound R0 ltac:(lra)) as (rho & c & d & endpt & rot & radius & height & cx & small).
  exists rho,(map (image_arc (recenter r s c d)) B). split;[exact endpt|]. split.
  - clear reg. induction near as [|a b L B link tail ih]; [constructor|].
    constructor; [|apply ih;intros A h;apply ref;now right].
    assert (kh:M+delta+Rabs r<=K) by (unfold K;pose proof (Rabs_pos s);lra).
    assert (kk:M+delta+Rabs s<=K) by (unfold K;pose proof (Rabs_pos r);lra).
    destruct (recenter_arc _ _ _ _ _ _ _ _ _ _ (ref a (or_introl eq_refl))
       link cx kh kk) as (nx & ny & ex & ey).
    split;[exact nx|]. split;[exact ny|]. split;
      [apply (recenter_widen _ _ _ _ ex)|apply (recenter_widen _ _ _ _ ey)];
      unfold delta in *;lra.
  - apply recenter_zero; [exact rot|exact radius|exact height|].
    intros A mem t ht. destruct (arc_match _ _ _ _ near A mem) as (a & ha & link).
    pose proof (proj2 (sm_head _ _ _ (proj1 (ref a ha)) t ht)).
    pose proof (proj1 (proj1 (proj2 (proj2 link)) t ht)).
    pose proof (Rabs_triang_inv (ax A t) (ax a t)).
    pose proof (Rle_abs (-ax A t)) as q. rewrite Rabs_Ropp in q. lra.
Qed.
