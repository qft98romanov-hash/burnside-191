module
public import EarlyForms
public import Stage12
public import Stage23
public import Stage28

@[expose] public section

-- Burnside253/FastCreditStage
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! If an inadmissible bar lay entirely in either arm, it would inherit
the correction promised by that arm. Hence such a bar crosses the middle.
Its two partial lengths keep a margin of 65 periods each. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A X L E R : Wd m} {p : ℕ} {I : Span}

theorem CreditFit.cross (h : CreditFit T A) (lb : 191 ≤ n) (gate : HasShortGate T)
    (sub : A <+: X) (bar : Bar (nextRoots T hn) X p I)
    (over : n*p < I.width+72*p)
    (bad : ¬Permit T hn X p I) :
    A.length < I.stop ∧ A.length-I.start+65*p ≤ n*p := by
  have num := Nat.mul_le_mul_right p lb
  rcases h sub bar with ordinary|⟨upper,small,credit⟩
  · unfold Span.stop at *
    omega
  have upper := upper 65 (by omega)
  by_cases yes : I.stop ≤ A.length
  · rw [min_eq_left yes,Span.stop,Nat.add_sub_cancel_left] at upper credit
    exact (bad ⟨by omega,gate,small,credit⟩).elim
  omega

/-- A shortfall of at most one period is paid automatically as soon
as the preceding short-period bar is present. -/
def NoCloseBar (T : TowerFull m n 10 0 (k : ℕ∞)) (q : ℕ) (P : Wd m) : Prop :=
  ∀ {hn : 1 ≤ n} {L Z b Y : Wd m}, P=L++Z → Fits (nextRoots T hn).set 20 Z →
    Selection.Root T k b → b.length < q → Y <:+ L → FracPower b Y →
    93*b.length ≤ Y.length → False

private theorem no_close_bar {P : Wd m} (gate : HasShortGate T)
    (pre : P <+: X) (bar : Bar (nextRoots T hn) X p I)
    (start : I.start = P.length) (low : I.width+71*p ≤ n*p)
    (bad : ¬Permit T hn X p I) : NoCloseBar T p P := by
  intro hn' L Z b Y ep fit rt lt sub fr wide
  have pos := rt.prim.length_pos
  apply bad
  refine ⟨by omega,gate,?_,?_⟩
  swap
  · intro B W J K side _ _
    have := (side.cost rfl).1
    omega
  obtain ⟨R,e⟩ := pre
  obtain ⟨F,f⟩ := sub
  have full : L++Z++R = X := by rw [← ep,e]
  have len := congrArg List.length ep
  have lf := congrArg List.length f
  rw [List.length_append] at len lf
  obtain ⟨t,rd⟩ := (frac_iff rt.prim F Y (Z++R)).mp fr
  rw [←List.append_assoc,f,full] at rd
  let x := lineOf b rt.prim t
  have px : x.p=b.length := rfl
  have cx : (nextRoots T hn).family.current x := ⟨_,rt,t,rfl⟩
  obtain ⟨l,r,lo,hi,run⟩ := Windows.maximal rd
  let K : Span := ⟨l,r-l⟩
  have st : K.start=l := rfl
  have en : K.stop=r := by change l+(r-l)=r;omega
  have now : Run X x K.start K.stop := by rw [st,en];exact run
  have big : 52*b.length ≤ K.width := by change _ ≤ r-l;omega
  have old : Bar (nextRoots T hn) X b.length K := Bar.of_long (by omega) cx px now
  refine ⟨b.length,K,old,old.rich45 big,lt.le,by omega,.inl ?_,?_⟩
  · obtain ⟨a,ha,la,clean⟩ := x.exists_clean_at K.start
    exact ⟨x,cx,px,now,a,ha,by omega,clean⟩
  intro u J hit rich45 before after
  have a := (old.contact hit before).2
  have d := (hit.contact bar after).1
  have v := rich45.width
  obtain ⟨_,y,cy,py,ry⟩ := hit
  have bound := inside (F:=nextRoots T hn) fit cy (P:=L) (Q:=R)
    (by rw [full];exact ry.toReads)
  unfold Span.contact at a d
  unfold Span.stop at a d bound en
  omega

/-- If the fixed prefix is too long, only the first period of
the credit range can remain. -/
theorem crossing_excess [Burnside253.Paths.Hub.Stable T] (mix : Mix T)
    (lb : 191 ≤ n) (gate : HasShortGate T)
    (ha : A ∈ Decided.fixedWords T) (la : L <+: A) (sub : L <+: X)
    (bar : Bar (nextRoots T hn) X p I)
    (reach : L.length ≤ I.stop) (over : n*p < I.width+72*p)
    (bad : ¬Permit T hn X p I) :
    (L.length - I.start + 16*p < I.width ∨ I.width+71*p ≤ n*p) ∧
    2*(L.length - I.start)+31*p < 2*I.width := by
  by_contra! cap
  have num := Nat.mul_le_mul_right p lb
  have pos := bar.pos
  obtain ⟨hi,pr,credit⟩ := prefix_long_pay mix lb ha la sub bar (by omega)
    reach (by omega) over (by intro deep cond;omega)
  exact bad ⟨by omega,gate,pr,credit⟩

set_option maxHeartbeats 800000 in
theorem crossing_credit_full [Burnside253.Paths.Hub.Stable T] [Splice6 T] {B : Wd m}
    (mix : Mix T) (lb : 191 ≤ n)
    (ha : A ∈ Decided.fixedWords T) (hb : B ∈ Decided.fixedWords T)
    (la : L <+: A) (rb : R <:+ B)
    (can : L++E++R ∈ T.Can k)
    (le : CreditFit T (L++E)) (er : CreditFit T (invRev (E++R)))
    (bad : ¬Flexible T hn (L++E++R)) :
    ∃ P U Q c, L++E++R = P++U++Q ∧ P <+: L ∧ P.length < L.length ∧
      Q <:+ R ∧ Q.length < R.length ∧ Selection.Root T k c ∧ FracPower c U ∧
      ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q ∧
      (n-72)*c.length < U.length ∧
      L.length-P.length+E.length+65*c.length ≤ n*c.length ∧
      E.length+(R.length-Q.length)+65*c.length ≤ n*c.length ∧
      ((L.length-P.length+16*c.length < U.length ∨ NoCloseBar T c.length (invRev Q)) ∧
      (R.length-Q.length+16*c.length < U.length ∨ NoCloseBar T c.length P)) ∧
      2*(L.length-P.length)+31*c.length < 2*U.length ∧
      2*(R.length-Q.length)+31*c.length < 2*U.length := by
  have fail : ∃ p I, Bar (nextRoots T hn) (L++E++R) p I ∧ 52*p ≤ I.width ∧
      ¬Qualified T hn (L++E++R) p I := by
    by_contra! none
    exact bad ⟨can,fun {p I} bar large => none p I bar large⟩
  obtain ⟨p,I,bar,wide,wrong⟩ := fail
  have gate : HasShortGate T := short_gate_of_six (T:=T) hn
  have over : n*p<I.width+72*p := lt_of_not_ge (fun h => wrong (.inl h))
  obtain ⟨late,lp⟩ := le.cross lb gate (List.prefix_append _ _) bar over
    (fun permit => wrong (.inr (.inl permit)))
  have suff : E++R <:+ L++E++R := ⟨L,(List.append_assoc ..).symm⟩
  obtain ⟨early,lq⟩ := er.cross lb gate (prefix_invRev_of_suffix suff)
    (bar.mirror (D:=withRoots T) rfl) over (fun permit => wrong (.inr (.inr permit)))
  have left := crossing_excess mix lb gate ha la
    ((List.prefix_append _ E).trans (List.prefix_append _ R)) bar
    (by rw [List.length_append] at late;omega) over (fun permit => wrong (.inr (.inl permit)))
  have right := crossing_excess mix lb gate (fixed_rev227 lb hb) (prefix_invRev_of_suffix rb)
    (prefix_invRev_of_suffix (List.suffix_append _ R))
    (bar.mirror (D:=withRoots T) rfl)
    (by simp only [FreeGroup.invRev_length,List.length_append] at early ⊢;omega)
    over (fun permit => wrong (.inr (.inr permit)))
  rw [Span.end_refl bar.bound] at early
  simp only [FreeGroup.invRev_length,List.length_append,Span.reflect,Span.stop] at early late lp lq right
  obtain ⟨u,hit,per,rfl⟩ := bar.hit wide
  simp only at early late lp lq over left right
  obtain ⟨P,U,Q,c,e,st,_,width,hc,size,fu,hm,_⟩ :=
    Marks.literal (nextRoots_ctx T (withRoots T) hn rfl) hit
  rw [per] at size
  have sz := congrArg List.length e
  simp only [List.length_append] at sz
  have pl : P <+: L := List.prefix_of_prefix_length_le
    (show P <+: L++E++R from ⟨U++Q,by rw [←List.append_assoc,e]⟩)
    (show L <+: L++E++R from ⟨E++R,by rw [List.append_assoc]⟩) (by omega)
  have qr : Q <:+ R := List.suffix_of_suffix_length_le
    (show Q <:+ L++E++R from ⟨P++U,e.symm⟩) (List.suffix_append _ _) (by omega)
  refine ⟨P,U,Q,c,e,pl,by omega,qr,by omega,(at_root rfl hn).mp hc,fu,hm,?_,?_,?_,⟨?_,?_⟩,?_,?_⟩
  · rw [Nat.sub_mul,size]
    omega
  · rw [size];omega
  · rw [size];omega
  · rw [size]
    rcases left.1 with h|h
    · left;omega
    right
    have suf : Q <:+ L++E++R := qr.trans (List.suffix_append _ _)
    intro one L' Z b Y ep fit rt' lt sub' fr big
    refine no_close_bar gate (prefix_invRev_of_suffix suf) (bar.mirror (D:=withRoots T) rfl) ?_ h
      (fun permit => wrong (.inr (.inr permit))) ep fit rt' lt sub' fr big
    simp only [FreeGroup.invRev_length,List.length_append,Span.reflect,Span.stop]
    omega
  · rw [size]
    rcases right.1 with h|h
    · left;omega
    right
    have sub : P <+: L++E++R := pl.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))
    intro one L' Z b Y ep fit rt' lt sub' fr big
    exact no_close_bar gate sub bar st.symm h (fun permit => wrong (.inr (.inl permit)))
      ep fit rt' lt sub' fr big

  · rw [size]
    have strong := left.2
    omega
  · rw [size]
    have strong := right.2
    omega

theorem crossing_credit [Burnside253.Paths.Hub.Stable T] [Splice6 T] {B : Wd m}
    (mix : Mix T) (lb : 191 ≤ n)
    (ha : A ∈ Decided.fixedWords T) (hb : B ∈ Decided.fixedWords T)
    (la : L <+: A) (rb : R <:+ B)
    (can : L++E++R ∈ T.Can k)
    (le : CreditFit T (L++E)) (er : CreditFit T (invRev (E++R)))
    (bad : ¬Flexible T hn (L++E++R)) :
    ∃ P U Q c, L++E++R = P++U++Q ∧ P <+: L ∧ P.length < L.length ∧
      Q <:+ R ∧ Q.length < R.length ∧ Selection.Root T k c ∧ FracPower c U ∧
      ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q ∧
      (n-72)*c.length < U.length ∧
      L.length-P.length+E.length+65*c.length ≤ n*c.length ∧
      E.length+(R.length-Q.length)+65*c.length ≤ n*c.length ∧
      (L.length-P.length+16*c.length < U.length ∨ NoCloseBar T c.length (invRev Q)) ∧
      (R.length-Q.length+16*c.length < U.length ∨ NoCloseBar T c.length P) := by
  obtain ⟨P,U,Q,c,e,pl,lp,qr,lq,root,fu,hm,over,lp',lq',extra,_⟩ :=
    crossing_credit_full mix lb ha hb la rb can le er bad
  exact ⟨P,U,Q,c,e,pl,lp,qr,lq,root,fu,hm,over,lp',lq',extra⟩

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastLast
section
-- SPDX-License-Identifier: GPL-3.0-only







namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L E R A B : Wd m}

def PreciseTurn (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (one : 1 ≤ n)
    (A B X : Wd m) : Prop :=
  ∃ P x E y Q a V, P++x <+: A ∧ y++Q <:+ B ∧ 0 < x.length ∧ 0 < y.length ∧
    Fits (roots D n) 62 E ∧
    ((x++E).length + 65*a.length ≤ n*a.length ∧ (E++y).length + 65*a.length ≤ n*a.length) ∧
    P++(x++E++y)++Q ∈ T.Can k ∧
    Selection.Root T k a ∧ ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q ∧
    (n-72)*a.length < (x++E++y).length ∧ (x++E++y).length ≤ n*a.length+75*a.length ∧
    TurnCompl n a (x++E++y) V ∧ T.can k (P++V++Q) = X ∧
    (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) (P++(x++E++y)++Q) ∧
    Spans (nextRoots T one) P Q X

theorem PreciseTurn.extend {one : 1 ≤ n} (h : PreciseTurn T D one A B X) (la : A <+: L) (rb : B <:+ R) :
    PreciseTurn T D one L R X := by
  obtain ⟨P,x,E,y,Q,a,V,p,q,rest⟩ := h
  exact ⟨P,x,E,y,Q,a,V,p.trans la,q.trans rb,rest⟩

theorem lastTurn_of_step229 (lb0 : 191 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (can : L++E++R ∈ T.Can k) (fl : Fits (roots D n) (n+27) L)
    (fe : Fits (roots D n) 62 E) (fr : Fits (roots D n) (n+27) R)
    (le : L.length-P.length+E.length+65*a.length ≤ n*a.length)
    (er : E.length+(R.length-Q.length)+65*a.length ≤ n*a.length)
    (e : L++E++R = P++U++Q)
    (pl : P <+: L) (lp : P.length < L.length) (qr : Q <:+ R) (lq : Q.length < R.length)
    (rt : Selection.Root T k a) (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (over : (n-72)*a.length < U.length) (hv : TurnCompl n a U V) (hx : T.can k (P++V++Q) = X) :
    PreciseTurn T D (by omega) L R X := by
  obtain ⟨i,pre⟩ := turn_phase (by omega) sel rt occ hv
  have root : a ∈ roots D n := by rw [← nextRoots_eq T D (by omega) sel];exact rt
  have bound := ((fl.append fe).append fr) a root U ⟨P,Q,e.symm⟩ ⟨i,pre.isInfix⟩
  have upper : U.length ≤ n*a.length+75*a.length := by
    simp only [Nat.add_mul] at bound
    omega
  have long : n*a.length ≤ U.length+72*a.length := by rw [Nat.sub_mul] at over;omega
  rw [e] at can
  have sp := turn_spans (by omega) sel rt can occ pre long upper hv
  have cls := turn_class (P:=P) (Q:=Q) sel rt hv
  rw [hx] at sp cls
  obtain ⟨x,rfl⟩ := pl
  obtain ⟨y,rfl⟩ := qr
  rw [List.length_append] at lp lq
  have eq : x++E++y = U := by
    apply List.append_cancel_right (bs:=Q)
    apply List.append_cancel_left (as:=P)
    simpa only [List.append_assoc] using e
  rw [List.length_append,Nat.add_sub_cancel_left] at le
  rw [List.length_append,Nat.add_sub_cancel_right] at er
  exact ⟨P,x,E,y,Q,a,V,List.prefix_refl _,List.suffix_refl _,by omega,by omega,
    fe,⟨by rw [List.length_append];exact le,by rw [List.length_append];exact er⟩,by rwa [eq],rt,by rwa [eq],by rwa [eq],by rwa [eq],by rwa [eq],hx,by rwa [eq],sp⟩

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {a A B P U Q V X Y L E R : Wd m}

open FreeGroup (invRev)

open Square (Span Bar)

private theorem erase_permit [Burnside253.Paths.Hub.Stable T] [Splice6 T]
    (mix : Mix T) (lb : 191 ≤ n) {hn : 1 ≤ n} {p : ℕ} {I : Span}
    (anchor : Anchor T a P U Q) (pre : P <+: X)
    (read : Bar (nextRoots T hn) X p I)
    (over : n*p < I.width+72*p) (reach : I.stop ≤ P.length+11*p) :
    Permit T hn X p I := by
  obtain ⟨A,ha,pa⟩ : ∃ A, A ∈ Decided.fixedWords T ∧ P <+: A := by
    rcases anchor with ⟨A,x,ha,px,_⟩|⟨u,_⟩
    · exact ⟨A,ha,(List.prefix_append _ _).trans px⟩
    exact u
  let C := P.take I.stop
  have cut : C <+: P := List.take_prefix _ _
  have len : C.length = min I.stop P.length := by unfold C;rw [List.length_take]
  have num := Nat.mul_le_mul_right p lb
  unfold Span.stop at len reach
  have pay := prefix_long_pay mix lb ha (cut.trans pa) (cut.trans pre) read
    (by omega) (by unfold Span.stop;omega) (by omega) over (by intro deep;omega)
  exact ⟨pay.1,short_gate_of_six hn,pay.2⟩

theorem safe_compl [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] (mix : Mix T) (lb : 191 ≤ n) (sel : (withRoots T).Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (aa : Anchor T a P U Q) (bb : Anchor T (invRev a) (invRev Q) (invRev U) (invRev P))
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (left : Fits (roots (withRoots T) n) (n+27) P) (right : Fits (roots (withRoots T) n) (n+27) Q)
    (hv : TurnCompl n a U V) :
    Flexible T (by omega) (T.can k (P++V++Q)) ∨
    (n*a.length+2 < U.length+31*a.length ∧ U.length < n*a.length+11*a.length ∧
      True) := by
  have hn : 150 ≤ n := by omega
  have hp := rt.prim.length_pos
  have large : 11*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn;omega
  rcases le_or_gt (U.length+31*a.length) (n*a.length+2) with room|room
  · left
    rcases hv with eq|eq
    · have h : Ready T (withRoots T) P U Q a (invRev V) := ⟨can,rt,occ,eq,by omega,room⟩
      obtain ⟨X,G,Y,turn⟩ := h.exists_corresponding sel
      obtain ⟨hm,L',d₁,d₂,d₃,W,e₁,e₂,e₃,R',P',Q',cut,hp,hq,rfl⟩ := turn
      have ll := (h.margins sel cut hp hq hm).2.2.2.2.1
      simpa only [FreeGroup.invRev_invRev] using strong_survive mix lb rt can occ long left right aa bb eq cut ll
    · rw [eq,List.length_append,length_flatten_replicate] at room
      omega
  rcases lt_or_ge U.length (n*a.length + 11*a.length) with small|big
  · exact .inr ⟨room,small,trivial⟩
  left
  rcases hv with eq|eq
  · have := congrArg List.length eq
    rw [List.length_append,length_flatten_replicate] at this
    omega
  rw [eq] at can occ pre big upper
  simp only [List.length_append,length_flatten_replicate] at big upper
  have p : V <+: (List.replicate i a).flatten := by
    obtain ⟨Z,e⟩ := pre.trans (TowerFull.pow_prefix_le (Nat.le_add_left i n))
    rw [flatten_replicate_add,List.append_assoc] at e
    exact ⟨Z,List.append_cancel_left e⟩
  obtain ⟨⟨old,_⟩,newOcc,_⟩ := erase hn sel rt can occ p (by omega) (by omega) left right
  rw [T.ih6 k le_rfl _ old]
  let one : 1 ≤ n := by omega
  obtain ⟨x,cx,px,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) one sel)
    newOcc ((at_root sel one).mpr rt) (show FracPower a V from ⟨i,p.isInfix⟩)
  let J : Span := ⟨P.length,V.length⟩
  have center : Bar (nextRoots T one) (P++V++Q) a.length J :=
    Bar.of_long (by change 11*a.length ≤ V.length;omega) cx px run
  refine ⟨old,?_⟩
  intro q I read _
  by_cases ordinary : I.width + 72*q ≤ n*q
  · exact .inl ordinary
  right
  rcases lt_trichotomy I.start J.start with l|e|r
  · have cross := (read.contact center l).1
    apply Or.inl
    apply erase_permit mix lb aa ((List.prefix_append _ _).trans (List.prefix_append _ _))
      read (by omega)
    change I.stop - P.length < 11*q at cross
    omega
  · obtain ⟨eq,per⟩ := read.inject center e
    rw [eq,per] at ordinary
    change ¬V.length+72*a.length ≤ n*a.length at ordinary
    have := Nat.mul_le_mul_right a.length lb
    omega
  · have cross := (center.contact read r).2
    apply Or.inr
    apply erase_permit mix lb bb (prefix_invRev_of_suffix (List.suffix_append _ _))
      (read.mirror sel) (lt_of_not_ge ordinary)
    change P.length + V.length - I.start < 11*q at cross
    rw [Span.end_refl read.bound,FreeGroup.invRev_length,List.length_append,List.length_append]
    omega

theorem safe_prepare [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] (mix : Mix T) (lb : 191 ≤ n) (sel : (withRoots T).Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (aa : Anchor T a P U Q) (bb : Anchor T (invRev a) (invRev Q) (invRev U) (invRev P))
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (left : Fits (roots (withRoots T) n) (n+27) P) (right : Fits (roots (withRoots T) n) (n+27) Q) :
    ∃ V X, TurnCompl n a U V ∧ T.can k (P++V++Q) = X ∧ X ∈ T.Can k ∧
      (setData T (withRoots T)).toTower.cls (k+1) X = (setData T (withRoots T)).toTower.cls (k+1) (P++U++Q) ∧
      (Flexible T (by omega) X ∨ (n*a.length+2 < U.length+31*a.length ∧
        U.length < n*a.length+11*a.length ∧ True)) := by
  obtain ⟨V,hv⟩ := complement n pre
  exact ⟨V,_,hv,rfl,T.toTower.can_mem k le_rfl _,turn_class sel rt hv,
    safe_compl mix lb sel rt can occ aa bb pre long upper left right hv⟩

theorem build_anchor [Burnside253.Paths.Hub.Stable T] [ForkActive T] (hn : 191 ≤ n)
    (ha : A ∈ Decided.fixedWords T) (hb : B ∈ Decided.fixedWords T)
    (la : L <+: A) (rb : R <:+ B)
    (fl : Fits (roots (withRoots T) n) (n+27) L)
    (fr : Fits (roots (withRoots T) n) (n+27) R)
    (e : L++E++R = P++U++Q) (pl : P <+: L) (qr : Q <:+ R)
    (rt : Selection.Root T k a) (pre : U <+: (List.replicate i a).flatten)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : n*a.length ≤ U.length + 72*a.length)
    (excess : (L.length-P.length+16*a.length < U.length ∨ NoCloseBar T a.length (invRev Q)) ∧
      (R.length-Q.length+16*a.length < U.length ∨ NoCloseBar T a.length P))
    (_sparse : Sparse T L E R)
    (armL : Fits (roots (withRoots T) n) 20 E ∨ Protected T L)
    (armR : Fits (roots (withRoots T) n) 20 E ∨ Protected T (invRev R)) :
    Anchor T a P U Q ∧ Anchor T (invRev a) (invRev Q) (invRev U) (invRev P) := by
  obtain ⟨x,rfl⟩ := pl
  obtain ⟨y,rfl⟩ := qr
  have eq : x++E++y = U := by
    apply List.append_cancel_right (bs:=Q)
    apply List.append_cancel_left (as:=P)
    simpa only [List.append_assoc] using e
  have fu : FracPower a (x++E++y) := eq.symm ▸ (show FracPower a U from ⟨i,pre.isInfix⟩)
  have root : a ∈ roots (withRoots T) n := by
    rw [← nextRoots_eq T (withRoots T) (by omega) rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))

  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  have xp : x <+: U := by rw [← eq];exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have yp : y <:+ U := by rw [← eq];exact List.suffix_append _ _
  rw [Nat.add_mul] at l r
  simp only [List.length_append] at excess
  have floor := Nat.mul_le_mul_right a.length hn
  have z := congrArg List.length eq
  simp only [List.length_append] at z
  have e10 (arm : Fits (roots (withRoots T) n) 20 E) : E.length ≤ 10*a.length := by
    have t := arm a root E (List.infix_refl _) (Sec72.fracPower_infix fu
      (List.infix_append_right.trans List.infix_append_left))
    omega
  have revpre : invRev Q++invRev y <+: invRev B := by
    simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix rb
  constructor
  · rcases armL with small|pr
    · have := e10 small
      rcases excess.2 with h|no
      · exact .inl ⟨A,x,ha,la,xp,by omega⟩
      right
      refine ⟨⟨A,ha,(List.prefix_append _ _).trans la⟩,?_⟩
      intro hn' L' Z b Y eP fz root lt sy fy large
      exact (no eP fz root lt sy fy large).elim
    right
    refine ⟨⟨A,ha,(List.prefix_append _ _).trans la⟩,?_⟩
    intro hn' L' Z b Y eP fz hb lt sy fy
    apply pr rt (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
      (by rw [eP]) fz hb lt sy fy
  · rcases armR with small|pr
    · have := e10 small
      rcases excess.1 with h|no
      · exact .inl ⟨invRev B,invRev y,fixed_rev227 (by omega) hb,revpre,
          prefix_invRev_of_suffix yp,by simp only [FreeGroup.invRev_length];omega⟩
      right
      refine ⟨⟨_,fixed_rev227 (by omega) hb,(List.prefix_append _ _).trans revpre⟩,?_⟩
      intro hn' R' Z b Y eQ fz root lt sy fy large
      rw [FreeGroup.invRev_length] at lt
      exact (no eQ fz root lt sy fy large).elim
    right
    refine ⟨⟨_,fixed_rev227 (by omega) hb,(List.prefix_append _ _).trans revpre⟩,?_⟩
    intro hn' R' Z b Y eQ fz hb lt sy fy
    apply pr (rt.inverse le_rfl) (fracPower_invRev (Sec72.fracPower_infix fu List.infix_append_right))
      (by rw [FreeGroup.invRev_append,eQ]) fz hb lt sy fy

theorem step229_strong [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] (mix : Mix T) (lb0 : 191 ≤ n) (ho : n%2=1)
    (ha : A ∈ Decided.fixedWords T) (hb : B ∈ Decided.fixedWords T)
    (la : L <+: A) (rb : R <:+ B)
    (can : L++E++R ∈ T.Can k)
    (sparse : Sparse T L E R)
    (armL : Fits (roots (withRoots T) n) 20 E ∨ Protected T L)
    (armR : Fits (roots (withRoots T) n) 20 E ∨ Protected T (invRev R))
    (fe : Fits (roots (withRoots T) n) 62 E)
    (le : CreditFit T (L++E))
    (er : CreditFit T (invRev (E++R)))
    (bad : ¬Flexible T (by omega) (L++E++R)) :
    ∃ P Q X, P <+: L ∧ P.length < L.length ∧ Q <:+ R ∧
      X ∈ T.Can k ∧ (setData T (withRoots T)).toTower.cls (k+1) X =
        (setData T (withRoots T)).toTower.cls (k+1) (L++E++R) ∧
      PreciseTurn T (withRoots T) (by omega) L R X ∧
      (Flexible T (by omega) X ∨ Renew211 T L R X) := by
  have fl := (TailChart.fixed_strip35 mix (by omega) ho ha).2.infix la.isInfix
  have fr := (TailChart.fixed_strip35 mix (by omega) ho hb).2.infix rb.isInfix
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have pos : 1 ≤ n := by omega
  obtain ⟨P,U,Q,c,e,pl,lp,qr,lq,root,fu,hm,over,lp',lq',excess⟩ :=
    crossing_credit mix lb0 ha hb la rb can le er bad
  have hc' : c ∈ roots (withRoots T) n := by
    rw [←nextRoots_eq T (withRoots T) pos sel];exact root
  have bound := ((fl.append fe).append fr) c hc' U ⟨P,Q,e.symm⟩ fu
  have upper : U.length ≤ n*c.length+75*c.length := by
    simp only [Nat.add_mul] at bound;omega
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot root.prim.length_pos fu
  have rt := root.rotate pos le_rfl j
  have l : n*(c.rotate j).length ≤ U.length+72*(c.rotate j).length := by
    rw [List.length_rotate]
    rw [Nat.sub_mul] at over
    omega
  obtain ⟨aa,bb⟩ := build_anchor lb0 ha hb la rb fl fr e pl qr rt pre hm l (by rwa [List.length_rotate]) sparse armL armR
  obtain ⟨V,X,hv,hx,old,cls,goal⟩ := safe_prepare mix lb0 sel rt (e ▸ can) hm aa bb pre l
    (by rw [List.length_rotate]; exact upper) (fl.infix pl.isInfix) (fr.infix qr.isInfix)
  have last := lastTurn_of_step229 lb0 sel can fl fe fr
    (by rw [List.length_rotate];exact lp') (by rw [List.length_rotate];exact lq') e pl lp qr lq rt hm
    (by rw [List.length_rotate];exact over) hv hx
  refine ⟨P,Q,X,pl,lp,qr,old,by rw [e];exact cls,last,?_⟩
  rcases goal with done|⟨room,small,_⟩
  · exact .inl done
  obtain ⟨ends,x,y,px,xu,bx,ys,yu,big⟩ := ends229 (by omega) ha hb la rb fl fe fr e pl qr rt pre
    (by rw [List.length_rotate];exact lp') (by rw [List.length_rotate];exact lq') room
  rw [← hx]
  exact forms_both mix ho lb0 ⟨_,ha,la⟩ ⟨_,hb,rb⟩ px xu bx ys yu big ends rt (e ▸ can) hm pre l fl fr room small.le hv


theorem iterate_spans229_strong [Burnside253.Paths.Hub.Stable T] [ForkActive T] {L E R : Wd m} [Splice6 T] (mix : Mix T) (lb0 : 191 ≤ n) (ho : n%2=1)
    (ha : A ∈ Decided.fixedWords T) (hb : B ∈ Decided.fixedWords T)
    (la : L <+: A) (rb : R <:+ B)
    (can : L++E++R ∈ T.Can k)
    (sparse : Sparse T L E R)
    (armL : Fits (roots (withRoots T) n) 20 E ∨ Protected T L)
    (armR : Fits (roots (withRoots T) n) 20 E ∨ Protected T (invRev R))
    (fe : Fits (roots (withRoots T) n) 62 E)
    (le : CreditFit T (L++E))
    (er : CreditFit T (invRev (E++R))) :
    ∃ X, Flexible T (by omega) X ∧
      (setData T (withRoots T)).toTower.cls (k+1) X =
        (setData T (withRoots T)).toTower.cls (k+1) (L++E++R) ∧
      (X = L++E++R ∨ PreciseTurn T (withRoots T) (by omega) L R X) := by
  by_cases good : Flexible T (by omega) (L++E++R)
  · exact ⟨_,good,rfl,.inl rfl⟩
  obtain ⟨P,Q,X,pl,lp,qr,old,cls,final,result⟩ := step229_strong mix lb0 ho ha hb la rb can sparse armL armR fe le er good
  rcases result with done|⟨L',G,R',eq,pa,strict,sc,_,sp,sl,sr,fit,le',er'⟩
  · exact ⟨X,done,cls,.inr final⟩
  rw [eq] at old cls final
  obtain ⟨Z,hz,c,hist⟩ := iterate_spans229_strong mix lb0 ho ha hb (pa.trans la)
    (sc.trans rb) old sp sl sr fit le' er'
  refine ⟨Z,hz,c.trans cls,.inr ?_⟩
  rcases hist with rfl|turn
  · exact final
  · exact turn.extend pa sc
termination_by L.length
decreasing_by exact strict

end Burnside253.Paths.WindowTurn



/-! Preparation of a product of fixed representatives.
The initial old middle is 10-free. Later middles need only satisfy
the weaker bound, provided the two partial products are controlled. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Burnside253.Step (withRoots)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B L E R U M V X C : Wd m}

private theorem origin229_strong {one : 1 ≤ n} (f : Fits (roots (withRoots T) n) 60 E)
    (h : X = L++E++R ∨ PreciseTurn T (withRoots T) one L R X) :
    ∃ U M V, X = U++M++V ∧ PreciseOrigin T L E R U M V ∧ U <+: L ∧ V <:+ R ∧
      Seam (nextRoots T one) U M V := by
  rcases h with eq|⟨P,x,D,y,Q,a,W,l,r,lx,ly,d,extra,c,rt,occ,lo,hi,turn,eq,cl,sp⟩
  · rw [← nextRoots_eq T (withRoots T) one rfl] at f
    exact ⟨L,E,R,eq,.inl ⟨rfl,rfl,rfl⟩,List.prefix_refl _,List.suffix_refl _,SeamAt.of_fit f⟩
  · obtain ⟨U,M,V,rfl,p,q,seam⟩ := sp
    exact ⟨U,M,V,rfl,.inr ⟨P,x,D,y,Q,a,W,l,r,lx,ly,p,q,d,extra,c,rt,occ,lo,hi,turn,eq,cl⟩,
      p.trans ((List.prefix_append _ _).trans l),q.trans ((List.suffix_append _ _).trans r),seam⟩

theorem prepare_window229_strong [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] (mix : Mix T) (lb0 : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (ha : A ∈ fixedWords T) (hb : B ∈ fixedWords T)
    (la : L <+: A) (rb : R <:+ B) (free : FreeMod n T.Rel 10 k E)
    (can : L++E++R ∈ T.Can k) :
    ∃ U M V, Prepared T (by omega) L E R U M V (Decided.rule227 (by omega) T (L++E++R)) ∧
      PreciseOrigin T L E R U M V := by
  have pos : 1 ≤ n := by omega
  have lb : 191 ≤ n := by omega
  have l := (TailChart.fixed_strip35 mix (by omega) ho ha).2.infix la.isInfix
  have r := (TailChart.fixed_strip35 mix (by omega) ho hb).2.infix rb.isInfix
  have mid : Fits (roots (withRoots T) n) 20 E := by
    rw [← nextRoots_eq T (withRoots T) pos rfl]
    have f : Sec72.Free (nextRoots T pos).set 10 E :=
      fun b h => free.2 b h.prim (fun j _ hj => h.fresh j hj)
    intro b h W sub fr
    have := Sec72.Free.bnd (nextRoots T pos).rotate h f W sub fr
    omega
  have sparse : Sparse T L E R := by
    intro a P U Q rt dense eq fu occ long
    rw [←nextRoots_eq T (withRoots T) pos rfl] at mid
    have h := sparse_pair pos rt dense (D:=[]) (E:=E) (L:=L) (R:=R)
      (by simpa using eq) fu occ long (mid.infix List.nil_prefix.isInfix) mid
    simpa using h
  obtain ⟨X,band,cls,path⟩ := iterate_spans229_strong mix lb0 ho ha hb la rb can sparse (.inl mid) (.inl mid)
    (mid.mono (by decide)) (credit_of_fits (by omega) ((l.append mid).mono (by omega)))
    (credit_of_fits (by omega) (by
      have z := (mid.append r).mono (show (20+(n+27)) ≤ n+(n-144) by omega)
      rw [← nextRoots_eq T (withRoots T) pos rfl] at z ⊢
      exact next_inv_fit T pos z))
  obtain ⟨U,M,V,rfl,org,u,v,seam⟩ := origin229_strong (mid.mono (by decide)) path
  have eq := (Decided.spec227 lb T (U++M++V)).equal227 (Decided.spec227 lb T (L++E++R)) lb ho hs hk cls
  have fixed : Decided.rule227 lb T (L++E++R) ∈ fixedWords T := by
    rw [Decided.fixed_eq227 lb ho hs hk]
    exact ⟨_,rfl⟩
  exact ⟨U,M,V,⟨org.origin,u,v,seam,band,cls,(Decided.band227 lb ho hs hk).mpr ⟨band,eq⟩,fixed⟩,org⟩

/-- Specialize to the actual stored IH10 triangle. In particular the
inherited ends are outside the maximal free cancellation. -/
theorem prepare_product229_strong [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] (mix : Mix T) (lb0 : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (ha : A ∈ fixedWords T) (hb : B ∈ fixedWords T) :
    let d := T.dec k A B
    ∃ U M V, Prepared T (by omega) d.A' d.D₃ d.B' U M V
      (Decided.rule227 (by omega) T (A++B)) ∧ PreciseOrigin T d.A' d.D₃ d.B' U M V := by
  let d := T.dec k A B
  have b := (Decided.fixed_spec227 (by omega) ho hs hk).1
  obtain ⟨tri,ea,eb,_,old⟩ := T.ih10 _ le_rfl _ _ (b.ih2 ha) (b.ih2 hb)
  have l : d.A' <+: A := ⟨d.D₁++d.X,by rw [← List.append_assoc];exact ea.symm⟩
  have r : d.B' <:+ B := ⟨_,eb.symm⟩
  have can := T.toTower.can_mem k le_rfl (A++B)
  rw [old] at can
  have e : Decided.rule227 (by omega) T (A++B) = Decided.rule227 (by omega) T (T.can k (A++B)) :=
    b.can_ext _
  rw [old] at e
  dsimp only
  rw [e]
  exact prepare_window229_strong mix lb0 ho hs hk ha hb l r tri.2.2.1 can


end Burnside253.Paths.Hub
end
