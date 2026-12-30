module
public import PriceArms
public import Stage12
public import Stage27
public import Stage29

@[expose] public section

-- Burnside253/FastLong
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}

theorem short_gate_of_six [Splice6 T] (pos : 1 ≤ n) : HasShortGate T := by
  intro a rt L R P Q h j
  obtain ⟨Z,old,sub⟩ := rt.long
  have ten_sub : ten a <:+: Z :=
    (TowerFull.pow_prefix_le (a:=a) (show 10 ≤ 10*n by omega)).isInfix.trans sub
  exact Splice6.get (T:=T) (L:=L) (R:=R) (P:=P) (Q:=Q)
    rt.prim rt.red rt.fresh old ten_sub h j

private theorem overlap_long (rt : Selection.Root T k a) (fg : FracPower a G)
    (bar : Bar (nextRoots T hn) (L++G++R) p I) (ne : p ≠ a.length) :
    let u := min I.stop (L.length+G.length) - max I.start L.length
    u < 11*p ∧ u < 11*a.length ∧ u < p+a.length := by
  obtain ⟨_,x,cx,rfl,rx⟩ := bar
  obtain ⟨t,ry⟩ := (frac_iff rt.prim L G R).mp fg
  let y := lineOf a rt.prim t
  have cy : (nextRoots T hn).family.current y := ⟨_,rt,t,rfl⟩
  have neq : x ≠ y := fun eq => ne (congrArg Line.p eq)
  have mt : Match x y (max I.start L.length)
      (min I.stop (L.length+G.length) - max I.start L.length) :=
    rx.common ry (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
  exact ⟨(overlap cx cy neq mt).1,(overlap cy cx neq.symm mt.symm).1,
    (overlap cx cy neq mt).2.1⟩

private theorem reject_long (rt : Selection.Root T k a) (fg : FracPower a G)
    (len : 11*a.length ≤ G.length)
    (guard : OneGuard (nextRoots T hn) L G a.length)
    (bar : Bar (nextRoots T hn) (L++G++R) p I)
    (far : I.start+10*p ≤ L.length) (reach : L.length+p ≤ I.stop)
    (eq : p = a.length) : False := by
  let X := L++G++R
  let F := X.take I.start
  let M := X.take I.width
  have up := bar.bound
  have sz : F.length = I.start := by
    unfold F X;rw [List.length_take];unfold Span.stop at up;omega
  have sw : M.length = I.width := by
    unfold M X;rw [List.length_take];unfold Span.stop at up;omega
  obtain ⟨_,x,⟨b,hb,z,rfl⟩,per,rd⟩ := bar
  have pos := rt.prim.length_pos
  apply OneGuard.reject229 (J:=F) (U:=M) (E:=R) (z:=z) guard hb (per.trans eq)
    _ (List.take_prefix _ _) (by omega) (by omega) _ ⟨a,rt,rfl,fg⟩
  · rw [sz,sw];exact rd.toReads
  · unfold Span.stop at reach;omega

set_option maxHeartbeats 800000 in
theorem flank211 [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 191 ≤ n)
    (rt : Selection.Root T k a) (anchor : Anchor T a P U Q)
    (l : P = L++Z) (fit : Fits (nextRoots T hn).set 20 Z)
    (arc : SupportsArc T a.length P U Z D G)
    (fl : Fits (nextRoots T hn).set (n+27) P) (fd : Fits (nextRoots T hn).set 20 D)
    (fg : FracPower (invRev a) G)
    (len : 11*a.length ≤ G.length)
    (guard : OneGuard (nextRoots T hn) (L++D) G a.length)
    (bar : Bar (nextRoots T hn) (L++D++G++R) p I)
    (big : n*p < I.width+72*p) (far : I.start+10*p ≤ (L++D).length) :
    LongPay T hn (L++D++G++R) p I.start I.width := by
  have old := fl.infix (show L <:+: P from ⟨[],Z,by simp [l]⟩)
  have pos := bar.pos
  have num := Nat.mul_le_mul_right p lb
  have again := bar
  obtain ⟨_,x,cx,rfl,run⟩ := bar
  have rd := inside (old.append fd) cx (P:=[]) (Q:=G++R)
    (by rw [List.nil_append,←List.append_assoc];exact run.toReads)
  simp only [List.length_nil,Nat.zero_add,Nat.max_zero,Nat.add_mul] at rd
  have weak : (L++D).length ≤ I.stop := by unfold Span.stop at *;omega
  by_cases hi : (L++D).length+x.p ≤ I.stop
  swap
  · have bound := inside fd cx (P:=L) (Q:=G++R)
      (by rw [←List.append_assoc];exact run.toReads)
    have ex : ∃ A, A ∈ Decided.fixedWords T ∧ P <+: A := by
      rcases anchor with ⟨A,x,ha,px,_⟩|⟨pr,_⟩
      · exact ⟨A,ha,(List.prefix_append _ _).trans px⟩
      exact pr
    obtain ⟨A,ha,pa⟩ := ex
    have pre : L <+: A := (show L <+: P from ⟨Z,l.symm⟩).trans pa
    have sub : L <+: L++D++G++R := ⟨D++G++R,by simp only [List.append_assoc]⟩
    rw [List.length_append] at far weak hi
    unfold Span.stop at bound weak hi
    exact prefix_long_pay mix lb ha pre sub again (by omega)
      (by unfold Span.stop;omega) (by omega) big (by intro deep;omega)
  have ne : x.p ≠ a.length := by
    intro bad
    have f : FracPower (invRev a) G := fg
    exact reject_long (rt.inverse le_rfl) f (by rw [FreeGroup.invRev_length];exact len)
      (by rw [FreeGroup.invRev_length];exact guard) again far (by omega)
      (by rwa [FreeGroup.invRev_length])
  have ov := overlap_long (rt.inverse le_rfl) fg again (by rwa [FreeGroup.invRev_length])
  rw [FreeGroup.invRev_length] at ov
  have left := inside fd cx (P:=L) (Q:=G++R)
    (by rw [←List.append_assoc];exact run.toReads)
  rw [List.length_append] at far hi ov
  unfold Span.stop at hi left ov
  have small : L.length+D.length+2*x.p ≤ I.start+I.width → x.p < a.length := by intro high;omega
  have early : I.start + 52*x.p ≤ L.length := by omega
  let H := G.take (I.stop-(L++D).length)
  let Y := L.drop I.start
  let F := L.take I.start
  have fy : F++Y = L := List.take_append_drop _ _
  have sf : F.length=I.start := by unfold F;rw [List.length_take];omega
  have sy : Y.length=L.length-I.start := List.length_drop
  have sh : H.length = I.stop-(L++D).length := by
    unfold H;rw [List.length_take,List.length_append];unfold Span.stop;omega
  have ph : H <+: G := List.take_prefix _ _
  obtain ⟨b,hb,t,rfl⟩ := cx
  change L.length+D.length+2*b.length ≤ I.start+I.width → b.length < a.length at small
  change I.start+52*b.length ≤ L.length at early
  change n*b.length < _ + 72*b.length at big
  change I.start+10*b.length ≤ _ at far
  change _+b.length ≤ _ at hi
  change _ ≤ 20*b.length at left
  change _ < 11*b.length ∧ _ < 11*a.length ∧ _ < b.length+a.length at ov
  rw [List.length_append] at sh
  unfold Span.stop at sh
  have tot : I.width=Y.length+D.length+H.length := by omega
  have frac : FracPower b (Y++D++H) := by
    obtain ⟨V,hv⟩ := show H <+: G from ph
    refine (frac_iff hb.prim F _ (V++R)).mpr ⟨t,?_⟩
    rw [←List.append_assoc F,←List.append_assoc F,fy,List.append_assoc _ H,
      ←List.append_assoc H,hv,←List.append_assoc,sf,List.length_append,List.length_append,←tot]
    exact run.toReads
  have pre : L <+: L++D++G++R := ⟨D++G++R,by simp only [List.append_assoc]⟩
  exact flank_paid mix lb anchor l fit arc pre again hb (fun large => small (by omega)) frac ⟨F,fy⟩ ph
    (by omega) tot (by omega) (by omega) big

end Burnside253.Paths.WindowTurn
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}

set_option maxHeartbeats 800000 in
theorem strong_survive [Burnside253.Paths.Hub.Stable T] [Splice6 T] {d₁ d₂ d₃ e₁ e₂ e₃ : Wd m}
    (mix : Mix T) (lb : 191 ≤ n) (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : n*a.length ≤ U.length+72*a.length)
    (left : Fits (roots (withRoots T) n) (n+27) P) (right : Fits (roots (withRoots T) n) (n+27) Q)
    (la : Anchor T a P U Q) (ra : Anchor T (invRev a) (invRev Q) (invRev U) (invRev P))
    (eq : U++S = (List.replicate n a).flatten)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q (invRev S) L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (len : 11*a.length ≤ G.length) : Flexible T (by omega) (T.can k (P++invRev S++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have l : 11*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length lb;omega
  have size := congrArg List.length eq
  rw [List.length_append,length_flatten_replicate] at size
  have sz := congrArg List.length cut.hv
  rw [FreeGroup.invRev_length,List.length_append,List.length_append] at sz
  have bound : G.length ≤ 72*a.length := by omega
  have fv : FracPower (invRev a) G := by
    refine ⟨n,d₂,e₁++invRev U,?_⟩
    rw [←S41.invRev_pow,←eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  have guard := guard_one pos rt can occ eq (by omega) cut
  have fd := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have fe := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  have fz := side_fit pos sel ⟨_,_,_,cut.triD,.inl rfl⟩
  have fj := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
  rw [←nextRoots_eq T (withRoots T) pos sel] at left right fd fe fz fj
  have res := cut.hres
  change (setData T (withRoots T)).can k _ = _ at res
  rw [setData_can_of_le T (withRoots T) le_rfl] at res
  have out := T.toTower.can_mem k le_rfl (P++invRev S++Q)
  rw [res] at out
  have part : U++invRev (d₂++G++e₁) = (List.replicate n a).flatten := by
    rw [←cut.hv,FreeGroup.invRev_invRev,eq]
  have ex : L++d₃++G++(e₃++R) ∈ T.Can k := by simpa only [List.append_assoc] using out
  have cl : oldClass T d₁ * oldClass T d₂ = oldClass T d₃ :=
    (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triD
  have arc : SupportsArc T a.length P U d₁ d₃ G := supportsArc lb rt rfl can (by omega) cl part ex len
  let z := (invRev a).rotate (invRev S).length
  have hz : Selection.Root T k z := (rt.inverse le_rfl).rotate pos le_rfl _
  have per : z.length = (invRev a).length := List.length_rotate _ _
  have pc : invRev U++invRev (invRev e₁++invRev G++invRev d₂) = (List.replicate n z).flatten := by
    have q : invRev e₁++invRev G++invRev d₂ = S := by
      have v := congrArg invRev cut.hv
      simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using v.symm
    rw [q,show z=(invRev a).rotate (invRev S).length by rfl,
      ←L515.pow_rotate (rt.inverse le_rfl).prim.length_pos,←S41.invRev_pow,←eq,
       FreeGroup.invRev_append,List.rotate_append_length_eq]
  have oc : invRev Q++invRev U++invRev P ∈ T.Can k := by
    simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl can
  have ec : invRev R++invRev e₃++invRev G++(invRev d₃++invRev L) ∈ T.Can k := by
    simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl out
  have cr : oldClass T (invRev e₂) * oldClass T (invRev e₁) = oldClass T (invRev e₃) := by
    have r := (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triE
    unfold oldClass
    rw [Tower.cls_invRev,Tower.cls_invRev,Tower.cls_invRev,←r,mul_inv_rev]
  have backarc : SupportsArc T (invRev a).length (invRev Q) (invRev U) (invRev e₂) (invRev e₃) (invRev G) := supportsArc lb hz per oc (by simp only [per,FreeGroup.invRev_length];omega) cr pc ec
    (by simp only [per,FreeGroup.invRev_length];omega)
  rw [res]
  refine ⟨out,?_⟩
  intro p I reading _
  by_cases ok : I.width+72*p≤n*p
  · exact .inl ok
  have gate : HasShortGate T := short_gate_of_six pos
  rw [List.append_assoc _ e₃] at reading ⊢
  by_cases far : I.start+10*p ≤ (L++d₃).length
  · obtain ⟨high,small,price⟩ := flank211 mix lb rt la cut.hL fz arc left fd fv len guard.1
      reading (by omega) far
    exact .inr (.inl ⟨by omega,gate,small,price⟩)
  have rev := reading.mirror (D:=withRoots T) rfl
  by_cases rightFar : (I.reflect (L++d₃++G++(e₃++R)).length).start+10*p ≤ (invRev R++invRev e₃).length
  · let K := I.reflect (L++d₃++G++(e₃++R)).length
    change Bar _ _ _ K at rev
    rw [FreeGroup.invRev_append,FreeGroup.invRev_append,FreeGroup.invRev_append,
      FreeGroup.invRev_append,← List.append_assoc _ (invRev G)] at rev
    have pay := flank211 mix lb (rt.inverse le_rfl) ra
      (show invRev Q = invRev R++invRev e₂ by rw [cut.hR,FreeGroup.invRev_append])
      (next_inv_fit T pos fj) backarc (next_inv_fit T pos right) (next_inv_fit T pos fe)
      (fracPower_invRev fv)
      (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];exact len)
      (by rw [FreeGroup.invRev_length];exact guard.2) rev (lt_of_not_ge ok) rightFar
    right;right
    change Permit _ _ _ _ K
    rw [FreeGroup.invRev_append,FreeGroup.invRev_append,FreeGroup.invRev_append,
      FreeGroup.invRev_append,← List.append_assoc _ (invRev G)]
    exact ⟨by have := pay.1;omega,gate,pay.2⟩
  have mid : min I.stop ((L++d₃).length+G.length) - max I.start (L++d₃).length ≤ 72*p := by
    by_cases same : p=a.length
    · omega
    have w := overlap_long (rt.inverse le_rfl) fv reading (by rwa [FreeGroup.invRev_length])
    omega
  have num := Nat.mul_le_mul_right p lb
  have bound := reading.bound
  simp only [Span.reflect,Span.stop,List.length_append,FreeGroup.invRev_length] at far rightFar mid bound
  exfalso;omega

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastFront
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Prefixes retaining part of a turned shoulder inherit protection
from the preceding chart. Once only the free tail remains, its own
width bound suffices. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A X U D C G H : Wd m} {I : Span}

theorem front209 [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 191 ≤ n) (hx : X ∈ Decided.fixedWords T)
    (e : X=U++D++C) (fd : Fits (nextRoots T hn).set 20 D)
    (bar : Bar (nextRoots T hn) X q I) (wide : 24*q ≤ I.width)
    (st : I.start = U.length+D.length) (same : A <+: X)
    (fit : Fits (roots (withRoots T) n) 42 G) (tail : Fits (roots (withRoots T) n) 20 H)
    (echo : Echo T X (U++G) I.start) : Front209 T A U (G++H) := by
  intro P E pa eq low
  rw [←List.append_assoc] at eq
  rcases le_total E.length H.length with small|large
  · exact .inl (tail.infix (List.suffix_of_suffix_length_le
      (show E <:+ U++G++H from ⟨P,eq⟩) (List.suffix_append _ _) small).isInfix)
  have sz := congrArg List.length eq
  rw [List.length_append,List.length_append] at sz
  have pg : P <+: U++G := List.prefix_of_prefix_length_le
    (show P <+: U++G++H from ⟨E,eq⟩) (List.prefix_append _ _) (by omega)
  have px := pa.trans same
  refine .inr (protected_of_bar mix lb hx e fd bar wide st px low ?_
    (fun side h => pg.trans (echo side h)))
  by_contra! long
  obtain ⟨_,x,cx,per,run⟩ := bar
  let j := min I.stop P.length
  have share : SamePrefix X (U++G) P.length := by
    obtain ⟨a,ha⟩ := px
    obtain ⟨b,hb⟩ := pg
    intro i hi
    rw [←ha,←hb,List.getElem?_append_left hi,List.getElem?_append_left hi]
  have part := (run.toReads.restrict (a:=I.start) (b:=j) le_rfl
    (by unfold j Span.stop;omega) (min_le_left ..)).copy share (min_le_right ..) pg.length_le
  rw [←nextRoots_eq T (withRoots T) hn rfl] at fit
  have cap := inside fit cx (P:=U) (Q:=[]) (by rw [List.append_nil];exact part)
  rw [per] at cap
  have pos := x.pos
  have len := pg.length_le
  rw [List.length_append] at len
  unfold j Span.stop at cap
  omega

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastTail
section
-- SPDX-License-Identifier: GPL-3.0-only






namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}

class ForkActive (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop where
  get : NearPay T

theorem retain27 {F : Roots (Fin m × Bool)} (bar : Bar F X q I) (st : I.start = P.length)
    (pre : P++Z <+: X) (keep : P++Z <+: A) (wide : 24*q ≤ Z.length)
    (last : P.length+Z.length ≤ I.stop) :
    ∃ J, Bar F A q J ∧ 24*q ≤ J.width ∧ J.start = P.length := by
  have same : SamePrefix X A (P++Z).length := by
    obtain ⟨D,e⟩ := pre
    obtain ⟨E,h⟩ := keep
    intro i hi
    rw [← e,← h,List.getElem?_append_left hi,List.getElem?_append_left hi]
  have can := keep.length_le
  obtain ⟨_,x,cx,px,r⟩ := bar
  rw [st] at r
  have rd := (r.restrict (a:=P.length) (b:=P.length+Z.length) le_rfl (by omega)
    last).copy same (by simp) can
  obtain ⟨e,le,z⟩ := extend_right rd (by
    intro t a
    rw [←same t (by rw [List.length_append];omega)]
    exact r.left t a)
  refine ⟨⟨P.length,e-P.length⟩,Bar.of_long ?_ cx px ?_,?_,rfl⟩
  · change 11*q ≤ e-P.length;omega
  · change Run A x P.length (P.length + (e-P.length))
    rw [Nat.add_sub_of_le (by omega)]
    exact z
  · change 24*q ≤ e-P.length;omega

def Ahead209 (T : TowerFull m n 10 0 (k : ℕ∞)) (A P U a : Wd m) : Prop :=
  ∃ X x, X ∈ Decided.fixedWords T ∧ A <+: X ∧ P++x <+: X ∧ x <+: U ∧ 24*a.length ≤ x.length

theorem front_short209 (fe : Fits (roots (withRoots T) n) 20 E) : Front209 T A L E := by
  intro P D _ eq le
  have size := congrArg List.length eq
  rw [List.length_append,List.length_append] at size
  have sub : D <:+ E := List.suffix_of_suffix_length_le
    (show D <:+ L++E from ⟨P,eq⟩) (List.suffix_append _ _) (by omega)
  exact .inl (fe.infix sub.isInfix)

theorem tail_prefix209 [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] {L₀ d₁ d₂ d₃ v₀ Y₀ : Wd m} (mix : Mix T) (lb : 191 ≤ n)
    (ahead : Ahead209 T L₀ P U a) (rt : Selection.Root T k a)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (base : (setData T (withRoots T)).TurnP1 k a P L d₁ d₂ d₃ v₀ Y₀)
    (left : Fits (roots (withRoots T) n) (n+27) P)
    (sub : H <+: d₃) (fh : Fits (roots (withRoots T) n) 20 H)
    (fe : Fits (roots (withRoots T) n) 20 E) :
    Front209 T L₀ L (H++E) ∧ CreditFit T (L++(H++E)) := by
  have fit : Fits (roots (withRoots T) n) 40 (H++E) := fh.append fe
  have hn : 1 ≤ n := by omega
  obtain ⟨A,x,ha,same,xa,xu,bx⟩ := ahead
  obtain ⟨z,cz,pz,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) hn rfl) occ
    ((at_root (D:=withRoots T) rfl hn).mpr rt) (show FracPower a U from ⟨i,pre.isInfix⟩)
  have bar : Bar (nextRoots T hn) (P++U++Q) a.length ⟨P.length,U.length⟩ :=
    Bar.of_long (by change 11*a.length ≤ U.length;have := xu.length_le;omega) cz pz run
  have front : P++x <+: P++U++Q := by
    obtain ⟨R,rfl⟩ := xu
    exact ⟨R++Q,by simp [List.append_assoc]⟩
  obtain ⟨I,held,wide,st⟩ := retain27 bar rfl front xa bx
    (by exact Nat.add_le_add_left xu.length_le _)
  obtain ⟨Y,hY⟩ := xa
  have ax := S44b.prefix_pow_comparable (S41.pow_prefix_pow a hn)
    (xu.trans pre) (by rw [S41.pow_one];omega)
  rw [S41.pow_one] at ax
  have old := base.hZ
  rw [setData_Can_of_le T (withRoots T) le_rfl] at old
  have echo' : Echo T A (L++H) I.start := by
    intro q F J J' side start
    obtain ⟨t,ht⟩ := sub
    have pref : L++H <+: L++d₃++[] := by
      rw [List.append_nil,←ht,←List.append_assoc];exact List.prefix_append _ _
    exact pref.trans (echo_full_power lb ha hY.symm base.hL rt ax
      ((setData T (withRoots T)).toTower.triAt_cls (i:=k) base.tri)
      (by rw [S41.invRev_pow,←base.hv₀]) old base.hD₂.le held st List.nil_prefix (by simp) side (start.trans st))
  have f := side_fit hn rfl (D:=withRoots T) ⟨_,_,_,base.tri,.inl rfl⟩
  rw [←nextRoots_eq T (withRoots T) hn rfl] at fit left f
  rw [base.hL,List.length_append] at st
  rw [base.hL,List.append_assoc] at hY
  refine ⟨front209 mix lb ha hY.symm f held wide st same (fh.mono (by omega)) fe
    (fun d s => echo' d s),?_⟩
  have echo : Echo T A L (L.length+d₁.length) := by
    intro q F J J' side start
    exact (List.prefix_append _ _).trans (echo' side (start.trans st.symm))
  have oldL := left.infix (show L <+: P from ⟨_,base.hL.symm⟩).isInfix
  intro one X p J pre current
  let V := L++(H++E)
  let v := min J.stop V.length - J.start
  change v+72*p ≤ n*p ∨ _
  by_cases ordinary : v+72*p≤n*p
  · exact .inl ordinary
  right
  have pos := current.pos
  have num := Nat.mul_le_mul_right p lb
  have a : L <+: A := ⟨d₁++(x++Y),by rw [←hY,List.append_assoc]⟩
  have b : L <+: X := (show L <+: V from (List.prefix_append _ _)).trans pre
  have same : SamePrefix X A L.length := by
    obtain ⟨Y,rfl⟩ := b
    obtain ⟨M,rfl⟩ := a
    intro t ht
    rw [List.getElem?_append_left ht,List.getElem?_append_left ht]
  have sameV : SamePrefix X V V.length := by
    obtain ⟨Y,h⟩ := pre
    change V++Y=X at h
    intro t ht
    rw [←h,List.getElem?_append_left ht]
  obtain ⟨len,x,cx,rfl,rx⟩ := current
  have read : Reads V x J.start (J.start+v) :=
    (rx.toReads.restrict le_rfl (by omega) (by unfold v;omega)).copy sameV
      (by unfold v;omega) le_rfl
  have bound := read.bound
  have last := inside fit cx (P:=L) (Q:=[]) (by rw [List.append_nil];exact read)
  have first := inside oldL cx (P:=[]) (Q:=H++E) (by rw [List.nil_append];exact read)
  simp only [V,List.length_append,List.length_nil,Nat.zero_add,Nat.add_mul] at first last bound
  have past : J.start+52*x.p ≤ L.length := by omega
  have reach : L.length ≤ J.start+v := by omega
  have cap : v ≤ L.length-J.start+20*x.p := by omega
  have rd := (rx.toReads.restrict (a:=J.start) (b:=L.length) le_rfl (by omega)
    (by unfold v at reach;omega)).copy same le_rfl a.length_le
  obtain ⟨stop,le,old⟩ := extend_right rd (by
    intro t ht
    rw [← same t (by omega)]
    exact rx.left t ht)
  let K : Span := ⟨J.start,stop-J.start⟩
  have oldBar : Bar (nextRoots T hn) A x.p K := by
    refine Bar.of_long (by change 11*x.p ≤ stop-J.start;omega) cx rfl ?_
    change Run A x J.start (J.start+(stop-J.start))
    rwa [Nat.add_sub_of_le (by omega)]
  obtain ⟨upper,small,cost⟩ := old_charge (J:=K) (w:=v) mix lb ha hY.symm f held wide st echo
    ForkActive.get (by intro h; change L.length-J.start+21*x.p<v at h;omega) oldBar
    past (by change L.length ≤ J.start+(stop-J.start);omega) (by change v ≤ L.length-J.start+31*x.p;omega) (by omega) (by change L.length-J.start+21*x.p<v → _;intro;omega)
  have newBar : Bar (nextRoots T hn) X x.p J := ⟨len,x,cx,rfl,rx⟩
  refine ⟨upper,small.transfer oldBar newBar rfl (by omega) a b,?_⟩
  apply FirstCredit.change cost
  obtain ⟨Y,hY⟩ := b
  obtain ⟨M,hM⟩ := a
  change X.take (J.start+11*x.p) = A.take (J.start+11*x.p)
  rw [←hY,←hM,List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]

theorem renew_tail209 {L₀ R₀ y : Wd m} (lb : 191 ≤ n)
    (pl0 : P <+: L₀) (lt0 : P.length < L₀.length)
    (ys : y++Q <:+ R₀) (yu : y <:+ U) (big : 24*a.length ≤ y.length)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (small : U.length ≤ n*a.length + 11*a.length)
    (res : T.can k (P++V++Q) = L++G++Y) (tail : TurnTail n 10 a U Q Y)
    (pl : L <+: P) 
    (fit : ∃ D E, G=D++E ∧ Fits (roots (withRoots T) n) 20 D ∧ Fits (roots (withRoots T) n) 20 E)
    (left : Fits (roots (withRoots T) n) (n+27) P)
    (protect : Front209 T L₀ L G)
    (full : CreditFit T (L++G)) :
    Half211 T L₀ R₀ (T.can k (P++V++Q)) := by
  have hn : 1 ≤ n := by omega
  have qr := (List.suffix_append y Q).trans ys
  obtain ⟨D,E,rfl,fd,fe⟩ := fit
  have fg := fd.append fe
  have simple (Z : Wd m) (out : T.can k (P++V++Q)=L++(D++E)++Z)
      (suf : Z <:+ R₀) (lt : Z.length < R₀.length) :
      Half211 T L₀ R₀ (T.can k (P++V++Q)) := by
    refine ⟨L,D++E,Z,out,pl.trans pl0,pl.length_le.trans_lt lt0,suf,lt,?_,protect,
      fg.mono (by decide),full⟩
    intro a' P' U' Q' rt' dense eq fu occ' long
    rw [← List.append_assoc L D] at eq
    rw [←nextRoots_eq T (withRoots T) hn rfl] at fd fe
    exact sparse_pair hn rt' dense eq fu occ' long fd fe
  have pos := rt.prim.length_pos
  have cap := ys.length_le
  rw [List.length_append] at cap
  have tail_short (W : Wd m) (sw : W <:+ U) (sm : W.length ≤ 11*a.length) :
      W++Q <:+ R₀ ∧ (W++Q).length < R₀.length := by
    obtain ⟨Z,hZ⟩ := List.suffix_of_suffix_length_le sw yu (by omega)
    have sc : W++Q <:+ y++Q := ⟨Z,by rw [← List.append_assoc,hZ]⟩
    exact ⟨sc.trans ys,by rw [List.length_append];omega⟩
  rcases tail_split249 hn rfl rt can occ pre large hv res tail with (s|⟨W,e,sw,f⟩)|⟨W,e,h⟩
  · exact simple Y res (s.trans qr) (by have := s.length_le;omega)
  · rw [← nextRoots_eq T (withRoots T) hn rfl] at f
    have fw : FracPower a W := ⟨i,sw.isInfix.trans pre.isInfix⟩
    have sm : W.length ≤ 11*a.length := by
      have := f a rt W (List.infix_refl _) fw
      omega
    obtain ⟨sc,lt⟩ := tail_short W sw sm
    rw [e] at res
    exact simple _ res sc lt
  · have sw : W <:+ U := ⟨_,e.symm⟩
    have sm : W.length ≤ 11*a.length := by
      rw [e,List.length_append,length_flatten_replicate] at small
      omega
    obtain ⟨sc,lt⟩ := tail_short W sw sm
    refine ⟨P,[],W++Q,?_,pl0,lt0,sc,lt,?_,front_short209 (fd.infix List.nil_prefix.isInfix),(fg.infix List.nil_prefix.isInfix).mono (by decide),?_⟩
    · simpa only [List.append_nil,List.append_assoc] using res.trans h
    · intro a' P' U' Q' rt' dense eq fu occ' long
      rw [List.length_nil]
      omega
    · rw [List.append_nil]
      exact credit_of_fits (by omega) (left.mono (by omega))

end Burnside253.Paths.WindowTurn
end

-- Burnside253/FastForms
section
-- SPDX-License-Identifier: GPL-3.0-only






namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a U V : Wd m} {I : Span}

theorem retain31 {F : Roots (Fin m × Bool)} (bar : Bar F X q I) (st : I.start = P.length)
    (pre : P++Z <+: X) (keep : P++Z <+: A) (wide : 31*q ≤ Z.length)
    (last : P.length+Z.length ≤ I.stop) :
    ∃ J, Bar F A q J ∧ 31*q ≤ J.width ∧ J.start = P.length := by
  have same : SamePrefix X A (P++Z).length := by
    obtain ⟨D,e⟩ := pre
    obtain ⟨E,h⟩ := keep
    intro i hi
    rw [← e,← h,List.getElem?_append_left hi,List.getElem?_append_left hi]
  have can := keep.length_le
  obtain ⟨_,x,cx,px,r⟩ := bar
  rw [st] at r
  have rd := (r.restrict (a:=P.length) (b:=P.length+Z.length) le_rfl (by omega)
    last).copy same (by simp) can
  obtain ⟨e,le,z⟩ := extend_right rd (by
    intro t a
    rw [←same t (by rw [List.length_append];omega)]
    exact r.left t a)
  refine ⟨⟨P.length,e-P.length⟩,Bar.of_long ?_ cx px ?_,?_,rfl⟩
  · change 11*q ≤ e-P.length;omega
  · change Run A x P.length (P.length + (e-P.length))
    rw [Nat.add_sub_of_le (by omega)]
    exact z
  · change 31*q ≤ e-P.length;omega

/-- Enlarge the retained suffix across E. It cannot reach the whole
right word because the latter contains a long terminal piece of U. -/
theorem terminal_piece {R₀ J a y : Wd m}
    (rt : Selection.Root T k a)
    (ys : y++Q <:+ R₀) (yu : y <:+ U) (fy : FracPower a U)
    (long : 24*a.length ≤ y.length) (re : Q=J++R)
    (fit : Fits (nextRoots T hn).set 20 E)
    (X : Wd m) :
    ∃ S G, S++G=E++R ∧ S <+: E ∧ G <:+ R₀ ∧ G.length < R₀.length ∧
      (0<S.length → ∀ P' : Wd m, P' <:+ X++S++G → P' <:+ P++U++Q → P'.length ≤ G.length) := by
  classical
  let ok (d : ℕ) := ∃ M G, M++G=E++R ∧ G <:+ P++U++Q ∧ G.length=d
  let d := Nat.findGreatest ok (E++R).length
  have sub : R <:+ P++U++Q := (show R <:+ Q from ⟨J,re.symm⟩).trans (List.suffix_append _ _)
  have lb : R.length ≤ d := by
    by_contra! bad
    exact Nat.findGreatest_is_greatest (P:=ok) bad
      (show R.length ≤ (E++R).length from (List.suffix_append _ _).length_le)
      (show ok R.length from ⟨E,R,rfl,sub,rfl⟩)
  have found : ok d := by
    by_cases z : d=0
    · have nil : R=[] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨E,R,rfl,sub,by omega⟩
    exact Nat.findGreatest_of_ne_zero (P:=ok) (n:=(E++R).length) rfl z
  obtain ⟨S,G,s,hg,len⟩ := found
  obtain ⟨M,l⟩ := List.suffix_of_suffix_length_le (List.suffix_append E R)
    (show G <:+ E++R from ⟨S,s⟩) (by omega)
  have short : G.length < (y++Q).length := by
    by_contra! bad
    have y' : y++Q <:+ P++U++Q := by
      obtain ⟨Y,hy⟩ := yu
      exact ⟨P++Y,by simp only [←hy,List.append_assoc]⟩
    obtain ⟨N,hN⟩ := List.suffix_of_suffix_length_le y' hg bad
    have e : S++N++y++J=E := by
      apply List.append_cancel_right (bs:=R)
      rw [←s,←hN,re]
      simp only [List.append_assoc]
    have occ : y <:+: E := ⟨S++N,J,e⟩
    have f := fit a rt y occ (Sec72.fracPower_infix fy yu.isInfix)
    have := rt.prim.length_pos
    omega
  have suff : G <:+ R₀ := (List.suffix_of_suffix_length_le hg (show y++Q <:+ P++U++Q from by
    obtain ⟨Y,hy⟩ := yu
    exact ⟨P++Y,by simp only [←hy,List.append_assoc]⟩) short.le).trans ys
  have pre : S <+: E := by
    rw [←l,←List.append_assoc] at s
    exact ⟨M,List.append_cancel_right s⟩
  refine ⟨S,G,s,pre,suff,short.trans_le ys.length_le,?_⟩
  intro pos P' read hist
  by_contra! bad
  let V := P'.drop (P'.length-(G.length+1))
  have lv : V.length=G.length+1 := by unfold V;rw [List.length_drop];omega
  have vs : V <:+ P' := List.drop_suffix ..
  obtain ⟨A,hA⟩ := List.suffix_of_suffix_length_le (vs.trans read)
    (show S++G <:+ X++S++G from ⟨X,(List.append_assoc ..).symm⟩)
    (by rw [List.length_append];omega)
  have le : V.length ≤ (E++R).length := by rw [←s,List.length_append];omega
  have gt : d < V.length := by omega
  exact Nat.findGreatest_is_greatest (P:=ok) gt le ⟨A,V,hA.trans s,vs.trans hist,rfl⟩

set_option maxHeartbeats 1200000 in
theorem renew211_double [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] (mix : Mix T) (odd : n%2=1) {L₀ R₀ : Wd m} {C H S : Wd m} (lb : 191 ≤ n)
    (pl : P <+: L₀) (lp : P.length < L₀.length) (qr : Q <:+ R₀) (lq : Q.length < R₀.length)
    (ahead : Ahead209 T L₀ P U a)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (rt : Selection.Root T k a) (pre : U <+: (List.replicate i a).flatten)
    (le : P = L++Z) (re : Q = J++R)
    (fz : Fits (nextRoots T hn).set 20 Z) (fj : Fits (nextRoots T hn).set 20 J)
    (d : Fits (nextRoots T hn).set 20 D) (w : Fits (nextRoots T hn).set 22 W)
    (f : Fits (nextRoots T hn).set 20 E)
    (fc : C.length ≤ 10*a.length)
    (cl : oldClass T Z * oldClass T C = oldClass T D)
    (compl : U++invRev (C++W++H) = (List.replicate n a).flatten)
    (ex : L++D++W++H++invRev U++S ∈ T.Can k)
    (guard : OneGuard (nextRoots T hn) (L++D) W a.length ∧
      OneGuard (nextRoots T hn) (invRev R++invRev E) (invRev W) a.length)
    (word : ∃ b ∈ (nextRoots T hn).set, b.length = a.length ∧ FracPower b W)
    (eq : V = L++D++W++E++R)
    (canU : P++U++Q ∈ T.Can k) (canV : V ∈ T.Can k)
    {y : Wd m} (ys : y++Q <:+ R₀) (yu : y <:+ U) (big : 24*a.length ≤ y.length)
    (ctx : oldClass T H * oldClass T J = oldClass T E) :
    Half211 T L₀ R₀ V := by
  obtain ⟨A,x,ha,same,xa,xu,bx⟩ := ahead
  obtain ⟨z,cz,pz,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) hn rfl) occ
    ((at_root (D:=withRoots T) rfl hn).mpr rt) (show FracPower a U from ⟨i,pre.isInfix⟩)
  have bar : Bar (nextRoots T hn) (P++U++Q) a.length ⟨P.length,U.length⟩ :=
    Bar.of_long (by change 11*a.length ≤ U.length;have := xu.length_le;omega) cz pz run
  obtain ⟨E',G,red,pref,suff,dim,last⟩ := terminal_piece (P:=P) rt ys yu
    (show FracPower a U from ⟨i,pre.isInfix⟩) big re f (L++D++W)
  have val : V=L++D++W++E'++G := by
    rw [eq,List.append_assoc (L++D++W),List.append_assoc (L++D++W) E',red]
  have f' := f.infix pref.isInfix
  have rc : oldClass T H * oldClass T Q = oldClass T (E'++G) := by
    unfold oldClass at ctx ⊢
    rw [red,re,Tower.cls_append,Tower.cls_append,←ctx,mul_assoc]
  have bl (Y : Wd m) (eqA : P++x++Y=A) : BridgeWithPrefix T a.length L Z (x++Y) D W E' := by
    have old := (TailChart.fixed_strip (by omega) ha).1
    rw [← eqA,List.append_assoc] at old
    exact bridge_left213 hn rt old cl (List.prefix_append _ _) xu bx compl ex
      canU (by rw [←val];exact canV) rc last

  have front : P++x <+: P++U++Q := by
    obtain ⟨R,rfl⟩ := xu
    exact ⟨R++Q,by simp [List.append_assoc]⟩
  obtain ⟨I,held,wide,st⟩ := retain27 bar rfl front xa bx
    (by exact Nat.add_le_add_left xu.length_le _)
  obtain ⟨Y,hY⟩ := xa
  have full : Echo T A (L++(D++W)) P.length := by
    have len : W.length ≤ 11*a.length := by
      obtain ⟨b,hb,pb,fb⟩ := word
      have := w b hb W (List.infix_refl _) fb
      omega
    have ax := S44b.prefix_pow_comparable (S41.pow_prefix_pow a hn)
      (xu.trans pre) (by rw [S41.pow_one];omega)
    rw [S41.pow_one] at ax
    have pow : invRev (List.replicate n a).flatten = C++(W++H++invRev U) := by
      rw [←compl,FreeGroup.invRev_append,FreeGroup.invRev_invRev];simp only [List.append_assoc]
    rw [← List.append_assoc L]
    intro q F K K' side start
    exact echo_full_power (Y:=S) lb ha hY.symm le rt ax cl pow
      (by simpa only [List.append_assoc] using ex) fc held st
      ((List.prefix_append W H).trans (List.prefix_append _ _)) len side start
  have ec : Echo T A L P.length := by
    intro q F K K' side start
    exact (List.prefix_append _ _).trans (full side start)
  have real := bl Y hY
  rw [le,List.length_append] at st ec
  rw [le,List.append_assoc] at hY
  have left : CreditFit T (L++D++W++E') := left_credit ForkActive.get mix (by omega) ha hY.symm fz held wide st d w f' (by decide)
    ⟨rfl,real⟩ ec guard.1 word
  have l : L <+: P := ⟨_,le.symm⟩
  refine ⟨L,D++W++E',G,by simp only [val,List.append_assoc],l.trans pl,
    lt_of_le_of_lt l.length_le lp,suff,dim,?_,?_,?_,?_⟩
  · intro b F M H root dense he fm occ long
    rw [←List.append_assoc L,←List.append_assoc L] at he
    apply sparse hn root dense he fm occ long d f' word w
    rw [←FreeGroup.invRev_append,red,FreeGroup.invRev_append]
    exact guard
  · apply front209 mix lb ha hY.symm fz held wide st same
    · rw [←nextRoots_eq T (withRoots T) hn rfl]
      exact d.append w
    · rw [←nextRoots_eq T (withRoots T) hn rfl]
      exact f'
    rw [←List.length_append,←le] at st
    rw [st];exact full
  · rw [←nextRoots_eq T (withRoots T) hn rfl]
    exact (d.append w).append f'
  · rw [←List.append_assoc L,←List.append_assoc L]
    exact left

theorem Ends211.anchors [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] (lb : 191 ≤ n) (h : Ends211 T P U Q a) :
    Anchor T a P U Q ∧ Anchor T (invRev a) (invRev Q) (invRev U) (invRev P) := by
  obtain ⟨A,B,x,y,ha,hb,xa,yb,xu,yu,bx,by'⟩ := h
  have ht := fixed_rev227 (by omega) hb
  have p : invRev Q++invRev y <+: invRev B := by
    simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix yb
  have q := prefix_invRev_of_suffix yu
  rw [←FreeGroup.invRev_length (L₁:=a),←FreeGroup.invRev_length (L₁:=y)] at by'
  exact ⟨.inl ⟨A,x,ha,xa,xu,by omega⟩,.inl ⟨_,_,ht,p,q,by omega⟩⟩
end Burnside253.Paths.WindowTurn
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {a P U Q V X Y L G R S : Wd m}





theorem forms_one [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] (mix : Mix T) (odd : n%2=1) {L₀ R₀ y : Wd m} (lb : 191 ≤ n)
    (ahead : Ahead209 T L₀ P U a) (pl0 : P <+: L₀) (lt0 : P.length < L₀.length)
    (ys : y++Q <:+ R₀) (yu : y <:+ U) (big : 24*a.length ≤ y.length) (ends : Ends211 T P U Q a)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (left : Fits (roots (withRoots T) n) (n+27) P) (right₀ : Fits (roots (withRoots T) n) (n+27) R₀)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V) :
    Flexible T (by omega) (T.can k (P++V++Q)) ∨ Half211 T L₀ R₀ (T.can k (P++V++Q)) := by
  have qr := (List.suffix_append y Q).trans ys
  have right := right₀.infix qr.isInfix
  have pos : 1 ≤ n := by omega
  have hn : 150 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have h3 := selected_ih3 T (withRoots T) pos sel
  have ha := (at_root sel pos).mpr rt
  have old : P++U++Q ∈ (setData T (withRoots T)).Can k := by
    rw [setData_Can_of_le T (withRoots T) le_rfl];exact can
  have large : 10*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn;omega
  have cuts := (setData T (withRoots T)).cuts_exposed209 (i:=k) (by simp) h3
    ((setData T (withRoots T)).toTower.sideFree_zero k h3) (by omega) ha old
    (fun L c h f => by
      have := (occ.2 [c] [] L Q h (by simp) ⟨a,ha,by simpa using f⟩).1
      contradiction)
    (fun R c h f => by
      have := (occ.2 [] [c] P R (by simp) h ⟨a,ha,by simpa using f⟩).2
      contradiction) pre large hv
  rcases cuts with ⟨L,D₁,D₂,D₃,W,E₁,E₂,E₃,R,compl,⟨F,exp⟩,h⟩|⟨L,D₁,H,E₃,Z,h,_,_,_,_,base,subH⟩|⟨L,E₃,Z,h⟩
  · have cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q V L D₁ D₂ D₃ W E₁ E₂ E₃ R :=
      ⟨h.hL,h.hR,h.hv,h.hres,h.hne,h.triD,h.triE⟩
    have sub : W <:+: V := ⟨D₂,E₁,h.hv.symm⟩
    have short : Fits (roots (withRoots T) n) 22 W ∨ Flexible T (by omega) (T.can k (P++V++Q)) := by
      rcases hv with eq|eq
      · let S := invRev V
        have e : V = invRev S := FreeGroup.invRev_invRev.symm
        rcases le_total (11*a.length) W.length with len|len
        · right
          rw [e] at cut ⊢
          obtain ⟨la,ra⟩ := ends.anchors lb
          exact strong_survive mix lb rt can occ long left right la ra eq cut len
        left
        have pref : V <+: (List.replicate n (invRev a)).flatten :=
          ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
        rw [← nextRoots_eq T (withRoots T) pos sel]
        apply fragment_fit (by decide) (show invRev a ∈ (nextRoots T pos).set from rt.inverse le_rfl)
          (show FracPower (invRev a) W from ⟨n,sub.trans pref.isInfix⟩)
        rw [FreeGroup.invRev_length];omega
      · exact .inl ((remainder pos sel rt pre small eq).infix sub)
    rcases short with short|done
    swap
    · exact .inl done
    have d := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
    have e := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T (withRoots T)).can k _ = _ at res
    rw [setData_can_of_le T (withRoots T) le_rfl] at res

    have front := side_fit pos sel ⟨_,_,_,cut.triD,.inl rfl⟩
    have back := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
    rw [← nextRoots_eq T (withRoots T) pos sel] at front back d e short
    have mid : ∃ b ∈ (nextRoots T pos).set, b.length = a.length ∧ FracPower b W := by
      rcases hv with hv|hv
      · have pref : V <+: (List.replicate n (invRev a)).flatten :=
          ⟨invRev U,by rw [← S41.invRev_pow,← hv,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
        exact ⟨invRev a,rt.inverse le_rfl,FreeGroup.invRev_length,n,sub.trans pref.isInfix⟩
      · have u : V <:+ U := ⟨_,hv.symm⟩
        exact ⟨a,rt,rfl,i,(sub.trans u.isInfix).trans pre.isInfix⟩
    right
    let S := invRev V
    have e' : V = invRev S := FreeGroup.invRev_invRev.symm
    have cut' := cut
    rw [e'] at cut'
    have guard := guard_one pos rt can occ compl large cut'
    have trL := (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triD
    have side := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inl rfl)⟩
    have pref : V <+: (List.replicate n (invRev a)).flatten :=
      ⟨invRev U,by rw [← S41.invRev_pow,← compl,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
    have fd : FracPower (invRev a) D₂ :=
      ⟨n,((show D₂ <+: V from ⟨W++E₁,by rw [←List.append_assoc,←cut.hv]⟩).trans pref).isInfix⟩
    rw [←nextRoots_eq T (withRoots T) pos sel] at side
    have sm := side (invRev a) (rt.inverse le_rfl) _ (List.infix_refl _) fd
    rw [FreeGroup.invRev_length] at sm
    rw [cut.hv] at compl
    rw [setData_Can_of_le T (withRoots T) le_rfl] at exp
    have lt : Q.length < R₀.length := by
      have := ys.length_le
      rw [List.length_append] at this
      have := rt.prim.length_pos
      omega
    exact renew211_double mix odd lb pl0 lt0 qr lt ahead occ rt pre cut.hL cut.hR front back d short e
      (by omega) trL compl exp guard mid (by rw [res]) can (T.toTower.can_mem k le_rfl _)
      ys yu big ((setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triE)
  · obtain ⟨D₂,D₃,t,td,eq⟩ := h.triD
    obtain ⟨E₁,E₂,te⟩ := h.triE
    have d := side_fit pos sel ⟨_,_,_,td,.inr (.inr rfl)⟩
    have e := side_fit pos sel ⟨_,_,_,te,.inr (.inr rfl)⟩
    have s := d.infix (show H <:+: D₃ from ⟨[],t,by simp [eq]⟩)
    have res := h.hres
    change (setData T (withRoots T)).can k _ = _ at res
    rw [setData_can_of_le T (withRoots T) le_rfl,List.append_assoc L H E₃] at res
    obtain ⟨guard,u⟩ := tail_prefix209 mix lb ahead rt occ pre base left subH s e
    exact .inr (renew_tail209 lb pl0 lt0 ys yu big rt can occ pre large hv small res h.tail
      ⟨_,h.hL.symm⟩ ⟨H,E₃,rfl,s,e⟩ left guard u)
  · obtain ⟨E₁,E₂,te⟩ := h.triE
    have e := side_fit pos sel ⟨_,_,_,te,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T (withRoots T)).can k _ = _ at res
    rw [setData_can_of_le T (withRoots T) le_rfl] at res
    exact .inr (renew_tail209 lb pl0 lt0 ys yu big rt can occ pre large hv small res h.tail
      h.hL ⟨[],_,by simp,e.infix (List.nil_prefix.isInfix),e⟩ left (front_short209 e) (credit_of_fits (by omega) (((left.infix h.hL.isInfix).append e).mono (by omega))))

end Burnside253.Paths.WindowTurn
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {a A B P U Q V X Y L E R : Wd m}

theorem ends229 (hn : 191 ≤ n)
    (ha : A ∈ Decided.fixedWords T) (hb : B ∈ Decided.fixedWords T)
    (la : L <+: A) (rb : R <:+ B)
    (fl : Fits (roots (withRoots T) n) (n+27) L)
    (fe : Fits (roots (withRoots T) n) 62 E)
    (fr : Fits (roots (withRoots T) n) (n+27) R)
    (e : L++E++R = P++U++Q) (pl : P <+: L) (qr : Q <:+ R)
    (rt : Selection.Root T k a) (pre : U <+: (List.replicate i a).flatten)
    (partL : L.length-P.length+E.length+65*a.length ≤ n*a.length)
    (partR : E.length+(R.length-Q.length)+65*a.length ≤ n*a.length)
    (room : n*a.length+2 < U.length+31*a.length) :
    Ends211 T P U Q a ∧ ∃ x y : Wd m, P++x <+: L ∧ x <+: U ∧ 24*a.length ≤ x.length ∧
      y++Q <:+ R ∧ y <:+ U ∧ 24*a.length ≤ y.length := by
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
  have m := fe a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [← eq,List.length_append,List.length_append] at room
  rw [List.length_append] at partL partR
  rw [Nat.add_mul] at l r
  have := Nat.mul_le_mul_right a.length hn
  refine ⟨⟨A,B,x,y,ha,hb,la,rb,?_,?_,by omega,by omega⟩,x,y,List.prefix_refl _,?_,by omega,List.suffix_refl _,?_,by omega⟩
  · rw [← eq];exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  · rw [← eq];exact List.suffix_append _ _
  · rw [← eq];exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  · rw [← eq];exact List.suffix_append _ _

end Burnside253.Paths.WindowTurn
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}

theorem forms_both [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] {x y : Wd m} (mix : Mix T) (odd : n%2=1) (lb : 191 ≤ n)
    (fixedL : ∃ A, A ∈ Decided.fixedWords T ∧ L <+: A)
    (fixedR : ∃ B, B ∈ Decided.fixedWords T ∧ R <:+ B)
    (px : P++x <+: L) (xu : x <+: U) (bx : 24*a.length ≤ x.length)
    (ys : y++Q <:+ R) (yu : y <:+ U) (by' : 24*a.length ≤ y.length)
    (ends : Ends211 T P U Q a)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (left : Fits (roots (withRoots T) n) (n+27) L) (right : Fits (roots (withRoots T) n) (n+27) R)
    (room : n*a.length+2 < U.length+31*a.length)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V) :
    Flexible T (by omega) (T.can k (P++V++Q)) ∨ Renew211 T L R (T.can k (P++V++Q)) := by
  have hn : 1 ≤ n := by omega
  have pl : P <+: L := (List.prefix_append _ _).trans px
  have qr : Q <:+ R := (List.suffix_append _ _).trans ys
  have pos := rt.prim.length_pos
  have lp : P.length < L.length := by have t:=px.length_le;rw [List.length_append] at t;omega
  obtain ⟨A,ha,la⟩ := fixedL
  obtain ⟨B,hb,rb⟩ := fixedR
  have ahead : Ahead209 T L P U a := ⟨A,x,ha,la,px.trans la,xu,bx⟩
  rcases forms_one mix odd lb ahead pl lp ys yu by' ends rt can occ pre long (left.infix pl.isInfix) right small hv
    with h|half
  · exact .inl h
  obtain ⟨i',b,ends',rt',can',occ',pre',long',_,bs,eq',out⟩ := mirror209 lb ends rt can occ pre long room hv
  have flip {d : ℕ} {X : Wd m} (fit : Fits (roots (withRoots T) n) d X) :
      Fits (roots (withRoots T) n) d (invRev X) := by
    rw [←nextRoots_eq T (withRoots T) hn rfl] at fit ⊢
    exact next_inv_fit T hn fit
  have r : invRev Q <+: invRev R := prefix_invRev_of_suffix qr
  have lq : (invRev Q).length < (invRev R).length := by
    have t := ys.length_le;rw [List.length_append] at t
    rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega
  have z : (invRev x)++invRev P <:+ invRev L := by
    simpa only [FreeGroup.invRev_append] using S71d.invRev_suffix_of_prefix px
  have back : Ahead209 T (invRev R) (invRev Q) (invRev U) b := by
    refine ⟨_,_,fixed_rev227 (by omega) hb,prefix_invRev_of_suffix rb,?_,
      prefix_invRev_of_suffix yu,by rw [bs,FreeGroup.invRev_length];exact by'⟩
    simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix (ys.trans rb)
  have f := forms_one mix odd lb back r lq z (S71d.invRev_suffix_of_prefix xu)
    (by rw [FreeGroup.invRev_length,bs];exact bx) ends' rt' can' occ' pre' long'
    (flip (right.infix qr.isInfix)) (flip left) (by rw [FreeGroup.invRev_length,bs];exact small) (V:=invRev V) eq'
  rw [out] at f
  rcases f with done|other
  · left
    simpa only [FreeGroup.invRev_invRev] using done.inv
  exact .inr (half.combine lb other (right.mono (by omega)))

end Burnside253.Paths.WindowTurn
end
