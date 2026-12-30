module
public import Stage03
public import Stage09
public import Stage10
public import Stage12
public import Stage14
public import Stage16
public import Stage18
public import Stage19
public import Stage20
public import Stage21
public import Stage23
public import Stage28
public import Stage33
public import Stage34

@[expose] public section

-- Burnside253/NextOneRange
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Geometry of exactly one strict phase in a tenth power. The
two uncovered margins are positive and at most one word period. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


namespace StrictShift
variable (ss : StrictShift Y v K F.length W.length t u 1)
include ss

theorem same_phase (lo : t ≤ j) (hi : j ≤ u) :
    (Y.s j).start = (Y.s t).start+(j-t)*W.length ∧
    (Y.s j).width = (Y.s t).width ∧ v j = v t := by
  induction j,lo using Nat.le_induction with
  | base => simp
  | succ j lo ih =>
    obtain ⟨d,w,p⟩ := ih (by omega)
    obtain ⟨st,wd,per⟩ := ss.move j lo hi
    rw [st,d,wd,w,per,p,show j+1-t=j-t+1 by omega,Nat.succ_mul,Nat.add_assoc]
    exact ⟨rfl,rfl,rfl⟩

theorem ten_bound : u ≤ t+9 := by
  by_contra! big
  have lo := ss.first.2.1
  have e := ((ss.range (t+10)) ⟨by omega,by omega⟩).2.2
  have st := (ss.same_phase (j:=t+10) (by omega) (by omega)).1
  rw [Nat.add_sub_cancel_left] at st
  unfold Span.stop at e
  omega

theorem phase_width (il : Index (nextRoots T one) K v Y) :
    (Y.s t).width < W.length+v t := by
  have ht := ss.first.1
  have hu := ((ss.range (t+1)) ⟨by omega,ss.room⟩).1
  obtain ⟨a,hitA,sa,pa⟩ := il.label ht
  obtain ⟨b,hitB,sb,pb⟩ := il.label hu
  have ba : Square.Bar (nextRoots T one) Y.w (v t) (Y.s t) := by
    rw [sa,pa];exact Square.marked_bar hitA
  have bb : Square.Bar (nextRoots T one) Y.w (v (t+1)) (Y.s (t+1)) := by
    rw [sb,pb];exact Square.marked_bar hitB
  obtain ⟨_,x,cx,px,rx⟩ := ba
  obtain ⟨_,z,cz,pz,rz⟩ := bb
  obtain ⟨s,e⟩ := il.strict ht hu (by omega)
  obtain ⟨move,_,same⟩ := ss.move t le_rfl ss.room
  have ov := (rx.ordered_overlap rz cx cz s e).2.2.2 (by omega)
  unfold Span.stop at ov
  omega

theorem margins :
    let l := (Y.s t).start - F.length
    let d := F.length+10*W.length - (Y.s u).stop
    0 < l ∧ l ≤ W.length ∧ 0 < d ∧ d ≤ W.length ∧
      l+d+(Y.s t).width+(u-t)*W.length = 10*W.length := by
  dsimp only
  have l := ss.first.2.1
  have lo := ss.lo
  have r' := ss.last.2.2
  have r := ss.hi
  have b := ss.room
  obtain ⟨st,w,_⟩ := ss.same_phase (j:=u) (by omega) le_rfl
  unfold Span.stop at r' r ⊢
  omega

end StrictShift
end Burnside253.Paths.Track
end

-- Burnside253/NextBudgetEdge
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Two consecutive separators translated one word period backwards
cut the interaction at the left edge of a strict interval. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


namespace StrictShift
variable (ss : StrictShift Y v K F.length W.length t u 1)
include ss


private theorem edge_door (il : Index (nextRoots T one) K v Y)
    (eq : Y.w = F++ten W++G) (wide' : F.length+W.length+31*v t ≤ (Y.s t).stop)
    {d : ℕ} (hd : d + 10*v t ≤ 31*v t) :
    ∃ b : Wd m, Selection.Root T k b ∧
      (Y.w.drop (F.length+d)).take (10*v t) = ten b := by
  have lo := ss.lo
  have hi := ss.first.2.2
  obtain ⟨u,hu,atU,per⟩ := il.label ss.first.1
  have bar : Bar (nextRoots T one) Y.w (v t) (Y.s t) := by
    rw [atU,per]
    exact Square.marked_bar hu
  obtain ⟨P,b,R,hb,pb,e,w⟩ := Bridge.block (d:=F.length+(d+W.length)-(Y.s t).start)
      (e:=0) bar (by unfold Span.stop at wide';omega)
  have shift := block_window (q:=10) (z:=d) (d:=10*v t) eq (by omega)
  have sz : P.length = F.length+(d+W.length) := by omega
  change Y.w = P++ten b++R at w
  have size : (ten b).length = 10*v t := by rw [ten,length_flatten_replicate,pb]
  refine ⟨b,hb,?_⟩
  rw [shift,←sz,w,List.append_assoc,List.drop_left,←size,List.take_left]

theorem edge_silent (il : Index (nextRoots T one) K v Y) (hl : Records l C)
    (eq : Y.w = F++ten W++G) (prev : On K (t-1))
    (early : (Y.s (t-1)).stop < F.length+11*v t)
    (wide : F.length+31*v t ≤ (Y.s t).start)
    (wide' : F.length+W.length+31*v t ≤ (Y.s t).stop) :
    Descending.silent C (t-1) true := by
  obtain ⟨b,hb,cut⟩ := ss.edge_door il eq wide' (d:=11*v t) (by omega)
  obtain ⟨c,hc,cut'⟩ := ss.edge_door il eq wide' (d:=21*v t) (by omega)
  let a := F.length+11*v t
  let P := Y.w.take a
  let S := Y.w.drop a
  let R := S.drop (10*v t)
  have first : S = ten b ++ R := by
    rw [←cut]
    exact (List.take_append_drop _ _).symm
  have second : R = ten c ++ R.drop (10*v t) := by
    have right : R.take (10*v t) = ten c := by
      unfold R S a
      rw [List.drop_drop,show F.length+11*v t+10*v t=F.length+21*v t by omega]
      exact cut'
    rw [←right]
    exact (List.take_append_drop _ _).symm
  have split : Y.w = P++ten b++[]++ten c++R.drop (10*v t) := by
    rw [List.append_nil,List.append_assoc,List.append_assoc,←second,←first]
    exact (List.take_append_drop _ _).symm
  have cap := (l.pin_start.bar _ ss.first.1).bound
  unfold Span.stop at cap
  have start : P.length = F.length+11*v t := by
    unfold P a
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have sh : t-1+1=t := Nat.sub_add_cancel ss.first.1.1
  have post : (P++ten b++[]++ten c).length ≤ (Y.s (t-1+1)).start := by
    have m := List.length_take_le (10*v t) (Y.w.drop (F.length+11*v t))
    have n' := List.length_take_le (10*v t) (Y.w.drop (F.length+21*v t))
    rw [cut] at m
    rw [cut'] at n'
    rw [sh,List.append_nil,List.length_append,List.length_append]
    omega
  exact (hl.silent_pair prev (by rw [sh];exact ss.first.1) split hb hc
    (by omega) post).1

end StrictShift
end Burnside253.Paths.Track
end

-- Burnside253/NextBudgetEdgeStop
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! An eleven-period contact identifies the preceding phase and its right blocker. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


namespace StrictShift
variable (ss : StrictShift Y v K F.length W.length t u 1)
include ss



theorem edge_stop (il : Index (nextRoots T one) K v Y) (_hl : Records l C)
    (eq : Y.w = F++ten W++G) (prev : On K (t-1))
    (prior : (Y.s (t-1)).start ≤ F.length)
    (late : F.length+11*v t ≤ (Y.s (t-1)).stop)
    (wide : F.length+21*v t ≤ (Y.s t).start)
    (wide' : F.length+W.length+21*v t ≤ (Y.s t).stop) :
    (Y.s (t-1)).stop + W.length = (Y.s t).stop ∧ v (t-1) = v t := by
  have pos := ss.first.1.1
  have gap : F.length+21*v t ≤ F.length+W.length := wide.trans ss.lo
  have lo := ss.lo
  have hi := ss.first.2.2
  have shift (j : ℕ) (left : F.length ≤ j) (right : j+W.length < F.length+10*W.length) :
      Y.w[j]? = Y.w[j+W.length]? := by
    have e := block_letter (q:=10) (z:=j-F.length) eq (by omega)
    rwa [show F.length+(j-F.length)=j by omega,
        show F.length+(j-F.length+W.length)=j+W.length by omega] at e
  obtain ⟨_,x,cx,px,run⟩ := l.pin_start.bar _ ss.first.1
  obtain ⟨_,y,cy,py,old⟩ := l.pin_start.bar _ prev
  obtain ⟨z,cz,pz,align⟩ := (nextRoots T one).translate cx W.length 0
  have phase (j : ℕ) : z.letter j = x.letter (j+W.length) := by
    simpa only [Nat.zero_add,Nat.add_comm W.length] using align j
  have mt : Match z y F.length (11*v t) := by
    intro j left right
    apply Option.some.inj
    rw [phase,←old.at_pos j (by omega) (by omega),shift j left (by omega)]
    exact (run.at_pos _ (by omega) (by omega)).symm
  have same : z = y := by
    by_contra ne
    have := (overlap cz cy ne mt).1
    omega
  subst z
  refine ⟨?_,by omega⟩
  rcases lt_trichotomy ((Y.s (t-1)).stop+W.length) (Y.s t).stop with lt|eq|gt
  · apply False.elim
    apply old.right
    rw [shift _ (by omega) (by omega),phase]
    exact run.at_pos _ (by omega) lt
  · exact eq
  · let j := (Y.s t).stop-W.length
    have endp : j+W.length = (Y.s t).stop := by unfold j; omega
    apply False.elim
    apply run.right
    rw [←endp,←shift _ (by omega) (by omega),←phase]
    exact old.at_pos _ (by omega) (by omega)

end StrictShift
end Burnside253.Paths.Track
end

-- Burnside253/NextOneEdgeLink
section
-- SPDX-License-Identifier: GPL-3.0-only







/-! A left-hand gate may be aligned at its right endpoint. Reflection
turns a transported suffix into a transported prefix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (State Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k K t i j u a b d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {v v' : ℕ → ℕ} {A B A' B' Y Y' : Config m} {C : Chain}
    {F G W : Wd m}
local notation "cv" => T.toTower.cls k
local notation "GroupK" => FreeGroup (Fin m) ⧸ T.toTower.N k

theorem Linked.reverse {z : GroupK} (base : Reflected K v v' A A')
    (base' : Reflected K v v' B B') (hi : On K i) (hj : On K j)
    (fit : (A.s i).stop ≤ A.w.length) (fit' : (B.s j).stop ≤ B.w.length)
    (h : Linked T A' B' (K+1-i) (K+1-j) d z) :
    Linked T A B i j d (cv B.w * z * (cv A.w)⁻¹) := by
  obtain ⟨D,P,Q,gate,len,⟨U,ex⟩,⟨V,ey⟩,eq,lo,hi',lo',hj'⟩ := h
  rw [base.start hi] at lo
  rw [base'.start hj] at lo'
  rw [base.span i hi] at hi'
  rw [base'.span j hj] at hj'
  have e : A.w = invRev U ++ invRev D ++ invRev P := by
    rw [base.word] at ex
    simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append,List.append_assoc] using
      congrArg invRev ex
  have e' : B.w = invRev V ++ invRev D ++ invRev Q := by
    rw [base'.word] at ey
    simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append,List.append_assoc] using
      congrArg invRev ey
  refine ⟨invRev D,invRev U,invRev V,gate.inverse le_rfl,by rw [FreeGroup.invRev_length,len],
    ⟨_,e⟩,⟨_,e'⟩,?_,?_⟩
  · simp only [e,e',Tower.cls_append,Tower.cls_invRev,eq]
    group
  · simp only [e,e',Span.stop,Span.reflect,List.length_append,FreeGroup.invRev_length] at lo hi' lo' hj' fit fit' ⊢
    omega

/-- The second gate knows the entire phase at the beginning of its bar,
since its distance to the left endpoint is fixed by the first gate. -/
private theorem Linked.second_phase {i' j' : ℕ} {z : GroupK}
    (u : Ordered (nextRoots T one) K v A) (w : Ordered (nextRoots T one) K v B)
    (can : A.w ∈ T.Can k) (can' : B.w ∈ T.Can k)
    (li : On K i) (lj : On K j) (il : i < j)
    (li' : On K i') (lj' : On K j') (il' : i' < j')
    (pi : v i = v i') (pj : v j = v j')
    (lc : Linked T A B i i' (v i) z) (mc : Linked T A B j j' (v j) z) :
    A.phase v j = B.phase v j' := by
  have vl := w.bar i' li'
  have vs := w.bar j' lj'
  have us := u.bar j lj
  rw [← pi] at vl
  rw [← pj] at vs
  obtain ⟨L,P,P',a,ha,pu,pv,pl,sp,ep,sp',ep'⟩ := lc
  obtain ⟨M,Q,Q',d,hd,qu,qv,ql,sq,eq,sq',eq'⟩ := mc
  have first := (Bridge.one_align can can' a d pu pv qu qv pl ql (u.bar _ li) vl us vs
    (u.lt _ _ li lj il) (w.lt _ _ li' lj' il')
    sp (by omega) sp' (by omega) sq (by omega) sq' (by omega) (by omega) (by omega)).2
  have anchor := Bridge.anchor qu qv hd.ge
  unfold Config.phase
  rw [←pj]
  apply List.ext_getElem?
  intro h
  by_cases lt : h < v j
  · rw [List.getElem?_take_of_lt lt,List.getElem?_take_of_lt lt,List.getElem?_drop,List.getElem?_drop]
    exact anchor.inside us vs sq eq sq' eq' (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [List.getElem?_eq_none (by rw [List.length_take];omega),
      List.getElem?_eq_none (by rw [List.length_take];omega)]

namespace Cube
variable (l : Cube T (withRoots T) one K v Y) (f : Cube T (withRoots T) one K v' Y')

/-- The prefix and reversed suffix corrections meet on opposite sides
of a mark. -/
theorem reflected_corr (base : Reflected K v v' Y Y') (hi : On K i) (hi' : On K (i+1))
    {x y : State} (bits : ∀ j, On K j → y (K+1-j) = x j) :
    cv (l.v x).w * f.corr y (K+1-i) = l.corr x (i+1) * cv Y.w := by
  let a : State := fun j => if j ≤ i then x j else false
  have trunc : fromIndex a (i+1) = zero := by
    funext j
    simp only [fromIndex,a,zero]
    split_ifs <;> first | rfl | omega
  have rev := (l.reflect_from f base bits).word
  have rev' := (l.reflect_from f base (x:=a) (y:=fromIndex y (K+1-i)) (by
    intro j hj
    have bound := hj.2
    have lim := hi.2
    simp only [fromIndex,a,bits _ hj,show K+1-i ≤ K+1-j ↔ j ≤ i by omega])).word
  rw [l.corr_before hi' (y:=a) (by intro j _ lt; simp [a,show j ≤ i by omega])]
  rw [corr,corr,trunc,l.start,rev,rev',Tower.cls_invRev,Tower.cls_invRev]
  group


include f in
theorem link_reverse (base : Reflected K v v' Y Y')
    (hi : On K i) (hi' : On K (i+1)) (hj : On K j) (hj' : On K (j+1))
    {x y : State} (bit : x i = y j) {z : GroupK}
    (phase : Y'.phase v' (K+1-i) = Y'.phase v' (K+1-j))
    (val : cv (Y'.pre (K+1-j)) = (cv Y.w)⁻¹*z*cv Y.w*cv (Y'.pre (K+1-i))) :
    Linked T (l.v x) (l.v y) i j (v i) (l.corr y (j+1)*z*(l.corr x (i+1))⁻¹) := by
  let rev := fun (x : State) => fun a => x (K+1-a)
  have bits (x : State) (a : ℕ) (ha : On K a) : rev x (K+1-a) = x a := by
    unfold rev
    rw [show K+1-(K+1-a)=a by have := ha.2;omega]
  have cut := f.link f (x:=rev x) (y:=rev y) hi.reverse hj.reverse phase
    (by rw [bits _ _ hi,bits _ _ hj,bit]) val
  have b := cut.reverse (l.reflect_from f base (bits x)) (l.reflect_from f base (bits y)) hi hj
    ((l.valid x).bar _ hi).bound ((l.valid y).bar _ hj).bound
  have c := l.reflected_corr f base hi hi' (bits x)
  have c' := l.reflected_corr f base hj hj' (bits y)
  rw [base.period _ hi] at b
  have repl : cv (l.v y).w * (f.corr (rev y) (K+1-j) * ((cv Y.w)⁻¹*z*cv Y.w) *
      (f.corr (rev x) (K+1-i))⁻¹) * (cv (l.v x).w)⁻¹ =
      l.corr y (j+1)*z*(l.corr x (i+1))⁻¹ := by
    rw [← mul_assoc,← mul_assoc,c',mul_assoc _ _ (cv (l.v x).w)⁻¹,
      ← mul_inv_rev,c]
    group
  rwa [repl] at b


include f in
theorem edge_width (base : Reflected K v v' Y Y') {z : GroupK}
    (hi : On K i) (hj : On K (i+1)) (hk : On K (i+2)) (hu : On K (i+3))
    (h₀ : Y'.phase v' (K+1-i) = Y'.phase v' (K+1-(i+1)))
    (e₀ : cv (Y'.pre (K+1-(i+1))) = (cv Y.w)⁻¹*z*cv Y.w*cv (Y'.pre (K+1-i)))
    (h₁ : Y.phase v (i+1) = Y.phase v (i+2))
    (e₁ : cv (Y.pre (i+2)) = z*cv (Y.pre (i+1)))
    (h₂ : Y.phase v (i+2) = Y.phase v (i+3))
    (e₂ : cv (Y.pre (i+3)) = z*cv (Y.pre (i+2)))
    (per : v i = v (i+1)) {x y : State} (a : x i = y (i+1)) (b : x (i+1) = y (i+2))
    (c : x (i+2) = y (i+3)) :
    l.w x (i+1) = l.w y (i+2) ∧ (l.mark x (i+1) 85 ↔ l.mark y (i+2) 85) := by
  have left := l.link_reverse f base hi hj hj hk a h₀ e₀
  have mid := l.link l hj hk h₁ b e₁
  have right := l.link l hk hu h₂ c e₂
  have step := l.link_step l hj hk h₁ b e₁
  rw [step] at right
  have width := eq_middle (l.valid x).toOrdered (l.valid y).toOrdered (l.valid x).can (l.valid y).can
    hi hj hk (by omega) (by omega) hj hk hu (by omega) (by omega) per
    (by rw [← l.phase_length hj,← l.phase_length hk,h₁])
    (by rw [← l.phase_length hk,← l.phase_length hu,h₂]) left mid right
  refine ⟨width,?_⟩
  have pv : v (i+1) = v (i+2) := by rw [← l.phase_length hj,← l.phase_length hk,h₁]
  have ph := Linked.second_phase (l.valid x).toOrdered (l.valid y).toOrdered
    (l.valid x).can (l.valid y).can hi hj (by omega) hj hk (by omega) per pv left mid
  have a := (l.valid x).bar _ hj
  have b := (l.valid y).bar _ hk
  unfold Config.phase at ph
  unfold Cube.mark
  rw [pv] at a ph ⊢
  exact ⟨fun h => h.of_phase b ph width,fun h => h.of_phase a ph.symm width.symm⟩

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/NextOneEdgeMargin
section
-- SPDX-License-Identifier: GPL-3.0-only






/-! The one-phase left margin. The preceding interval may start outside
the tenth power. Only its right end and the phase at that end are used. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (State Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {f : Cube T (withRoots T) one K v' Y'}
    {F G W X L : Wd m}
local notation "cv" => T.toTower.cls k

namespace StrictShift
variable (ss : StrictShift Y v K F.length W.length t u 1)
include ss

theorem prev_rev
    (base : Reflected K v v' Y Y') (eq : Y.w = F++ten W++G)
    (prev : On K (t-1)) (per : v (t-1) = v t)
    (late : F.length+v t ≤ (Y.s (t-1)).stop)
    (stop : (Y.s (t-1)).stop+W.length = (Y.s t).stop) :
    Y'.phase v' (K+1-(t-1)) = Y'.phase v' (K+1-t) ∧
    cv (Y'.pre (K+1-t)) =
      (cv Y.w)⁻¹*cv (F++W++invRev F)*cv Y.w*cv (Y'.pre (K+1-(t-1))) := by
  have cap := ss.first.2.2
  have eq' : Y'.w = invRev G ++ (List.replicate 10 (invRev W)).flatten ++ invRev F := by
    simp only [base.word,eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have len : Y.w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  let d := F.length + 10*W.length - (Y.s t).stop
  have st : (Y'.s (K+1-t)).start = (invRev G).length+d := by
    rw [base.start ss.first.1,FreeGroup.invRev_length]
    unfold d
    omega
  have st' : (Y'.s (K+1-(t-1))).start = (invRev G).length+(d+(invRev W).length) := by
    rw [base.start prev,FreeGroup.invRev_length,FreeGroup.invRev_length]
    unfold d
    omega
  constructor
  · rw [Config.phase,Config.phase,st,st',base.period _ prev,base.period _ ss.first.1,per]
    exact (block_window eq' (by rw [FreeGroup.invRev_length];unfold d;omega)).symm
  rw [Config.pre,Config.pre,st,st',block_class T eq' (by rw [FreeGroup.invRev_length];unfold d;omega)]
  simp only [eq,ten,Tower.cls_append,Tower.cls_invRev,Tower.cls_pow]
  group

theorem edge_cell (hl : Records l C) (f : Cube T (withRoots T) one K v' Y')
    (base : Reflected K v v' Y Y') (eq : Y.w = F++ten W++G)
    (prev : On K (t-1)) (per : v (t-1) = v t) (enough : t+2 ≤ u)
    (late : F.length+v t ≤ (Y.s (t-1)).stop)
    (stop : (Y.s (t-1)).stop+W.length = (Y.s t).stop) :
    Incoming.atSite C t true = Incoming.atSite C (t+1) true := by
  obtain ⟨h₀,e₀⟩ := ss.prev_rev (T:=T) base eq prev per late stop
  have mid (j : ℕ) (lo : t ≤ j) (hi : j+1 ≤ u) :
      Y.phase v j = Y.phase v (j+1) ∧
      cv (Y.pre (j+1)) = cv (F++W++invRev F)*cv (Y.pre j) := by
    obtain ⟨st,_,p₁⟩ := ss.move j lo hi
    have a := ((ss.range j) ⟨lo,by omega⟩).2.1
    obtain ⟨on,_,b⟩ := (ss.range _) ⟨by omega,hi⟩
    have big := (l.pin_start.bar _ on).large
    unfold Span.stop at b
    exact Y.vertex_period T (q:=10) (z:=(Y.s j).start-F.length) eq
      (by omega) (by omega) p₁.symm (by omega)
  obtain ⟨h₁,e₁⟩ := mid t le_rfl (by omega)
  obtain ⟨h₂,e₂⟩ := mid (t+1) (by omega) enough
  have hi := ss.first.1
  have hj := ((ss.range (t+1)) ⟨by omega,by omega⟩).1
  have hk := ((ss.range (t+2)) ⟨by omega,enough⟩).1
  have data (a b c : Bool) :
      l.w (Cube.patch t a b c) t = l.w (Cube.patch (t+1) a b c) (t+1) ∧
      (l.mark (Cube.patch t a b c) t 85 ↔ l.mark (Cube.patch (t+1) a b c) (t+1) 85) := by
    have key := l.edge_width f base (z:=cv (F++W++invRev F)) prev (x:=Cube.patch t a b c)
      (y:=Cube.patch (t+1) a b c)
    rw [Nat.sub_add_cancel hi.1,show t-1+2=t+1 by have := hi.1; omega,
      show t-1+3=t+2 by have := hi.1; omega] at key
    exact key hi hj hk h₀ e₀ h₁ e₁ h₂ e₂ per (by simp [Cube.patch,show t-1 ≠ t by have := hi.1;omega])
      (by simp [Cube.patch]) (by simp [Cube.patch,show t+1 ≠ t-1 by omega])
  have Fsame (a b c) : (entry C t).F a b c = (entry C (t+1)).F a b c := by
    rw [hl.reading _ (hl.isOn.mpr hi),hl.reading _ (hl.isOn.mpr hj),(data a b c).1]
  have tags (a b c) : (entry C t).tag a b c = (entry C (t+1)).tag a b c := by
    apply Bool.eq_iff_iff.mpr
    rw [hl.tags _ (hl.isOn.mpr hi),hl.tags _ (hl.isOn.mpr hj),(data a b c).2]
  have pay : (Incoming.paySite C t true).F = (Incoming.paySite C (t+1) true).F := by
    funext a b c
    rw [Incoming.pay_as (hl.eligible hl.force_valid (hl.isOn.mpr hi)),
      Incoming.pay_as (hl.eligible hl.force_valid (hl.isOn.mpr hj))]
    simp only [Incoming.proposed,Descending.site,Descending.orientedTag,↓reduceIte,Fsame,tags,
      hl.boost _ (hl.isOn.mpr hi),hl.boost _ (hl.isOn.mpr hj),
      hl.period _ (hl.isOn.mpr hi),hl.period _ (hl.isOn.mpr hj),(ss.move t le_rfl (by omega)).2.2]
  change Incoming.Cell.mk (Adaptive.Site.mk (entry C t).p (entry C (t+1)).p (Incoming.paySite C t true).F)
    (entry C (t-1)).p = Incoming.Cell.mk (Adaptive.Site.mk (entry C (t+1)).p (entry C (t+2)).p
    (Incoming.paySite C (t+1) true).F) (entry C t).p
  rw [pay,hl.period _ (hl.isOn.mpr hi),hl.period _ (hl.isOn.mpr hj),
    hl.period _ (hl.isOn.mpr hk),hl.period _ (hl.isOn.mpr prev),per,
    (ss.move (t+1) (by omega) enough).2.2,(ss.move t le_rfl (by omega)).2.2]


theorem edge_margin (il : Index (nextRoots T one) K v Y) (hl : Records l C)
    (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 144 ≤ n) (eq : Y.w = F++ten W++G) (enough : t+2 ≤ u)
    (prev : On K (t-1)) (prior : (Y.s (t-1)).start ≤ F.length) (loud : ¬Descending.silent C (t-1) true)
    (ne : Incoming.atSite C t true ≠ Incoming.atSite C (t+1) true) :
    (Y.s t).start-F.length < (W.length-(Y.s t).width)+31*v t := by
  by_contra! high
  have wide : F.length+31*v t ≤ (Y.s t).start := by have := ss.first.2.1;omega
  have wide' : F.length+W.length+31*v t ≤ (Y.s t).stop := by unfold Span.stop;omega
  have late : F.length+11*v t ≤ (Y.s (t-1)).stop :=
    le_of_not_gt fun e => loud (ss.edge_silent il hl eq prev e wide wide')
  obtain ⟨stop,per⟩ := ss.edge_stop il hl eq prev prior late (by omega) (by omega)
  obtain ⟨q,Z,B,f,base,iz,_,_⟩ := l.reversed_chart il (by omega)
  exact ne (ss.edge_cell hl f base eq prev per enough (by omega) stop)

end StrictShift
end Burnside253.Paths.Track
end

-- Burnside253/NextOneMargins
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Trimming a single phase of eight or nine strict sites leaves
two central sites. The bar and the step each exceed 62 periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


def marginSize (w d p : ℕ) : ℕ :=
  if 62*p < w ∧ 63*p < d then 31*p else 21*p

namespace StrictShift
variable (ss : StrictShift Y v K F.length W.length t u 1)
include ss


/-- Eight strict sites force both outer margins to contain a block
of 31 periods after alignment. For nine sites one side suffices. -/
theorem eight_nine_aux (il : Index (nextRoots T one) K v Y)
    (large : 53*v t < (Y.s t).width) (stride : 53*v t < W.length) :
    let h := (Y.s t).start-F.length
    let d := F.length+10*W.length-(Y.s u).stop
    let z := W.length-(Y.s t).width+marginSize (Y.s t).width W.length (v t)
    (u=t+7 → z ≤ h ∧ z ≤ d) ∧ (u=t+8 → z ≤ h ∨ z ≤ d) := by
  dsimp only
  obtain ⟨_,left,_,right,sum⟩ := ss.margins
  have width := ss.phase_width il
  constructor
  · intro e
    rw [show u-t=7 by omega] at sum
    unfold marginSize
    split <;> omega
  · intro e
    rw [show u-t=8 by omega] at sum
    unfold marginSize
    split <;> omega

theorem eight_nine (il : Index (nextRoots T one) K v Y)
    (large : 73*v t < (Y.s t).width) :
    let h := (Y.s t).start-F.length
    let d := F.length+10*W.length-(Y.s u).stop
    let z := W.length-(Y.s t).width+32*v t
    (u=t+7 → z ≤ h ∧ z ≤ d) ∧ (u=t+8 → z ≤ h ∨ z ≤ d) :=
  by
    dsimp only
    obtain ⟨_,left,_,right,sum⟩ := ss.margins
    have width := ss.phase_width il
    constructor
    · intro e
      rw [show u-t=7 by omega] at sum
      omega
    · intro e
      rw [show u-t=8 by omega] at sum
      omega

/-- Count the surviving consecutive sites after excising two to
four positions from each side, using the four-site margin test. -/
theorem two_central (il : Index (nextRoots T one) K v Y)
    (large : 53*v t < (Y.s t).width) (stride : 53*v t < W.length) (len : t+7 ≤ u) (left right : ℕ)
    (lo : left ≤ 4) (hi : right ≤ 4)
    (l4 : left = 4 → (Y.s t).start-F.length < W.length-(Y.s t).width+marginSize (Y.s t).width W.length (v t))
    (r4 : right = 4 → F.length+10*W.length-(Y.s u).stop < W.length-(Y.s t).width+marginSize (Y.s t).width W.length (v t)) :
    t + max 2 left + 1 + max 2 right ≤ u := by
  obtain ⟨eight,nine⟩ := ss.eight_nine_aux il large stride
  by_cases a : u=t+7
  · have := eight a
    omega
  by_cases b : u=t+8
  · have := nine b
    omega
  omega

end StrictShift
end Burnside253.Paths.Track
end

-- Burnside253/NextOneEdgeRight
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Reflection of the one-phase strict block and its short margin. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (State Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {F G W X L : Wd m}

theorem StrictShift.mirror_one (ss : StrictShift Y v K F.length W.length t u 1)
    (eq : Y.w = F++ten W++G) (base : Reflected K v v' Y Y')
    (ord : Ordered (nextRoots T one) K v Y) :
    StrictShift Y' v' K (invRev G).length (invRev W).length (K+1-u) (K+1-t) 1 := by
  have st := ss.first.1.1
  have en := ss.last.1.2
  have room := ss.room
  have len : Y.w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have lo : (Y'.s (K+1-u)).start ≤ (invRev G).length+(invRev W).length := by
    rw [base.start ss.last.1,FreeGroup.invRev_length,FreeGroup.invRev_length]
    have := ss.hi
    omega
  have hi : (invRev G).length+10*(invRev W).length ≤
      (Y'.s (K+1-t)).stop+(invRev W).length := by
    rw [base.stop ss.first.1 (ord.bar _ ss.first.1).bound,
      FreeGroup.invRev_length,FreeGroup.invRev_length]
    have := ss.lo
    omega
  refine ⟨⟨ss.mirror_inside eq base le_rfl (by omega),ss.mirror_inside eq base (by omega) le_rfl,
    ?_,lo,hi⟩,by decide,by omega,?_,?_,?_⟩
  · exact fun _ h => ss.mirror_inside eq base h.1 h.2
  · intro j left right
    let b := K+1-(j+1)
    have bt : t ≤ b := by unfold b;omega
    have bu : b+1 ≤ u := by unfold b;omega
    have a := ((ss.range b) ⟨bt,by omega⟩).1
    have c := ((ss.range (b+1)) ⟨by omega,bu⟩).1
    obtain ⟨s,w,p⟩ := ss.move b bt bu
    rw [show j+1=K+1-b by unfold b;omega,show j=K+1-(b+1) by unfold b;omega]
    rw [base.start a,base.start c,base.width a,base.width c,base.period _ a,base.period _ c,
      FreeGroup.invRev_length]
    have bd := (ord.bar _ c).bound
    unfold Span.stop at bd ⊢
    exact ⟨by omega,w.symm,p.symm⟩
  · intro j _ h small
    rcases h.eq_or_lt with rfl|lt
    · omega
    · exact lt


  · intro j l r
    obtain rfl : j = K+1-u := by omega
    exact lo

end Burnside253.Paths.Track
end

-- Burnside253/PriorEdge
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! A phase on either margin of the power can be omitted only across
a silent block. A single nonsilent interior edge detects every earlier
phase by translation. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich)
open Descending (Chain silent)
open Burnside253.Step (withRoots)
variable {m n k N i j t u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {p : ℕ → ℕ} {O : Config m} {C : Chain}
    {g : Cube T (withRoots T) hn N p O}
    {F G W : Wd m}

theorem StrictShift.prior [Stable T] (ss : StrictShift O p N F.length W.length t u 1)
    (eq : O.w = F++ten W++G) (ix : Index (nextRoots T hn) N p O) (h : Records g C)
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (on : On N (t-1)) (_ : ¬silent C (t-1) true) :
    (O.s (t-1)).start ≤ F.length := by
  by_contra! early
  have hd := ss.first.2.1
  have hi := ss.lo
  have sh : Orbit.Slide O.w F.length W.length :=
    ⟨by omega,Index.block_shift (q:=10) eq (by decide)⟩
  have valid (s) (lo : t ≤ s) (up : s ≤ u) := (ss.range s ⟨lo,up⟩).1
  have repeated (j) (lo : t ≤ j) (up : j ≤ u) :
      ∃ I, Rich (nextRoots T hn) O.w (p (t-1)) I ∧ F.length < I.start ∧
        I.start < (O.s j).start ∧ (t < j → (O.s (j-1)).start < I.start) := by
    induction j,lo using Nat.le_induction with
    | base =>
      exact ⟨_,ix.rich45 on,early,(ix.strict on ss.first.1 (by have := ss.first.1.1;omega)).1,
        fun ne => (lt_irrefl _ ne).elim⟩
    | succ j leg ih =>
      obtain ⟨I,ri,e,b,a⟩ := ih (by omega)
      have endp := (LetterBlock.bar ri).order (g.pin_start.bar _ (valid j leg (by omega))) b
      have room := (ss.range (j+1) ⟨by omega,up⟩).2.2
      obtain ⟨st,wd,_⟩ := ss.move j leg up
      have short : I.stop+W.length < F.length+10*W.length := by
        unfold Span.stop at endp room ⊢
        omega
      obtain ⟨J,rj,ej,mv,_⟩ := sh.next ri ⟨e,by omega⟩ short
      refine ⟨J,rj,ej.1,by omega,fun _ => ?_⟩
      rw [Nat.add_sub_cancel]
      rcases leg.eq_or_lt with same|strict
      · rw [←same]
        omega
      have rise := (ss.move (j-1) (by omega) (by omega)).1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at rise
      specialize a strict
      omega
  obtain ⟨d,l,r,loud⟩ := loud
  obtain ⟨I,ri,_,b,a⟩ := repeated (d+1) (by omega) (by omega)
  specialize a (by omega)
  rw [Nat.add_sub_cancel] at a
  apply loud
  apply (h.quiet_hidden (b:=zero) Stable.mix (valid d (by omega) (by omega))
    (valid (d+1) (by omega) (by omega)) (by simp [zero]) (by simp [zero]) ?_).1
  rw [g.start]
  exact ⟨_,_,LetterBlock.bar ri,a,b,.inl ri.width⟩

#print axioms StrictShift.prior
end Burnside253.Paths.Track
end

-- Burnside253/NextPeak
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A continuing request has a large entry in either row. At a
changed head the other word supplies a sharper witness. The
three-index comparison transports the witness to a zero row. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}
    {R : ℕ → ℕ → Prop}

/-- The two opposite decisions at a continuing request give large
cells for *both* signs. No hypothesis about the adjacent periods. -/
theorem continued_peak {c : Site} {s v : Bool} (g : c.Good n)
    (run : c.Continues n v s) (i : Bool) :
    ∃ l r, (n-44)*(c.p:ℤ) < 2*c.F l i r := by
  obtain ⟨⟨r,l,yes⟩,b,no⟩ := Site.sides run
  by_cases h : i = s
  · subst i
    have y := no l
    have := (g.sum l s b).1
    refine ⟨l,b,?_⟩
    rw [sub_mul]
    unfold Site.level Site.R at y
    unfold Site.H at y this
    split at y <;> omega
  have eq : i = !s := by cases i <;> cases s <;> simp_all
  have := (g.sum l s r).1
  refine ⟨l,r,?_⟩
  rw [eq,sub_mul]
  unfold Site.level Site.R at yes
  unfold Site.H at yes this
  split at yes <;> omega

theorem from_paid {l r s : Bool} {d : ℤ} (v : Valid A n) (hi : live A i)
    (lim : 21 ≤ d) (high : (n-d)*((entry A i).p:ℤ) < 2*(paySite A i true).F l s r) :
    (n-d)*((entry A i).p:ℤ) < 2*(entry A i).F l s r := by
  by_cases big : 192 ≤ n
  · rw [pay_unchanged v.toGood hi big] at high
    exact high
  rcases pay_band A i true l s r with eq|ex
  · rw [eq] at high;exact high
  have low : 85*((entry A i).p:ℤ) < (entry A i).F l s r := ex.1
  have := mul_le_mul_of_nonneg_right (show n-d ≤ 170 by omega) (Int.natCast_nonneg (entry A i).p)
  omega

theorem best_peak (v : Valid A n) (hi : live A i) :
    ∃ l r, (n-21)*((entry A i).p:ℤ) < 2*(entry A i).F l (!solve A n i) r := by
  obtain ⟨l,r,best⟩ := v.best hi
  have le := best.low l best.left r best.right (!solve A n i)
  have low := ((pay_good v.toGood hi true).sum l (solve A n i) r).1
  refine ⟨l,r,from_paid v hi (by decide) ?_⟩
  change n*((entry A i).p:ℤ) - 20*(entry A i).p < (paySite A i true).F l (solve A n i) r + (paySite A i true).F l (!solve A n i) r at low
  rw [sub_mul]
  omega

end Burnside253.Incoming
end

-- Burnside253/NextLocalPeak
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}
    {R : ℕ → ℕ → Prop}

theorem continued_center {c : Site} {s : Bool} (g : c.Good n)
    (run : c.Continues n true s) (i : Bool) :
    ∃ l r, (n-20)*(c.p:ℤ) < 2*c.F l i r := by
  obtain ⟨⟨r,l,yes⟩,b,no⟩ := Site.sides run
  by_cases h : i = s
  · subst i
    have y := no l
    have := (g.sum l s b).1
    refine ⟨l,b,?_⟩
    rw [sub_mul]
    unfold Site.level Site.R at y
    unfold Site.H at y this
    simp only [↓reduceIte] at y; omega
  have eq : i = !s := by cases i <;> cases s <;> simp_all
  have := (g.sum l s r).1
  refine ⟨l,r,?_⟩
  rw [eq,sub_mul]
  unfold Site.level Site.R at yes
  unfold Site.H at yes this
  simp only [↓reduceIte] at yes; omega


theorem peak_mean {c : Site} {s : Bool} (ok : c.Good n)
    {l r : Bool} (peak : (n-21)*(c.p:ℤ) < 2*c.F l s r) :
    ∃ y, (n-44)*(c.p:ℤ) < c.F false s y + c.F true s y := by
  refine ⟨r,?_⟩
  have := ok.row l (!l) s r
  rw [sub_mul] at peak ⊢
  cases l <;> simp only [Bool.not_false,Bool.not_true] at * <;> omega

theorem continue_mean {c : Cell} {j : ℕ} {s : Bool} (ht : c.t.Good n)
    (run : c.calc.Continues n (phase c j) s) (i : Bool) :
    ∃ y, (n-44)*(c.t.p:ℤ) < c.t.F false i y + c.t.F true i y := by
  by_cases le : c.a ≤ c.t.p
  · obtain ⟨_,r,e⟩ := continued_peak (good_calc ht) run i
    rw [show c.calc = mixed c.t from ite_eq_left le] at e
    simp only [mixed,Nat.cast_add,mul_add] at e
    exact ⟨r,by omega⟩
  rw [show c.calc = c.t from ite_eq_right le,show phase c j = true from ite_eq_right le] at run
  obtain ⟨l,r,e⟩ := continued_center ht run i
  exact peak_mean (l:=l) (r:=r) ht (by rw [sub_mul] at e ⊢; omega)

theorem Valid.from_mean (v : Valid A n) (hi : live A i) {s : Bool}
    (big : ∃ r, (n-44)*((entry A i).p:ℤ) <
      (paySite A i true).F false s r + (paySite A i true).F true s r) :
    ∃ r, (n-44)*((entry A i).p:ℤ) < (entry A i).F false s r + (entry A i).F true s r := by
  by_cases ok : 192 ≤ n
  · rw [pay_unchanged v.toGood hi ok] at big; exact big
  obtain ⟨r,big⟩ := big
  refine ⟨r,?_⟩
  have h := mul_le_mul_of_nonneg_right (show n-44 ≤ 149 by omega) (Int.natCast_nonneg (entry A i).p)
  have row (l b : Bool) := (v.table i hi true).row l b s r
  have x := row false true
  have y := row true false
  simp only [site,↓reduceIte,Site.H] at x y
  rcases pay_band A i true false s r with eq|ex
  · rw [eq] at big
    rcases pay_band A i true true s r with e|ex
    · rw [e] at big; exact big
    have low : 85*((entry A i).p:ℤ) < (entry A i).F true s r := ex.1
    omega
  have low : 85*((entry A i).p:ℤ) < (entry A i).F false s r := ex.1
  omega

theorem PrefixMatch.seen_mean (h : PrefixMatch A B u)
    (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (lo : 0 < i) (hi : i < u) (ch : Seen A B n i)
    :
    ∃ r, (n-44)*((entry A i).p:ℤ) < (entry A i).F false (solve A n i) r + (entry A i).F true (solve A n i) r := by
  rcases ch with head|test
  · obtain ⟨l,r,large⟩ := best_peak w (h.liveB lo hi.le)
    refine peak_mean (s:=solve A n i) (v.table _ (h.liveA lo hi.le) true) (l:=l) (r:=r) ?_
    change (n-21)*((entry A i).p:ℤ) < 2*(entry A i).F l (solve A n i) r
    rw [head.1,h.read hi]
    rw [zero_iff.mpr fixed] at large
    simp only [zero,Bool.not_false] at large
    rw [sub_mul] at large ⊢
    omega
  obtain ⟨⟨k,_,go⟩,_⟩ := h.test_more lo hi test
  have live' := h.liveA lo hi.le
  apply Valid.from_mean v live'
  exact continue_mean (pay_good v.toGood live' true) go (solve A n i)

end Burnside253.Incoming


namespace Burnside253.Paths.Track.Records
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N M K u j i t a : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ}
    {A B C : Chain} {g : Cube T (withRoots T) hn N p O}
    {f : Cube T (withRoots T) hn M q O'} {l : Cube T (withRoots T) hn K v Y}

theorem Trimmed.mean {z : ℤ} (trim : Trimmed A B u) (a : Incoming.Valid A z)
    (b : Incoming.Valid B z) (fixed : Incoming.ZeroTest B z) (ch : Incoming.Seen A B z u)
    :
    ∃ r, (z-44)*((entry A u).p:ℤ) < (entry A u).F false (Incoming.solve A z u) r + (entry A u).F true (Incoming.solve A z u) r := by
  rcases ch with head|test
  · obtain ⟨l,r,large⟩ := Incoming.best_peak b trim.pref.lastB
    refine Incoming.peak_mean (s:=Incoming.solve A z u) (a.table _ trim.pref.lastA true) (l:=l) (r:=false) ?_
    change (z-21)*((entry A u).p:ℤ) < 2*(entry A u).F l (Incoming.solve A z u) false
    rw [head.1,trim.col,trim.pref.period (i:=u) le_rfl]
    rw [Incoming.zero_iff.mpr fixed] at large
    have eq : (entry B u).F l true false = (entry B u).F l true r := by
      cases r
      · rfl
      exact trim.flatB l true
    simp only [zero,Bool.not_false] at large
    rw [eq,sub_mul]
    rw [sub_mul] at large
    omega
  obtain ⟨k,_,go⟩ := trim.continues test
  have live' := trim.pref.lastA
  apply Incoming.Valid.from_mean a live'
  exact Incoming.continue_mean (Incoming.pay_good a.toGood live' true) go
    (Incoming.solve A z u)

variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
include h hf ix iy ex ey tg tf

theorem viewer_mean [Forward ix L.length] [Forward iy L.length] (fixed : Incoming.ZeroTest B n)
    (first : FirstTurn N (Incoming.solve A n) i) (hu : On N u)
    (room : (O.s u).start+42*p u ≤ L.length) (lo : i ≤ j) (hi : j < u)
    :
    ∃ r, ((n:ℤ)-44)*((entry A j).p:ℤ) < (entry A j).F false (Incoming.solve A n j) r + (entry A j).F true (Incoming.solve A n j) r := by
  have pos := first.1.1.trans_le lo
  have common {z : ℕ} (pref : Incoming.PrefixMatch A B z) (hz : j < z) :=
    pref.seen_mean h.force_valid hf.force_valid fixed pos hz
      (pref.seen_all fixed first.1.1 (h.head first) lo hz)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.1.ne'
  rcases h.viewer_tables hf ix iy ex ey tg tf hu (by omega) room with pref|trim
  · exact common pref hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
  · exact trim.mean h.force_valid hf.force_valid fixed
      (trim.seen h.linear hf.linear fixed first.1.1 (h.head first) lo)
  exact common trim.pref lt

end Burnside253.Paths.Track.Records
end

-- Burnside253/NextBoundLeft
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! Transfer of the one-sided decision path all the way to a matched
output entry. The first strict output index need not be known to have
a source. A source outside the first three repeats and one further site cannot have 42
periods in the common prefix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N K u a c r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {L U F X : Wd m}

/-- The comparison chart is only required to pass the zero test.
The fit is used on the shared prefix alone. -/
theorem Records.cover_limit_chart_tight [Burnside253.Paths.Hub.Stable T] {M : ℕ} {q : ℕ → ℕ} {B : Chain} {O' : Config m}
    {f : Cube T (withRoots T) one M q O'} (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 191 ≤ n)
    (hf : Records f B) (iy : Index (nextRoots T one) M q O') [Forward iy L.length]
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (zero : Incoming.ZeroTest B n) (fit : Fits (nextRoots T one).set (n+44) L)
    (left : L <+: O'.w) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length ≤ (Y.s a).start)
    (per : Incoming.Repeated C a (a+3*r+1) r)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) : c < a+3*r+1 := by
  by_contra! high
  have hr := per.pos
  have cu := last.2.1
  have width : Square.Rich (nextRoots T one) (g.v (Incoming.solve A n)).w (p u)
      ((g.v (Incoming.solve A n)).s u) := by
    rw [last.span (g.valid _).toOrdered l.pin_start ct.word,
      last.period (g.valid _).toOrdered l.pin_start ct.word,ct.word]
    exact il.rich45 cu
  have st : F.length ≤ ((g.v (Incoming.solve A n)).s u).start := by
    rw [last.2.2]
    exact after.trans ((il.le_start onA cu).mp (by omega))
  have comparison : ChartOf T O'.w B := .make f iy hf tf
  obtain ⟨i,first,iu,wide,before⟩ := covered_left_fixed h ix (by omega)
    (comparison.membership.mpr zero) left pre
    (by rw [ct.word];exact miss : ¬ ReachesLeft (g.v (Incoming.solve A n)).w L F)
    last.1 (by omega) width st
  have someHit : ∃ j, MatchSites N K (g.v (Incoming.solve A n)) Y i j := by
    rcases wide with rfl|wide
    · exact ⟨_,last⟩
    exact ct.hit_rich il first.1 wide
  obtain ⟨s,hit⟩ := someHit
  have bar := l.pin_start.bar a onA
  rw [← ct.word] at bar
  have sa := (il.le_start hit.2.1 onA).mpr
    (hit.2.2.symm.le.trans (before bar (by have := il.width_lower onA;omega) after))
  obtain ⟨Z,ex⟩ := pre
  obtain ⟨Q,ey⟩ := left
  have prop (j : ℕ) (lo : i ≤ j) (hi : j < u) :=
    h.viewer hf ix iy ex.symm ey.symm tg tf (by omega) zero first last.1 room lo hi
  have full (j : ℕ) (lo : i ≤ j) (hi : j ≤ u) :
      ∃ t, MatchSites N K (g.v (Incoming.solve A n)) Y j t := by
    rcases hi.eq_or_lt with eq|lt
    · subst j;exact ⟨_,last⟩
    exact ct.hit_shown il ⟨first.1.1.trans_le lo,lt.le.trans last.1.2⟩ (prop j lo lt).2.2
  have sound := fun j lo hi => (prop j lo hi).2.1
  have pair := ct.paired h hl
  have eq := Incoming.PrefixMatch.range_closed pair ct.order full sound
    le_rfl hit last le_rfl (by omega)
  have matched := Incoming.PrefixMatch.follow_closed pair ct.order full sound
    le_rfl hit (show i+(a-s) ≤ u by omega)
  rw [Nat.add_sub_of_le sa] at matched
  exact high.not_gt (h.viewer_limit_tight hf ix iy ex.symm ey.symm tg tf (by omega)
    zero first last.1 room ct il hl (Nat.le_add_right _ _) matched last le_rfl per)


theorem Records.cover_limit_tight [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 191 ≤ n)
    (fixed : X ∈ Decided.fixedWords T) (left : L <+: X) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length ≤ (Y.s a).start)
    (per : Incoming.Repeated C a (a+3*r+1) r)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) : c < a+3*r+1 := by
  have fit := (TailChart.fixed_strip (by omega) fixed).2.infix left.isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fit
  obtain ⟨N',q,Q,B,f,iy,word,hf,tf,front,zero⟩ := front_fixed one fixed
  haveI := front L.length
  rw [←word] at left
  exact h.cover_limit_chart_tight ix tg ct il hl lb hf iy tf zero fit left pre miss
    onA after per last room

open FreeGroup (invRev)

/-- Right-hand version. The reflected output list may be chosen
independently. The hypothesis on its repeated entries is stated in its
own indexing, while the matched site is given in the original list. -/
theorem Records.cover_limit_right_tight [Burnside253.Paths.Hub.Stable T] {v' : ℕ → ℕ} {C' : Chain} {Y' : Config m}
    {l' : Cube T (withRoots T) one K v' Y'}
    (h : Records g A) (ix : Index (nextRoots T one) N p O) [back : Backward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (final : Reflected K v v' Y Y') (lb : 191 ≤ n)
    (fixed : invRev X ∈ Decided.fixedWords T) (right : L <:+ X) (suf : L <:+ O.w)
    (miss : ¬ ReachesRight Y.w L F)
    (onA : On K a) (after : F.length ≤ (Y'.s a).start)
    (per : Incoming.Repeated C' a (a+3*r+1) r)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : O.w.length - (O.s u).stop + 42*p u ≤ L.length) : K+1-c < a+3*r+1 := by
  have rev := final.word
  obtain ⟨q,Q,B,f,base,iz,hf,tf⟩ := g.reversed_chart ix (by omega)
  have old := base.word
  haveI : Forward iz (invRev L).length := by
    rw [FreeGroup.invRev_length]
    exact back.mirror base iz
  have out := h.reflect_output hf base tg tf
  have contact : Contact f l' (Incoming.solve B n) :=
    ⟨by rw [out.word,ct.word,rev]⟩
  have edge : MatchSites N K (f.v (Incoming.solve B n)) Y' (N+1-u) (K+1-c) := by
    refine ⟨last.1.reverse,last.2.1.reverse,?_⟩
    rw [out.start last.1,final.start last.2.1,last.span (g.valid _).toOrdered l.pin_start ct.word,
      ct.word]
  have absent : ¬ReachesLeft Y'.w (invRev L) (invRev F) := by
    rw [rev]
    rintro ⟨W,h₁,h₂,h₃⟩
    have a₁ := S71d.invRev_suffix_of_prefix h₁
    have a₂ := S71d.invRev_suffix_of_prefix h₂
    rw [FreeGroup.invRev_invRev] at a₁ a₂
    rw [FreeGroup.invRev_length] at h₃
    exact miss ⟨_,a₁,a₂,by rwa [FreeGroup.invRev_length]⟩
  exact hf.cover_limit_tight iz tf contact il' hl' lb fixed (prefix_invRev_of_suffix right)
    (by rw [old];exact prefix_invRev_of_suffix suf) absent onA
    (by rwa [FreeGroup.invRev_length]) per edge
    (by rw [base.start last.1,base.period _ last.1,FreeGroup.invRev_length];exact room)


end Burnside253.Paths.Track
end

-- Burnside253/NextOneLargePeak
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The relative peak survives in the indexed output. The right
edge of every such peak in a forward path is non-silent. -/
namespace Burnside253.Incoming
open Descending
variable {A C : Chain} {n : ℤ} {i j t u a b : ℕ}
    {R : ℕ → ℕ → Prop}

def MeanPeak (C : Chain) (n : ℤ) (j : ℕ) : Prop :=
  (∃ r, (n-44)*((entry C j).p:ℤ) < (entry C j).F false false r + (entry C j).F true false r) ∨
  (∃ l, (n-44)*((entry C j).p:ℤ) < (entry C j).F l false false + (entry C j).F l false true)

theorem Paired.meanPeak (p : Paired (relabel A (solve A n)) C R)
    (mid : R t a) (prev : R (t-1) (a-1)) (nxt : R (t+1) (a+1))
    (large : ∃ r, (n-44)*((entry A t).p:ℤ) < (entry A t).F false (solve A n t) r +
      (entry A t).F true (solve A n t) r) :
    MeanPeak C n a := by
  obtain ⟨r,key⟩ := large
  have per := p.period _ _ mid
  rw [(relabel_mirror A (solve A n)).periods] at per
  let x := solve A n
  refine .inl ⟨swap (x (t+1)) r,?_⟩
  rw [←per,←p.table mid false false _ (fun f => (f prev).elim) (fun f => (f nxt).elim),
    ←p.table mid true false _ (fun f => (f prev).elim) (fun f => (f nxt).elim),
    relabel_entry (p.places _ _ mid).1]
  have same (a : Bool) : swap a false = a := by cases a <;> rfl
  simp only [relabelEntry,same,x,swap_swap,id_eq]
  cases solve A n (t-1)
  · exact key
  rw [add_comm]
  exact key

def StrongPeak (C : Chain) (n : ℤ) (j : ℕ) : Prop :=
  MeanPeak C n j ∧ Thick C j

theorem silent_reversed (hj : live C j) (hj' : live C (j+1)) :
    silent C (j+1) false ↔ silent C j true := by
  simp only [silent,next,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
    Nat.add_sub_cancel,hj,hj',not_true_eq_false,false_or]
  exact and_comm

end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N K u a c : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {L U F X : Wd m}

/-- The comparison chart is only required to pass the zero test.
The fit is used on the shared prefix alone. -/
theorem Records.cover_high_chart [Burnside253.Paths.Hub.Stable T] {M : ℕ} {q : ℕ → ℕ} {B : Chain} {O' : Config m}
    {f : Cube T (withRoots T) one M q O'} (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 191 ≤ n)
    (hf : Records f B) (iy : Index (nextRoots T one) M q O') [Forward iy L.length]
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (zero : Incoming.ZeroTest B n) (fit : Fits (nextRoots T one).set (n+44) L)
    (left : L <+: O'.w) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length ≤ (Y.s a).start)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) :
    ∀ j, a < j → j < c → Incoming.StrongPeak C n j ∧ ¬ Descending.silent C j true := by
  intro j lower upper
  have cu := last.2.1
  have width : Square.Rich (nextRoots T one) (g.v (Incoming.solve A n)).w (p u)
      ((g.v (Incoming.solve A n)).s u) := by
    rw [last.span (g.valid _).toOrdered l.pin_start ct.word,
      last.period (g.valid _).toOrdered l.pin_start ct.word,ct.word]
    exact il.rich45 cu
  have st : F.length ≤ ((g.v (Incoming.solve A n)).s u).start := by
    rw [last.2.2]
    exact after.trans ((il.le_start onA cu).mp (by omega))
  have comparison : ChartOf T O'.w B := .make f iy hf tf
  obtain ⟨i,first,iu,wide,before⟩ := covered_left_fixed h ix (by omega)
    (comparison.membership.mpr zero) left pre
    (by rw [ct.word];exact miss : ¬ ReachesLeft (g.v (Incoming.solve A n)).w L F)
    last.1 (by omega) width st
  have someHit : ∃ j, MatchSites N K (g.v (Incoming.solve A n)) Y i j := by
    rcases wide with rfl|wide
    · exact ⟨_,last⟩
    exact ct.hit_rich il first.1 wide
  obtain ⟨s,hit⟩ := someHit
  have bar := l.pin_start.bar a onA
  rw [← ct.word] at bar
  have sa := (il.le_start hit.2.1 onA).mpr
    (hit.2.2.symm.le.trans (before bar (by have := il.width_lower onA;omega) after))
  obtain ⟨Z,ex⟩ := pre
  obtain ⟨Q,ey⟩ := left
  have prop (j : ℕ) (lo : i ≤ j) (hi : j < u) :=
    h.viewer hf ix iy ex.symm ey.symm tg tf (by omega) zero first last.1 room lo hi
  have full (j : ℕ) (lo : i ≤ j) (hi : j ≤ u) :
      ∃ t, MatchSites N K (g.v (Incoming.solve A n)) Y j t := by
    rcases hi.eq_or_lt with eq|lt
    · subst j;exact ⟨_,last⟩
    exact ct.hit_shown il ⟨first.1.1.trans_le lo,lt.le.trans last.1.2⟩ (prop j lo lt).2.2
  have sound := fun j lo hi => (prop j lo hi).2.1
  have pair := ct.paired h hl
  have eq := Incoming.PrefixMatch.range_closed pair ct.order full sound
    le_rfl hit last le_rfl (by omega)
  let t := i+(j-s)
  have start : i < t := by unfold t;omega
  have stop : t < u := by unfold t;omega
  have matchAt (d : ℕ) (p : s ≤ d) (q : d ≤ c) :
      MatchSites N K (g.v (Incoming.solve A n)) Y (i+(d-s)) d := by
    have z := Incoming.PrefixMatch.follow_closed pair ct.order full sound
      le_rfl hit (show i+(d-s) ≤ u by omega)
    rw [Nat.add_sub_of_le p] at z
    exact z

  have mid : MatchSites N K (g.v (Incoming.solve A n)) Y t j :=
    matchAt j (by omega) upper.le
  have nxt : MatchSites N K (g.v (Incoming.solve A n)) Y (t+1) (j+1) := by
    rw [show t+1 = i+(j+1-s) by unfold t;omega]
    exact matchAt _ (by omega) upper
  have prev : MatchSites N K (g.v (Incoming.solve A n)) Y (t-1) (j-1) := by
    rw [show t-1 = i+(j-1-s) by unfold t;omega]
    exact matchAt _ (by omega) (by omega)
  refine ⟨⟨pair.meanPeak mid prev nxt ?_,?_⟩,(ct.sound h hl mid nxt (sound t start.le stop)).2⟩
  · exact h.viewer_mean hf ix iy ex.symm ey.symm tg tf zero first last.1 room start.le stop
  have pa := pair.period _ _ mid
  rw [(Incoming.relabel_mirror A (Incoming.solve A n)).periods] at pa
  have table (b d : Bool) : (entry C j).F b false d =
      (entry A t).F (Descending.swap (Incoming.solve A n (t-1)) b)
        (Incoming.solve A n t) (Descending.swap (Incoming.solve A n (t+1)) d) := by
    rw [←pair.table mid b false d (fun f => (f prev).elim) (fun f => (f nxt).elim),
      Incoming.relabel_entry (pair.places _ _ mid).1]
    change (entry A t).F _ (Descending.swap _ false) _ = _
    have eq (z : Bool) : Descending.swap z false = z := by cases z <;> rfl
    rw [eq]
  constructor
  · intro weak
    obtain ⟨r,big⟩ := h.viewer_mean hf ix iy ex.symm ey.symm tg tf zero first last.1 room start.le stop
    have all (b d : Bool) := weak (Descending.swap (Incoming.solve A n (t-1)) b)
      (Descending.swap (Incoming.solve A n (t+1)) d)
    have ep : ((entry A t).p:ℤ) = ((entry C j).p:ℤ) := by exact_mod_cast (show (entry A t).p = (entry C j).p from pa)
    have x := all false r
    have y := all true r
    rw [←pa,table,Descending.swap_swap,Descending.swap_swap] at x y
    have := mul_le_mul_of_nonneg_right (show 144 ≤ (n:ℤ)-44 by omega) (Int.natCast_nonneg (entry A t).p)
    omega
  intro b d small low
  rw [←pa,table] at small
  apply (h.viewer_width hf ix iy ex.symm ey.symm tg tf zero first last.1 room lb start.le stop).2.2 _ _ (.inl small)
  intro e f
  have z := low (Descending.swap (Incoming.solve A n (t-1)) e)
    (Descending.swap (Incoming.solve A n (t+1)) f)
  rw [←ct.paidBlock h hl mid prev nxt,(Incoming.relabel_mirror A (Incoming.solve A n)).pay_words (pair.places _ _ mid).1,
    (Incoming.relabel_mirror A (Incoming.solve A n)).pay_words (pair.places _ _ mid).1] at z
  have sf (x : Bool) : Descending.swap x false = x := by cases x <;> rfl
  have st (x : Bool) : Descending.swap x true = !x := by cases x <;> rfl
  let s := Incoming.solve A (n:ℤ)
  change (Incoming.paySite A t true).F (Descending.swap (s (t-1)) (Descending.swap (s (t-1)) e))
    (Descending.swap (s t) false) (Descending.swap (s (t+1)) (Descending.swap (s (t+1)) f)) <
    (Incoming.paySite A t true).F (Descending.swap (s (t-1)) (Descending.swap (s (t-1)) e))
    (Descending.swap (s t) true) (Descending.swap (s (t+1)) (Descending.swap (s (t+1)) f)) at z
  simpa only [Descending.swap_swap,sf,st] using z

theorem Records.cover_high [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 191 ≤ n)
    (fixed : X ∈ Decided.fixedWords T) (left : L <+: X) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length ≤ (Y.s a).start)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) :
    ∀ j, a < j → j < c → Incoming.StrongPeak C n j ∧ ¬ Descending.silent C j true := by
  have fit := (TailChart.fixed_strip (by omega) fixed).2.infix left.isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fit
  obtain ⟨N',q,Q,B,f,iy,word,hf,tf,front,zero⟩ := front_fixed one fixed
  haveI := front L.length
  rw [←word] at left
  exact h.cover_high_chart ix tg ct il hl lb hf iy tf zero fit left pre miss
    onA after last room

open FreeGroup (invRev)

/-- Right-hand version. The reflected output list may be chosen
independently. The row bound is stated in its own indexing, while the matched site is given in the original list. -/
theorem Records.cover_high_right [Burnside253.Paths.Hub.Stable T] {v' : ℕ → ℕ} {C' : Chain} {Y' : Config m}
    {l' : Cube T (withRoots T) one K v' Y'}
    (h : Records g A) (ix : Index (nextRoots T one) N p O) [back : Backward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (final : Reflected K v v' Y Y') (lb : 191 ≤ n)
    (fixed : invRev X ∈ Decided.fixedWords T) (right : L <:+ X) (suf : L <:+ O.w)
    (miss : ¬ ReachesRight Y.w L F)
    (onA : On K a) (after : F.length ≤ (Y'.s a).start)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : O.w.length - (O.s u).stop + 42*p u ≤ L.length) :
    ∀ j, a < j → j < K+1-c → Incoming.StrongPeak C' n j ∧ ¬ Descending.silent C' j true := by
  have rev := final.word
  obtain ⟨q,Q,B,f,base,iz,hf,tf⟩ := g.reversed_chart ix (by omega)
  have old := base.word
  haveI : Forward iz (invRev L).length := by
    rw [FreeGroup.invRev_length]
    exact back.mirror base iz
  have out := h.reflect_output hf base tg tf
  have contact : Contact f l' (Incoming.solve B n) :=
    ⟨by rw [out.word,ct.word,rev]⟩
  have edge : MatchSites N K (f.v (Incoming.solve B n)) Y' (N+1-u) (K+1-c) := by
    refine ⟨last.1.reverse,last.2.1.reverse,?_⟩
    rw [out.start last.1,final.start last.2.1,last.span (g.valid _).toOrdered l.pin_start ct.word,
      ct.word]
  have absent : ¬ReachesLeft Y'.w (invRev L) (invRev F) := by
    rw [rev]
    rintro ⟨W,h₁,h₂,h₃⟩
    have a₁ := S71d.invRev_suffix_of_prefix h₁
    have a₂ := S71d.invRev_suffix_of_prefix h₂
    rw [FreeGroup.invRev_invRev] at a₁ a₂
    rw [FreeGroup.invRev_length] at h₃
    exact miss ⟨_,a₁,a₂,by rwa [FreeGroup.invRev_length]⟩
  exact hf.cover_high iz tf contact il' hl' lb fixed (prefix_invRev_of_suffix right)
    (by rw [old];exact prefix_invRev_of_suffix suf) absent onA
    (by rwa [FreeGroup.invRev_length]) edge
    (by rw [base.start last.1,base.period _ last.1,FreeGroup.invRev_length];exact room)



variable {v' : ℕ → ℕ} {C' : Chain} {Y' : Config m}
    {l' : Cube T (withRoots T) one K v' Y'} {j : ℕ}

theorem Records.reflect_mean {z : ℤ} (hl : Records l C) (hl' : Records l' C')
    (ref : Reflected K v v' Y Y') (hj : On K j) :
    Incoming.MeanPeak C' z (K+1-j) → Incoming.MeanPeak C z j := by
  have first := hl.isOn.mpr hj
  have second := hl'.isOn.mpr hj.reverse
  unfold Incoming.MeanPeak
  rw [hl.period _ first,hl'.period _ second,ref.period _ hj]
  rintro (⟨a,large⟩|⟨a,large⟩)
  · refine .inr ⟨a,?_⟩
    simp only [hl'.reading _ second] at large
    simp only [hl.reading _ first,l.reflect_width l' ref hj]
    exact large
  refine .inl ⟨a,?_⟩
  simp only [hl'.reading _ second] at large
  simp only [hl.reading _ first,l.reflect_width l' ref hj]
  exact large

theorem Records.reflect_loud (hl : Records l C) (hl' : Records l' C')
    (ref : Reflected K v v' Y Y') (hj : On K j) (hj' : On K (j+1)) :
    ¬ Descending.silent C' (K+1-(j+1)) true ↔ ¬ Descending.silent C j true := by
  have mirror := hl.reflect_mirror hl' (fun _ h => l.reflected_at l' ref h)
  exact not_congr (((mirror.silent_iff (hl.isOn.mpr hj') false).symm).trans
    (Incoming.silent_reversed (hl.isOn.mpr hj) (hl.isOn.mpr hj')))

end Burnside253.Paths.Track
end

-- Burnside253/NextBoundInner
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A matched output place past three repeats and one further step at both ends
must come from the central block of at most three input places. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z : Wd m}

theorem Records.inner_source_tight [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (rev : Reflected K v v' Y Y') (lb : 191 ≤ n)
    [Forward ix U.length] [Backward ix V.length]
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : invRev Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (onA : On K a) (after : F.length ≤ (Y.s a).start)
    (onB : On K b) (before : G.length ≤ (Y'.s b).start)
    (per : Incoming.Repeated C a (a+3*r+1) r)
    (per' : Incoming.Repeated C' b (b+3*s+1) s)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (late : a+3*r+1 ≤ c) (early : b+3*s+1 ≤ K+1-c) :
    U.length < (O.s u).start + 42*p u ∧
    (O.s u).stop < U.length+M.length+42*p u ∧
    Meets U M (O.s u) ∧ (O.s u).width < 115*p u := by
  have ml' : ¬ ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  have lo : U.length < (O.s u).start + 42*p u := by
    apply lt_of_not_ge
    intro room
    exact late.not_gt (h.cover_limit_tight ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' onA after per last room)
  have hi : V.length < O.w.length - (O.s u).stop + 42*p u := by
    apply lt_of_not_ge
    intro room
    exact early.not_gt (h.cover_limit_right_tight ix tg ct il il' hl' rev lb right
      (prep.right.trans suf) ⟨U++M,word.symm⟩ mr' onB before per' last room)
  have bar := g.pin_start.bar _ last.1
  have e := bar.bound
  rw [word] at bar
  rw [word,List.length_append,List.length_append] at e hi
  have up : (O.s u).stop < U.length+M.length+42*p u := by omega
  have low := ix.width_lower last.1
  refine ⟨lo,up,?_,?_⟩
  · unfold Meets Square.Span.stop
    unfold Square.Span.stop at up
    omega
  · exact lt_of_not_ge fun wide => up.not_ge ((prep.seam.anchor bar wide).resolve_left lo.not_ge)

end Burnside253.Paths.Track
end

-- Burnside253/NextOneLarge
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! With one strict phase the three central tables have the same
period. A non-silent edge forces adjacent sources. The exact
equal-period cost is less than 11 periods on either side. -/
namespace Burnside253.Incoming

open Descending
variable {A C : Chain} {n : ℤ} {i j t u b d : ℕ} {R : ℕ → ℕ → Prop}

theorem Repeated.one_entry (per : Repeated C t u 1)
    (lo : t < j) (hi : j < u) : entry C j = entry C (t+1) := by
  induction j,lo using Nat.le_induction with
  | base => rfl
  | succ j lo ih => exact (per.eq j lo hi).trans (ih (by omega))

theorem Repeated.one_loud (per : Repeated C t u 1)
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (lo : t < j) (hi : j+1 < u) : ¬silent C j true := by
  obtain ⟨d,low,high,bad⟩ := loud
  intro quiet
  apply bad
  have valid : live C (j+1) := by
    by_contra no
    have emp : entry C (j+1) = blank := by simp [entry,no]
    have same := (per.one_entry (j:=d) low (by omega)).trans
      (per.one_entry (j:=j+1) (by omega) hi).symm
    have same' := (per.one_entry (j:=d+1) (by omega) high).trans
      (per.one_entry (j:=j+1) (by omega) hi).symm
    exact bad (.inr (by simp [flat,site,next,same,same',emp,blank]))
  have yes := quiet.resolve_left (not_not.mpr valid)
  right
  simp only [flat,site,next,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    per.one_entry lo (by omega),per.one_entry (j:=j+1) (by omega) hi,
    per.one_entry low (by omega),per.one_entry (j:=d+1) (by omega) high] at yes ⊢
  exact yes

theorem Paired.return_zero (pair : Paired (relabel A (solve A n)) C R)
    (mid : R i j) (prev : R (i-1) (j-1)) (nxt : R (i+1) (j+1)) :
    Sweep.len A Paths.zero i =
      (entry C j).F (solve A n (i-1)) (solve A n i) (solve A n (i+1)) := by
  rw [← pair.table mid _ _ _ (fun a => (a prev).elim) (fun a => (a nxt).elim),
    relabel_entry (pair.places _ _ mid).1]
  have off (z : Bool) : swap z z = false := by cases z <;> rfl
  simp only [Sweep.len,Paths.zero,site,↓reduceIte,relabelEntry,off]

theorem Paired.return_peak (pair : Paired (relabel A (solve A n)) C R)
    (mid : R i j) (prev : R (i-1) (j-1)) (nxt : R (i+1) (j+1))
    (ok : Valid A n) (hi : live A i) (act : solve A n i = true) :
    ∃ l r, (n-21)*((entry C j).p:ℤ) < 2*(entry C j).F l true r := by
  obtain ⟨l,r,big⟩ := best_peak ok hi
  have per := pair.period _ _ mid
  rw [(relabel_mirror A (solve A n)).periods] at per
  refine ⟨swap (solve A n (i-1)) l,swap (solve A n (i+1)) r,?_⟩
  rw [← per,← pair.table mid _ true _ (fun a => (a prev).elim) (fun a => (a nxt).elim),
    relabel_entry (pair.places _ _ mid).1]
  simp only [relabelEntry,swap_swap,act,show swap true true = false from rfl] at big ⊢
  exact big

end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
variable {m n k N K t u i j b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {F G W : Wd m}

theorem Records.equal_edge (hl : Records l C) (hj : live C j)
    (d : Bool) (per : (entry C (next j d)).p = (entry C j).p) (a s b r : Bool) :
    (site C j d).F a s b < (site C j d).F a s r + 11*((entry C j).p:ℤ) - 1 := by
  have hp : 0 < (entry C j).p := (hl.force_valid.table j hj d).pos
  have cap : OverlapCap (nextRoots T one).family (site C j d).p
      (site C j d).q ((entry C j).p-1) := by
    intro x y start width hx hy px py ne mt
    change x.p = (entry C j).p at px
    change y.p = (entry C (next j d)).p at py
    have := (overlap hx hy ne mt).2.2 (by omega)
    omega
  have ed := (hl.edit hj d a s).edit l.rules.selected
  have cost := ed.exact_cost hp cap
  cases b <;> cases r <;> omega

theorem Records.equal_row (hl : Records l C) (hj : live C j)
    (left : (entry C (j-1)).p = (entry C j).p)
    (right : (entry C (j+1)).p = (entry C j).p) (a s b l r : Bool) :
    (entry C j).F a s b + 4 ≤ (entry C j).F l s r + 22*((entry C j).p:ℤ) := by
  have row := hl.equal_edge hj false left b s a l
  have col := hl.equal_edge hj true right l s b r
  simp only [site,Bool.false_eq_true,↓reduceIte] at row col
  omega


end Burnside253.Paths.Track
end

-- Burnside253/NextCentral
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Removing the first and last 3r+1 places in the full strict
interval leaves at most three places with a source. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}

namespace Records
variable (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 191 ≤ n)
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (eq : Y.w = F++ten W++G) (ss : StrictShift Y v K F.length W.length t u r)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss

theorem central [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c)
    (late : t+3*r+1 ≤ c) (early : c+3*r+1 ≤ u) :
    U.length < (O.s i).start + 42*p i ∧
    (O.s i).stop < U.length+M.length+42*p i ∧
    Meets U M (O.s i) ∧ (O.s i).width < 115*p i := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := ss.block eq hl tl
  have back := ss.mirror_block eq base hl' tl'
  have lo := ss.first.1.1
  have hi := ss.last.1.2
  have short := last.2.1.2
  have before := (ss.mirror_inside eq base (j:=K+1-u) le_rfl (by omega)).2.1
  rw [FreeGroup.invRev_length] at before
  have reduce {B : Chain} {d e : ℕ} (b : Incoming.Repeated B d e r)
      (len : d+3*r+1 ≤ e) : Incoming.Repeated B d (d+3*r+1) r :=
    ⟨b.start,b.pos,fun _ l q => b.per _ l (q.trans len),fun _ l q => b.eq _ l (q.trans_le len)⟩
  exact h.inner_source_tight ix tg ct il hl il' hl' base lb prep word left
    (fixed_rev146 (by omega) right) pre suf ml mr ss.first.1 ss.first.2.1.le
    ss.last.1.reverse before.le (reduce per (by omega)) (reduce back (by omega)) last late (by omega)

end Records
end Burnside253.Paths.Track
end

-- Burnside253/NextTwelve
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Two bounds on the size of a central interval.  If all places
have sources, four places are impossible. Without any matching
assumption divide twelve places into four disjoint triples. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


variable {x : Descending.State}

def Centered (O : Config m) (N K : ℕ) (H Y : Config m)
    (U M : Wd m) (a b : ℕ) : Prop :=
  ∀ i j, MatchSites N K H Y i j → a ≤ j → j ≤ b → Meets U M (O.s i)

namespace Contact
variable (ct : Contact g l x) (il : Index (nextRoots T one) K v Y)
    (ix : Index (nextRoots T one) N p O) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V)
    (oa : On K a) (ob : On K b)
    (middle : Centered O N K (g.v x) Y U M a b)
include ct il ix word seam oa ob middle

theorem miss_four (len : a+3 ≤ b) :
    ∃ j, a ≤ j ∧ j ≤ b ∧ Missing N K (g.v x) Y j := by
  by_contra bad
  have hit (j) (lo : a ≤ j) (hi : j ≤ b) :
      ∃ i, MatchSites N K (g.v x) Y i j := by
    by_contra! no
    exact bad ⟨j,lo,hi,⟨oa.1.trans_le lo,hi.trans ob.2⟩,no⟩
  obtain ⟨s₁,e₁⟩ := hit a le_rfl (by omega)
  obtain ⟨s₂,e₂⟩ := hit (a+1) (by omega) (by omega)
  obtain ⟨s₃,e₃⟩ := hit (a+2) (by omega) (by omega)
  obtain ⟨s₄,e₄⟩ := hit b (by omega) le_rfl
  have l := (ct.order _ _ _ _ e₁ e₂).mpr (by omega)
  have m := (ct.order _ _ _ _ e₂ e₃).mpr (by omega)
  have r := (ct.order _ _ _ _ e₃ e₄).mpr (by omega)
  have bound := seam.three ix word e₁.1 e₄.1 (middle _ _ e₁ le_rfl (by omega))
    (middle _ _ e₄ (by omega) le_rfl)
  omega

theorem no_twelve [Stable T] (core : ∀ j, a < j → j < b → Essential (nextRoots T one) Y.w (v j) (Y.s j)) (h : Records g A) (cost : Cube.ShortCost g U M)
    (fitL : Fits (nextRoots T one).set (n+44) U)
    (fitR : Fits (nextRoots T one).set (n+44) V) : b < a+11 := by
  by_contra! len
  have on (j) (lo : a ≤ j) (hi : j ≤ b) : On K j := ⟨oa.1.trans_le lo,hi.trans ob.2⟩
  have tri (j) (lo : a ≤ j) (hi : j+2 ≤ b) :=
    h.triple ix ct il cost fitL fitR word (core (j+1) (by omega) (by omega)) (on j lo (by omega)) (on (j+1) (by omega) (by omega))
      (on (j+2) (by omega) hi) (by omega) (by omega)
      (fun i t m p q => middle i t m (by omega) (by omega))
  obtain ⟨s₁,h₁,e₁,_,r₁⟩ := tri a le_rfl (by omega)
  obtain ⟨s₂,h₂,_,l₂,r₂⟩ := tri (a+3) (by omega) (by omega)
  obtain ⟨s₃,h₃,_,l₃,r₃⟩ := tri (a+6) (by omega) (by omega)
  obtain ⟨s₄,h₄,e₄,l₄,_⟩ := tri (a+9) (by omega) (by omega)
  have order {i j z w} (hi : On N i) (hj : On N j)
      (right : ((g.v x).s i).start ≤ (Y.s z).start)
      (left : (Y.s w).start ≤ ((g.v x).s j).start)
      (lo : a ≤ z) (hi' : w ≤ b) (lt : z < w) : i < j := by
    have start := (il.strict (on z lo (by omega)) (on w (by omega) hi') lt).1
    have val := right.trans_lt (start.trans_le left)
    rcases lt_trichotomy i j with cut|rfl|op
    · exact cut
    · exact (lt_irrefl _ val).elim
    · exact (val.not_ge ((g.valid x).lt j i hj hi op).le).elim
  have l := order h₁ h₂ r₁ l₂ (by omega) (by omega) (by omega)
  have m := order h₂ h₃ r₂ l₃ (by omega) (by omega) (by omega)
  have r := order h₃ h₄ r₃ l₄ (by omega) (by omega) (by omega)
  have bound := seam.three ix word h₁ h₄ e₁ e₄
  omega

end Contact
end Burnside253.Paths.Track
end

-- Burnside253/DonorLowPeak
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! A strict local minimum gets the central comparison. Else a non-silent
edge of non-increasing period gives a sharper upper bound for a missing
peak. Periodicity propagates both facts throughout the interior. -/
namespace Burnside253.Incoming.Repeated
open Descending
variable {C : Chain} {t u r c b : ℕ} {n : ℤ}

theorem fill_high (per : Repeated C t u r) (run : ∀ j, t < j → j < c → StrongPeak C n j)
    (many : t+r+1 ≤ c) (lo : t < b) (hi : b < u) : StrongPeak C n b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases first : b < c
    · exact run _ lo first
    have pos := per.pos
    have step := per.eq (b-r) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : r ≤ b)] at step
    have past := ih (b-r) (by omega) (by omega) (by omega)
    refine ⟨?_,?_⟩
    · unfold MeanPeak
      rw [step]
      exact past.1
    have same := per.thick_iff (j:=b-r) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : r ≤ b)] at same
    exact same.mpr past.2

theorem fill_loud (per : Repeated C t u r)
    (valid : ∀ j, t ≤ j → j ≤ u → live C j)
    (run : ∀ j, t < j → j < c → ¬silent C j true)
    (many : t+r+1 ≤ c) (lo : t < b) (hi : b+1 < u) : ¬silent C b true := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases first : b < c
    · exact run _ lo first
    have pos := per.pos
    have step := per.eq (b-r) (by omega) (by omega)
    have nxt := per.eq (b-r+1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : r ≤ b)] at step
    rw [show b-r+1+r = b+1 by omega] at nxt
    intro quiet
    apply ih (b-r) (by omega) (by omega) (by omega)
    have inside : live C (next b true) := valid (b+1) (by omega) (by omega)
    have flat' := quiet.resolve_left (not_not.mpr inside)
    right
    simp only [flat,site,next,Bool.not_true,Bool.false_eq_true,↓reduceIte,step,nxt] at flat' ⊢
    exact flat'

end Burnside253.Incoming.Repeated

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live silent next)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {L E R U M V F G X Z W : Wd m}

theorem Contact.no_all_high [Hub.Stable T] {x : Descending.State} (ct : Contact g l x)
    (ix : Index (nextRoots T one) N p O) (hl : Records l C) (il : Index (nextRoots T one) K v Y)
    (absent : Missing N K (g.v x) Y b) (lt : t < b) (gt : b < u)
    (safe : t+2 ≤ b ∧ b+2 ≤ u) (lb : 191 ≤ n)
    (valid : ∀ j, t ≤ j → j ≤ u → live C j)
    (all : ∀ j, t < j → j < u → Incoming.StrongPeak C n j)
    (loud : ∀ j, t < j → j+1 < u → ¬silent C j true) : False := by
  refine ct.no_exposed (j:=b) ix il hl (hl.isOn.mp (valid _ (by omega) (by omega)))
    (hl.isOn.mp (valid _ (by omega) (by omega)))
    (loud _ (by omega) (by omega)) (loud _ (by omega) (by omega)) absent lb (all b lt gt).1 ?_
  intro l r small
  exact (all b lt gt).2.2 l r (by omega)

end Burnside253.Paths.Track
end

-- Burnside253/NextOnePay
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Counting the four central positions in the one-phase case.
A direct source, a short active boundary or an outer active neighbour
can account for a position. Each source is used at most once. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


variable {x : Descending.State}


namespace Contact

private theorem four_narrow {a b c d : ℕ}
    (ab : a ≠ b ∧ a ≤ b + 2 ∧ b ≤ a + 2)
    (ac : a ≠ c ∧ a ≤ c + 2 ∧ c ≤ a + 2)
    (ad : a ≠ d ∧ a ≤ d + 2 ∧ d ≤ a + 2)
    (bc : b ≠ c ∧ b ≤ c + 2 ∧ c ≤ b + 2)
    (bd : b ≠ d ∧ b ≤ d + 2 ∧ d ≤ b + 2)
    (cd : c ≠ d ∧ c ≤ d + 2 ∧ d ≤ c + 2) : False := by omega

theorem no_four_pay (ct : Contact g l x) (il : Index (nextRoots T one) K v Y)
    (ix : Index (nextRoots T one) N p O) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V) (cost : Cube.ShortCost g U M)
    (fitL : Fits (nextRoots T one).set (n+44) U)
    (fitR : Fits (nextRoots T one).set (n+44) V)
    (len : t+7 ≤ u)
    (valid : ∀ j, t ≤ j → j ≤ u → On K j)
    (near : Centered O N K (g.v x) Y U M (t+2) (u-2))
    (edge : ∀ j, t+2 ≤ j → j+2 ≤ u → Missing N K (g.v x) Y j →
      (g.fee x K Y j).card = 0 →
      ∃ i c, MatchSites N K (g.v x) Y i c ∧ Meets U M (O.s i) ∧
        ((c=t+1 ∧ j=t+2) ∨ (c+1=u ∧ j+2=u))) : False := by
  let R := MatchSites N K (g.v x) Y
  let fee := g.fee x K Y
  let pay (j i : ℕ) := On N i ∧ Meets U M (O.s i) ∧ t+2 ≤ j ∧ j+2 ≤ u ∧
    ((∃ c, R i c ∧ (c=j ∨ c=t+1 ∧ j=t+2 ∨ c+1=u ∧ j+2=u)) ∨ i ∈ fee j)
  have short {j i : ℕ} (h : i ∈ fee j) : i ∈ g.unseen x K Y := by
    classical
    exact (Finset.mem_filter.mp h).1
  have find (j : ℕ) (lo : t+2 ≤ j) (hi : j+2 ≤ u) : ∃ i, pay j i := by
    by_cases has : ∃ i, R i j
    · obtain ⟨i,r⟩ := has
      exact ⟨i,r.1,near _ _ r lo (by omega),lo,hi,.inl ⟨_,r,.inl rfl⟩⟩
    have miss : Missing N K (g.v x) Y j :=
      ⟨valid _ (by omega) (by omega),fun i h => has ⟨i,h⟩⟩
    by_cases zero : (fee j).card = 0
    · obtain ⟨i,c,r,meet,ext⟩ := edge j lo hi miss zero
      exact ⟨i,r.1,meet,lo,hi,.inl ⟨c,r,.inr ext⟩⟩
    obtain ⟨i,atI⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero zero)
    have on := (Cube.mem_shortActive.mp (ct.unseen_short il (short atI))).1.1
    have big : Meets U M (O.s i) := by
      classical
      have mem := short atI
      obtain ⟨⟨hi,bit⟩,small⟩ := Cube.mem_shortActive.mp (ct.unseen_short il mem)
      exact cost.protected_high hi bit (Cube.fee_protected atI) (ct.unseen_not50 il mem)
    exact ⟨i,on,big,lo,hi,.inr atI⟩
  have apart {j i c : ℕ} (m : R i c) (f : i ∈ fee j) : False := by
    exact (Cube.mem_unseen.mp (short f)).2 _ m
  have pair {a b i j : ℕ} (h : pay a i) (h' : pay b j) (lt : a < b) :
      i ≠ j ∧ i ≤ j + 2 ∧ j ≤ i + 2 := by
    obtain ⟨oi,mi,lo,hi,r⟩ := h
    obtain ⟨oj,mj,lo',hi',r'⟩ := h'
    refine ⟨?_,seam.three ix word oj oi mj mi,seam.three ix word oi oj mi mj⟩
    rintro rfl
    rcases r with ⟨c,m,bound⟩|f <;> rcases r' with ⟨c',m',bound'⟩|f'
    · have := MatchSites.right_unique m m' l.pin_start
      omega
    · exact apart m f'
    · exact apart m' f
    · exact lt.ne (ct.fee_unique il f f')
  obtain ⟨a,ha⟩ := find (t+2) le_rfl (by omega)
  obtain ⟨b,hb⟩ := find (t+3) (by omega) (by omega)
  obtain ⟨c,hc⟩ := find (t+4) (by omega) (by omega)
  obtain ⟨d,hd⟩ := find (t+5) (by omega) (by omega)
  exact four_narrow (pair ha hb (by omega)) (pair ha hc (by omega)) (pair ha hd (by omega))
    (pair hb hc (by omega)) (pair hb hd (by omega)) (pair hc hd (by omega))

end Contact
end Burnside253.Paths.Track
end

-- Burnside253/DonorLowRestore
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Equal periods improve the one-sided loss to 11 periods minus two letters. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
open Descending (State)

variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x : State}



namespace Contact
variable (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
include c iy

theorem restore_choices (hit : MatchSites N M (g.v x) Y i t)
    (hl : On M (t-1)) (hr : On M (t+1))
    (pl : q t = q (t-1)) (pr : q t = q (t+1))
    (left : On N (i-1) → x (i-1) = true →
      ((g.v x).s (i-1)).start ≤ (Y.s (t-1)).start)
    (right : On N (i+1) → x (i+1) = true →
      (Y.s (t+1)).start ≤ ((g.v x).s (i+1)).start) :
    ((MatchSites N M (g.v x) Y (i-1) (t-1) ∧ p i = p (i-1)) ∨
       g.w (Function.update x (i-1) false) i = g.w x i) ∧
    ((MatchSites N M (g.v x) Y (i+1) (t+1) ∧ p i = p (i+1)) ∨
       g.w (Function.update x (i+1) false) i = g.w x i) := by
  have hi := hit.1
  have pos := hi.1
  have ord := (g.valid x).toOrdered
  have pt := hit.period ord f.pin_start c.word
  have l : (MatchSites N M (g.v x) Y (i-1) (t-1) ∧ p i = p (i-1)) ∨
      g.w (Function.update x (i-1) false) i = g.w x i := by
    by_cases act : On N (i-1) ∧ x (i-1) = true
    swap
    · right
      unfold Cube.w
      rw [show g.v (Function.update x (i-1) false) = g.v x by
        apply g.agree
        intro d hd
        by_cases h : d = i-1
        · subst d
          rw [Function.update_self]
          exact (Bool.eq_false_iff.mpr (fun b => act ⟨hd,b⟩)).symm
        rw [Function.update_of_ne h]]
    rcases (left act.1 act.2).eq_or_lt with e|lt
    · have h : MatchSites N M (g.v x) Y (i-1) (t-1) := ⟨act.1,hl,e⟩
      exact .inl ⟨h,pt.trans (pl.trans (h.period ord f.pin_start c.word).symm)⟩
    right
    have site : InCut N M (g.v x) Y (i-1) (t-1) := by
      refine ⟨hl,by have := hi.2; omega,?_,?_⟩
      · intro a ha le
        rcases le.eq_or_lt with rfl|h
        · exact lt
        exact (ord.lt _ _ ha act.1 h).trans lt
      · intro a ha gt
        have first := (iy.strict hl hit.2.1 (by have := hit.2.1.1;omega)).1.trans_eq hit.2.2.symm
        rcases (show i ≤ a by omega).eq_or_lt with rfl|h
        · exact first
        exact first.trans (ord.lt _ _ hi ha h)
    have bar := f.pin_start.bar _ hl
    rw [←c.word] at bar
    have eq := congrArg Span.width (g.gap_back bar site.2
        (by have := iy.width_lower hl;omega) (by rwa [Nat.sub_add_cancel pos]))
    simp only [Span.width_reflect,Nat.sub_add_cancel pos] at eq
    exact eq
  have r : (MatchSites N M (g.v x) Y (i+1) (t+1) ∧ p i = p (i+1)) ∨
      g.w (Function.update x (i+1) false) i = g.w x i := by
    by_cases act : On N (i+1) ∧ x (i+1) = true
    swap
    · right
      unfold Cube.w
      rw [show g.v (Function.update x (i+1) false) = g.v x by
        apply g.agree
        intro d hd
        by_cases h : d = i+1
        · subst d
          rw [Function.update_self]
          exact (Bool.eq_false_iff.mpr (fun b => act ⟨hd,b⟩)).symm
        rw [Function.update_of_ne h]]
    rcases (right act.1 act.2).eq_or_lt with e|lt
    · have h : MatchSites N M (g.v x) Y (i+1) (t+1) := ⟨act.1,hr,e.symm⟩
      exact .inl ⟨h,pt.trans (pr.trans (h.period ord f.pin_start c.word).symm)⟩
    right
    have site : InCut N M (g.v x) Y i (t+1) := by
      refine ⟨hr,hi.2,?_,?_⟩
      · intro a ha le
        have first := hit.2.2.trans_lt (iy.strict hit.2.1 hr (by omega)).1
        rcases le.eq_or_lt with rfl|h
        · exact first
        exact (ord.lt _ _ ha hi h).trans first
      · intro a ha gt
        rcases (show i+1 ≤ a by omega).eq_or_lt with rfl|h
        · exact lt
        exact lt.trans (ord.lt _ _ act.1 ha h)
    have bar := f.pin_start.bar _ hr
    rw [←c.word] at bar
    exact congrArg Span.width (g.gap_front bar site.2 (by have := iy.width_lower hr;omega) hi)
  exact ⟨l,r⟩

/-- If one adjacent output is missing, the loss of eleven periods
requires an actual input neighbour of equal period on the other side. -/
theorem restore_one_equal (hit : MatchSites N M (g.v x) Y i t) (bit : x i = true)
    (hl : On M (t-1)) (hr : On M (t+1))
    (pl : q t = q (t-1)) (pr : q t = q (t+1))
    (left : On N (i-1) → x (i-1) = true →
      ((g.v x).s (i-1)).start ≤ (Y.s (t-1)).start)
    (right : On N (i+1) → x (i+1) = true →
      (Y.s (t+1)).start ≤ ((g.v x).s (i+1)).start) :
    (Missing N M (g.v x) Y (t-1) ∨ Missing N M (g.v x) Y (t+1)) →
    g.w (Cube.patch i false true false) i + 2 ≤ (Y.s t).width + 11*p i := by
  have hi := hit.1
  have pos := hi.1
  have ord := (g.valid x).toOrdered
  obtain ⟨l,r⟩ := c.restore_choices iy hit hl hr pl pr left right
  have lo := g.restore_loss hi (.inr (show i-1+1=i by omega))
    (fun _ _ => l.imp_left (fun ⟨_,e⟩ => e))
  have up := g.restore_loss hi (.inl (show i+1=i+1 by rfl))
    (fun _ _ => r.imp_left (fun ⟨_,e⟩ => e))
  have eq := g.restore_identity hi x
  rw [bit] at eq
  rw [←hit.width ord f.pin_start c.word]
  intro missing
  change g.w (Cube.patch i false true false) i + 2 ≤ g.w x i + 11*p i
  rcases missing with a|a
  · have left := l.resolve_left (fun ⟨q,_⟩ => a.2 _ q)
    omega
  · have right := r.resolve_left (fun ⟨q,_⟩ => a.2 _ q)
    omega


open Descending (entry swap Chain)
variable {A B : Chain}

/-- Every restored pin is one actual reading in the matched table, provided
one adjacent site is missing and the exterior neighbor has not intruded. -/
theorem restore_cell (h : Records g A) (hf : Records f B) (hit : MatchSites N M (g.v x) Y i t) (bit : x i = true)
    (hl : On M (t-1)) (hr : On M (t+1))
    (pl : q t = q (t-1)) (pr : q t = q (t+1))
    (left : On N (i-1) → x (i-1) = true →
      ((g.v x).s (i-1)).start ≤ (Y.s (t-1)).start)
    (right : On N (i+1) → x (i+1) = true →
      (Y.s (t+1)).start ≤ ((g.v x).s (i+1)).start)
    (missing : Missing N M (g.v x) Y (t-1) ∨ Missing N M (g.v x) Y (t+1)) :
    ∃ a b, (g.w (Cube.patch i false true false) i:ℤ) = (entry B t).F a false b := by
  have pair := c.paired h hf
  have pos := hit.1.1
  have off (z : Bool) : swap z z = false := by cases z <;> rfl
  have init (z : Bool) : swap z false = z := by cases z <;> rfl
  have restore := g.restore_identity hit.1 x
  rw [bit] at restore
  obtain ⟨l,r⟩ := c.restore_choices iy hit hl hr pl pr left right
  rcases l with ⟨m,_⟩ | l
  · have void := missing.resolve_left (fun v => v.2 _ m)
    have same := r.resolve_left (fun z => void.2 _ z.1)
    refine ⟨x (i-1),false,?_⟩
    rw [←pair.table hit _ _ _ (fun no => (no m).elim) (fun _ => rfl),
      Incoming.relabel_entry (pair.places _ _ hit).1]
    simp only [Incoming.relabelEntry,off,init,bit,h.reading _ (h.isOn.mpr hit.1)]
    rw [g.reduce hit.1 (Function.update x (i-1) false),Function.update_self,
      Function.update_of_ne (by omega : i ≠ i-1),Function.update_of_ne (by omega : i+1 ≠ i-1),bit] at restore
    omega
  rcases r with ⟨m,_⟩ | r
  · refine ⟨false,x (i+1),?_⟩
    rw [←pair.table hit _ _ _ (fun _ => rfl) (fun no => (no m).elim),
      Incoming.relabel_entry (pair.places _ _ hit).1]
    simp only [Incoming.relabelEntry,off,init,bit,h.reading _ (h.isOn.mpr hit.1)]
    rw [g.reduce hit.1 (Function.update x (i+1) false),Function.update_self,
      Function.update_of_ne (by omega : i ≠ i+1),Function.update_of_ne (by omega : i-1 ≠ i+1),bit] at restore
    omega
  refine ⟨false,false,?_⟩
  rw [←pair.table hit _ _ _ (fun _ => rfl) (fun _ => rfl),
    Incoming.relabel_entry (pair.places _ _ hit).1]
  simp only [Incoming.relabelEntry,init,bit,h.reading _ (h.isOn.mpr hit.1)]
  have val := g.reduce hit.1 x
  rw [bit] at val
  omega

theorem directed_cell (h : Records g A) (hf : Records f B) (hit : MatchSites N M (g.v x) Y i t) (bit : x i = true)
    (hl : On M (t-1)) (hr : On M (t+1))
    (pl : q t = q (t-1)) (pr : q t = q (t+1))
    (left : On N (i-1) → x (i-1) = true →
      ((g.v x).s (i-1)).start ≤ (Y.s (t-1)).start)
    (right : On N (i+1) → x (i+1) = true →
      (Y.s (t+1)).start ≤ ((g.v x).s (i+1)).start)
    (missing : Missing N M (g.v x) Y (t-1) ∨ Missing N M (g.v x) Y (t+1)) :
    ∃ a b, (Missing N M (g.v x) Y (t-1) → a=false) ∧
      (Missing N M (g.v x) Y (t+1) → b=false) ∧ (g.w (Cube.patch i false true false) i:ℤ) = (entry B t).F a false b := by
  have pair := c.paired h hf
  have pos := hit.1.1
  have off (z : Bool) : swap z z = false := by cases z <;> rfl
  have init (z : Bool) : swap z false = z := by cases z <;> rfl
  have restore := g.restore_identity hit.1 x
  rw [bit] at restore
  obtain ⟨l,r⟩ := c.restore_choices iy hit hl hr pl pr left right
  rcases l with ⟨m,_⟩ | l
  · have void := missing.resolve_left (fun v => v.2 _ m)
    have same := r.resolve_left (fun z => void.2 _ z.1)
    refine ⟨x (i-1),false,fun z => (z.2 _ m).elim,fun _ => rfl,?_⟩
    rw [←pair.table hit _ _ _ (fun no => (no m).elim) (fun _ => rfl),
      Incoming.relabel_entry (pair.places _ _ hit).1]
    simp only [Incoming.relabelEntry,off,init,bit,h.reading _ (h.isOn.mpr hit.1)]
    rw [g.reduce hit.1 (Function.update x (i-1) false),Function.update_self,
      Function.update_of_ne (by omega : i ≠ i-1),Function.update_of_ne (by omega : i+1 ≠ i-1),bit] at restore
    omega
  rcases r with ⟨m,_⟩ | r
  · refine ⟨false,x (i+1),fun _ => rfl,fun z => (z.2 _ m).elim,?_⟩
    rw [←pair.table hit _ _ _ (fun _ => rfl) (fun no => (no m).elim),
      Incoming.relabel_entry (pair.places _ _ hit).1]
    simp only [Incoming.relabelEntry,off,init,bit,h.reading _ (h.isOn.mpr hit.1)]
    rw [g.reduce hit.1 (Function.update x (i+1) false),Function.update_self,
      Function.update_of_ne (by omega : i ≠ i+1),Function.update_of_ne (by omega : i-1 ≠ i+1),bit] at restore
    omega
  refine ⟨false,false,fun _ => rfl,fun _ => rfl,?_⟩
  rw [←pair.table hit _ _ _ (fun _ => rfl) (fun _ => rfl),
    Incoming.relabel_entry (pair.places _ _ hit).1]
  simp only [Incoming.relabelEntry,init,bit,h.reading _ (h.isOn.mpr hit.1)]
  have val := g.reduce hit.1 x
  rw [bit] at val
  omega

#print axioms directed_cell
end Contact
end Burnside253.Paths.Track
end
