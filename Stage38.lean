module
public import Stage33
public import Stage34
public import Stage35
public import Stage36
public import Stage37

@[expose] public section

-- Burnside253/CushCount
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

theorem StrictShift.advance_cushion (ss : StrictShift Y v K F.length W.length t u r)
    (l : t ≤ j) (b : ℕ) (d : j+b*r ≤ u) :
    (Y.s (j+b*r)).start = (Y.s j).start+b*W.length := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, ←Nat.add_assoc] at d
    rw [Nat.succ_mul, Nat.succ_mul, ←Nat.add_assoc, (ss.move _ (by omega) d).1,
      ih (by omega), Nat.add_assoc]

theorem StrictShift.per_advance (ss : StrictShift Y v K F.length W.length t u r)
    (l : t ≤ j) (b : ℕ) (d : j+b*r ≤ u) : v (j+b*r) = v j := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, ←Nat.add_assoc] at d
    rw [Nat.succ_mul, ←Nat.add_assoc, (ss.move _ (by omega) d).2.2,
      ih (by omega)]

theorem StrictShift.blocks_cushion (ss : StrictShift Y v K P.length W.length t u r)
    (il : Index (nextRoots T one) K v Y)
    (many : 2 ≤ r) (size : t+9*r ≤ u+1) (dist : F.length=P.length+W.length)
    (room : F.length+8*W.length+G.length ≤ Y.w.length) :
    ∃ b, t ≤ b ∧ b+8*r-1 ≤ u ∧ F.length+21*v b ≤ (Y.s b).stop ∧
      (Y.s (b+8*r-1)).start+21*v (b+8*r-1)+G.length ≤ Y.w.length := by
  have on (i) (lo : t ≤ i) (hi : i ≤ u) := (ss.range i ⟨lo,hi⟩).1
  have active : ∃ j, t ≤ j ∧ F.length+21*v j ≤ (Y.s j).stop := by
    have after := (ss.range t ⟨by omega,by omega⟩).2.1
    have edge := (ss.move t le_rfl ss.room).1
    have thick := il.width_lower (on (t+r) (by omega) (by omega))
    refine ⟨t+r,by omega,?_⟩
    unfold Square.Span.stop
    omega
  let b := Nat.find active
  obtain ⟨lo,ge⟩ : t ≤ b ∧ F.length+21*v b ≤ (Y.s b).stop := Nat.find_spec active
  have hi : b ≤ t+r := by
    apply Nat.find_min'
    have after := (ss.range t ⟨by omega,by omega⟩).2.1
    have edge := (ss.move t le_rfl ss.room).1
    have thick := il.width_lower (on (t+r) (by omega) (by omega))
    unfold Square.Span.stop
    constructor <;> omega
  refine ⟨b,lo,by omega,ge,?_⟩
  rcases lo.eq_or_lt with eq|lt
  · let j := t+r-1
    have st := ss.early j (by unfold j;omega) (by unfold j;omega)
    have ends := ss.advance_cushion (j:=j) (by unfold j;omega) 7 (by unfold j;omega)
    have per := ss.per_advance (j:=j) (by unfold j;omega) 7 (by unfold j;omega)
    have thick := il.width_lower (on j (by unfold j;omega) (by unfold j;omega))
    have gap := il.gap31 (on j (by unfold j;omega) (by unfold j;omega))
      (on (j+1) (by unfold j;omega) (by unfold j;omega)) (on (j+r) (by unfold j;omega) (by unfold j;omega))
      (by omega) (by omega)
    have shifted := (ss.move j (by unfold j;omega) (by unfold j;omega)).1
    rw [show b+8*r-1 = j+7*r by unfold j;omega, per,ends]
    unfold Square.Span.stop at gap
    omega
  let j := b-1
  have edge := Nat.find_min active (m:=j) (by change j < b;unfold j;omega)
  have low : t ≤ j := by unfold j;omega
  have small := (not_and.mp edge low)
  have ends := ss.advance_cushion (j:=j) low 8 (by unfold j;omega)
  have per := ss.per_advance (j:=j) low 8 (by unfold j;omega)
  have thick := il.width_lower (on j low (by unfold j;omega))
  rw [show b+8*r-1 = j+8*r by unfold j;omega, per,ends]
  unfold Square.Span.stop at small
  omega

#print axioms StrictShift.blocks_cushion
end Burnside253.Paths.Track
end

-- Burnside253/CushSpare
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

theorem StrictShift.blocks_padded (ss : StrictShift Y v K P.length W.length t u r)
    (il : Index (nextRoots T one) K v Y)
    (many : 2 ≤ r) (size : t+9*r ≤ u+1) (dist : F.length=P.length+W.length)
    (room : F.length+8*W.length+G.length ≤ Y.w.length) :
    ∃ b, t < b ∧ b+8*r-1 < u ∧ F.length+21*v b ≤ (Y.s b).stop ∧
      (Y.s (b+8*r-1)).start+21*v (b+8*r-1)+G.length ≤ Y.w.length := by
  have on (i) (lo : t ≤ i) (hi : i ≤ u) := (ss.range i ⟨lo,hi⟩).1
  have active : ∃ j, t ≤ j ∧ F.length+21*v j ≤ (Y.s j).stop := by
    have after := (ss.range t ⟨by omega,by omega⟩).2.1
    have edge := (ss.move t le_rfl ss.room).1
    have thick := il.width_lower (on (t+r) (by omega) (by omega))
    refine ⟨t+r,by omega,?_⟩
    unfold Square.Span.stop
    omega
  let b := Nat.find active
  obtain ⟨lo,ge⟩ : t ≤ b ∧ F.length+21*v b ≤ (Y.s b).stop := Nat.find_spec active
  have hi : b ≤ t+r := by
    apply Nat.find_min'
    have after := (ss.range t ⟨by omega,by omega⟩).2.1
    have edge := (ss.move t le_rfl ss.room).1
    have thick := il.width_lower (on (t+r) (by omega) (by omega))
    unfold Square.Span.stop
    constructor <;> omega
  have lt : t < b := by
    by_contra! zz
    have early := ss.early (t+1) (by omega) (by omega)
    have onb := on b lo (by omega)
    have onnext := on (t+1) (by omega) (by omega)
    have narrow := ((il.bar onb).contact (il.bar onnext)
      (il.strict onb onnext (by omega)).1).1
    unfold Square.Span.contact at narrow
    omega
  let j := b-1
  have edge := Nat.find_min active (m:=j) (by change j < b;unfold j;omega)
  have low : t ≤ j := by unfold j;omega
  have small := (not_and.mp edge low)
  have padded : b+8*r-1 < u := by
    by_contra! end'
    have onj := on j low (by unfold j;omega)
    have narrow := ((il.bar ss.first.1).contact (il.bar onj)
      (il.strict ss.first.1 onj (by unfold j;omega)).1).2
    have thick := il.width_lower onj
    unfold Square.Span.contact at narrow
    unfold Square.Span.stop at small
    have bonus := (ss.advance le_rfl (by omega) 9 (by omega)).1
    omega
  refine ⟨b,lt,padded,ge,?_⟩
  have ends := ss.advance_cushion (j:=j) low 8 (by unfold j;omega)
  have per := ss.per_advance (j:=j) low 8 (by unfold j;omega)
  have thick := il.width_lower (on j low (by unfold j;omega))
  rw [show b+8*r-1 = j+8*r by unfold j;omega, per,ends]
  unfold Square.Span.stop at small
  omega

#print axioms StrictShift.blocks_padded
end Burnside253.Paths.Track
end

-- Burnside253/UnitJump
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

theorem StrictShift.blocks_anchored (ss : StrictShift Y v K P.length W.length t u r)
    (il : Index (nextRoots T one) K v Y)
    (under : (Y.s t).start+21*v t ≤ F.length)
    (above : F.length+21*v t ≤ (Y.s t).stop+W.length)
    (held : (Y.s t).stop < P.length+W.length)
    (room : F.length+8*W.length+G.length ≤ Y.w.length) :
    ∃ b, t < b ∧ b+8*r-1 < u ∧ F.length+21*v b ≤ (Y.s b).stop ∧
      (Y.s (b+8*r-1)).start+21*v (b+8*r-1)+G.length ≤ Y.w.length := by
  have hr := ss.pos
  have headRoom := ss.room
  have size := (ss.advance le_rfl (by omega) 9 (by omega)).1
  have on (i) (lo : t ≤ i) (hi : i ≤ u) := (ss.range i ⟨lo,hi⟩).1
  have good : t < t+r ∧ F.length+21*v (t+r) ≤ (Y.s (t+r)).stop := by
    obtain ⟨start,width,per⟩ := ss.move t le_rfl ss.room
    unfold Square.Span.stop at above ⊢
    omega
  have active : ∃ j, t < j ∧ F.length+21*v j ≤ (Y.s j).stop := ⟨_,good⟩
  let b := Nat.find active
  obtain ⟨lt,ge⟩ : t < b ∧ F.length+21*v b ≤ (Y.s b).stop := Nat.find_spec active
  have hi : b ≤ t+r := Nat.find_min' active good
  let j := b-1
  have low : t ≤ j := by unfold j;omega
  have small : (Y.s j).start+21*v j ≤ F.length := by
    rcases low.eq_or_lt with eq|lo
    · rwa [←eq]
    have edge := Nat.find_min active (m:=j) (by change j < b;unfold j;omega)
    have cap := not_and.mp edge lo
    have thick := il.width_lower (on j low (by unfold j;omega))
    unfold Square.Span.stop at cap
    omega
  refine ⟨b,lt,by omega,ge,?_⟩
  have ends := ss.advance_cushion (j:=j) low 8 (by unfold j;omega)
  have per := ss.per_advance (j:=j) low 8 (by unfold j;omega)
  rw [show b+8*r-1 = j+8*r by unfold j;omega, per,ends]
  omega
#print axioms StrictShift.blocks_anchored
end Burnside253.Paths.Track
end

-- Burnside253/UnitOrbit
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track.Orbit
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich Label span)
variable {m n k N l v d q r i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {F : Roots (Fin m × Bool)} {L R a Z W : Wd m} {X : Config m} {p : ℕ → ℕ}
    {I J K : Span}

namespace Atlas
variable {ix : Index F N p X} (atlas : Atlas ix l v)
include atlas

theorem anchored (first : Site F p X N l v i) (edge : (X.s i).start=l+1) :
    ∃ t u r, t=i ∧ StrictShift X p N l v t u r ∧
      ∀ i, t < i → i < u → Essential F X.w (p i) (X.s i) := by
  obtain ⟨t,u,st,su,sites,core⟩ := atlas.interval ⟨_,first⟩
  have startAt : t=i := by
    have low := ((sites _).mp first).1
    have hi := (ix.le_start first.1 st.1).mpr (by have := st.2.1.1;omega)
    omega
  have pos := atlas.loop.pos
  have first := st.2.1
  have last := su.2.1
  have lo : (X.s t).start ≤ l+v := by
    by_contra! gt
    obtain ⟨i,si,e,_,_⟩ := atlas.prev st gt
    have := (ix.le_start st.1 si.1).mp ((sites _).mp si).1
    omega
  have hi : l+10*v ≤ (X.s u).stop+v := by
    by_contra! gt
    obtain ⟨i,si,e,_,_⟩ := atlas.next su gt
    have := (ix.le_start si.1 su.1).mp ((sites _).mp si).2
    omega
  have inside (j) (inRange : t ≤ j ∧ j ≤ u) : InsideTen X N l v j := by
    have h := (sites _).mpr inRange
    exact ⟨h.1,h.2.1⟩
  have start : StrictSites X N l v t u :=
    ⟨⟨st.1,first⟩,⟨su.1,last⟩,inside,lo,hi⟩
  have top := atlas.loop.short _ _ (ix.rich45 st.1) (by omega)
  obtain ⟨b,sb,bs,bw,bp⟩ := atlas.next st (by omega)
  have tb : t < b := by
    by_contra! le
    have := (ix.le_start sb.1 st.1).mp le
    omega
  have bu := ((sites _).mp sb).2
  have base := first.1
  have late := (ix.le_start sb.1 su.1).mp bu
  obtain ⟨c,sc,us,uw,up⟩ := atlas.prev su (by omega)
  obtain ⟨tc,cu⟩ := (sites _).mp sc
  let r := b-t
  have valid (j) (a : t ≤ j) (d : j ≤ u) := (sites j).mpr ⟨a,d⟩
  have fwd (j) (a : t ≤ j) (d : j ≤ c) :
      ∃ z, b ≤ z ∧ z ≤ u ∧ (X.s z).start = (X.s j).start+v := by
    have sj := valid j a (by omega)
    have en := ix.le_stop sj.1 sc.1 d
    have cap : (X.s j).stop+v < l+10*v := by
      have := last.2
      unfold Span.stop at en this ⊢
      omega
    obtain ⟨z,sz,e,_,_⟩ := atlas.next sj cap
    have := (ix.le_start st.1 sj.1).mp a
    exact ⟨z,(ix.le_start sb.1 sz.1).mpr (by omega),((sites _).mp sz).2,e⟩
  have back (z) (a : b ≤ z) (d : z ≤ u) :
      ∃ j, t ≤ j ∧ j ≤ c ∧ (X.s z).start = (X.s j).start+v := by
    have sz := valid z (by omega) d
    have := (ix.le_start sb.1 sz.1).mp a
    obtain ⟨j,sj,e,_,_⟩ := atlas.prev sz (by omega)
    have := (ix.le_start sz.1 su.1).mp d
    exact ⟨j,((sites _).mp sj).1,(ix.le_start sj.1 sc.1).mpr (by omega),e⟩
  have move (j) (a : t ≤ j) (d : j ≤ c) : b ≤ j+r ∧ j+r ≤ u ∧
      (X.s (j+r)).start = (X.s j).start+v :=
    shift_indices (f:=fun t => (X.s t).start) tb.le cu
      (fun x y l r l' r' => ix.le_start (valid _ l r).1 (valid _ l' r').1)
      bs fwd back a d
  have endp : c+r = u := by
    obtain ⟨l,r,e⟩ := move c tc le_rfl
    exact le_antisymm r ((ix.le_start su.1 (valid _ (by omega) r).1).mpr (us.trans e.symm).le)
  have size : t+r = b := Nat.add_sub_of_le tb.le
  refine ⟨t,u,r,startAt,⟨start,by omega,by omega,?_,?_,?_⟩,core⟩
  · intro j a d
    obtain ⟨l,e,s⟩ := move j a (by omega)
    have sj := valid j a (by omega)
    have sh := valid (j+r) (by omega) e
    have z := sj.2.1.1
    obtain ⟨i,si,eq,w,p⟩ := atlas.prev sh (by omega)
    have ij := (ix.le_start si.1 sj.1).mpr (by omega)
    have ji := (ix.le_start sj.1 si.1).mpr (by omega)
    obtain rfl : i=j := le_antisymm ij ji
    exact ⟨s,w,p⟩
  · intro j a d cap
    obtain ⟨z,sz,e,_,_⟩ := atlas.next (valid _ a d) cap
    have zu := (ix.le_start sz.1 su.1).mp ((sites _).mp sz).2
    have := (ix.le_start (valid _ a d).1 sc.1).mpr (by omega)
    omega
  intro j a d
  have sj := valid j a (by omega)
  have cmp := (ix.strict sj.1 sb.1 (by omega)).1
  by_contra! bad
  obtain ⟨i,si,e,_,_⟩ := atlas.prev sj bad
  have := (ix.le_start st.1 si.1).mp ((sites _).mp si).1
  omega

end Atlas
end Burnside253.Paths.Track.Orbit
end

-- Burnside253/CapJumpSeven
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

theorem StrictShift.blocks_seven (ss : StrictShift Y v K P.length W.length t u r)
    (il : Index (nextRoots T one) K v Y)
    (under : (Y.s t).start+21*v t ≤ F.length)
    (above : F.length+21*v t ≤ (Y.s t).stop+W.length)
    (held : (Y.s t).stop < P.length+W.length)
    (room : F.length+7*W.length+G.length ≤ Y.w.length) :
    ∃ b, t < b ∧ b+7*r-1 < u ∧ F.length+21*v b ≤ (Y.s b).stop ∧
      (Y.s (b+7*r-1)).start+21*v (b+7*r-1)+G.length ≤ Y.w.length := by
  have hr := ss.pos
  have headRoom := ss.room
  have size := (ss.advance le_rfl (by omega) 9 (by omega)).1
  have on (i) (lo : t ≤ i) (hi : i ≤ u) := (ss.range i ⟨lo,hi⟩).1
  have good : t < t+r ∧ F.length+21*v (t+r) ≤ (Y.s (t+r)).stop := by
    obtain ⟨start,width,per⟩ := ss.move t le_rfl ss.room
    unfold Square.Span.stop at above ⊢
    omega
  have active : ∃ j, t < j ∧ F.length+21*v j ≤ (Y.s j).stop := ⟨_,good⟩
  let b := Nat.find active
  obtain ⟨lt,ge⟩ : t < b ∧ F.length+21*v b ≤ (Y.s b).stop := Nat.find_spec active
  have hi : b ≤ t+r := Nat.find_min' active good
  let j := b-1
  have low : t ≤ j := by unfold j;omega
  have small : (Y.s j).start+21*v j ≤ F.length := by
    rcases low.eq_or_lt with eq|lo
    · rwa [←eq]
    have edge := Nat.find_min active (m:=j) (by change j < b;unfold j;omega)
    have cap := not_and.mp edge lo
    have thick := il.width_lower (on j low (by unfold j;omega))
    unfold Square.Span.stop at cap
    omega
  refine ⟨b,lt,by omega,ge,?_⟩
  have ends := ss.advance_cushion (j:=j) low 7 (by unfold j;omega)
  have per := ss.per_advance (j:=j) low 7 (by unfold j;omega)
  rw [show b+7*r-1 = j+7*r by unfold j;omega, per,ends]
  omega
#print axioms StrictShift.blocks_seven
end Burnside253.Paths.Track
end

-- Burnside253/CushTight
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Incoming.PrefixMatch
open Descending Adaptive
open Paths.Track.Records (Trimmed)
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b c r d : ℕ}
    {R : ℕ → ℕ → Prop}

private theorem rename_advance (x : State) (liveA : live A i) {k : ℕ} {s : Bool}
    (go : (atSite A i true).calc.Continues n (phase (atSite A i true) k) s) :
    (atSite (relabel A x) i true).calc.Continues n
      (phase (atSite (relabel A x) i true) k) (swap (x i) s) := by
  have mir := relabel_mirror A x
  have liveX := (mir.places i).mpr liveA
  have phase' := (mirror_clock mir liveX true k).1
  unfold Site.Continues
  rw [phase',mirror_pass mir liveX,mirror_pass mir liveX]
  simp only [swap_swap,swap_none,id_eq]
  cases bit : x (next i true)
  · exact go
  · exact Ne.symm go


variable (pref : PrefixMatch A B u) (end' : EndTest A B n u)
include pref end'

private theorem run_short (x : State) {k : ℕ} {s : Bool}
    (diff : request n (walk A i true) k s ≠ request n (walk B i true) k s)
    (lo : 0 < i) (stop : i+d ≤ u+1) (hr : 0 < r) (space : 2*r ≤ d)
    (mode : 3*r ≤ d ∨ k = 0)
    (per : ∀ j, j+r < d → atSite (relabel A x) (i+(j+r)) true =
      atSite (relabel A x) (i+j) true) (good : Valid A n) : False := by
  let T := fun j => atSite (relabel A x) (i+j) true
  have visit (j : ℕ) (hj : j < d) : ∃ z,
      request n (walk A (i+j) true) (idx T k j) z ≠
      request n (walk B (i+j) true) (idx T k j) z := by
    induction j with
    | zero => exact ⟨s,diff⟩
    | succ j ih =>
      obtain ⟨v,ne⟩ := ih (by omega)
      have lt : i+j < u := by omega
      have liveA := pref.liveA (by omega : 0 < i+j) lt.le
      have liveX := ((relabel_mirror A x).places _).mpr liveA
      have clock : tick (T j) = tick (atSite A (i+j) true) :=
        (mirror_clock (relabel_mirror A x) liveX true 0).2
      rw [walk_eq liveA,walk_eq (pref.liveB (by omega) lt.le),←pref.cell lt] at ne
      rw [request,request] at ne
      split at ne
      · exact (ne rfl).elim
      · rw [idx,clock,← Nat.add_assoc]
        exact ⟨_,ne⟩
  have linked : Linked T r := by
    intro j _
    change (entry (relabel A x) (next (i+j) true)).p =
      (entry (relabel A x) (i+(j+1))).p ∧
      (entry (relabel A x) (next (i+(j+1)) false)).p = (entry (relabel A x) (i+j)).p
    simp [next,← Nat.add_assoc]
  have alive (j : ℕ) (hj : j < d) := pref.liveA (by omega : 0 < i+j) (by omega)
  have tables (j : ℕ) (hj : j < d) : (T j).t.Good n :=
    pay_good (good.relabel x).toGood (((relabel_mirror A x).places _).mpr (alive j (by omega))) true
  suffices cont : ∀ j, j < d → ∃ b, (T j).calc.Continues n (phase (T j) (idx T k j)) b from by
    rcases mode with big|rfl
    · exact no_three (J:=idx T k) hr (fun j hj => per j (by omega)) linked (fun _ _ => rfl)
        (fun j hj => tables _ (by omega)) (fun j hj => cont _ (by omega))
    · exact no_two hr (fun j hj => per j (by omega)) linked (fun j hj => tables _ (by omega))
        (fun j hj => cont _ (by omega))
  intro j hj
  obtain ⟨v,ne⟩ := visit j hj
  refine ⟨_,rename_advance x (alive j hj) (k:=idx T k j) (s:=v) ?_⟩
  have le : i+j ≤ u := by omega
  rcases le.eq_or_lt with eq|lt
  · rw [eq] at ne ⊢
    exact end' _ _ ne
  rw [walk_eq (alive j hj),walk_eq (pref.liveB (by omega) lt.le),←pref.cell lt] at ne
  intro same
  change (atSite A (i+j) true).calc.pass _ _ _ false =
    (atSite A (i+j) true).calc.pass _ _ _ true at same
  rw [request,request,ite_eq_left same,ite_eq_left same] at ne
  exact ne rfl


variable (fixed : ZeroTest B n) (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j ≤ u+1 → ∃ t, R j t)
    (sound : ∀ j, i ≤ j → j < u+1 → ¬ silent A j true)
include p ord full sound

include fixed head lo

theorem limit_padded (v : Valid A n) (pay : PaidBlock (relabel A (solve A n)) C R)
    (start : i ≤ t) (hit : R t a)
    (last : R b c) (stop : b ≤ u+1) (per : Repeated C (a-1) (a+3*r) r) :
    c < a+3*r := by
  by_contra! short
  have hr := per.pos
  have eq := range_closed p ord full sound start hit last stop (by omega)
  have a0 := (p.places _ _ hit).2.1
  obtain start|early := start.eq_or_lt
  swap
  · obtain ⟨q,hq⟩ := full (t-1) (by omega) (by omega)
    have before := (ord _ _ _ _ hq hit).mp (by omega)
    have diff := range_closed p ord full sound (show i ≤ t-1 by omega) hq hit (by omega) before.le
    obtain rfl : q = a-1 := by omega
    have old : Repeated C (a-1) (a-1+3*r+1) r := by
      rw [show a-1+3*r+1=a+3*r by omega]
      exact per
    have limit := pref.block_limit_tight end' fixed head lo p ord full sound v pay
      (show i ≤ t-1 by omega) hq last stop old
    omega
  subst t
  have align (j : ℕ) (hj : j ≤ 3*r) := follow_closed p ord full sound le_rfl hit
    (show i+j ≤ u+1 by omega)
  have cells (j : ℕ) (lj : 0 < j) (hj : j < 3*r) :
      atSite (relabel A (solve A n)) (i+j) true = atSite C (a+j) true := by
    apply p.block_cell pay (align _ hj.le)
    · rw [show i+j-1 = i+(j-1) by omega,show a+j-1 = a+(j-1) by omega]
      exact align _ (by omega)
    · rw [Nat.add_assoc,Nat.add_assoc]
      exact align _ hj
  have same : (entry A (i+r)).p = (entry A i).p := by
    have h1 := p.period _ _ hit
    have h2 := p.period _ _ (align r (by omega))
    rw [(relabel_mirror A (solve A n)).periods] at h1 h2
    exact h2.trans ((per.per a (by omega) (by omega)).trans h1.symm)
  obtain ⟨j,lj,hj,s,test⟩ := pref.first_zero fixed lo (by omega) hr head same
  apply run_short pref end' (solve A n) test (d:=2*r) (by omega) (by omega) hr le_rfl (.inr rfl) _ v
  intro y hy
  have l := cells (j+y-i) (by omega) (by omega)
  have z := cells (j+(y+r)-i) (by omega) (by omega)
  rw [Nat.add_sub_of_le (by omega : i ≤ j+y)] at l
  rw [Nat.add_sub_of_le (show i ≤ j+(y+r) by omega),
    show a+(j+(y+r)-i) = a+(j+y-i)+r by omega] at z
  exact z.trans ((per.cell (by omega) (by omega)).trans l.symm)

#print axioms limit_padded
end Burnside253.Incoming.PrefixMatch
end

-- Burnside253/CushView
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain entry live site flat)
open Burnside253.Step (withRoots)
variable {m n k N M K u j i r t a b c : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ}
    {A B C : Chain} {g : Cube T (withRoots T) hn N p O}
    {f : Cube T (withRoots T) hn M q O'} {l : Cube T (withRoots T) hn K v Y}

namespace Records
variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
include h hf ix iy ex ey tg tf


theorem viewer_padded [Stable T] [Forward ix L.length] [Forward iy L.length] (lb : 191 ≤ n) (fixed : Incoming.ZeroTest B n)
    (first : FirstTurn N (Incoming.solve A n) i) (hu : On N u)
    (room : (O.s u).start+42*p u ≤ L.length)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T hn) K v Y) (hl : Records l C)
    (start : i ≤ t) (hit : MatchSites N K (g.v (Incoming.solve A n)) Y t a)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y b c) (stop : b ≤ u)
    (per : Incoming.Repeated C (a-1) (a+3*r) r) : c < a+3*r := by

  have hr := per.pos
  by_cases low : a < c
  swap
  · omega
  have lt := (ct.order _ _ _ _ hit last).mpr low
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero last.1.1.ne'
  have nz : 0 < z := by have := first.1.1;omega
  have prop (j : ℕ) (lo : i ≤ j) (hi : j < z+1) :=
    h.viewer hf ix iy ex ey tg tf lb fixed first hu room lo (hi.trans_le stop)
  have full (j : ℕ) (lo : i ≤ j) (hi : j ≤ z+1) :
      ∃ d, MatchSites N K (g.v (Incoming.solve A n)) Y j d := by
    rcases hi.eq_or_lt with rfl|lj
    · exact ⟨_,last⟩
    exact ct.hit_shown il ⟨first.1.1.trans_le lo,hi.trans last.1.2⟩ (prop j lo lj).2.2
  have sound := fun j lo hi => (prop j lo hi).2.1
  have row : Incoming.PrefixMatch A B (z+1) ∨ Trimmed A B z := by
    rcases stop.eq_or_lt with rfl|early
    · exact h.viewer_tables hf ix iy ex ey tg tf hu nz room
    · exact .inl (h.viewer_prefix hf ix iy ex ey tg tf hu (by omega) (Nat.succ_pos _) early)
  have pref := h.viewer_prefix hf ix iy ex ey tg tf hu (by omega) nz (by omega)
  have key : Incoming.PrefixMatch.EndTest A B n z := by
    rcases row with good|trim
    · exact good.end_test
    · exact fun _ _ => trim.continues_at
  exact pref.limit_padded key fixed (h.head first) first.1.1 (ct.paired h hl)
    ct.order full sound h.force_valid (ct.paidBlock h hl) start hit last le_rfl per

end Records
end Burnside253.Paths.Track
end

-- Burnside253/CushPad
section
-- SPDX-License-Identifier: GPL-3.0-only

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
theorem Records.pad_limit_chart_tight [Burnside253.Paths.Hub.Stable T] {M : ℕ} {q : ℕ → ℕ} {B : Chain} {O' : Config m}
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
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (per : Incoming.Repeated C (a-1) (a+3*r) r)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) : c < a+3*r := by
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
    have cross := il.gap31 onA (show On K (a+1) from ⟨by have := onA.1;omega, by have := cu.2;omega⟩) cu (by omega) (by omega)
    omega
  have comparison : ChartOf T O'.w B := .make f iy hf tf
  obtain ⟨i,first,iu,wide,before⟩ := cushed_left_fixed h ix (by omega)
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
  exact high.not_gt (h.viewer_padded hf ix iy ex.symm ey.symm tg tf (by omega)
    zero first last.1 room ct il hl (Nat.le_add_right _ _) matched last le_rfl per)


theorem Records.pad_limit_tight [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 191 ≤ n)
    (fixed : X ∈ Decided.fixedWords T) (left : L <+: X) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (per : Incoming.Repeated C (a-1) (a+3*r) r)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) : c < a+3*r := by
  have fit := (TailChart.fixed_strip (by omega) fixed).2.infix left.isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fit
  obtain ⟨N',q,Q,B,f,iy,word,hf,tf,front,zero⟩ := front_fixed one fixed
  haveI := front L.length
  rw [←word] at left
  exact h.pad_limit_chart_tight ix tg ct il hl lb hf iy tf zero fit left pre miss
    onA after per last room

open FreeGroup (invRev)

/-- Right-hand version. The reflected output list may be chosen
independently. The hypothesis on its repeated entries is stated in its
own indexing, while the matched site is given in the original list. -/
theorem Records.pad_limit_right_tight [Burnside253.Paths.Hub.Stable T] {v' : ℕ → ℕ} {C' : Chain} {Y' : Config m}
    {l' : Cube T (withRoots T) one K v' Y'}
    (h : Records g A) (ix : Index (nextRoots T one) N p O) [back : Backward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (final : Reflected K v v' Y Y') (lb : 191 ≤ n)
    (fixed : invRev X ∈ Decided.fixedWords T) (right : L <:+ X) (suf : L <:+ O.w)
    (miss : ¬ ReachesRight Y.w L F)
    (onA : On K a) (after : F.length + 21*v' a ≤ (Y'.s a).stop)
    (per : Incoming.Repeated C' (a-1) (a+3*r) r)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : O.w.length - (O.s u).stop + 42*p u ≤ L.length) : K+1-c < a+3*r := by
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
  exact hf.pad_limit_tight iz tf contact il' hl' lb fixed (prefix_invRev_of_suffix right)
    (by rw [old];exact prefix_invRev_of_suffix suf) absent onA
    (by rwa [FreeGroup.invRev_length]) per edge
    (by rw [base.start last.1,base.period _ last.1,FreeGroup.invRev_length];exact room)


end Burnside253.Paths.Track
end

-- Burnside253/CushInner
section
-- SPDX-License-Identifier: GPL-3.0-only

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

theorem Records.cush_inner_pair [Burnside253.Paths.Hub.Stable T] (h : Records g A)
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
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (onB : On K b) (before : G.length + 21*v' b ≤ (Y'.s b).stop)
    (per : Incoming.Repeated C (a-1) (a+3*r) r)
    (per' : Incoming.Repeated C' (b-1) (b+3*s) s)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (late : a+3*r ≤ c) (early : b+3*s ≤ K+1-c) :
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
    exact late.not_gt (h.pad_limit_tight ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' onA after per last room)
  have hi : V.length < O.w.length - (O.s u).stop + 42*p u := by
    apply lt_of_not_ge
    intro room
    exact early.not_gt (h.pad_limit_right_tight ix tg ct il il' hl' rev lb right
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

-- Burnside253/UnitLimit
section
-- SPDX-License-Identifier: GPL-3.0-only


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
theorem Records.pair_unit_chart_tight [Burnside253.Paths.Hub.Stable T] {M : ℕ} {q : ℕ → ℕ} {B : Chain} {O' : Config m}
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
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (per : Incoming.Repeated C (a-1) (a+3*r) r)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (equal : p (u-1) = p u) (room : (O.s u).start+32*p u ≤ L.length) : c < a+3*r := by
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
    have cross := il.gap31 onA (show On K (a+1) from ⟨by have := onA.1;omega, by have := cu.2;omega⟩) cu (by omega) (by omega)
    omega
  have comparison : ChartOf T O'.w B := .make f iy hf tf
  obtain ⟨i,first,iu,wide,before⟩ := cushed_left_fixed h ix (by omega)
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
    h.viewer32 hf ix iy ex.symm ey.symm tg tf (by omega) zero first last.1 equal room lo hi
  have full (j : ℕ) (lo : i ≤ j) (hi : j ≤ u) :
      ∃ t, MatchSites N K (g.v (Incoming.solve A n)) Y j t := by
    rcases hi.eq_or_lt with eq|lt
    · subst j;exact ⟨_,last⟩
    exact ct.hit_shown il ⟨first.1.1.trans_le lo,lt.le.trans last.1.2⟩ (prop j lo lt).2.2
  have sound := fun j lo hi => (prop j lo hi).2.1
  have pair := ct.paired h hl
  have eq := Incoming.PrefixMatch.range_closed pair ct.order full sound
    le_rfl hit last le_rfl (by omega)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero last.1.1.ne'
  have nz : 0 < z := by have := first.1.1; omega
  have pref := h.viewer_prefix hf ix iy ex.symm ey.symm tg tf last.1 (by omega) nz (by omega)
  have key : Incoming.PrefixMatch.EndTest A B n z := by
    rcases h.viewer_tables32 hf ix iy ex.symm ey.symm tg tf last.1 nz equal room with good|trim
    · exact good.end_test
    · exact fun _ _ => trim.continues_at
  have align := Incoming.PrefixMatch.follow_closed pair ct.order full sound
    le_rfl hit (show i+(a-s) ≤ z+1 by omega)
  rw [Nat.add_sub_of_le sa] at align
  exact high.not_gt (pref.limit_padded key zero (h.head first) first.1.1 pair ct.order full sound
    h.force_valid (ct.paidBlock h hl) (Nat.le_add_right _ _) align last le_rfl per)
theorem Records.pair_unit_tight [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 191 ≤ n)
    (fixed : X ∈ Decided.fixedWords T) (left : L <+: X) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (per : Incoming.Repeated C (a-1) (a+3*r) r)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (equal : p (u-1) = p u) (room : (O.s u).start+32*p u ≤ L.length) : c < a+3*r := by
  have fit := (TailChart.fixed_strip (by omega) fixed).2.infix left.isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fit
  obtain ⟨N',q,Q,B,f,iy,word,hf,tf,front,zero⟩ := front_fixed one fixed
  haveI := front L.length
  rw [←word] at left
  exact h.pair_unit_chart_tight ix tg ct il hl lb hf iy tf zero fit left pre miss
    onA after per last equal room

open FreeGroup (invRev)

/-- Right-hand version. The reflected output list may be chosen
independently. The hypothesis on its repeated entries is stated in its
own indexing, while the matched site is given in the original list. -/
theorem Records.pair_unit_right_tight [Burnside253.Paths.Hub.Stable T] {v' : ℕ → ℕ} {C' : Chain} {Y' : Config m}
    {l' : Cube T (withRoots T) one K v' Y'}
    (h : Records g A) (ix : Index (nextRoots T one) N p O) [back : Backward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (final : Reflected K v v' Y Y') (lb : 191 ≤ n)
    (fixed : invRev X ∈ Decided.fixedWords T) (right : L <:+ X) (suf : L <:+ O.w)
    (miss : ¬ ReachesRight Y.w L F)
    (onA : On K a) (after : F.length + 21*v' a ≤ (Y'.s a).stop)
    (per : Incoming.Repeated C' (a-1) (a+3*r) r)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (nxt : On N (u+1)) (equal : p (u+1) = p u)
    (room : O.w.length - (O.s u).stop + 32*p u ≤ L.length) : K+1-c < a+3*r := by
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
  exact hf.pair_unit_tight iz tf contact il' hl' lb fixed (prefix_invRev_of_suffix right)
    (by rw [old];exact prefix_invRev_of_suffix suf) absent onA
    (by rwa [FreeGroup.invRev_length]) per edge
    (by rw [show N+1-u-1=N+1-(u+1) by omega,base.period _ nxt,base.period _ last.1,equal])
    (by rw [base.start last.1,base.period _ last.1,FreeGroup.invRev_length];exact room)


end Burnside253.Paths.Track
end

-- Burnside253/CushPeak
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A query ends when the first local maximum following two periods
has been visited. Placing that maximum at offset d cuts the bound
from 3r to 2r+d+1, simultaneously in the two directions. -/
namespace Burnside253.Incoming
open BurnsideOdd Adaptive Descending
variable {k : ℕ} {T : ℕ → Cell} {J : ℕ → ℕ} {n : ℤ}

def PeakAt (C : Chain) (a r d : ℕ) : Prop :=
  d < r ∧ (entry C (a+d-1)).p ≤ (entry C (a+d)).p ∧
    (entry C (a+d+1)).p ≤ (entry C (a+d)).p

private theorem first_clock {a m : ℕ}
    (hj : ∀ i, i < m → J (i+1) = J i + tick (T i))
    (lo : J 0 ≤ a) (hi : a < J m) : ∃ i, i < m ∧ J i = a ∧
      (T i).a ≤ (T i).t.p ∧ (T i).t.q ≤ (T i).t.p := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm : a < J m
    · obtain ⟨i,hi',e,h⟩ := ih (fun i h => hj i (by omega)) hm
      exact ⟨i,by omega,e,h⟩
    · have he := hj m (Nat.lt_succ_self _)
      unfold tick at he
      refine ⟨m,by omega,?_⟩
      split at he <;> omega

private theorem no_third_peak {e : ℕ} (hk : 0 < k) (ek : e < k) (one : tick (T e) = 1)
    (same : ∀ i, i < k+e+1 → T (i+k) = T i)
    (linked : Linked T k)
    (hj : ∀ i, i < 2*k+e+1 → J (i+1) = J i + tick (T i))
    (good : ∀ i, i < k+e+1 → (T i).t.Good n)
    (cont : ∀ i, i < 2*k+e+1 → ∃ s, (T i).calc.Continues n (phase (T i) (J i)) s) : False := by
  have he := same 0 (by omega)
  rw [Nat.zero_add] at he
  have lt := advances hk he linked (J := J) (fun i hi => hj i (by omega))
  let d := J k - J 0
  have hd : 0 < d := by unfold d; omega
  have shift : ∀ i, i ≤ k+e+1 → J (i+k) = J i + d := by
    intro i
    induction i with
    | zero => rw [Nat.zero_add]; unfold d; omega
    | succ i ih =>
      intro h
      rw [show i+1+k = i+k+1 by omega, hj (i+k) (by omega), hj i (by omega),
        same i h, ih (by omega)]
      omega
  have mono (i : ℕ) (lt : i ≤ e) : J 0 ≤ J i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have := ih (by omega)
      rw [hj i (by omega)]
      omega
  have high : J 0 + d < J (k+e+1) := by
    have := mono e le_rfl
    rw [show k+e+1=e+1+k by omega,shift (e+1) (by omega),hj e (by omega),one]
    omega
  apply tm_overlapFree d (J 0)
  refine ⟨hd,?_⟩
  intro j hj'
  obtain ⟨i,hip,eq,ha,hq⟩ := first_clock (m := k+e+1) (J := J) (T := T) (a := J 0+j)
    (fun i hi => hj i (by omega)) (by omega) (by omega)
  obtain ⟨s,hc⟩ := cont i (by omega)
  obtain ⟨s',hc'⟩ := cont (i+k) (by omega)
  rw [same i hip, shift i (by omega)] at hc'
  simp only [phase,ha,↓reduceIte] at hc hc'
  rw [← eq]
  exact Site.unique (good_calc (good i hip)) (small_calc hq) hc hc'

end Burnside253.Incoming

namespace Burnside253.Incoming.PrefixMatch
open Descending Adaptive
open Paths.Track.Records (Trimmed)
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b c r d : ℕ}
    {R : ℕ → ℕ → Prop}

private theorem before_peak (h : PrefixMatch A B u) (fixed : ZeroTest B n)
    (lo : 0 < i) (last : i+d+1 < u)
    (head : HeadChange A n i) (drop : (entry A (i+d+1)).p ≤ (entry A (i+d)).p) :
    ∃ v, i < v ∧ v ≤ i+d+1 ∧ ∃ s,
      request n (walk A v true) 0 s ≠ request n (walk B v true) 0 s := by
  let z := i+d
  have l : i ≤ z := by unfold z;omega
  have hz : z < i+d+1 := by unfold z;omega
  suffices stop : ∃ j, i ≤ j ∧ j ≤ z ∧ HeadChange A n j ∧
      (entry A (j+1)).p ≤ (entry A j).p from by
    obtain ⟨j,lj,uj,hj,dj⟩ := stop
    exact ⟨j+1,by omega,by omega,h.starts_zero fixed (by omega) (by omega) hj dj⟩
  by_contra bad
  have all (j : ℕ) (low : i ≤ j) (le : j ≤ z) : HeadChange A n j := by
    induction j,low using Nat.le_induction with
    | base => exact head
    | succ j lj ih =>
      have ch := ih (by omega)
      have higher : (entry A j).p < (entry A (j+1)).p := by
        by_contra! nothi
        exact bad ⟨j,lj,by omega,ch,nothi⟩
      have left : allow A n (solve A n) j false = allow B n zero j false := by
        have prev : next j false < u := by simp [next];omega
        funext s
        rw [allow_zero,allow]
        simp only [h.quiet (i:=j) (by omega),h.left prev,← h.read prev,
          ← h.read (by omega : j < u)]
        rw [show next j false = j-1 from rfl]
        split
        · rfl
        split
        · next gt => rw [ch.2.resolve_left gt.not_ge];cases s <;> rfl
        · rfl
      refine ⟨Bool.eq_true_of_not_eq_false ?_,.inl (by simpa only [Nat.add_sub_cancel] using higher.le)⟩
      intro off
      have right : allow A n (solve A n) j true = allow B n zero j true := by
        funext s
        simp only [allow,← h.quiet (i:=j) (by omega),
          ← h.read (i:=j) (by omega),← h.read (i:=j+1) (by omega),
          show next j true = j+1 from rfl,higher,off,↓reduceIte]
        cases s <;> simp [zero]
      have opp : step A n (solve A n) j = step B n zero j := by
        simp only [step,h.liveA (show 0 < j by omega) (by omega),h.liveB (show 0 < j by omega)
          (by omega),↓reduceIte,left,right,pick,optimal,basis,site,h.paidAt (i:=j) (by omega),h.read (i:=j) (by omega)]
      rw [← solve_eq,ch.1,fixed _ (h.liveB (by omega) (by omega))] at opp
      contradiction
  exact bad ⟨z,l,le_rfl,all z l le_rfl,drop⟩

private theorem rename_clock (x : State) (liveA : live A i) {k : ℕ} {s : Bool}
    (go : (atSite A i true).calc.Continues n (phase (atSite A i true) k) s) :
    (atSite (relabel A x) i true).calc.Continues n
      (phase (atSite (relabel A x) i true) k) (swap (x i) s) := by
  have mir := relabel_mirror A x
  have liveX := (mir.places i).mpr liveA
  have phase' := (mirror_clock mir liveX true k).1
  unfold Site.Continues
  rw [phase',mirror_pass mir liveX,mirror_pass mir liveX]
  simp only [swap_swap,swap_none,id_eq]
  cases bit : x (next i true)
  · exact go
  · exact Ne.symm go


variable (pref : PrefixMatch A B u) (end' : EndTest A B n u)
include pref end'

private theorem run_peak (x : State) {k : ℕ} {s : Bool}
    (diff : request n (walk A i true) k s ≠ request n (walk B i true) k s)
    (lo : 0 < i) (stop : i+d ≤ u+1) (hr : 0 < r) (space : 2*r ≤ d)
    (mode : (∃ e, e < r ∧ 2*r+e+1 ≤ d ∧ tick (atSite (relabel A x) (i+e) true) = 1) ∨ k = 0)
    (per : ∀ j, j+r < d → atSite (relabel A x) (i+(j+r)) true =
      atSite (relabel A x) (i+j) true) (good : Valid A n) : False := by
  let T := fun j => atSite (relabel A x) (i+j) true
  have visit (j : ℕ) (hj : j < d) : ∃ z,
      request n (walk A (i+j) true) (idx T k j) z ≠
      request n (walk B (i+j) true) (idx T k j) z := by
    induction j with
    | zero => exact ⟨s,diff⟩
    | succ j ih =>
      obtain ⟨v,ne⟩ := ih (by omega)
      have lt : i+j < u := by omega
      have liveA := pref.liveA (by omega : 0 < i+j) lt.le
      have liveX := ((relabel_mirror A x).places _).mpr liveA
      have clock : tick (T j) = tick (atSite A (i+j) true) :=
        (mirror_clock (relabel_mirror A x) liveX true 0).2
      rw [walk_eq liveA,walk_eq (pref.liveB (by omega) lt.le),←pref.cell lt] at ne
      rw [request,request] at ne
      split at ne
      · exact (ne rfl).elim
      · rw [idx,clock,← Nat.add_assoc]
        exact ⟨_,ne⟩
  have linked : Linked T r := by
    intro j _
    change (entry (relabel A x) (next (i+j) true)).p =
      (entry (relabel A x) (i+(j+1))).p ∧
      (entry (relabel A x) (next (i+(j+1)) false)).p = (entry (relabel A x) (i+j)).p
    simp [next,← Nat.add_assoc]
  have alive (j : ℕ) (hj : j < d) := pref.liveA (by omega : 0 < i+j) (by omega)
  have tables (j : ℕ) (hj : j < d) : (T j).t.Good n :=
    pay_good (good.relabel x).toGood (((relabel_mirror A x).places _).mpr (alive j (by omega))) true
  suffices cont : ∀ j, j < d → ∃ b, (T j).calc.Continues n (phase (T j) (idx T k j)) b from by
    rcases mode with ⟨e,ek,lt,one⟩|rfl
    · exact no_third_peak (J:=idx T k) (e:=e) hr ek one (fun j hj => per j (by omega)) linked (fun _ _ => rfl)
        (fun j hj => tables _ (by omega)) (fun j hj => cont _ (by omega))
    · exact no_two hr (fun j hj => per j (by omega)) linked (fun j hj => tables _ (by omega))
        (fun j hj => cont _ (by omega))
  intro j hj
  obtain ⟨v,ne⟩ := visit j hj
  refine ⟨_,rename_clock x (alive j hj) (k:=idx T k j) (s:=v) ?_⟩
  have le : i+j ≤ u := by omega
  rcases le.eq_or_lt with eq|lt
  · rw [eq] at ne ⊢
    exact end' _ _ ne
  rw [walk_eq (alive j hj),walk_eq (pref.liveB (by omega) lt.le),←pref.cell lt] at ne
  intro same
  change (atSite A (i+j) true).calc.pass _ _ _ false =
    (atSite A (i+j) true).calc.pass _ _ _ true at same
  rw [request,request,ite_eq_left same,ite_eq_left same] at ne
  exact ne rfl


variable (fixed : ZeroTest B n) (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j ≤ u+1 → ∃ t, R j t)
    (sound : ∀ j, i ≤ j → j < u+1 → ¬ silent A j true)
include p ord full sound

include fixed head lo

set_option maxHeartbeats 1000000 in
theorem limit_at_peak (v : Valid A n) (pay : PaidBlock (relabel A (solve A n)) C R)
    (start : i ≤ t) (hit : R t a)
    (last : R b c) (stop : b ≤ u+1) (per : Repeated C (a-1) (a+3*r) r)
    (peak : PeakAt C a r d) :
    c < a+2*r+d+1 := by
  by_contra! short
  have hr := per.pos
  have dr := peak.1
  have eq := range_closed p ord full sound start hit last stop (by omega)
  have a0 := (p.places _ _ hit).2.1
  have align (j : ℕ) (hj : j ≤ 2*r+d+1) := follow_closed p ord full sound start hit
    (show t+j ≤ u+1 by omega)
  have cells (j : ℕ) (lj : i < t+j) (hj : j < 2*r+d+1) :
      atSite (relabel A (solve A n)) (t+j) true = atSite C (a+j) true := by
    apply p.block_cell pay (align _ hj.le)
    · by_cases small : j=0
      · subst j
        obtain ⟨q,hq⟩ := full (t-1) (by omega) (by omega)
        have before := (ord _ _ _ _ hq hit).mp (by omega)
        have diff := range_closed p ord full sound (show i ≤ t-1 by omega) hq hit (by omega) before.le
        obtain rfl : q = a-1 := by omega
        exact hq
      rw [show t+j-1 = t+(j-1) by omega,show a+j-1 = a+(j-1) by omega]
      exact align _ (by omega)
    · rw [Nat.add_assoc,Nat.add_assoc]
      exact align _ hj
  have stop_head (ch : HeadChange A n t) : False := by
    have drop : (entry A (t+d+1)).p ≤ (entry A (t+d)).p := by
      have x := p.period _ _ (align d (by omega))
      have y := p.period _ _ (align (d+1) (by omega))
      rw [(relabel_mirror A (solve A n)).periods] at x y
      simp only [id_eq] at x y
      rw [Nat.add_assoc,y,x,←Nat.add_assoc]
      exact peak.2.2
    obtain ⟨j,lj,hj,s,test⟩ := pref.before_peak fixed (by omega) (by omega) ch drop
    apply run_peak pref end' (solve A n) test (d:=2*r) (by omega) (by omega) hr le_rfl (.inr rfl) _ v
    intro y hy
    have l := cells (j+y-t) (by omega) (by omega)
    have z := cells (j+(y+r)-t) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : t ≤ j+y)] at l
    rw [Nat.add_sub_of_le (show t ≤ j+(y+r) by omega),
      show a+(j+(y+r)-t) = a+(j+y-t)+r by omega] at z
    exact z.trans ((per.cell (by omega) (by omega)).trans l.symm)
  rcases start.eq_or_lt with eq|early
  · subst t; exact stop_head head
  rcases pref.seen_all fixed lo head start (by omega) with ch|⟨k,s,test⟩
  · exact stop_head ch
  have clock : tick (atSite (relabel A (solve A n)) (t+d) true) = 1 := by
    rw [cells d (by omega) (by omega)]
    unfold tick
    exact if_pos peak.2
  apply run_peak pref end' (solve A n) test (d:=2*r+d+1) (by omega) (by omega) hr (by omega)
    (.inl ⟨d,dr,le_rfl,clock⟩) _ v
  intro y hy
  rw [cells (y+r) (by omega) (by omega),cells y (by omega) (by omega),←Nat.add_assoc]
  exact per.cell (by omega) (by omega)
end Burnside253.Incoming.PrefixMatch

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain entry live site flat)
open Burnside253.Step (withRoots)
variable {m n k N M K u j i r t a b c : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ}
    {A B C : Chain} {g : Cube T (withRoots T) hn N p O}
    {f : Cube T (withRoots T) hn M q O'} {l : Cube T (withRoots T) hn K v Y}

namespace Records
variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
include h hf ix iy ex ey tg tf


theorem viewer_peak [Stable T] [Forward ix L.length] [Forward iy L.length] (lb : 191 ≤ n) (fixed : Incoming.ZeroTest B n)
    (first : FirstTurn N (Incoming.solve A n) i) (hu : On N u)
    (room : (O.s u).start+42*p u ≤ L.length)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T hn) K v Y) (hl : Records l C)
    (start : i ≤ t) (hit : MatchSites N K (g.v (Incoming.solve A n)) Y t a)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y b c) (stop : b ≤ u)
    (per : Incoming.Repeated C (a-1) (a+3*r) r)
    {d : ℕ} (peak : Incoming.PeakAt C a r d) : c < a+2*r+d+1 := by

  have hr := per.pos
  have dr := peak.1
  by_cases low : a < c
  swap
  · omega
  have lt := (ct.order _ _ _ _ hit last).mpr low
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero last.1.1.ne'
  have nz : 0 < z := by have := first.1.1;omega
  have prop (j : ℕ) (lo : i ≤ j) (hi : j < z+1) :=
    h.viewer hf ix iy ex ey tg tf lb fixed first hu room lo (hi.trans_le stop)
  have full (j : ℕ) (lo : i ≤ j) (hi : j ≤ z+1) :
      ∃ d, MatchSites N K (g.v (Incoming.solve A n)) Y j d := by
    rcases hi.eq_or_lt with rfl|lj
    · exact ⟨_,last⟩
    exact ct.hit_shown il ⟨first.1.1.trans_le lo,hi.trans last.1.2⟩ (prop j lo lj).2.2
  have sound := fun j lo hi => (prop j lo hi).2.1
  have row : Incoming.PrefixMatch A B (z+1) ∨ Trimmed A B z := by
    rcases stop.eq_or_lt with rfl|early
    · exact h.viewer_tables hf ix iy ex ey tg tf hu nz room
    · exact .inl (h.viewer_prefix hf ix iy ex ey tg tf hu (by omega) (Nat.succ_pos _) early)
  have pref := h.viewer_prefix hf ix iy ex ey tg tf hu (by omega) nz (by omega)
  have key : Incoming.PrefixMatch.EndTest A B n z := by
    rcases row with good|trim
    · exact good.end_test
    · exact fun _ _ => trim.continues_at
  exact pref.limit_at_peak key fixed (h.head first) first.1.1 (ct.paired h hl)
    ct.order full sound h.force_valid (ct.paidBlock h hl) start hit last le_rfl per peak

end Records
end Burnside253.Paths.Track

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
theorem Records.peak_limit_chart_tight [Burnside253.Paths.Hub.Stable T] {M : ℕ} {q : ℕ → ℕ} {B : Chain} {O' : Config m}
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
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (per : Incoming.Repeated C (a-1) (a+3*r) r)
    {d : ℕ} (peak : Incoming.PeakAt C a r d)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) : c < a+2*r+d+1 := by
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
    have cross := il.gap31 onA (show On K (a+1) from ⟨by have := onA.1;omega, by have := cu.2;omega⟩) cu (by omega) (by omega)
    omega
  have comparison : ChartOf T O'.w B := .make f iy hf tf
  obtain ⟨i,first,iu,wide,before⟩ := cushed_left_fixed h ix (by omega)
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
  exact high.not_gt (h.viewer_peak hf ix iy ex.symm ey.symm tg tf (by omega)
    zero first last.1 room ct il hl (Nat.le_add_right _ _) matched last le_rfl per peak)


theorem Records.peak_limit_tight [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 191 ≤ n)
    (fixed : X ∈ Decided.fixedWords T) (left : L <+: X) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (per : Incoming.Repeated C (a-1) (a+3*r) r)
    {d : ℕ} (peak : Incoming.PeakAt C a r d)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) : c < a+2*r+d+1 := by
  have fit := (TailChart.fixed_strip (by omega) fixed).2.infix left.isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fit
  obtain ⟨N',q,Q,B,f,iy,word,hf,tf,front,zero⟩ := front_fixed one fixed
  haveI := front L.length
  rw [←word] at left
  exact h.peak_limit_chart_tight ix tg ct il hl lb hf iy tf zero fit left pre miss
    onA after per peak last room

open FreeGroup (invRev)

/-- Right-hand version. The reflected output list may be chosen
independently. The hypothesis on its repeated entries is stated in its
own indexing, while the matched site is given in the original list. -/
theorem Records.peak_limit_right_tight [Burnside253.Paths.Hub.Stable T] {v' : ℕ → ℕ} {C' : Chain} {Y' : Config m}
    {l' : Cube T (withRoots T) one K v' Y'}
    (h : Records g A) (ix : Index (nextRoots T one) N p O) [back : Backward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (final : Reflected K v v' Y Y') (lb : 191 ≤ n)
    (fixed : invRev X ∈ Decided.fixedWords T) (right : L <:+ X) (suf : L <:+ O.w)
    (miss : ¬ ReachesRight Y.w L F)
    (onA : On K a) (after : F.length + 21*v' a ≤ (Y'.s a).stop)
    (per : Incoming.Repeated C' (a-1) (a+3*r) r)
    {d : ℕ} (peak : Incoming.PeakAt C' a r d)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : O.w.length - (O.s u).stop + 42*p u ≤ L.length) : K+1-c < a+2*r+d+1 := by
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
  exact hf.peak_limit_tight iz tf contact il' hl' lb fixed (prefix_invRev_of_suffix right)
    (by rw [old];exact prefix_invRev_of_suffix suf) absent onA
    (by rwa [FreeGroup.invRev_length]) per peak edge
    (by rw [base.start last.1,base.period _ last.1,FreeGroup.invRev_length];exact room)


end Burnside253.Paths.Track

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

theorem Records.cush_inner_peaks [Burnside253.Paths.Hub.Stable T] (h : Records g A)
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
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (onB : On K b) (before : G.length + 21*v' b ≤ (Y'.s b).stop)
    (per : Incoming.Repeated C (a-1) (a+3*r) r)
    (per' : Incoming.Repeated C' (b-1) (b+3*s) s)
    {d d' : ℕ} (peak : Incoming.PeakAt C a r d) (peak' : Incoming.PeakAt C' b s d')
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (late : a+2*r+d+1 ≤ c) (early : b+2*s+d'+1 ≤ K+1-c) :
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
    exact late.not_gt (h.peak_limit_tight ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' onA after per peak last room)
  have hi : V.length < O.w.length - (O.s u).stop + 42*p u := by
    apply lt_of_not_ge
    intro room
    exact early.not_gt (h.peak_limit_right_tight ix tg ct il il' hl' rev lb right
      (prep.right.trans suf) ⟨U++M,word.symm⟩ mr' onB before per' peak' last room)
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

-- Burnside253/DonorLowRight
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

theorem Records.cover_margin_right32 [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [back : Backward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (tl' : ∀ j, live C' j → (entry C' j).tie = l'.priority listCode j)
    (final : Reflected K v v' Y Y') (lb : 191 ≤ n)
    (fixed : invRev X ∈ Decided.fixedWords T) (right : L <:+ X) (suf : L <:+ O.w)
    (miss : ¬ReachesRight Y.w L G) (eq : Y.w = F++ten W++G)
    (ss : StrictShift Y v K F.length W.length t u 1)
    (prior : On K (K+1-u-1) → ¬Descending.silent C' (K+1-u-1) true →
      (Y'.s (K+1-u-1)).start ≤ (invRev G).length) (enough : t+4 ≤ u)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i j) (early : j+3 ≤ u)
    (nxt : On N (i+1)) (equal : p (i+1) = p i)
    (room : O.w.length - (O.s i).stop + 32*p i ≤ L.length) :
    j+3 = u ∧ F.length+10*W.length-(Y.s u).stop < (W.length-(Y.s t).width)+marginSize (Y.s t).width W.length (v t) := by
  have rev := final.word
  obtain ⟨q,Q,B,f,base,iz,hf,tf⟩ := g.reversed_chart ix (by omega)
  have old := base.word
  haveI : Forward iz (invRev L).length := by
    rw [FreeGroup.invRev_length]
    exact back.mirror base iz
  have out := h.reflect_output hf base tg tf
  have contact : Contact f l' (Incoming.solve B n) :=
    ⟨by rw [out.word,ct.word,rev]⟩
  have ht := ss.first.1.1
  have hu := ss.last.1.2
  have edge : MatchSites N K (f.v (Incoming.solve B n)) Y' (N+1-i) (K+1-j) := by
    refine ⟨last.1.reverse,last.2.1.reverse,?_⟩
    rw [out.start last.1,final.start last.2.1,last.span (g.valid _).toOrdered l.pin_start ct.word,
      ct.word]
  have absent : ¬ReachesLeft Y'.w (invRev L) (invRev G) := by
    rw [rev]
    rintro ⟨V,h₁,h₂,h₃⟩
    have a₁ := S71d.invRev_suffix_of_prefix h₁
    have a₂ := S71d.invRev_suffix_of_prefix h₂
    rw [FreeGroup.invRev_invRev] at a₁ a₂
    rw [FreeGroup.invRev_length] at h₃
    exact miss ⟨_,a₁,a₂,by rwa [FreeGroup.invRev_length]⟩
  have eq' : Y'.w = invRev G ++ ten (invRev W) ++ invRev F := by
    simp only [rev,eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have bound := hf.cover_margin32 iz tf contact il' hl' tl' lb fixed (prefix_invRev_of_suffix right)
    (by rw [old];exact prefix_invRev_of_suffix suf) absent eq'
    (ss.mirror_one eq final l.pin_start) prior (by omega) edge (by omega)
    (by rw [show N+1-i-1=N+1-(i+1) by omega,base.period _ nxt,base.period _ last.1,equal])
    (by rw [base.start last.1,base.period _ last.1,FreeGroup.invRev_length];exact room)
  obtain ⟨_,w,p'⟩ := ss.same_phase (j:=u) (by omega) le_rfl
  rw [final.start ss.last.1,final.width ss.last.1,final.period _ ss.last.1,
    FreeGroup.invRev_length,FreeGroup.invRev_length,w,p',eq,List.length_append,
    List.length_append,ten,length_flatten_replicate] at bound
  omega


end Burnside253.Paths.Track
end

-- Burnside253/DonorLowInside
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! At n ≥ 233 an unaccounted interior peak forces a larger
neighbouring non-peak. After eliminating missing indices this way,
two equal-period marks remain. A 32-period end allowance then forces
both original marks to use more than 31 periods of the seam. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd Geometry Windows
open Square (Bar Span)
variable {m q : ℕ} {D : Roots (Fin m × Bool)} {U M V : Wd m} {I J : Span}

theorem Seam.not_pair32 (seam : Seam D U M V)
    (first : Bar D (U++M++V) q I) (last : Bar D (U++M++V) q J)
    (lt : I.start < J.start) (gt : I.stop < J.stop)
    (wide : 63*q < I.width) (wide' : 63*q < J.width)
    (low : U.length < I.start+32*q) (high : J.stop < U.length+M.length+32*q) :
    False := by
  obtain ⟨_,x,cx,px,rx⟩ := id first
  obtain ⟨_,z,cz,pz,rz⟩ := id last
  have ov := (rx.ordered_overlap rz cx cz lt gt).2.2.2 (by omega)
  obtain ⟨_,_,recognize⟩ := seam.recognize
  apply lt.ne
  exact (recognize first (by unfold Span.stop at *;omega)).1.trans
    (recognize last (by unfold Span.stop at *;omega)).1.symm

end Burnside253.Paths.WindowTurn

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
    (eq : Y.w = F++ten W++G) (ss : StrictShift Y v K F.length W.length t u 1)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss


theorem no_single_phase233 [Forward ix U.length] [Backward ix V.length] (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) [Burnside253.Paths.Hub.Stable T] (structured : 203 ≤ n ∨ SplitCenter (nextRoots T one) M)
    (mix : Mix T ∨ 211 ≤ n) (size : t+7 ≤ u) : False := by
  have full := h.one_full233 ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss core mix size
  obtain ⟨b,lt,gt,peak,loud⟩ := h.one_peak232 ix tg ct il hl tl (by omega) prep word left right pre suf ml mr eq ss full size
  have wide := hl.one_mean_width tl (by omega) eq ss peak lt gt
    (j:=t+1) (by omega) (by omega)
  have stride := hl.one_mean_stride tl (by omega) eq ss peak lt gt
    (j:=t+1) (by omega) (by omega)
  obtain ⟨_,wd,pr⟩ := ss.move t le_rfl ss.room
  rw [pr] at stride
  rw [wd,pr] at wide


  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have prior := ss.prior eq il hl loud
  have eq' : Y'.w = invRev G++ten (invRev W)++invRev F := by
    simp only [base.word,eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have back := ss.mirror_one eq base l.pin_start
  have prior' : On K (K+1-u-1) → ¬Descending.silent C' (K+1-u-1) true →
      (Y'.s (K+1-u-1)).start ≤ (invRev G).length := by
    apply back.prior eq' il' hl'
    obtain ⟨d,ld,ud,nonsilent⟩ := loud
    have bound := ss.last.1.2
    exact ⟨K+1-(d+1),by omega,by omega,(hl.reflect_loud hl' base
      (ss.range d ⟨by omega,by omega⟩).1 (ss.range _ ⟨by omega,by omega⟩).1).mpr nonsilent⟩
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  let threshold := W.length-(Y.s t).width+marginSize (Y.s t).width W.length (v t)
  let front := (Y.s t).start-F.length
  let back := F.length+10*W.length-(Y.s u).stop
  let lcut := if front < threshold then 4 else 3
  let rcut := if back < threshold then 4 else 3
  have d₁ : 3 ≤ lcut ∧ lcut ≤ 4 ∧ (lcut = 4 ↔ front < threshold) := by
    unfold lcut
    split <;> omega
  have d₂ : 3 ≤ rcut ∧ rcut ≤ 4 ∧ (rcut = 4 ↔ back < threshold) := by
    unfold rcut
    split <;> omega
  have mid := ss.two_central il (by omega) (by omega) size lcut rcut d₁.2.1 d₂.2.1 d₁.2.2.mp d₂.2.2.mp
  let j := t+lcut
  have lj : t+3 ≤ j := by unfold j;omega
  have uj : j+1+3 ≤ u := by unfold j;omega
  obtain ⟨i,first⟩ := full j (by omega) (by omega)
  obtain ⟨i',last⟩ := full (j+1) (by omega) (by omega)
  have data {i a : ℕ} := h.one_strength (i:=i) (j:=a) ct hl tl (by omega) eq ss full peak lt gt loud
  obtain ⟨w,pl,_⟩ := data first (by omega) (by omega)
  obtain ⟨w',_,pr⟩ := data last (by omega) (by omega)
  have low : U.length < (O.s i).start+32*p i := by
    by_contra! room
    obtain ⟨loc,small⟩ := h.cover_margin32 ix tg ct il hl tl (by omega) left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' eq ss prior (by omega) first lj pl room
    have four := d₁.2.2.mpr small
    unfold j at loc
    omega
  have high : (O.s i').stop < U.length+M.length+32*p i' := by
    by_contra! room
    have lim := (g.pin_start.bar _ last.1).bound
    rw [word,List.length_append,List.length_append] at lim
    have nxt := (h.one_neighbors232 ct hl tl eq ss full loud last
      (by omega) (by omega)).2.1
    obtain ⟨loc,small⟩ := h.cover_margin_right32 ix tg ct il il' hl' tl' base (by omega)
      (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩ mr'
      eq ss prior' (by omega) last uj nxt pr (by rw [word,List.length_append,List.length_append];omega)
    have four := d₂.2.2.mpr small
    unfold j at loc
    omega
  have per : p i' = p i := by
    rw [first.period (g.valid _).toOrdered l.pin_start ct.word,
      last.period (g.valid _).toOrdered l.pin_start ct.word,
      (ss.move j (by omega) (by omega)).2.2]
  have bar := g.pin_start.bar _ first.1
  have bar' := g.pin_start.bar _ last.1
  rw [word] at bar bar'
  rw [per] at bar' high w'
  obtain ⟨f₁,f₂⟩ := ix.strict first.1 last.1 ((ct.order _ _ _ _ first last).mpr (by omega))
  rcases structured with big|split
  · exact prep.seam.not_pair32 bar bar' f₁ f₂ (w.2 big) (w'.2 big) low high
  exact split.not_pair32 bar bar' f₁ f₂ (by have := w.1;omega) (by have := w'.1;omega) low high

omit ss in
theorem no_inside233 [Forward ix U.length] [Backward ix V.length] [Burnside253.Paths.Hub.Stable T] (structured : 203 ≤ n ∨ SplitCenter (nextRoots T one) M)
    (mix : Mix T ∨ 211 ≤ n) (ha : NewFree T W) (atlas : Orbit.Atlas il F.length W.length)
    {q : ℕ} {I : Square.Span} (ri : Square.Rich (nextRoots T one) Y.w q I) (hit : Orbit.inner F.length W.length I) : False := by
  have old := (l.valid zero).can
  rw [l.start] at old
  obtain ⟨t,u,r,shift,core⟩ := atlas.shift ri hit
  have size := shift.eight il ha old eq
  have er := h.single_phase232 ix tg ct il hl tl (by omega) prep word left right pre suf ml mr eq shift core mix ha
  subst r
  exact h.no_single_phase233 ix tg ct il hl tl lb prep word left right pre suf ml mr eq shift core structured mix (by omega)

end Records
end Burnside253.Paths.Track

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Decided (fixedWords)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D L E R U M V F G X Z W : Wd m}

theorem Prepared.no_strict233 [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n)
    (prep : Prepared T one L E R U M V D)
    (lb : 191 ≤ n) (left : X ∈ fixedWords T) (right : Z ∈ fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (eq : D = F++ten W++G) (ha : NewFree T W)
    (structured : 203 ≤ n ∨ SplitCenter (nextRoots T one) M) :
    NoStrict T one D F W := by
  have fl := (show Computed T D D from prep.fixed).input (by omega)
  obtain ⟨K,v,Y,C,l,il,ey,hl,tl,atlas⟩ := Orbit.chart (by omega) fl ha eq
  rw [←ey] at prep ml mr eq ⊢
  obtain ⟨N,p,O,A,g,ix,word,h,tg,fw,bw,out⟩ := flex_ends one prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  have ct : Contact g l (Incoming.solve A n) := ⟨out⟩
  intro q mark lo hi
  have stop : (Square.span q).stop = q.stop := Nat.add_sub_of_le (Marks.mem_iff.mp mark).run.order
  exact h.no_inside233 ix tg ct il hl tl lb prep word left right pre suf ml mr eq structured mix
    ha atlas (ordered_rich mark) ⟨lo,by rwa [stop]⟩

#print axioms Prepared.no_strict233
end Burnside253.Paths.Hub
end

-- Burnside253/DonorLowStreams
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Passage from the strict-mark bound at 233 to the stream bound
of 32 periods, without any hypothesis on the phase of the missed word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N j c w s a d B z : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U M V W X Z : Wd m}

namespace Records
variable (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j) (lb : 191 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : U <+: X) (suf : V <:+ Z) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V) (stream : Stream53 T one W)
    (eq : (g.v (Incoming.solve A n)).w = F++ten W++G)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (mr : ¬ ReachesRight (g.v (Incoming.solve A n)).w V G)
include h ix tg lb left right pre suf word seam stream eq ml mr

theorem cut_limits_233 [Burnside253.Paths.Hub.Stable T] :
    CutLimits T one O (g.v (Incoming.solve A n)) (active N (Incoming.solve A n))
      U M F.length W.length := by
  have l : U <+: O.w := ⟨M++V,by rw [word,List.append_assoc]⟩
  have r : V <:+ O.w := ⟨_,word.symm⟩
  constructor
  · intro j a d B i cut hi after near
    obtain ⟨e,f,s,tr,cp⟩ := cut.keep (by decide)
    have early := h.kept_left ix tg left pre l stream eq ml cut (by decide) tr cp
    have late := cp.right i hi after
    exact cut.six_left tr cp word seam (by omega) (by omega)
  · intro j a d B i cut hi before near
    obtain ⟨e,f,s,tr,cp⟩ := cut.keep (by decide)
    have late := h.kept_right ix tg (by omega) right suf r stream eq mr cut (by decide) tr cp
    have early := cp.left i hi before
    exact cut.six_right tr cp word seam (by omega) (by omega)
  · intro j a d B i cut hi after near
    obtain ⟨e,f,s,tr,cp⟩ := cut.keep (by decide)
    have early := h.kept_left ix tg left pre l stream eq ml cut (by decide) tr cp
    have late := cp.right i hi after
    omega
  · intro j a d B i cut hi before near
    obtain ⟨e,f,s,tr,cp⟩ := cut.keep (by decide)
    have late := h.kept_right ix tg (by omega) right suf r stream eq mr cut (by decide) tr cp
    have early := cp.left i hi before
    rw [word,List.length_append,List.length_append] at late
    omega

/-- If there is no active site between the first and eighth translations,
the two arm estimates alone give the contradiction. No active source
needs to be known to meet the seam. -/
theorem no_eight_233 [Burnside253.Paths.Hub.Stable T]
    (split : SplitCenter (nextRoots T one) M)
    (cut : AtCut T one (g.v (Incoming.solve A n)) (active N (Incoming.solve A n))
      F.length W.length j a d B 7) : False := by
  have l : U <+: O.w := ⟨M++V,by rw [word,List.append_assoc]⟩
  have r : V <:+ O.w := ⟨_,word.symm⟩
  obtain ⟨e,f,s,tr,cp⟩ := cut.keep (by decide)
  have early := h.kept_left ix tg left pre l stream eq ml cut (by decide) tr cp
  have late := h.kept_right ix tg (by omega) right suf r stream eq mr cut (by decide) tr cp
  exact cut.eight tr cp word seam split (by omega) (by omega)

end Records
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U V W X Z M : Wd m}

theorem Records.stream32_233 [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j) (lb : 191 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : U <+: X) (suf : V <:+ Z) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V) (stream : Stream53 T one W)
    (eq : (g.v (Incoming.solve A n)).w = F++ten W++G)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (mr : ¬ ReachesRight (g.v (Incoming.solve A n)).w V G) (hw : NewFree T W)
    (split : SplitCenter (nextRoots T one) M)
    (none : innerTurns N (g.v (Incoming.solve A n)) (Incoming.solve A n) F.length W.length = ∅) :
    Stream32 T one W := by
  intro b root P pw pb long mark
  have val := g.valid (Incoming.solve A n)
  obtain ⟨a,B,le,run,clean⟩ := EightRuns.of_stream hw val.can eq root pw pb (by omega) mark
  obtain ⟨j,cut⟩ := run.empty_cut val.toOrdered (by have := root.prim.length_pos; omega) clean none
  exact h.no_eight_233 ix tg lb left right pre suf word seam stream eq ml mr split cut

end Burnside253.Paths.Track


namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open Track
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U V W X Z M : Wd m}

namespace Track.Records
variable (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j) (lb : 191 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : U <+: X) (suf : V <:+ Z) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V) (stream : Stream53 T one W)
    (eq : (g.v (Incoming.solve A n)).w = F++ten W++G)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (mr : ¬ ReachesRight (g.v (Incoming.solve A n)).w V G)
variable (absent : NoStrict T one (g.v (Incoming.solve A n)).w F W)
include h ix tg lb left right pre suf word seam stream eq ml mr absent

theorem inner_empty_233 [Splice6 T] [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n) (hw : Primitive W)
    (window : CheapInput T one X Z O.w := by exact .inl (by omega)) :
    innerTurns N (g.v (Incoming.solve A n)) (Incoming.solve A n) F.length W.length = ∅ := by
  have small := stream.inner eq
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix pre.isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix suf.isInfix
  rw [←nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have limit := h.cut_limits_233 ix tg lb left right pre suf word seam stream eq ml mr
  have count := h.short_count203 ix tg lb left right pre suf word seam window
  have allMissing : innerTurns N (g.v (Incoming.solve A n)) (Incoming.solve A n) F.length W.length ⊆ g.unmarkedActive (Incoming.solve A n) := by
    intro i hit
    obtain ⟨⟨on,lo,up⟩,bit⟩ := mem_innerTurns.mp hit
    refine Cube.mem_unmarkedActive.mpr ⟨⟨on,bit⟩,?_⟩
    intro marked
    obtain ⟨q,mq,_,same⟩ := marked.hit
    rw [same] at lo up
    change (Square.span q).stop < _ at up
    have e : (Square.span q).stop = q.stop := Nat.add_sub_of_le (Marks.mem_iff.mp mq).run.order
    rw [e] at up
    exact absent q mq lo up
  
  refine g.inner_empty hw eq ?_ small ?_ ix (by omega) (h.pin_contact ix tg mix (by omega) left right pre suf word) fitL fitR word seam limit
  · exact le_trans (Finset.card_le_card allMissing) count
  intro i hit mark
  exact (Cube.mem_unmarkedActive.mp (allMissing hit)).2 (rich_iff_mark.mpr mark)
  
theorem stream32_auto_233 [Splice6 T] [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n) (hw : NewFree T W)
    (split : SplitCenter (nextRoots T one) M)
    (window : CheapInput T one X Z O.w := by exact .inl (by omega)) : Stream32 T one W :=
  h.stream32_233 ix tg lb left right pre suf word seam stream eq ml mr hw split
    (h.inner_empty_233 ix tg lb left right pre suf word seam stream eq ml mr absent mix hw.1 window)

end Track.Records
end Burnside253.Paths


namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Decided (fixedWords)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

section
variable {one : 1 ≤ n} {D L E R U M V F G X Z W : Wd m}

theorem Prepared.stream32_233 [Splice6 T] [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n)
    (prep : Prepared T one L E R U M V D)
    (lb : 191 ≤ n) (left : X ∈ fixedWords T) (right : Z ∈ fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (eq : D = F++ten W++G) (hw : NewFree T W)
    (window : CheapInput T one X Z (U++M++V) := by exact .inl (by omega))
    (structured : SplitCenter (nextRoots T one) M) :
    Stream32 T one W := by
  have absent := prep.no_strict233 mix lb left right pre suf ml mr eq hw (.inr structured)
  have stream : Stream53 T one W := absent.stream prep.fixed hw eq
  have ml' : ¬ ReachesLeft D U F := fun ⟨P,h,q,e⟩ => ml ⟨P,h,q.trans prep.left,e⟩
  have mr' : ¬ ReachesRight D V G := fun ⟨P,h,q,e⟩ => mr ⟨P,h,q.trans prep.right,e⟩
  have comp := prep.output
  generalize word : U++M++V = B at comp
  generalize out : D = J at comp
  obtain @⟨N,p,O,_,A,g,ix,h,tg⟩ := comp
  rw [out] at eq ml' mr' absent
  intro a root
  exact h.stream32_auto_233 ix tg lb left right (prep.left.trans pre) (prep.right.trans suf)
    word.symm prep.seam stream eq ml' mr' absent mix hw structured (by rwa [word.symm]) root

end

end Burnside253.Paths.Hub
end

-- Burnside253/ClearMark
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! A maximal cyclic reading in the absence of a rigid rotation. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {W a P Q Z : Wd m}

def Soft (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (W : Wd m) : Prop :=
  ∀ i, i < W.length → ¬Rigid (nextRoots T one) (W.rotate i)

def Stream12 (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (W : Wd m) : Prop :=
  ∀ {a : Wd m}, a ∈ (nextRoots T one).set → ∀ {P : Wd m},
    FracPower W P → FracPower a P → P.length < 12*a.length ∧
      (11*a.length ≤ P.length → 10*a.length < W.length ∧ W.length < 11*a.length)

theorem Stream12.short (st : Stream12 T one W) :
    ∀ {a : Wd m}, a ∈ (nextRoots T one).set → ∀ {P : Wd m},
      FracPower W P → FracPower a P → P.length < 12*a.length :=
  by intro b ha P pw pa; exact (st ha pw pa).1

theorem Soft.stream12 (none : Soft T one W) (hw : NewFree T W)
    (old : Z ∈ T.Can k) (sub : ten W <:+: Z) : Stream12 T one W := by
  intro a root P pw pa
  have lt := (hw.stream_bounds one old sub root pw pa).1
  by_cases long : 11*a.length ≤ W.length
  swap
  · omega
  have part := (List.take_prefix (11*a.length) P).isInfix
  have len : (P.take (11*a.length)).length = min (11*a.length) P.length := List.length_take
  have := (nextRoots T one).short_of_no_rigid hw.1 none root
    (Sec72.fracPower_infix pw part) (Sec72.fracPower_infix pa part) (by omega)
  omega

structure CyclicMark (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (W a P Q : Wd m) (i : ℕ) : Prop where
  root : a ∈ (nextRoots T one).set
  phase : i < W.length
  word : W.rotate i = P++Q
  power : FracPower a P
  start : 10*a.length ≤ P.length
  stop : P.length < 11*a.length
  right : ∀ x R, Q = x::R → ¬FracPower a (P++[x])
  left : ∀ R x, Q = R++[x] → ¬FracPower a (x::P)

private def hit (W a : Wd m) (d : ℕ) : Prop :=
  ∃ i P Q, W.rotate i = P++Q ∧ FracPower a P ∧ P.length = d

theorem Soft.mark (none : Soft T one W) (hw : NewFree T W)
    (old : Z ∈ T.Can k) (sub : ten W <:+: Z) :
    ∃ a P Q i, CyclicMark T one W a P Q i := by
  classical
  obtain ⟨a,ha,⟨z,L,R,e⟩,fit⟩ := hw.hidden_root one old sub
  have root : a ∈ (nextRoots T one).set := ha
  let d := Nat.findGreatest (hit W a) W.length
  have lo : 10*a.length ≤ d := by
    by_contra! bad
    apply Nat.findGreatest_is_greatest bad fit
    refine ⟨z+L.length,ten a,R++L,?_,⟨10,List.infix_refl _⟩,length_flatten_replicate ..⟩
    rw [←List.rotate_rotate,←e,List.append_assoc,List.rotate_append_length_eq,List.append_assoc]
  have nz := ha.prim.length_pos
  obtain ⟨j,P,Q,h,pw,hp⟩ := show hit W a d from Nat.findGreatest_of_ne_zero rfl (by omega)
  have len := congrArg List.length h
  rw [List.length_rotate,List.length_append] at len
  have taut : FracPower W P := S44b.frac_of_rotate j
    ⟨1,by rw [S41.pow_one,h];exact (List.prefix_append _ _).isInfix⟩
  have small := (nextRoots T one).short_of_no_rigid hw.1 none root taut pw (by omega)
  refine ⟨a,P,Q,j%W.length,root,Nat.mod_lt _ hw.1.length_pos,
    by rw [List.rotate_mod,h],pw,by omega,small,?_,?_⟩
  · intro x R eq fr
    rw [eq,List.length_cons] at len
    apply Nat.findGreatest_is_greatest (Nat.lt_succ_self d) (by omega : d+1 ≤ W.length)
    exact ⟨j,P++[x],R,by rw [h,eq,List.append_assoc];rfl,fr,by simp [hp]⟩
  · intro R x eq fr
    rw [eq,List.length_append,List.length_singleton] at len
    apply Nat.findGreatest_is_greatest (Nat.lt_succ_self d) (by omega : d+1 ≤ W.length)
    refine ⟨j+(P++R).length,x::P,R,?_,fr,by simp [hp]⟩
    rw [←List.rotate_rotate,h,eq,←List.append_assoc,List.rotate_append_length_eq]
    rfl

end Burnside253.Paths.Hub
end
