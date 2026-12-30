module
public import CyclicBase
public import Stage06
public import Stage08
public import Stage10
public import Stage11

@[expose] public section

-- Burnside253/Anchors
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Admissible sublists of the complete 45-period list. Each omission
has an overlapping marker on at least one side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Label span Span)
variable {m n N i j : ℕ} {F : Roots (Fin m × Bool)} {W : Wd m}
    {p : ℕ → ℕ} {O : Config m}

namespace Anchors
variable (F : Roots (Fin m × Bool)) (W : Wd m) (u : Label m)
def HighLeft : Prop :=
  ∃ v ∈ Marks.all F.family W, v.start < u.start ∧ 2*u.line.p ≤ (span v).contact (span u)
def HighRight : Prop :=
  ∃ v ∈ Marks.all F.family W, u.start < v.start ∧ 2*u.line.p ≤ (span u).contact (span v)
def Full : Prop := Marked F W u.line.p (span u) 50
def Admissible : Prop := Full F W u ∨ ¬HighLeft F W u ∨ ¬HighRight F W u
def Required : Prop := Full F W u ∨ (¬HighLeft F W u ∧ ¬HighRight F W u)
def Left : Prop := Full F W u ∨ ¬HighLeft F W u
def Right : Prop := Full F W u ∨ ¬HighRight F W u

structure Policy (choose : Label m → Prop) : Prop where
  sound : ∀ u, choose u → Admissible F W u
  complete : ∀ u, Required F W u → choose u

theorem left : Policy F W (Left F W) := by
  constructor
  · rintro v (a|b)
    · exact .inl a
    · exact .inr (.inl b)
  · rintro v (a|b)
    · exact .inl a
    · exact .inr b.1

theorem right : Policy F W (Right F W) := by
  constructor
  · rintro v (a|b)
    · exact .inl a
    · exact .inr (.inr b)
  · rintro v (a|b)
    · exact .inl a
    · exact .inr b.2

theorem required : Policy F W (Required F W) :=
  ⟨fun v h => (left F W).sound v ((left F W).complete v h),fun _ h => h⟩

end Anchors

structure Index (F : Roots (Fin m × Bool)) (N : ℕ) (p : ℕ → ℕ) (O : Config m) : Prop where
  picked : ∀ i, On N i → ∃ u ∈ Marks.all F.family O.w, O.s i = span u ∧ p i = u.line.p ∧
    Anchors.Admissible F O.w u
  covers : ∀ u ∈ Marks.all F.family O.w, Anchors.Required F O.w u →
    ∃ i, On N i ∧ O.s i = span u ∧ p i = u.line.p
  lt : ∀ i j, On N i → On N j → i < j → (O.s i).start < (O.s j).start

namespace Index
variable (ix : Index F N p O)

structure Chosen (_ix : Index F N p O) (choose : Label m → Prop) : Prop where
  picked : ∀ i, On N i → ∃ u ∈ Marks.all F.family O.w, O.s i = span u ∧ p i = u.line.p ∧ choose u
  covers : ∀ u ∈ Marks.all F.family O.w, choose u →
    ∃ i, On N i ∧ O.s i = span u ∧ p i = u.line.p

include ix

theorem label (hi : On N i) : ∃ u ∈ Marks.all F.family O.w,
    O.s i = span u ∧ p i = u.line.p := by
  obtain ⟨u,hit,s,t,_⟩ := ix.picked i hi
  exact ⟨u,hit,s,t⟩

theorem locate {u : Label m} (hit : u ∈ Marks.all F.family O.w)
    (need : Anchors.Required F O.w u) :
    ∃ i, On N i ∧ (O.s i).start = u.start ∧ (O.s i).stop = u.stop ∧ p i = u.line.p := by
  obtain ⟨j,hj,s,t⟩ := ix.covers u hit need
  refine ⟨j,hj,by rw [s];rfl,?_,t⟩
  rw [s]
  exact Nat.add_sub_of_le (Marks.mem_iff.mp hit).run.order

theorem rich45 (hi : On N i) : Square.Rich F O.w (p i) (O.s i) := by
  obtain ⟨u,hit,s,t⟩ := ix.label hi
  rw [t,s]
  exact ordered_rich hit

theorem bar (hi : On N i) : Square.Bar F O.w (p i) (O.s i) := by
  obtain ⟨u,hit,s,t⟩ := ix.label hi
  rw [t,s]
  exact Square.marked_bar hit

theorem strict (hi : On N i) (hj : On N j) (lt : i < j) :
    (O.s i).start < (O.s j).start ∧ (O.s i).stop < (O.s j).stop := by
  have s := ix.lt _ _ hi hj lt
  exact ⟨s,(ix.bar hi).order (ix.bar hj) s⟩

theorem width_lower (hi : On N i) : 45*p i ≤ (O.s i).width :=
  (ix.rich45 hi).width

theorem safe : SafeSeed F N p O := by
  intro j hj
  obtain ⟨u,hu,e,g,keep⟩ := ix.picked _ hj
  rcases keep with full|l|r
  · left
    rw [e,g]
    exact full
  · right;left
    refine ⟨by simp,?_⟩
    by_cases h : On N (j-1)
    swap
    · simp [touch,h]
    rw [touch_left hj h]
    obtain ⟨v,hv,t,_⟩ := ix.label h
    have earlier := ix.lt _ _ h hj (by have := hj.1;omega)
    rw [e,t] at earlier
    rw [e,t,g]
    by_contra! bad
    exact l ⟨v,hv,earlier,bad.le⟩
  · right;right
    refine ⟨by simp,?_⟩
    by_cases h : On N (j+1)
    swap
    · simp [touch,h]
    rw [touch_right hj h]
    obtain ⟨v,hv,t,_⟩ := ix.label h
    have earlier := ix.lt _ _ hj h (by omega)
    rw [e,t] at earlier
    rw [e,t,g]
    by_contra! bad
    exact r ⟨v,hv,earlier,bad.le⟩

omit ix
theorem make {choose : Label m → Prop} (policy : Anchors.Policy F W choose) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m) (_ : O.w = W) (ix : Index F N p O),
      Chosen ix choose ∧ Ordered F N p O := by
  classical
  let L := (Marks.all F.family W).filter (fun u => decide (choose u))
  let N := L.length
  have ok (i : ℕ) (hi : On N i) : i-1 < L.length := by unfold On N at hi;omega
  let p := fun i => if h : On N i then (L[i-1]'(ok i h)).line.p else 0
  let O : Config m := ⟨W,fun i => if h : On N i then span (L[i-1]'(ok i h)) else ⟨0,0⟩⟩
  have spec (i : ℕ) (hi : On N i) :
      O.s i = span (L[i-1]'(ok i hi)) ∧ p i = (L[i-1]'(ok i hi)).line.p := by
    simp [O,p,hi]
  have hit (i : ℕ) (hi : On N i) :
      (L[i-1]'(ok i hi)) ∈ Marks.all F.family W ∧ choose (L[i-1]'(ok i hi)) := by
    have h : (L[i-1]'(ok i hi)) ∈ L := List.getElem_mem _
    simpa only [L,List.mem_filter,decide_eq_true_eq] using h
  have get (i : ℕ) (hi : On N i) :
      ∃ u ∈ Marks.all F.family O.w, O.s i = span u ∧ p i = u.line.p ∧ choose u :=
    ⟨_,(hit i hi).1,(spec i hi).1,(spec i hi).2,(hit i hi).2⟩
  have all (u : Label m) (hu : u ∈ Marks.all F.family O.w) (h : choose u) :
      ∃ i, On N i ∧ O.s i = span u ∧ p i = u.line.p := by
    have mem : u ∈ L := List.mem_filter.mpr ⟨hu,decide_eq_true h⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    have on : On N (j+1) := ⟨by omega,hj⟩
    exact ⟨_,on,spec _ on⟩
  have strict (i j : ℕ) (hi : On N i) (hj : On N j) (lt : i < j) :
      (O.s i).start < (O.s j).start := by
    rw [(spec i hi).1,(spec j hj).1]
    have ord : L.Pairwise (fun u v => u.start < v.start ∧ u.stop < v.stop) :=
      (Marks.ordered F.family W).filter _
    exact (ord.rel_getElem_of_lt (ok i hi) (ok j hj) (by have := hi.1;omega)).1
  have idx : Index F N p O := by
    refine ⟨?_,fun u hu h => all u hu (policy.complete _ h),strict⟩
    intro i hi
    obtain ⟨u,hu,e,v,c⟩ := get i hi
    exact ⟨u,hu,e,v,policy.sound _ c⟩
  refine ⟨N,p,O,rfl,idx,⟨get,all⟩,fun _ hi => idx.bar hi,strict,?_⟩
  intro i off
  simp [O,off]

end Index
end Burnside253.Paths.Track
end

-- Burnside253/CreditLabel
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
variable {m n k N u v i : ℕ} {F : Roots (Fin m × Bool)}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {hn : 1 ≤ n}
    {X : Wd m} {I J : Span} {p : ℕ → ℕ} {O : Config m}

/-- Marks present for every admissible choice of the list. -/
def Essential (F : Roots (Fin m × Bool)) (X : Wd m) (u : ℕ) (I : Span) : Prop :=
  Marked F X u I 50 ∨ ∀ v J, Bar F X v J → Square.Rich F X v J →
    (J.start < I.start → J.contact I < 2*u) ∧
    (I.start < J.start → I.contact J < 2*u)

theorem PriorGuard.essential (h : PriorGuard F X u I i) (pos : 0 < u)
    (nxt : ∀ v J, Bar F X v J → Square.Rich F X v J → I.start < J.start → J.start < i → False) :
    Essential F X u I := by
  rcases h with full|⟨hi,before⟩
  · exact .inl full
  right
  intro v J bar rich45
  constructor
  · intro lt
    have := before _ _ bar rich45 lt
    unfold Span.contact
    omega
  · intro lt
    have := le_of_not_gt (nxt _ _ bar rich45 lt)
    unfold Span.contact
    omega

theorem Essential.predecessor (h : Essential F X u I) (bar : Bar F X v J)
    (rich45 : Square.Rich F X v J) (lt : I.start < J.start) :
    PriorGuard F X u I J.start := by
  rcases h with full|low
  · exact .inl full
  right
  constructor
  · have := (low _ _ bar rich45).2 lt
    unfold Span.contact at this
    omega
  · intro w K b r before
    have := (low _ _ b r).1 before
    unfold Span.contact at this
    omega

theorem Index.essential {u} {I} (ix : Index F N p O)
    (rich45 : Square.Rich F O.w u I) (must : Essential F O.w u I) :
    ∃ j, On N j ∧ O.s j = I ∧ p j = u := by
  obtain ⟨a,ha,rfl,rfl⟩ := rich45.hit
  apply ix.covers a ha
  rcases must with full|low
  · exact .inl full
  right
  constructor
  · rintro ⟨v,hv,left,over⟩
    exact over.not_gt ((low _ _ (Square.marked_bar hv) (ordered_rich hv)).1 left)
  · rintro ⟨v,hv,right,over⟩
    exact over.not_gt ((low _ _ (Square.marked_bar hv) (ordered_rich hv)).2 right)

theorem Essential.mirror (h : Essential (nextRoots T hn) X u I)
    (bar : Bar (nextRoots T hn) X u I) :
    Essential (nextRoots T hn) (invRev X) u (I.reflect X.length) := by
  rcases h with full|low
  · exact .inl (full.mirror (by decide) (bar.mirror (D:=withRoots T) rfl))
  right
  intro v J b rich45
  have back := b.mirror (D:=withRoots T) rfl
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at back
  have mark : Marked (nextRoots T hn) (invRev X) v J 45 := by
    obtain ⟨x,c,rfl,r,m⟩ := rich45
    exact ⟨x,c,rfl,r,m⟩
  have backMark := mark.mirror (by decide) (b.mirror (D:=withRoots T) rfl)
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at backMark
  have backRich : Square.Rich (nextRoots T hn) X v (J.reflect X.length) := by
    obtain ⟨x,c,rfl,r,m⟩ := backMark
    exact ⟨x,c,rfl,r,m⟩
  have rev : (J.reflect X.length).reflect X.length = J := by
    have := b.bound
    rw [FreeGroup.invRev_length] at this
    exact Span.refl_twice this
  have bounds := low _ _ back backRich
  constructor
  · intro lt
    rw [← rev] at lt ⊢
    rw [Span.reflect_contact bar.bound back.bound]
    exact bounds.2 ((Marked.reflect_lt bar back).mp lt)
  · intro lt
    rw [← rev] at lt ⊢
    rw [Span.reflect_contact back.bound bar.bound]
    exact bounds.1 ((Marked.reflect_lt back bar).mp lt)

end Burnside253.Paths.Track
end

-- Burnside253/Locate51
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Square (Span Bar Label)
variable {m N : ℕ} {O : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}

theorem Index.locate51 (ix : Index F N p O) {u : Label m}
    (hit : u ∈ Marks.all F.family O.w) (big : u.start+51*u.line.p ≤ u.stop) :
    ∃ i, On N i ∧ (O.s i).start = u.start ∧ (O.s i).stop = u.stop ∧ p i = u.line.p := by
  apply ix.locate hit
  left
  apply Marked.of_long (Square.marked_bar hit)
  simp only [Square.span,Marks.Mark.width]
  omega

end Burnside253.Paths.Track
end

-- Burnside253/Transfer49
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A common block carries all clean lengths unchanged, including the
clean phase and both blocking letters. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m j a b d u r : ℕ} {F : Roots (Fin m × Bool)}
    {X Y : Wd m} {I J K : Span}

structure LetterBlock (X Y : Wd m) (a b d : ℕ) : Prop where
  left : a+d ≤ X.length
  right : b+d ≤ Y.length
  eq : ∀ i t, a ≤ i → i < a+d → i+b = t+a → X[i]? = Y[t]?

namespace LetterBlock
variable (h : LetterBlock X Y a b d)
include h

theorem symm : LetterBlock Y X b a d :=
  ⟨h.right,h.left,fun i t l r eq => (h.eq t i (by omega) (by omega) eq.symm).symm⟩

theorem marked (old : Marked F X u I j) (l : a < I.start) (r : I.stop < a+d)
    (s : I.start+b = J.start+a) (w : I.width = J.width) : Marked F Y u J j := by
  obtain ⟨x,c,rfl,run,t,lo,hi,clean⟩ := old
  obtain ⟨y,cy,py,align⟩ := F.translate c (I.start-1) (J.start-1)
  have len := h.right
  unfold Span.stop at r hi
  have e (k : ℕ) (hk : k ≤ I.width+1) :
      Y[J.start-1+k]? = X[I.start-1+k]? :=
    (h.eq _ _ (by omega) (by omega) (by omega)).symm
  have newrun : Run Y y J.start J.stop := by
    refine ⟨⟨by unfold Span.stop;omega,by unfold Span.stop;omega,?_⟩,?_,?_⟩
    · intro i li ui
      let k := i-(J.start-1)
      have ed : J.start-1+k = i := by unfold k;omega
      have copy := e k (by unfold Span.stop at ui;omega)
      rw [ed] at copy
      rw [copy,run.at_pos _ (by omega) (by unfold Span.stop at ui ⊢;omega),← ed,align]
    · intro i li
      have copy := e 0 (by omega)
      have f := align 0
      simp only [Nat.add_zero] at copy f
      rw [show i=J.start-1 by omega,copy,f]
      exact run.left _ (by omega)
    · have copy := e (I.width+1) le_rfl
      have f := align (I.width+1)
      rw [show J.start-1+(I.width+1)=J.stop by unfold Span.stop;omega,
          show I.start-1+(I.width+1)=I.stop by unfold Span.stop;omega] at copy f
      rw [copy,f]
      exact run.right
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le lo
  refine ⟨y,cy,py,newrun,J.start+z,by omega,by unfold Span.stop;omega,?_⟩
  apply (Line.clean_transfer py _).mpr clean
  intro t
  have f := align (z+t+1)
  rw [show J.start-1+(z+t+1)=J.start+z+t by omega,
      show I.start-1+(z+t+1)=I.start+z+t by omega] at f
  exact f

theorem rich45 (old : Square.Rich F X u I) (l : a < I.start) (r : I.stop < a+d)
    (s : I.start+b = J.start+a) (w : I.width = J.width) : Square.Rich F Y u J := by
  have hit : Marked F X u I 45 := by
    obtain ⟨x,c,rfl,rd,z⟩ := old
    exact ⟨x,c,rfl,rd,z⟩
  obtain ⟨x,c,rfl,rd,z⟩ := h.marked hit l r s w
  exact ⟨x,c,rfl,rd,z⟩

omit h in
theorem bar (old : Square.Rich F X u I) : Bar F X u I := by
  have wide := old.width
  obtain ⟨x,c,e,rd,_⟩ := old
  exact Bar.of_long (by omega) c e rd
end LetterBlock
end Burnside253.Paths.Track
end

-- Burnside253/BlockLow
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A common block carries all clean lengths unchanged, including the
clean phase and both blocking letters. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m j a b d u r : ℕ} {F : Roots (Fin m × Bool)}
    {X Y : Wd m} {I J K : Span}

namespace LetterBlock
variable (h : LetterBlock X Y a b d)
include h

theorem low_left
    (l : a < I.start) (r : I.stop < a+d)
    (s : I.start+b = J.start+a) (w : I.width = J.width)
    (old : Square.Rich F X u I)
    (low : ∀ v S, Bar F X v S → Square.Rich F X v S →
      S.start < I.start → S.contact I < 2*u)
    (pad : ∃ v S, Square.Rich F Y v S ∧ b < S.start ∧ S.start < J.start)
    (v : ℕ) (S : Span) (g : Bar F Y v S) (large : Square.Rich F Y v S)
    (lt : S.start < J.start) : S.contact J < 2*u := by
  have target := bar (h.rich45 old l r s w)
  have inside {z : ℕ} {L : Span} (rich45 : Square.Rich F Y z L)
      (first : b < L.start) (last : L.start < J.start) : L.contact J < 2*u := by
    let D : Span := ⟨L.start+a-b,L.width⟩
    have right := (bar rich45).order target last
    have tr := h.symm.rich45 (J:=D) rich45 first
      (by unfold Span.stop at r right ⊢;omega) (by unfold D;dsimp;omega) rfl
    have bound := low z D (bar tr) tr (by unfold D;dsimp;omega)
    unfold Span.contact Span.stop at bound ⊢
    simp only [D] at bound
    omega
  by_cases first : b < S.start
  · exact inside large first lt
  obtain ⟨z,L,rich45,first',last⟩ := pad
  have bound := inside rich45 first' last
  have := g.order (bar rich45) (by omega)
  unfold Span.contact at *
  omega

theorem low_right
    (l : a < I.start) (r : I.stop < a+d)
    (s : I.start+b = J.start+a) (w : I.width = J.width)
    (old : Square.Rich F X u I)
    (low : ∀ v S, Bar F X v S → Square.Rich F X v S →
      I.start < S.start → I.contact S < 2*u)
    (pad : ∃ v S, Square.Rich F Y v S ∧ J.start < S.start ∧ S.stop < b+d)
    (v : ℕ) (S : Span) (g : Bar F Y v S) (large : Square.Rich F Y v S)
    (lt : J.start < S.start) : J.contact S < 2*u := by
  have inside {z : ℕ} {L : Span} (rich45 : Square.Rich F Y z L)
      (first : J.start < L.start) (last : L.stop < b+d) : J.contact L < 2*u := by
    let D : Span := ⟨L.start+a-b,L.width⟩
    have tr := h.symm.rich45 (J:=D) rich45 (by omega) last (by unfold D;dsimp;omega) rfl
    have bound := low z D (bar tr) tr (by unfold D;dsimp;omega)
    unfold Span.contact Span.stop at bound ⊢
    simp only [D] at bound
    omega
  by_cases last : S.stop < b+d
  · exact inside large lt last
  obtain ⟨z,L,rich45,first,last'⟩ := pad
  have bound := inside rich45 first last'
  have : L.start ≤ S.start := by
    by_contra! bad
    have := g.order (bar rich45) bad
    omega
  unfold Span.contact at *
  omega
end LetterBlock
end Burnside253.Paths.Track
end

-- Burnside253/Register49
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! When a shared interval has a marked occurrence at each end,
the decision to retain an interior mark is independent of the context. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m N M i t a b d u : ℕ} {F : Roots (Fin m × Bool)}
    {X Y : Config m} {p q : ℕ → ℕ} {I J : Span}

namespace Index
def Core (_ix : Index F N p X) : Prop :=
  ∀ i, On N i → Essential F X.w (p i) (X.s i)

theorem Chosen.core {ix : Index F N p X}
    (canon : ix.Chosen (Anchors.Required F X.w)) : ix.Core := by
  intro i hi
  obtain ⟨v,hv,eq,per,full|⟨l,r⟩⟩ := canon.picked i hi
  · rw [eq,per]
    exact .inl full
  rw [eq,per]
  right
  intro q J bar rich45
  obtain ⟨z,mem,rfl,rfl⟩ := rich45.hit
  exact ⟨fun lt => lt_of_not_ge (fun ge => l ⟨z,mem,lt,ge⟩),
    fun lt => lt_of_not_ge (fun ge => r ⟨z,mem,lt,ge⟩)⟩

variable (ix : Index F N p X) (iy : Index F M q Y)
include ix iy

theorem bounded_transfer (canon : ix.Core)
    (bl : LetterBlock X.w Y.w a b d) (hi : On N i)
    (l : a < (X.s i).start) (r : (X.s i).stop < a+d)
    (s : (X.s i).start+b = J.start+a) (w : (X.s i).width = J.width)
    (guard : 51*p i ≤ (X.s i).width ∨
      (∃ v S, Square.Rich F Y.w v S ∧ b < S.start ∧ S.start < J.start) ∧
      (∃ v S, Square.Rich F Y.w v S ∧ J.start < S.start ∧ S.stop < b+d)) :
    ∃ j, On M j ∧ Y.s j = J ∧ q j = p i := by
  have old := ix.rich45 hi
  apply iy.essential (bl.rich45 old l r s w)
  rcases guard with wide|⟨left,right⟩
  · exact .inl (bl.marked (Marked.of_long (ix.bar hi) wide) l r s w)
  rcases canon _ hi with full|low
  · exact .inl (bl.marked full l r s w)
  right
  intro v S bar hit
  exact ⟨bl.low_left l r s w old (fun _ _ g h => (low _ _ g h).1) left _ _ bar hit,
         bl.low_right l r s w old (fun _ _ g h => (low _ _ g h).2) right _ _ bar hit⟩

end Index
#print axioms Index.bounded_transfer
end Burnside253.Paths.Track
end

-- Burnside253/TrackInitial
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Initial states indexed by the actual ordered list of marks.
The one-based geometric labels and the one-based chain positions
share the same zero-based entry of Marks.all. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Square (Label span)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {p : ℕ → ℕ} {O : Config m} {W : Wd m}

theorem Index.coverage (ix : Index F N p O) : Coverage F N ∅ O := by
  apply Coverage.initial
  intro u hu len
  have full : Anchors.Full F O.w u :=
    Marked.of_long (Square.marked_bar hu) len
  obtain ⟨j,hj,s,_⟩ := ix.locate hu (.inl full)
  exact ⟨j,hj,s⟩

/-- A complete, ordered, and covered initial configuration. The upper
strip bound gives 2w ≤ (n+83)p. For n ≥ 229 this implies w+73p ≤ np,
including the equality case at n = 229. -/
theorem initial (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k) (hx : Strip T D 83 W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid T (by omega) N p ∅ O ∧
      Coverage (nextRoots T (by omega)) N ∅ O ∧ Index (nextRoots T (by omega)) N p O := by
  let E := nextRoots T (by omega)
  obtain ⟨N,p,O,rfl,ix,_,ord⟩ := Index.make (Anchors.required E W)
  have fit : Fits E.set (n+83) O.w := by
    unfold E
    rw [nextRoots_eq T D (by omega) sel]
    exact hx.2
  refine ⟨N,p,O,rfl,?_,ix.coverage,ix⟩
  refine valid_empty (by omega) ord hx.1 (fun _ hi => ix.rich45 hi) ix.safe ?_
  intro i hi _
  obtain ⟨u,mem,s,t⟩ := ix.label hi
  rw [s,t]
  have w := Marks.mark_fit fit mem
  have h := Nat.mul_le_mul_right u.line.p hn
  rw [Nat.add_mul] at w
  dsimp only [span]
  omega

end Burnside253.Paths.Track
end

-- Burnside253/FlexInit
section
-- SPDX-License-Identifier: GPL-3.0-only




/-!
Initial bounds for a flexible word. The exceptional credit is a
one-ended condition, so it can be applied after reflection and to
any choice of the next-rank data with the prescribed relator list.
-/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Burnside253.Step (withRoots)

variable {m n k N i j u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {D E : RankData m} {hn : 1 ≤ n} {I J : Span} {X Y : Wd m}
  {O : Config m} {p : ℕ → ℕ}

private theorem moveMax {L U R : Wd m} (rel : D.Rel = E.Rel)
    (h : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R) :
    ((setData T E).toTower.ctxS (k+1) 10).MaxOcc L U R := by
  have e : ((setData T D).toTower.ctxS (k+1) 10).Root =
      ((setData T E).toTower.ctxS (k+1) 10).Root := by
    change {a | (List.replicate n a).flatten ∈ (setData T D).Rel (k+1)} =
      {a | (List.replicate n a).flatten ∈ (setData T E).Rel (k+1)}
    rw [setData_rel_succ, setData_rel_succ,rel]
  unfold RankCtx.MaxOcc RankCtx.IsFrac at *
  rw [e] at h
  exact h

private theorem moveSide (rel : D.Rel = E.Rel) (h : Square.Side T D u X Y I J) :
    Square.Side T E u X Y I J := by
  obtain ⟨L,U,R,a,S,A,G,B,r,⟨maxi,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,ex,ey,eg⟩,rest⟩ := h
  refine ⟨L,U,R,a,S,A,G,B,⟨r.can,r.root,moveMax rel r.maximal,r.eq,r.large,r.room⟩,
    ⟨moveMax rel maxi,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,?_,ex,ey,eg⟩,rest⟩
  have can : ((setData T D).toTower.ctxS (k+1) 10).can =
      ((setData T E).toTower.ctxS (k+1) 10).can :=
    (setData_can_of_le T D le_rfl).trans (setData_can_of_le T E le_rfl).symm
  have tri : ((setData T D).toTower.ctxS (k+1) 10).Tri =
      ((setData T E).toTower.ctxS (k+1) 10).Tri :=
    ((setData_extends T D).tri_eq (i:=k) (by omega)).trans
      ((setData_extends T E).tri_eq (i:=k) (by omega)).symm
  exact ⟨cut.hL,cut.hR,cut.hv,by rw [←can];exact cut.hres,cut.hne,
    by rw [←tri];exact cut.triD,by rw [←tri];exact cut.triE⟩

theorem FirstCredit.of_rel {e : ℕ} (h : FirstCredit T D X u i e) (rel : E.Rel = D.Rel) :
    FirstCredit T E X u i e :=
  fun side start keep => h (moveSide rel side) start keep

theorem Qualified.upper (q : Qualified T hn X u I) : I.width+65*u ≤ n*u := by
  rcases q with lo|permit|permit
  · omega
  · exact permit.1
  · exact permit.1

theorem Qualified.long (q : Qualified T hn X u I) (long : ¬ HasShortGate T) :
    I.width+72*u ≤ n*u := by
  rcases q with lo|permit|permit
  · exact lo
  · exact (long permit.2.1).elim
  · exact (long permit.2.1).elim

theorem Qualified.turn (q : Qualified T hn X u I) (sel : D.Rel = Selection.nextRel T k)
    (side : Square.Side T D u X Y I J) : 51*u+2 ≤ J.width := by
  rcases q with lo|permit|permit
  · have := (side.cost sel).1
    omega
  · have := (FirstCredit.of_rel (E:=D) (D:=withRoots T) permit.2.2.2 sel) side rfl rfl
    omega
  · have := (FirstCredit.of_rel (E:=D) (D:=withRoots T) permit.2.2.2 sel) (side.mirror sel) rfl rfl
    simp only [Span.width_reflect] at this
    omega

theorem Flexible.inv (h : Flexible T hn X) : Flexible T hn (invRev X) := by
  refine ⟨T.invRev_mem_can le_rfl h.1,?_⟩
  intro u I bar big
  have back := bar.mirror (D:=withRoots T) rfl
  rw [FreeGroup.invRev_invRev] at back
  rcases h.2 back big with lo|permit|permit
  · exact .inl lo
  · exact .inr (.inr (by rw [FreeGroup.invRev_invRev]; exact permit))
  · rw [← (show (invRev X).length = X.length from FreeGroup.invRev_length), Span.refl_twice bar.bound] at permit
    exact .inr (.inl permit)

theorem Flexible.of_strip (lb : 144 ≤ n) (h : Strip T (withRoots T) (n-144) X) :
    Flexible T (Nat.le_trans (by decide : 1 ≤ 144) lb) X := by
  refine ⟨h.1,?_⟩
  intro u I bar big
  obtain ⟨a,ha,per,rfl⟩ := bar.hit big
  have fit : Fits (nextRoots T (by omega)).set (n+(n-144)) X := by
    rw [nextRoots_eq T (withRoots T) (by omega) rfl]
    exact h.2
  have cap := Marks.mark_fit fit ha
  rw [per,Nat.add_mul,Nat.sub_mul] at cap
  have := Nat.mul_le_mul_right u lb
  exact .inl (show a.width + 72*u ≤ n*u by omega)

theorem rich_mirror (reg : Square.Rich (nextRoots T hn) X u I) :
    Square.Rich (nextRoots T hn) (invRev X) u (I.reflect X.length) := by
  obtain ⟨a,ha,pa,rfl⟩ := reg.hit
  obtain ⟨b,hb,opp⟩ := Marks.exists_mirror (nextRoots_ctx T (withRoots T) hn rfl) (Marks.next_closed T hn) ha
  have eq : (Span.mk a.start a.width).reflect X.length = Square.span b := by
    refine Span.eq ?_ opp.width.symm
    have := (Marks.mem_iff.mp ha).run.order
    have := opp.1
    simp only [Span.reflect,Span.stop,Marks.Mark.width,Square.span]
    omega
  rw [eq,←pa,←opp.2.2]
  exact ordered_rich hb

theorem Flexible.qualified (h : Flexible T hn O.w) (lb : 144 ≤ n) (ix : Index (nextRoots T hn) N p O)
    (ord : Ordered (nextRoots T hn) N p O) (i : ℕ) (hi : On N i) :
    Qualified T hn O.w (p i) (O.s i) := by
  by_cases big : 52*p i ≤ (O.s i).width
  · exact h.2 (ord.bar i hi) big
  have := Nat.mul_le_mul_right (p i) lb
  left
  omega

theorem Flexible.future (h : Flexible T hn O.w) (lb : 144 ≤ n) (ix : Index (nextRoots T hn) N p O)
    (ord : Ordered (nextRoots T hn) N p O) : Future T hn N p ∅ O (fun _ => 0) := by
  intro D sel i B hi _ step _
  have := (h.qualified lb ix ord i hi).turn sel step.side
  omega

private theorem mirrorAsc (ord : Ordered (nextRoots T hn) N p O)
    (hi : On N i) (hj : On N j) (lt : i < j) :
    ((O.s j).reflect O.w.length).start < ((O.s i).reflect O.w.length).start := by
  have h := (ord.bar _ hi).order (ord.bar _ hj) (ord.lt _ _ hi hj lt)
  have := (ord.bar _ hj).bound
  simp only [Span.reflect]
  omega

theorem Qualified.small (q : Qualified T hn O.w (p i) (O.s i))
    (ix : Index (nextRoots T hn) N p O) (ord : Ordered (nextRoots T hn) N p O)
    (hi : On N i) (bad : ¬ (O.s i).width+72*p i ≤ n*p i) :
    HasSmall N p i := by
  rcases q with lo|permit|permit
  · exact (bad lo).elim
  · obtain ⟨u,K,bar,big,small,before,guard,prev⟩ := permit.2.2.1
    obtain ⟨j,hj,rfl,per⟩ := ix.essential big (guard.essential bar.pos prev)
    have lt : j < i := by
      rcases lt_trichotomy j i with h|rfl|h
      · exact h
      · exact (lt_irrefl _ before).elim
      · exact (not_lt_of_ge (ord.lt _ _ hi hj h).le before).elim
    have eq : j = i-1 := by
      by_contra ne
      have next : On N (j+1) := by unfold On at *; omega
      exact prev _ _ (ord.bar _ next) (ix.rich45 next)
        (ord.lt _ _ hj next (by omega)) (ord.lt _ _ next hi (by omega))
    exact .inl (eq ▸ And.intro hj (per.le.trans small))
  · obtain ⟨u,K,bar,big,small,before,guard,prev⟩ := permit.2.2.1
    have back := bar.mirror (D:=withRoots T) rfl
    rw [FreeGroup.invRev_invRev] at back
    have bm := rich_mirror big
    rw [FreeGroup.invRev_invRev] at bm
    have force := (guard.essential bar.pos prev).mirror bar
    rw [FreeGroup.invRev_invRev] at force
    obtain ⟨j,hj,sp,per⟩ := ix.essential bm force
    have eq : (O.s j).reflect O.w.length = K := by
      rw [sp,← (show (invRev O.w).length = O.w.length from FreeGroup.invRev_length),
        Span.refl_twice bar.bound]
    rw [← eq] at before
    have lt : i < j := by
      rcases lt_trichotomy i j with h|rfl|h
      · exact h
      · exact (lt_irrefl _ before).elim
      · exact (not_lt_of_ge (mirrorAsc ord hj hi h).le before).elim
    have adj : j = i+1 := by
      by_contra ne
      have next : On N (i+1) := by unfold On at *; omega
      have mb := (ord.bar _ next).mirror (D:=withRoots T) rfl
      exact prev _ _ mb (rich_mirror (ix.rich45 next))
        (by rw [← eq];exact mirrorAsc ord next hj (by omega)) (mirrorAsc ord hi next (by omega))
    exact .inr (adj ▸ And.intro hj (per.le.trans small))

end Burnside253.Paths.Track
end

-- Burnside253/HubDisjoint
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Countably many requests, each with outputs avoiding any finite
set of classes, can be met with pairwise disjoint inverse pairs. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd

def listCode {α : Type} [Encodable α] : List α → ℕ
  | [] => 0
  | a :: t => Nat.pair (Encodable.encode a) (listCode t) + 1

theorem listCode_injective {α : Type} [Encodable α] :
    Function.Injective (listCode (α:=α)) := by
  intro u v
  induction u generalizing v with
  | nil => cases v <;> simp [listCode]
  | cons a t ih =>
    cases v with
    | nil => simp [listCode]
    | cons b w =>
      intro e
      obtain ⟨f,g⟩ := Nat.pair_eq_pair.mp (Nat.succ.inj e)
      rw [Encodable.encode_injective f,ih g]

end Burnside253.Paths.Hub
end

-- Burnside253/CornerInitial
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Initial states indexed by the actual ordered list of marks.
The one-based geometric labels and the one-based chain positions
share the same zero-based entry of Marks.all. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Square (Label span)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {p : ℕ → ℕ} {O : Config m} {W : Wd m}

theorem initial_band {q : ℕ} (hn : q+144 ≤ n) (sel : D.Rel = Selection.nextRel T k) (hx : Strip T D q W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid227 T (by omega) N p ∅ O ∧
      Coverage (nextRoots T (by omega)) N ∅ O ∧ Index (nextRoots T (by omega)) N p O := by
  let E := nextRoots T (by omega)
  obtain ⟨N,p,O,rfl,ix,_,ord⟩ := Index.make (Anchors.required E W)
  have fit : Fits E.set (n+q) O.w := by
    unfold E
    rw [nextRoots_eq T D (by omega) sel]
    exact hx.2
  have upper (i) (hi : On N i) : 2*(O.s i).width ≤ (n+q)*p i := by
    obtain ⟨u,mem,s,t⟩ := ix.label hi
    rw [s,t]
    exact Marks.mark_fit fit mem
  refine ⟨N,p,O,rfl,⟨ord,hx.1,Reserve.start_band hn ord (fun _ hi => ix.rich45 hi) ix.safe upper,?_⟩,ix.coverage,ix⟩
  intro D sel i B hi _ step _
  have up := upper i hi
  have := (step.side.cost sel).1
  have bounds := Nat.mul_le_mul_right (p i) hn
  rw [Nat.add_mul] at up bounds
  omega

theorem initial227 (hn : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k) (hx : Strip T D 83 W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid227 T (by omega) N p ∅ O ∧
      Coverage (nextRoots T (by omega)) N ∅ O ∧ Index (nextRoots T (by omega)) N p O :=
  initial_band (q:=83) hn sel hx

end Burnside253.Paths.Track
end

-- Burnside253/CorePick
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! Initial states indexed by the actual ordered list of marks.
The one-based geometric labels and the one-based chain positions
share the same zero-based entry of Marks.all. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Square (Label span)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {p : ℕ → ℕ} {O : Config m} {W : Wd m}

theorem initial_policy {hn : 1 ≤ n} (lb : 144 ≤ n) (hx : Flexible T hn W)
    {choose : Label m → Prop} (policy : Anchors.Policy (nextRoots T hn) W choose) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid T hn N p ∅ O ∧
      ∃ ix : Index (nextRoots T hn) N p O, ix.Chosen choose := by
  obtain ⟨N,p,O,rfl,ix,chosen,ord⟩ := Index.make policy
  have low (i) (hi : On N i) := ix.width_lower hi
  have qualify (i : ℕ) (hi : On N i) : Qualified T hn O.w (p i) (O.s i) :=
    hx.qualified lb ix ord i hi
  refine ⟨N,p,O,rfl,⟨ord,hx.1,fun j hj => le_trans (low j hj) (Nat.le_add_right _ _),
    by simp,?_,?_,hx.future lb ix ord,fun _ => qualify,?_⟩,ix,chosen⟩
  · intro i hi _
    exact le_trans (qualify i hi).upper (Nat.le_add_right _ _)
  · intro i hi _ long
    exact le_trans ((qualify i hi).long long) (Nat.le_add_right _ _)
  · constructor
    · intro i hi
      simpa [debt] using low i hi
    · intro i hi _
      by_cases std : (O.s i).width + 72*p i ≤ n*p i
      · omega
      have sm := (qualify i hi).small ix ord hi std
      have := (qualify i hi).upper
      unfold allowance
      rw [ite_eq_left sm]
      omega
    · exact fun j hj => ord.start_room hj (ix.rich45 hj) (ix.safe j hj)
    · intro i hi _ F ord'
      exact (ord.start_stamp hi (ix.rich45 hi) (ix.safe i hi)).reroot (ord'.bar i hi)
    · simp

theorem initial_core {hn : 1 ≤ n} (lb : 144 ≤ n) (hx : Flexible T hn W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid T hn N p ∅ O ∧
      ∃ ix : Index (nextRoots T hn) N p O, ix.Core := by
  obtain ⟨N,p,O,rfl,v,ix,chosen⟩ := initial_policy lb hx (Anchors.required _ _)
  exact ⟨N,p,O,rfl,v,ix,chosen.core⟩

end Burnside253.Paths.Track
end

-- Burnside253/FlexDomain
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Initial states indexed by the actual ordered list of marks.
The one-based geometric labels and the one-based chain positions
share the same zero-based entry of Marks.all. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Square (Label span)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {p : ℕ → ℕ} {O : Config m} {W : Wd m}

theorem initial_flexible {hn : 1 ≤ n} (lb : 144 ≤ n) (hx : Flexible T hn W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid T hn N p ∅ O ∧
      Index (nextRoots T hn) N p O := by
  let E := nextRoots T hn
  obtain ⟨N,p,O,rfl,ix,_,ord⟩ := Index.make (Anchors.required E W)
  have low (i) (hi : On N i) := ix.width_lower hi
  have qualify (i : ℕ) (hi : On N i) : Qualified T hn O.w (p i) (O.s i) :=
    hx.qualified lb ix ord i hi
  refine ⟨N,p,O,rfl,⟨ord,hx.1,fun j hj => le_trans (low j hj) (Nat.le_add_right _ _),
    by simp,?_,?_,hx.future lb ix ord,fun _ => qualify,?_⟩,ix⟩
  · intro i hi _
    exact le_trans (qualify i hi).upper (Nat.le_add_right _ _)
  · intro i hi _ long
    exact le_trans ((qualify i hi).long long) (Nat.le_add_right _ _)
  · constructor
    · intro i hi
      simpa [debt] using low i hi
    · intro i hi _
      by_cases std : (O.s i).width + 72*p i ≤ n*p i
      · omega
      have sm := (qualify i hi).small ix ord hi std
      have := (qualify i hi).upper
      unfold allowance
      rw [if_pos sm]
      omega
    · exact fun j hj => ord.start_room hj (ix.rich45 hj) (ix.safe j hj)
    · intro i hi _ F ord'
      exact (ord.start_stamp hi (ix.rich45 hi) (ix.safe i hi)).reroot (ord'.bar i hi)
    · simp

end Burnside253.Paths.Track
end

-- Burnside253/PriorityPhase
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A cyclic phase indexed by a signed coordinate, for the tie rule. -/
namespace Burnside253.Priority
open BurnsideOdd
open FreeGroup (invRev)
variable {m : ℕ} {a : Wd m} {x y : ℤ}

def phase (a : Wd m) (x : ℤ) := a.rotate (x % (a.length:ℤ)).toNat

theorem phase_nat (a : Wd m) (i : ℕ) : phase a i = a.rotate i := by
  rw [phase,← Int.natCast_emod,Int.toNat_natCast,List.rotate_mod]

theorem phase_mod (h : x % (a.length:ℤ) = y % (a.length:ℤ)) :
    phase a x = phase a y := by rw [phase,phase,h]

theorem phase_add (a : Wd m) (x y : ℤ) :
    phase (phase a x) y = phase a (x+y) := by
  by_cases nil : a.length = 0
  · rw [List.length_eq_zero_iff.mp nil];simp [phase]
  have xp := Int.emod_nonneg x (show (a.length:ℤ) ≠ 0 by omega)
  have yp := Int.emod_nonneg y (show (a.length:ℤ) ≠ 0 by omega)
  unfold phase
  rw [List.length_rotate,List.rotate_rotate,← phase_nat]
  apply phase_mod
  rw [Nat.cast_add,Int.ofNat_toNat,Int.ofNat_toNat,max_eq_left xp,max_eq_left yp]
  exact (Int.add_emod ..).symm

theorem phase_neg (a : Wd m) (x : ℤ) : phase (invRev a) x = invRev (phase a (-x)) := by
  by_cases nil : a.length = 0
  · rw [List.length_eq_zero_iff.mp nil];rfl
  let d := ((-x) % (a.length:ℤ)).toNat
  have nonneg := Int.emod_nonneg (-x) (show (a.length:ℤ) ≠ 0 by omega)
  have lt := Int.emod_lt_of_pos (-x) (show (0:ℤ) < a.length by omega)
  have dl : d ≤ a.length := by unfold d;omega
  have eq : phase (invRev a) x = (invRev a).rotate (a.length-d) := by
    rw [← phase_nat]
    apply phase_mod
    rw [FreeGroup.invRev_length,Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.ofNat_sub dl]
    have e := Int.emod_add_mul_ediv (-x) a.length
    have hd : (d:ℤ) = -x % (a.length:ℤ) := by unfold d;omega
    apply Int.emod_eq_zero_of_dvd
    refine ⟨-((-x) / (a.length:ℤ))-1,?_⟩
    rw [mul_sub,mul_neg,mul_one]
    omega
  rw [eq]
  change _ = invRev (a.rotate d)
  rw [List.rotate_eq_drop_append_take dl,FreeGroup.invRev_append]
  let s := a.take d
  let t := a.drop d
  have w : invRev a = invRev t ++ invRev s := by
    rw [← FreeGroup.invRev_append,List.take_append_drop]
  have size : a.length-d = (invRev t).length := by rw [FreeGroup.invRev_length,List.length_drop]
  rw [w,size,List.rotate_append_length_eq]


private theorem shift_ne (h : Primitive a) {i j : ℕ} (lt : i < j) (le : j < a.length) :
    a.rotate i ≠ a.rotate j := by
  intro e
  apply h.minimal_period_shift i (j-i) (by omega) (by omega)
  intro t
  rw [show i+(t+(j-i))=t+j by omega,show i+t=t+i by omega,← Sec72.pw_rotate,
    ← Sec72.pw_rotate,e]

theorem phase_eq (h : Primitive a) (e : phase a x = phase a y) :
    x % (a.length:ℤ) = y % (a.length:ℤ) := by
  have pos : (0:ℤ) < a.length := by exact_mod_cast h.length_pos
  have lx := Int.emod_nonneg x pos.ne'
  have ly := Int.emod_nonneg y pos.ne'
  have ux := Int.emod_lt_of_pos x pos
  have uy := Int.emod_lt_of_pos y pos
  rcases lt_trichotomy (x % (a.length:ℤ)) (y % (a.length:ℤ)) with lt|eq|gt
  · unfold phase at e
    exact False.elim (shift_ne h (by omega) (by omega) e)
  · exact eq
  · unfold phase at e
    exact False.elim (shift_ne h (by omega) (by omega) e.symm)

theorem half_separate {p n : ℤ} (hp : 2 ≤ p) (ho : n % 2 = 1)
    (l : n*p-1 ≤ 2*(y-x)) (r : 2*(y-x) ≤ n*p+1) : x%p ≠ y%p := by
  intro e
  obtain ⟨d,hd⟩ := Int.dvd_of_emod_eq_zero
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e.symm)
  have f : 2*(y-x) = (2*d)*p := by rw [hd,mul_comm p d,← mul_assoc]
  rcases le_or_gt (2*d) n with lt|gt
  · have g := Int.mul_le_mul_of_nonneg_right (show 2*d ≤ n-1 by omega) (show 0 ≤ p by omega)
    rw [sub_mul,one_mul] at g
    omega
  · have g := Int.mul_le_mul_of_nonneg_right (show n+1 ≤ 2*d by omega) (show 0 ≤ p by omega)
    rw [add_mul,one_mul] at g
    omega

end Burnside253.Priority
end

-- Burnside253/PriorityCut
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Tie resolution on a circle of n copies of an oriented primitive
word. The order is given by an arbitrary injective natural code. -/
namespace Burnside253.Priority
open BurnsideOdd
open FreeGroup (invRev)
variable {m : ℕ} {a : Wd m} {n : ℕ} {z o N : ℤ}

def forward (a : Wd m) (z : ℤ) := phase a ((z+1)/2)
def backward (a : Wd m) (z : ℤ) := invRev (phase a (z/2))

theorem move_f (a : Wd m) (o z : ℤ) :
    forward (phase a o) (z-2*o) = forward a z := by
  unfold forward
  rw [phase_add,show o+(z-2*o+1)/2=(z+1)/2 by omega]

theorem move_b (a : Wd m) (o z : ℤ) :
    backward (phase a o) (z-2*o) = backward a z := by
  unfold backward
  rw [phase_add,show o+(z-2*o)/2=z/2 by omega]

def flipAt (a : Wd m) (o : ℤ) := invRev (phase a o)

theorem flip_f (a : Wd m) (o z : ℤ) :
    forward (flipAt a o) (2*o-z) = backward a z := by
  unfold forward backward flipAt
  rw [phase_neg,phase_add,show o+ -((2*o-z+1)/2)=z/2 by omega]

theorem flip_b (a : Wd m) (o z : ℤ) :
    backward (flipAt a o) (2*o-z) = forward a z := by
  unfold forward backward flipAt
  rw [phase_neg,FreeGroup.invRev_invRev,phase_add,show o+ -((2*o-z)/2)=(z+1)/2 by omega]

theorem periodic_f (a : Wd m) (z : ℤ) (h : N = (n:ℤ)*a.length) :
    forward a (z+2*N) = forward a z := by
  unfold forward
  apply phase_mod
  rw [show (z+2*N+1)/2 = (z+1)/2+N by omega,h,Int.add_mul_emod_self_right]

theorem periodic_b (a : Wd m) (z : ℤ) (h : N = (n:ℤ)*a.length) :
    backward a (z+2*N) = backward a z := by
  unfold backward
  rw [show (z+2*N)/2=z/2+N by omega,h]
  exact congrArg invRev (phase_mod (Int.add_mul_emod_self_right ..))


theorem no_cross (ha : Primitive a) (hc : CycRed a) (z t : ℤ) :
    forward a z ≠ backward a t :=
  Paths.Hub.rotate_ne_invRev ha hc (((z+1)/2) % (a.length:ℤ)).toNat ((t/2) % (a.length:ℤ)).toNat

theorem distinct_f (ha : Primitive a) (p : 2 ≤ a.length) (odd : n%2 = 1)
    (h : N = (n:ℤ)*a.length) (z : ℤ) : forward a z ≠ forward a (z+N) := by
  intro e
  unfold forward at e
  have t := phase_eq ha e
  exact half_separate (by omega : 2 ≤ (a.length:ℤ)) (by omega : (n:ℤ)%2 = 1)
    (by omega) (by omega) t

theorem distinct_b (ha : Primitive a) (p : 2 ≤ a.length) (odd : n%2 = 1)
    (h : N = (n:ℤ)*a.length) (z : ℤ) : backward a z ≠ backward a (z+N) := by
  intro e
  have e' := congrArg invRev e
  simp only [backward,FreeGroup.invRev_invRev] at e'
  have t := phase_eq ha e'
  exact half_separate (by omega : 2 ≤ (a.length:ℤ)) (by omega : (n:ℤ)%2 = 1)
    (by omega) (by omega) t

variable (code : Wd m → ℕ)

def score (a : Wd m) (N z : ℤ) :=
  min (code (forward a z)) (code (backward a (z+N)))

def winner (a : Wd m) (N z : ℤ) : Bool :=
  decide (score code a N (z+N) < score code a N z)

theorem separate (inj : Function.Injective code) (ha : Primitive a) (hc : CycRed a)
    (p : 2 ≤ a.length) (odd : n%2 = 1)
    (h : N = (n:ℤ)*a.length) (z : ℤ) : score code a N z ≠ score code a N (z+N) := by
  unfold score
  rw [show z+N+N=z+2*N by omega,periodic_b _ _ h]
  have x := inj.ne (distinct_f ha p odd h z)
  have y := inj.ne (distinct_b ha p odd h z)
  have u := inj.ne (no_cross ha hc z z)
  have v := inj.ne (no_cross ha hc (z+N) (z+N))
  omega

end Burnside253.Priority
end

-- Burnside253/PriorityLaws
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Three symmetries of the two-row comparison. -/
namespace Burnside253.Priority
open BurnsideOdd
variable {m : ℕ} {a : Wd m} {n : ℕ} {N : ℤ} (code : Wd m → ℕ)

theorem score_shift (a : Wd m) (N z o : ℤ) :
    score code (phase a o) N (z-2*o) = score code a N z := by
  rw [score,score,move_f,show z-2*o+N=z+N-2*o by omega,move_b]

theorem winner_shift (a : Wd m) (N z o : ℤ) :
    winner code (phase a o) N (z-2*o) = winner code a N z := by
  rw [winner,winner,score_shift,show z-2*o+N=z+N-2*o by omega,score_shift]

theorem score_period (h : N = (n:ℤ)*a.length) (z : ℤ) :
    score code a N (z+2*N) = score code a N z := by
  rw [score,score,periodic_f a z h,show z+2*N+N=z+N+2*N by omega,periodic_b a _ h]

theorem winner_period (h : N = (n:ℤ)*a.length) (z : ℤ) :
    winner code a N (z+2*N) = winner code a N z := by
  rw [winner,winner,score_period code h,show z+2*N+N=z+N+2*N by omega,score_period code h]

theorem score_flip (h : N = (n:ℤ)*a.length) (z o : ℤ) :
    score code (flipAt a o) N (2*o-z) = score code a N (z+N) := by
  have e := periodic_f a (z-N) h
  rw [show z-N+2*N=z+N by omega] at e
  rw [score,score,flip_f,show 2*o-z+N=2*o-(z-N) by omega,flip_b,← e,
    show z+N+N=z+2*N by omega,periodic_b a _ h,min_comm]

theorem winner_flip (inj : Function.Injective code) (ha : Primitive a) (hc : CycRed a)
    (p : 2 ≤ a.length) (odd : n%2 = 1) (h : N = (n:ℤ)*a.length) (z o : ℤ) :
    winner code (flipAt a o) N (2*o-z) = !(winner code a N z) := by
  rw [winner,winner,score_flip code h,show 2*o-z+N=2*o-(z-N) by omega,score_flip code h,
    sub_add_cancel]
  have ne := separate code inj ha hc p odd h z
  rcases ne.lt_or_gt with lt|gt
  · simp [lt,lt.not_gt]
  · simp [gt,gt.not_gt]

theorem winner_inverse (h : N = (n:ℤ)*a.length) (z o : ℤ) :
    winner code (flipAt a o) N (2*o-N-z) = winner code a N z := by
  rw [winner,winner,show 2*o-N-z=2*o-(z+N) by omega,
    show 2*o-(z+N)+N=2*o-z by omega,score_flip code h,score_flip code h,
    show z+N+N=z+2*N by omega,score_period code h]

end Burnside253.Priority
end

-- Burnside253/AxisWalk
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Multiplicative displacement along a periodic word at signed coordinates. -/
namespace Burnside253.Priority
open BurnsideOdd
open FreeGroup (invRev)
variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

noncomputable def walk (a : Wd m) : ℤ → FreeGroup (Fin m) ⧸ T.toTower.N k :=
  let step := fun z => T.toTower.cls k ((phase a z).take 1)
  let back := Nat.rec (motive := fun _ => FreeGroup (Fin m) ⧸ T.toTower.N k)
    1 (fun j g => g * (step (Int.negSucc j))⁻¹)
  fun z => match z with
    | .ofNat i => Nat.rec (motive := fun _ => FreeGroup (Fin m) ⧸ T.toTower.N k)
        1 (fun j g => g * step (Int.ofNat j)) i
    | .negSucc i => back (i+1)

theorem walk_zero (a : Wd m) : walk T a 0 = 1 := rfl

theorem walk_succ (a : Wd m) (z : ℤ) :
    walk T a (z+1) = walk T a z * T.toTower.cls k ((phase a z).take 1) := by
  cases z with
  | ofNat i => rfl
  | negSucc i =>
    have eq : walk T a (.negSucc i) = walk T a (Int.negSucc i+1) *
        (T.toTower.cls k ((phase a (.negSucc i)).take 1))⁻¹ := by
      cases i <;> rfl
    rw [eq,inv_mul_cancel_right]


/-- Right multiplication by each letter fixes both forward and reverse
continuation from any starting value. -/
theorem walk_unique (a : Wd m) (f : ℤ → FreeGroup (Fin m) ⧸ T.toTower.N k)
    (step : ∀ z, f (z+1) = f z * T.toTower.cls k ((phase a z).take 1)) (z : ℤ) :
    f z = f 0 * walk T a z := by
  have move (i : ℤ) :
      f (i+1) = f 0 * walk T a (i+1) ↔ f i = f 0 * walk T a i := by
    rw [step,walk_succ,← mul_assoc,mul_left_inj]
  refine Int.inductionOn' (motive:=fun i => f i = f 0 * walk T a i) z 0 ?_ ?_ ?_
  · rw [walk_zero,mul_one]
  · exact fun i _ ih => (move i).mpr ih
  · intro i _ ih
    apply (move (i-1)).mp
    rwa [sub_add_cancel]

theorem walk_add (a : Wd m) (x y : ℤ) :
    walk T a (x+y) = walk T a x * walk T (phase a x) y := by
  have step (z : ℤ) : walk T a (x+(z+1)) =
      walk T a (x+z) * T.toTower.cls k ((phase (phase a x) z).take 1) := by
    rw [← add_assoc,walk_succ,phase_add]
  simpa only [add_zero] using walk_unique T (phase a x) (fun z => walk T a (x+z)) step y

private theorem phase_letter_inv (a : Wd m) (x : ℤ) :
    (phase (invRev a) x).take 1 = invRev ((phase a (-(x+1))).take 1) := by
  have last (b : Wd m) : (invRev (phase b 1)).take 1 = invRev (b.take 1) := by
    have e : phase b 1 = b.rotate 1 := phase_nat b 1
    rw [e]
    cases b with
    | nil => rfl
    | cons y b =>
      rw [List.rotate_eq_drop_append_take (by simp),FreeGroup.invRev_append]
      have l : (invRev ((y::b).take 1)).length = 1 := by
        rw [FreeGroup.invRev_length];simp
      exact l ▸ List.take_left
  rw [phase_neg,show -x = -(x+1)+1 by omega,← phase_add,last]

theorem walk_inv (a : Wd m) (x : ℤ) :
    walk T (invRev a) x = walk T a (-x) := by
  have step (z : ℤ) : walk T a (-(z+1)) =
      walk T a (-z) * T.toTower.cls k ((phase (invRev a) z).take 1) := by
    have e := walk_succ T a (-(z+1))
    rw [show -(z+1)+1 = -z by omega] at e
    rw [phase_letter_inv,T.toTower.cls_invRev,e,mul_inv_cancel_right]
  simpa only [neg_zero,walk_zero,one_mul] using
    (walk_unique T (invRev a) (fun z => walk T a (-z)) step x).symm

end Burnside253.Priority
end

-- Burnside253/AxisPower
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The signed walk reads literal powers. The old subword theorem on
arbitrarily long canonical occurrences prevents self-intersections. -/
namespace Burnside253.Priority
open BurnsideOdd
variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem walk_prefix (a : Wd m) (N u : ℕ) (h : u ≤ N*a.length) :
    walk T a (u:ℤ) = T.toTower.cls k ((List.replicate N a).flatten.take u) := by
  induction u with
  | zero => rw [Nat.cast_zero,walk_zero,List.take_zero,Tower.cls_nil]
  | succ u ih =>
    have len : u < (List.replicate N a).flatten.length := by
      rw [length_flatten_replicate];omega
    have pos : 0 < (a.rotate u).length := by
      rw [List.length_rotate]
      by_contra! no
      rw [show a.length=0 by omega,Nat.mul_zero] at h
      omega
    have step : (phase a u).take 1 = (List.replicate N a).flatten[u]?.toList := by
      rw [phase_nat,List.take_one,List.head?_eq_getElem?,← pw_of_lt pos,Sec72.pw_rotate,
        zero_add,pw_eq_of_prefix (x:=a) (n:=N) (List.prefix_refl _) len,List.getElem?_eq_getElem len]
    rw [Nat.cast_succ,walk_succ,ih (by omega),step,List.take_add_one,Tower.cls_append]

theorem walk_pow (a : Wd m) (k' : ℕ) :
    walk T a ((k':ℤ)*a.length) = T.toTower.cls k (List.replicate k' a).flatten := by
  rw [← Nat.cast_mul,walk_prefix T a k' _ le_rfl,List.take_of_length_le
    (length_flatten_replicate k' a).le]

private theorem n_positive {a : Wd m} (ha : Selection.Root T k a) : 1 ≤ n := by
  by_contra! small
  have bad := ha.fresh 0 (Nat.zero_le _)
  rw [T.ih3_zero,show n=0 by omega] at bad
  simp at bad

theorem walk_nontrivial {a : Wd m} (ha : Selection.Root T k a) {u : ℕ} (hu : 0 < u) :
    walk T a (u : ℤ) ≠ 1 := by
  obtain ⟨_,old,L,R,rfl⟩ := ha.short (n_positive T ha)
  let N := max 10 u
  have long := T.pow_mem_can le_rfl ha.prim ha.red ha.fresh old (le_max_left 10 u)
  have room : u ≤ N*a.length := by
    exact (le_max_right 10 u).trans (Nat.le_mul_of_pos_right N ha.prim.length_pos)
  have ne : (List.replicate N a).flatten.take u ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_take,length_flatten_replicate]
    omega
  rw [walk_prefix T a N u room,ne_eq,Tower.cls_eq_one_iff]
  exact T.ih9 k le_rfl _ _ long ((List.take_prefix u _).isInfix.trans
    (List.infix_append L _ R)) ne

theorem walk_injective {a : Wd m} (ha : Selection.Root T k a) :
    Function.Injective (walk T a) := by
  have no {x y : ℤ} (lt : x < y) (eq : walk T a x = walk T a y) : False := by
    let u := (y-x).toNat
    have pos : 0 < u := by unfold u;omega
    have endpt : x+(u:ℤ) = y := by unfold u;omega
    have rot : Selection.Root T k (phase a x) := ha.rotate (n_positive T ha) le_rfl _
    apply walk_nontrivial T rot pos
    apply mul_left_cancel (a:=walk T a x)
    rw [← walk_add,endpt,mul_one,eq]
  intro x y eq
  exact le_antisymm (le_of_not_gt fun lt => no lt eq.symm) (le_of_not_gt fun lt => no lt eq)

end Burnside253.Priority
end

-- Burnside253/CornerSquare
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Commuting transpositions with the sharp reserve. Only the two sites being
turned need the original estimate of 52 periods. All intervening sites have
at least ten periods left after charging the other turns. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
variable {s : Finset ℕ} {X Y : Config m}

theorem Valid227.leftRoom (h : Valid227 T hn N p s A) (hi : On N i)
    (own : i ∉ s) (no : j ∉ s) (_lt : i < j) : 4*p i + cost i j (p i) ≤ (A.s i).width := by
  unfold cost
  split
  · next eq => have := h.reserve.fresh_beside hi own no (.inl eq); omega
  · have := (h.bar i hi).1;omega

theorem Valid227.rightRoom (h : Valid227 T hn N p s A) (hj : On N j)
    (own : j ∉ s) (no : i ∉ s) (_lt : i < j) : 4*p j + cost i j (p j) ≤ (A.s j).width := by
  unfold cost
  split
  · next eq => have := h.reserve.fresh_beside hj own no (.inr eq); omega
  · have := (h.bar j hj).1;omega

theorem Step.outside227 (ha : Valid227 T hn N p s A)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (hj : On N j)
    (ni : i ∉ s) (nj : j ∉ s) (lt : i < j) :
    X.w = Y.w ∧
    T.toTower.cls k X.w = T.toTower.cls k B.w * (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k C.w ∧
    (B.s i).start = (Y.s i).start ∧ C.w.length-(C.s j).stop = X.w.length-(X.s j).stop := by
  have f := r.left i hi lt
  have b := l.right j hj lt
  unfold Back at b
  have fp := f.take11 (ha.leftRoom hi ni nj lt)
  have bp := b.take11 (ha.rightRoom hj nj ni lt)
  have ex := multiplier (r.side.mirror sel) (r'.side.mirror sel) b.same bp
  simp only [T.toTower.cls_invRev,inv_inv] at ex
  have ex' := congrArg Inv.inv ex
  simp only [mul_inv_rev,inv_inv] at ex'
  rw [← mul_assoc] at ex'
  have ey := multiplier l.side l'.side f.same fp
  have w := (T.toTower.cls_eq_iff le_rfl).mp (ex'.trans ey.symm)
  rw [T.ih6 k le_rfl _ r'.side.can,T.ih6 k le_rfl _ l'.side.can] at w
  exact ⟨w,ex',l.side.fixed_start10 l'.side sel f.same fp,
    (r.side.mirror sel).fixed_start10 (r'.side.mirror sel) sel b.same bp⟩

theorem Step.join227 (ha : Valid227 T hn N p s A)
    (hx : Ordered (nextRoots T hn) N p X) (hy : Ordered (nextRoots T hn) N p Y)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (hj : On N j)
    (ni : i ∉ s) (nj : j ∉ s) (lt : i < j)
    (middle : ∀ t, On N t → i < t → t < j →
      T.toTower.cls k X.w = T.toTower.cls k B.w * (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k C.w →
      T.toTower.cls k Y.w = T.toTower.cls k X.w → X.s t = Y.s t) : X = Y := by
  obtain ⟨eq,mul,fl,fr⟩ := Step.outside227 ha l r r' l' sel hi hj ni nj lt
  apply hx.ext hy eq
  intro t ht
  rcases lt_trichotomy t i with low|e|gt
  · apply hx.by_start hy eq ht
    rw [← (r'.left t ht (by omega)).same,← (l'.left t ht low).same,
      ← (l.left t ht low).same,← (r.left t ht (by omega)).same]
  · subst t
    exact hx.by_start hy eq ht ((r'.left i hi lt).same.symm.trans fl)
  rcases lt_trichotomy t j with low|e|high
  · exact middle t ht gt low mul (by rw [eq])
  · subst t
    exact hx.by_end hy eq ht (fr.symm.trans (Front.same (l'.right j hj lt)))
  · apply hx.by_end hy eq ht
    exact (Front.same (r'.right t ht high)).symm.trans
      ((Front.same (l.right t ht gt)).symm.trans
        ((Front.same (r.right t ht high)).trans (Front.same (l'.right t ht gt))))


namespace Bridge
variable {q t : ℕ}
theorem room227 {s : Finset ℕ} {w : ℕ}
    (low : 45*q ≤ w + debt s t q) (ni : i ∉ s) (nj : j ∉ s) :
    cost i t q + cost t j q + 3*q ≤ w := by
  have left : cost i t q + (if t-1 ∈ s then 21*q else 0) ≤ 21*q := by
    unfold cost
    split
    · next h => rw [show t-1=i by omega,ite_eq_right ni];omega
    · split <;> omega
  have right : cost t j q + (if t+1 ∈ s then 21*q else 0) ≤ 21*q := by
    unfold cost
    split
    · next h => rw [h,ite_eq_right nj];omega
    · split <;> omega
  unfold debt at low
  omega
end Bridge


section
variable {t : ℕ}
theorem bridge_of_class227 {s : Finset ℕ}
    (ha : Valid227 T hn N p s A) (hb : Valid227 T hn N p (insert i s) B)
    (hc : Valid227 T hn N p (insert j s) C)
    (hx : Valid227 T hn N p (insert j (insert i s)) X)
    (hy : Valid227 T hn N p (insert i (insert j s)) Y)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (_hi : On N i) (_hj : On N j) (ni : i ∉ s) (nj : j ∉ s)
    (hr : On N t) (it : i < t) (tj : t < j)
    (ex : T.toTower.cls k X.w = T.toTower.cls k B.w *
      (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k C.w)
    (ey : T.toTower.cls k Y.w = T.toTower.cls k X.w) :
    X.w = Y.w ∧ X.s t = Y.s t ∧
      (X.s t).width + (A.s t).width = (B.s t).width + (C.s t).width := by
  have same := Bridge.can_eq hy.can hx.can ey
  have low := ha.reserve.low t hr
  have onL : On N (t-1) := by unfold On at *;omega
  have onR : On N (t+1) := by unfold On at *;omega
  simp only [edgeCredit,ite_eq_left onL,ite_eq_left onR,Nat.add_zero,ite_self] at low
  have lc : 45*p t ≤ (A.s t).width + debt s t (p t) := by split at low <;> omega
  have large := Bridge.room227 lc ni nj
  have back := l.right t hr it
  have front := r.left t hr tj
  have bounds := Bridge.actual_room ha.reserve ha.toOrdered hb.toOrdered hc.toOrdered sel l r
    _hi _hj ni nj hr it tj
  have len := Bridge.length (ha.bar t hr) (hb.bar t hr) (hc.bar t hr) back front bounds hb.can hc.can hx.can ex
  have out := hy.bar t hr
  have back' := l'.right t hr it
  rw [same] at out back'
  exact ⟨same.symm,Bridge.mark (ha.bar t hr) (hb.bar t hr) (hc.bar t hr)
    (hx.bar t hr) out back front (r'.left t hr tj) back' (by omega) len⟩

end

variable {O : Config m}
theorem interchange227 (ha : Valid227 T hn N p s A)
    (hb : Valid227 T hn N p (insert i s) B) (hc : Valid227 T hn N p (insert j s) C)
    (hx : Valid227 T hn N p (insert j (insert i s)) X)
    (hy : Valid227 T hn N p (insert i (insert j s)) Y)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (hj : On N j)
    (ni : i ∉ s) (nj : j ∉ s) (lt : i < j) : X = Y := by
  refine Step.join227 ha hx.toOrdered hy.toOrdered l r r' l' sel hi hj ni nj lt ?_
  intro t ht it tj ex ey
  exact (bridge_of_class227 ha hb hc hx hy l r r' l' sel hi hj ni nj ht it tj ex ey).2.1

structure Rules227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) : Prop where
  selected : D.Rel = Selection.nextRel T k
  advance : ∀ {s A i}, Valid227 T hn N p s A → On N i → i ∉ s →
    ∃ B, Valid227 T hn N p (insert i s) B ∧ Step T D hn N p i A B
  commute : ∀ {s A B C X Y i j}, Valid227 T hn N p s A →
    Valid227 T hn N p (insert i s) B → Valid227 T hn N p (insert j s) C →
    Valid227 T hn N p (insert j (insert i s)) X → Valid227 T hn N p (insert i (insert j s)) Y →
    Step T D hn N p i A B → Step T D hn N p j A C →
    Step T D hn N p j B X → Step T D hn N p i C Y →
    On N i → On N j → i ∉ s → j ∉ s → i ≠ j → X = Y
  cross : ∀ {s A B C X i j t}, Valid227 T hn N p s A →
    Valid227 T hn N p (insert i s) B → Valid227 T hn N p (insert j s) C →
    Valid227 T hn N p (insert j (insert i s)) X →
    Step T D hn N p i A B → Step T D hn N p j A C →
    Step T D hn N p j B X → Step T D hn N p i C X →
    On N i → On N j → i ∉ s → j ∉ s → On N t → i < t → t < j →
    (X.s t).width + (A.s t).width = (B.s t).width + (C.s t).width

inductive Reach227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) (O : Config m) : Finset ℕ → Config m → Prop
  | base (h : Valid227 T hn N p ∅ O) : Reach227 T D hn N p O ∅ O
  | turn {s : Finset ℕ} {A B : Config m} {i : ℕ} (past : Reach227 T D hn N p O s A) (hi : On N i) (fresh : i ∉ s)
      (valid : Valid227 T hn N p (insert i s) B) (move : Step T D hn N p i A B) :
      Reach227 T D hn N p O (insert i s) B

theorem Reach227.valid (h : Reach227 T D hn N p O s A) : Valid227 T hn N p s A := by
  cases h with
  | base g => exact g
  | turn _ _ _ g _ => exact g

theorem Reach227.on (h : Reach227 T D hn N p O s A) : ∀ i ∈ s, On N i := by
  induction h with
  | base g => simp
  | turn _ hi _ _ _ ih =>
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|x
    · exact hi
    · exact ih _ x

/-- Any one of the performed turns can be moved to the end. -/
theorem Reach227.pop (h : Reach227 T D hn N p O s A) (rules : Rules227 T D hn N p)
    (mem : i ∈ s) :
    ∃ B, Reach227 T D hn N p O (s.erase i) B ∧ Step T D hn N p i B A := by
  induction h with
  | base _ => simp at mem
  | @turn s A B j past hj nj vb step ih =>
    by_cases same : i = j
    · subst i;rw [Finset.erase_insert nj];exact ⟨_,past,step⟩
    have hi := (Finset.mem_insert.mp mem).resolve_left same
    obtain ⟨Z,pz,m⟩ := ih hi
    have ni : i ∉ s.erase i := Finset.notMem_erase _ _
    have nj' : j ∉ s.erase i := fun bad => nj (Finset.mem_of_mem_erase bad)
    obtain ⟨C,vc,c⟩ := rules.advance pz.valid hj nj'
    obtain ⟨Y,vy,y⟩ := rules.advance vc (past.on _ hi) (by simp [same])
    have e := rules.commute pz.valid (by rw [Finset.insert_erase hi];exact past.valid)
      vc (by rw [Finset.insert_erase hi];exact vb) vy m c step y (past.on _ hi) hj ni nj' same
    subst Y
    have sets : (insert j s).erase i = insert j (s.erase i) := by
      ext a;simp;grind
    rw [sets]
    exact ⟨_,.turn pz hj nj' vc c,y⟩

theorem Reach227.unique (h : Reach227 T D hn N p O s A) (rules : Rules227 T D hn N p)
    (g : Reach227 T D hn N p O s B) : A = B := by
  induction h generalizing B with
  | base _ =>
    generalize es : (∅ : Finset ℕ) = w at g
    cases g with
    | base _ => rfl
    | @turn s A B j _ _ _ _ _ =>
      have : j ∈ (∅ : Finset ℕ) := es.symm ▸ Finset.mem_insert_self j s
      simp at this
  | @turn s A Z i past hi ni vz st ih =>
    obtain ⟨C,pc,e⟩ := g.pop rules (Finset.mem_insert_self i s)
    rw [Finset.erase_insert ni] at pc
    have eq := ih pc
    subst C
    exact st.unique e rules.selected vz.toOrdered g.valid.toOrdered

theorem Rules227.reach (h : Rules227 T D hn N p) (base : Valid227 T hn N p ∅ O)
    (ok : ∀ i ∈ s, On N i) : ∃ A, Reach227 T D hn N p O s A := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.base base⟩
  | @insert a s fresh ih =>
    have ha := ok _ (Finset.mem_insert_self _ _)
    obtain ⟨A,past⟩ := ih (fun i hi => ok i (Finset.mem_insert_of_mem hi))
    obtain ⟨B,vb,e⟩ := h.advance past.valid ha fresh
    exact ⟨_,.turn past ha fresh vb e⟩

theorem rules227 (sel : D.Rel = Selection.nextRel T k) : Rules227 T D hn N p := by
  refine ⟨sel,fun h hi ni => h.advance sel hi ni,?_,?_⟩
  · intro s A B C X Y i j ha hb hc hx hy l r r' l' hi hj ni nj ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact interchange227 ha hb hc hx hy l r r' l' sel hi hj ni nj lt
    · exact (interchange227 ha hc hb hy hx r l l' r' sel hj hi nj ni gt).symm
  · intro s A B C X i j t ha hb hc hx l r r' l' hi hj ni nj ht it tj
    have hy : Valid227 T hn N p (insert i (insert j s)) X := by
      rw [Finset.insert_comm];exact hx
    have ex := (Step.outside227 ha l r r' l' sel hi hj ni nj (it.trans tj)).2.1
    exact (bridge_of_class227 ha hb hc hx hy l r r' l' sel hi hj ni nj ht it tj ex rfl).2.2

end Burnside253.Paths.Track
end

-- Burnside253/CornerCover
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Propagation of the 95-period gap bound. The actual contact replaces
the uniform 32-period shield used at larger exponents. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar span)
open FreeGroup (invRev)

variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {s : Finset ℕ} {F : Roots (Fin m × Bool)}
    {A B O : Config m} {M K : Span}

section Geometry
variable {X Y : Wd m} {I J J' : Span} {a b : ℕ}

private theorem reflect_lt (h : Bar F X a I) (g : Bar F X b J) :
    (J.reflect X.length).start < (I.reflect X.length).start ↔ I.start < J.start := by
  have bound := g.bound
  simp only [Span.reflect]
  constructor
  · intro lt
    rcases lt_trichotomy I.start J.start with e|e|e
    · exact e
    · have := (h.inject g e).1
      subst I;omega
    · have := g.order h e
      omega
  · intro lt
    have := h.order g lt
    omega

/-- Pull a 52-period run from the left flank back through one change.
The input run is still a Bar, even when it is not an input mark. -/
private theorem pull_front (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (bar : Bar (nextRoots T hn) Y r M)
    (lt : M.start < J'.start) (big : 51*r ≤ M.width) :
    ∃ K, Bar (nextRoots T hn) X r K ∧ K.start = M.start ∧ K.start < J.start ∧
      M.width < K.width + 21*r := by
  have early := bar.order (ed.bars sel hn).2 lt
  obtain ⟨L,U,R,c,S,P,G,Q,ready,corr,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,d,e,py,change,run,hc,_,hd⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  have large := ready.large
  change M.stop < J'.start + J'.width at early
  rw [st',wd'] at early
  obtain ⟨f,old,lo,_,stay,eqPart,_,cost⟩ := change.pull_strict (r:=30) (by decide) read cx (by omega) early
    (by unfold Span.stop;omega) run hc
    (.inr (fun r low high => (Closed.of_maxOcc (nextRoots_ctx T D hn sel) ready.maximal cx r low high).1))
  have := x.pos
  refine ⟨⟨M.start,f-M.start⟩,Bar.of_long ?_ cx rfl ?_,rfl,lo.trans_eq st.symm,?_⟩
  · dsimp only;omega
  · have stop : (⟨M.start,f-M.start⟩ : Span).stop = f := by unfold Span.stop;dsimp;omega
    rw [stop]; exact old
  · unfold Span.stop at cost eqPart
    dsimp only;omega

private theorem protected_front (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) X a I)
    (old : Bar (nextRoots T hn) X r K) (nw : Bar (nextRoots T hn) Y r M)
    (left : K.start < I.start) (right : I.start < J.start)
    (room : 21*a+I.contact J ≤ I.width ∨ Marked (nextRoots T hn) X a I 30) (same : K.start = M.start) : K.width = M.width := by
  have bar := (Corner.prefix_far ed sel old guard left right room).1
  exact congrArg Span.width (bar.inject nw same).1

end Geometry


private theorem old_gap_left (va : Valid227 T hn N p s A)
    (e : Step T D hn N p i A B) (hi : On N i)
    (gap : Gap N B j M) (ji : j < i) (same : K.start = M.start)
    (early : K.start < (A.s i).start) : Gap N A j K := by
  refine ⟨gap.le,?_,?_⟩
  · intro a ha aj
    rw [(e.left a ha (by omega)).same,same]
    exact gap.left a ha aj
  · intro a ha ja
    rcases lt_trichotomy a i with lt|rfl|gt
    · rw [(e.left a ha lt).same,same]
      exact gap.right a ha ja
    · exact early
    · exact early.trans (va.lt _ _ hi ha gt)

private theorem old_gap_right (va : Valid227 T hn N p s A)
    (vb : Valid227 T hn N p (insert i s) B) (e : Step T D hn N p i A B) (hi : On N i)
    (gap : Gap N B j M) (ij : i ≤ j)
    (old : Bar (nextRoots T hn) A.w r K) (nw : Bar (nextRoots T hn) B.w r M)
    (same : (K.reflect A.w.length).start = (M.reflect B.w.length).start)
    (later : (K.reflect A.w.length).start < ((A.s i).reflect A.w.length).start) :
    Gap N A j K := by
  have lt := (reflect_lt (va.bar i hi) old).mp later
  refine ⟨gap.le,?_,?_⟩
  · intro a ha aj
    rcases lt_trichotomy a i with ai|rfl|ia
    · exact (va.lt _ _ ha hi ai).trans lt
    · exact lt
    · apply (reflect_lt (va.bar a ha) old).mp
      rw [same,(e.right a ha ia).same]
      exact (reflect_lt (vb.bar a ha) nw).mpr (gap.left a ha aj)
  · intro a ha ja
    apply (reflect_lt old (va.bar a ha)).mp
    rw [same,(e.right a ha (by omega)).same]
    exact (reflect_lt nw (vb.bar a ha)).mpr (gap.right a ha ja)

private theorem adjacent_insert (hi : On N i) (fresh : i ∉ s) :
    adjacent N (insert i s) j = adjacent N s j + (if i = j ∨ i = j+1 then 1 else 0) := by
  by_cases a : i = j
  · subst i
    simp [adjacent,sideCount,fresh,hi]
    omega
  by_cases b : i = j+1
  · subst i
    simp [adjacent,sideCount,fresh,hi]
  · simp [adjacent,sideCount,a,Ne.symm a,b,Ne.symm b]

private theorem charged (hi : On N i) (fresh : i ∉ s)
    (h : K.width ≤ (51 + 21 * adjacent N s j) * r)
    (gain : M.width < K.width + 21*r)
    (fixed : i ≠ j → i ≠ j+1 → K.width = M.width) :
    M.width ≤ (51 + 21 * adjacent N (insert i s) j) * r := by
  rw [adjacent_insert hi fresh]
  split
  · rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,Nat.add_mul]
    omega
  · next miss =>
    rw [Nat.add_zero,← fixed (fun a => miss (.inl a)) (fun a => miss (.inr a))]
    exact h

/-- An unturned site can change the estimate only in one of its two
adjacent gaps. The argument for the opposite direction uses reflected
coordinates but leaves the original list indices unchanged. -/
theorem Coverage.next227 (h : Coverage (nextRoots T hn) N s A)
    (va : Valid227 T hn N p s A) (vb : Valid227 T hn N p (insert i s) B)
    (e : Step T D hn N p i A B) (sel : D.Rel = Selection.nextRel T k)
    (hi : On N i) (fresh : i ∉ s) : Coverage (nextRoots T hn) N (insert i s) B := by
  constructor
  intro j r M bar gap
  by_cases big : 51*r ≤ M.width
  case neg =>
    exact (le_of_not_ge big).trans (Nat.mul_le_mul_right _ (by omega))
  rcases lt_or_ge j i with ji|ij
  · obtain ⟨K,old,same,early,gain⟩ := pull_front sel e.side bar (gap.right i hi ji) big
    have before := old_gap_left va e hi gap ji same early
    apply charged hi fresh (h.tight old before) gain
    intro _ far
    have hj : On N (i-1) := ⟨by omega,by have := hi.2;omega⟩
    exact protected_front sel e.side (va.bar _ hj) old bar
      (before.right _ hj (by omega)) (va.lt _ _ hj hi (by omega))
      (va.reserve.right_guard va.toOrdered hj hi fresh (by have := hj.1;omega)) same
  · have right := (reflect_lt (vb.bar _ hi) bar).mpr (gap.left _ hi ij)
    obtain ⟨L,back,same,early,gain⟩ :=
      pull_front sel (e.side.mirror sel) (bar.mirror sel) right big
    let K := L.reflect A.w.length
    have old : Bar (nextRoots T hn) A.w r K := by
      have rev := back.mirror sel
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
      exact rev
    have rev : K.reflect A.w.length = L := by
      have bound := back.bound
      rw [FreeGroup.invRev_length] at bound
      exact Span.refl_twice bound
    have before := old_gap_right va vb e hi gap ij old bar (by rw [rev];exact same)
      (by rw [rev];exact early)
    apply charged hi fresh (h.tight old before) gain
    intro far _
    have hj : On N (i+1) := ⟨Nat.succ_pos _,by have := gap.le;omega⟩
    have first := (reflect_lt (va.bar _ hj) old).mpr (before.left _ hj (by omega))
    rw [rev] at first
    have second := (reflect_lt (va.bar _ hi) (va.bar _ hj)).mpr
      (va.lt _ _ hi hj (Nat.lt_succ_self _))
    exact protected_front (K:=L) (M:=M.reflect B.w.length) sel (e.side.mirror sel)
      ((va.bar _ hj).mirror sel)
      back (bar.mirror sel) first second (by
        rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ hj).bound]
        exact (va.reserve.left_guard va.toOrdered hj hi fresh rfl).imp id
          (fun c => c.mirror (by decide) ((va.bar _ hj).mirror sel))) same

theorem Reach227.coverage (h : Reach227 T D hn N p O s A) (sel : D.Rel = Selection.nextRel T k)
    (initial : Coverage (nextRoots T hn) N ∅ O) :
    Coverage (nextRoots T hn) N s A := by
  induction h with
  | base _ => exact initial
  | turn past hi fresh va step ih => exact ih.next227 past.valid va step sel hi fresh

end Burnside253.Paths.Track
end

-- Burnside253/VertexShift
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Transport of a marked vertex through turns to its left.  The literal
suffix from the cut to the end survives. Hence the old quotient acts on
the cut by exactly the same left multiplier as on the whole word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Square (Span)
open Descending (State)

variable {m n k N j t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O R S : Config m} {Q c : Wd m}

section Literal
variable {A B C H : Wd m} {I J K : Span} {q d e f w : ℕ}

private theorem take_shorter (eq : A.take d = B.take d) (le : e ≤ d) :
    A.take e = B.take e := by
  have h := congrArg (List.take e) eq
  simpa only [List.take_take,Nat.min_eq_left le] using h

/-- Add the two losses, measuring the retained part from the same end. -/
theorem Front.compose (u : Front q d A B I J) (v : Front q e B C J K) (room : d+e ≤ f) :
    Front q f A C I K := by
  obtain ⟨a,b,c,h,hf⟩ := u
  obtain ⟨x,y,z,g,gf⟩ := v
  refine ⟨a.trans x,by omega,by omega,?_,hf.trans gf⟩
  exact (take_shorter h (by omega)).trans (take_shorter g (by unfold Span.stop;omega))

/-- No assumption on the letters in the block is needed.  The parameter
`w` specifies which position after the cut is required to stay in the span. -/
theorem Back.shift (T : TowerFull m n 10 0 (k : ℕ∞)) (b : Back q d A B I J)
    (ia : I.stop ≤ A.length) (jb : J.stop ≤ B.length)
    (cut : Pair.Cut A H Q) (left : I.start+d ≤ Q.length) (right : Q.length+w ≤ I.stop) :
    ∃ Q', Pair.Cut B H Q' ∧ J.start ≤ Q'.length ∧ Q'.length+w ≤ J.stop ∧
      J.stop-Q'.length = I.stop-Q.length ∧
      T.toTower.cls k Q' = T.toTower.cls k B * (T.toTower.cls k A)⁻¹ * T.toTower.cls k Q := by
  obtain ⟨U,word⟩ := cut
  have len := congrArg List.length word
  simp only [List.length_append] at len
  have sub : H++U <:+ A := ⟨Q,by rw [← List.append_assoc,← word]⟩
  have pre := prefix_invRev_of_suffix sub
  have keep := Front.keep b
  rw [Span.end_refl ia] at keep
  have pre' : invRev (H++U) <+: invRev B := by
    apply List.prefix_iff_eq_take.mpr
    exact (List.prefix_iff_eq_take.mp pre).trans (take_shorter keep (by
      rw [FreeGroup.invRev_length,List.length_append];omega))
  obtain ⟨V,hv⟩ := pre'
  have eq := congrArg invRev hv
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev,
    ← List.append_assoc] at eq
  have len' := congrArg List.length eq
  simp only [List.length_append] at len'
  have st : A.length-I.stop = B.length-J.stop := Front.same b
  have loss := Front.loss b
  simp only [Span.width_reflect] at loss
  refine ⟨invRev V,⟨U,eq.symm⟩,?_,by omega,by omega,?_⟩
  · unfold Span.stop at st ia jb right
    omega
  · rw [← eq,word]
    simp only [T.toTower.cls_append]
    group

end Literal

/-- One turn of an earlier mark can only cost the left margin. -/
theorem Step.shift (e : Step T D hn N p j R S)
    (hr : Ordered (nextRoots T hn) N p R) (hs : Ordered (nextRoots T hn) N p S)
    (ht : On N t) (lt : j < t) (cut : Pair.Cut R.w (ten c) Q)
    (left : (R.s t).start+21*p t ≤ Q.length) (right : Q.length+10*p t ≤ (R.s t).stop) :
    ∃ Q', Pair.Cut S.w (ten c) Q' ∧ (S.s t).start ≤ Q'.length ∧
      Q'.length+10*p t ≤ (S.s t).stop ∧ (S.s t).stop-Q'.length = (R.s t).stop-Q.length ∧
      T.toTower.cls k Q' = T.toTower.cls k S.w * (T.toTower.cls k R.w)⁻¹ * T.toTower.cls k Q :=
  Back.shift T (e.right t ht lt) (hr.bar t ht).bound (hs.bar t ht).bound cut
    (by unfold cost;split <;> omega) right

namespace Cube
variable (g : Cube T D hn N p O) {x y : State}

/-- An arbitrary set of distinct turns to the left costs at most
21 periods in total. Only the immediate neighbour can spend them. -/
theorem back_left {x y : State} (ht : On N t)
    (mono : ∀ j, On N j → x j = true → y j = true)
    (fixed : ∀ j, On N j → t ≤ j → x j = y j) :
    Back (p t) (if x (t-1) = y (t-1) then 0 else 21*p t)
      (g.v x).w (g.v y).w ((g.v x).s t) ((g.v y).s t) := by
  by_cases h : ∃ j, On N j ∧ x j = false ∧ y j = true
  · obtain ⟨j,hj,low,high⟩ := h
    have lt : j < t := by
      by_contra! bad
      rw [fixed j hj bad,high] at low
      contradiction
    let z := Function.update y j false
    have lo : ∀ i, On N i → x i = true → z i = true := by
      intro i hi e
      have ne : i ≠ j := by intro eq;rw [eq,low] at e;contradiction
      rw [show z i = y i from Function.update_of_ne ne ..]
      exact mono i hi e
    have same : ∀ i, On N i → t ≤ i → x i = z i := by
      intro i hi ge
      rw [show z i = y i from Function.update_of_ne (by omega) ..]
      exact fixed i hi ge
    have last := g.pair hj y
    rw [← high,Function.update_eq_self] at last
    have prev := back_left (x:=x) (y:=z) ht lo same
    apply Front.compose prev (last.right t ht lt)
    by_cases near : j+1 = t
    · simp [cost,near,show t-1=j by omega,z,low,high]
    · simp [cost,near,z,Function.update_of_ne (show t-1 ≠ j by omega)]
  · have eq : g.v x = g.v y := by
      apply g.agree
      intro i hi
      cases a : x i with
      | true => exact (mono i hi a).symm
      | false =>
        cases b : y i with
        | false => rfl
        | true => exact (h ⟨i,hi,a,b⟩).elim
    rw [eq]
    exact ⟨rfl,Nat.le_add_right _ _,Nat.le_add_right _ _,rfl,rfl⟩
termination_by (active N y).card
decreasing_by
  rw [active_minus]
  exact Finset.card_erase_lt_of_mem (mem_active.mpr ⟨hj,high⟩)

/-- Move a retained vertex from a partial state to its completion on
the left. There is no restriction on the order of the left turns. -/
theorem shift (ht : On N t)
    (mono : ∀ j, On N j → x j = true → y j = true)
    (fixed : ∀ j, On N j → t ≤ j → x j = y j)
    (cut : Pair.Cut (g.v x).w (ten c) Q)
    (left : ((g.v x).s t).start+21*p t ≤ Q.length)
    (right : Q.length+10*p t ≤ ((g.v x).s t).stop) :
    ∃ Q', Pair.Cut (g.v y).w (ten c) Q' ∧ ((g.v y).s t).start ≤ Q'.length ∧
      Q'.length+10*p t ≤ ((g.v y).s t).stop ∧
      ((g.v y).s t).stop-Q'.length = ((g.v x).s t).stop-Q.length ∧
      T.toTower.cls k Q' = T.toTower.cls k (g.v y).w *
        (T.toTower.cls k (g.v x).w)⁻¹ * T.toTower.cls k Q :=
  Back.shift T (g.back_left ht mono fixed) ((g.valid x).bar t ht).bound
    ((g.valid y).bar t ht).bound cut (by split <;> omega) right

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/VertexCorrection
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Old and new classes of the correction made by the turns to
the left of a cut. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (State)
variable {m n k N i j r q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {x : State} {O A B : Config m} {L a U : Wd m}
local notation "cv" => T.toTower.cls k

theorem Step.jump_eq (e : Step T D hn N p i A B) :
    cv B.w = jump (cv (A.pre i)) (cv (A.phase p i) ^ n) true * cv A.w := by
  obtain ⟨L,V,R,b,S,X,G,Y,h,f,per,u,v,st,_⟩ := e.side
  obtain ⟨pre,ph⟩ := Config.at_ready h u st per
  rw [pre,ph,u,v,← f.result,Diamond.leftClass T L V R S,h.eq,T.toTower.cls_pow]
  rfl

theorem Reach.value {s : Finset ℕ} (sel : D.Rel = Selection.nextRel T k)
    (h : Reach T D hn N p O s A) : (setData T D).toTower.cls (k+1) A.w = (setData T D).toTower.cls (k+1) O.w := by
  induction h with
  | base => rfl
  | turn _ _ _ _ e ih =>
    obtain ⟨L,V,R,b,S,X,G,Y,h,f,_,u,v,_⟩ := e.side
    exact (insert_class sel (forget (c:=n)
      ⟨L,V,R,b,S,u,h.root,h.maximal,h.eq,by simp,f.result.trans v.symm⟩)).trans ih

def fromIndex (x : State) (i : ℕ) : State := fun j => if i ≤ j then x j else false

theorem active_after {t : ℕ} (h : t ∈ active N (fromIndex x i)) : i ≤ t := by
  by_contra! lt
  have e := (mem_active.mp h).2
  simp [fromIndex,lt.not_ge] at e

namespace Cube
variable (g : Cube T D hn N p O)

noncomputable def corr (x : State) (i : ℕ) :=
  cv (g.v x).w * (cv (g.v (fromIndex x i)).w)⁻¹

theorem corr_next (x : State) (hi : On N i) :
    (g.corr x i)⁻¹ * g.corr x (i+1) =
      jump (cv (O.pre i)) (cv (O.phase p i)^n) (x i) := by
  have eq : fromIndex x i = Function.update (fromIndex x (i+1)) i (x i) := by
    ext j
    by_cases e : j=i
    · subst j;simp [fromIndex]
    · rw [Function.update_of_ne e]
      simp only [fromIndex,show i+1 ≤ j ↔ i ≤ j by omega]
  have ini : fromIndex x (i+1) i = false := by simp [fromIndex]
  unfold corr
  rw [eq]
  cases st : x i with
  | false =>
    rw [← ini,Function.update_eq_self,inv_mul_cancel,ini]
    rfl
  | true =>
    obtain ⟨pre,ph⟩ := g.past_phase (x:=fromIndex x (i+1)) hi
      (fun _ h => active_after h)
    rw [(g.next hi ini).jump_eq,← pre,← ph]
    group

theorem retained11 (x : State) (hi : On N i) :
    ∃ Q, Pair.Cut (g.v x).w (signedRoot (O.phase p i) (x i)) Q ∧
      ((g.v x).s i).start ≤ Q.length ∧ Q.length+p i ≤ ((g.v x).s i).stop ∧
      cv Q = g.corr x i * cv (O.pre i) * cv (offset (O.phase p i) (x i)) := by
  obtain ⟨P,h,l,r,u⟩ := g.seed (x:=fromIndex x i) hi (fun _ => active_after)
  have back := g.back_left (x:=fromIndex x i) (y:=x) hi
    (fun j _ e => by unfold fromIndex at e; split at e <;> simp_all)
    (fun j _ hj => by simp [fromIndex,hj])
  obtain ⟨Q,cut,ql,qr,_,v⟩ := Back.shift T back ((g.valid _).bar i hi).bound
    ((g.valid x).bar i hi).bound h (by split <;> omega) r
  simp only [fromIndex,le_refl,ite_true] at u cut
  refine ⟨Q,cut,ql,qr,?_⟩
  rw [v,u,← mul_assoc]
  rfl

theorem retained (x : State) (hi : On N i) :
    ∃ Q, Pair.Cut (g.v x).w (signedRoot (O.phase p i) (x i)) Q ∧
      cv Q = g.corr x i * cv (O.pre i) * cv (offset (O.phase p i) (x i)) := by
  obtain ⟨Q,h,_,_,eq⟩ := g.retained11 x hi
  exact ⟨Q,h,eq⟩
end Cube
end Burnside253.Paths.Track
end

-- Burnside253/TrackFrame
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The two-coordinate form of the table is a theorem about actual
widths in all states. No choice of tie priorities is assumed. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
open Descending (State SetB)
def Cube.mark {O : Config m} (g : Cube T D hn N p O) (x : State) (i j : ℕ) : Prop :=
  Marked (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) j

namespace Cube
variable {O : Config m} (g : Cube T D hn N p O)

theorem updL (hi : On N i) (l b r u : Bool) :
    Function.update (patch i l b r) (i-1) u = patch i u b r := by
  have := hi.1
  funext j
  by_cases h : j = i-1
  · simp [patch,h,show i-1 ≠ i by omega]
  · simp [patch,h]

theorem updR (i : ℕ) (l b r u : Bool) :
    Function.update (patch i l b r) (i+1) u = patch i l b u := by
  funext j
  by_cases h : j = i+1
  · simp [patch,h,show i+1 ≠ i-1 by omega]
  · simp [patch,h]

theorem base_patch (i : ℕ) : patch i false false false = zero := by
  funext j; simp [patch,zero]

theorem flatL (off : ¬On N (i-1)) (b r : Bool) :
    g.v (patch i false b r) = g.v (patch i true b r) := by
  apply g.agree;intro j hj
  have ne : j ≠ i-1 := by rintro rfl;contradiction
  simp [patch,ne]

theorem flatR (off : ¬On N (i+1)) (l b : Bool) :
    g.v (patch i l b false) = g.v (patch i l b true) := by
  apply g.agree;intro j hj
  have ne : j ≠ i+1 := by rintro rfl;contradiction
  simp [patch,ne]

theorem additive (hi : On N i) (b : Bool) :
    g.w (patch i true b true) i + g.w (patch i false b false) i =
    g.w (patch i true b false) i + g.w (patch i false b true) i := by
  by_cases hl : On N (i-1)
  swap
  · unfold w;rw [g.flatL hl b true,g.flatL hl b false,add_comm]
  by_cases hr : On N (i+1)
  swap
  · unfold w;rw [g.flatR hr true b,g.flatR hr false b]
  have pos := hi.1
  have left (r : Bool) : patch i false b r (i-1) = false := by simp [patch,show i-1 ≠ i by omega]
  have right (l : Bool) : patch i l b false (i+1) = false := by simp [patch,show i+1 ≠ i-1 by omega]
  have l (r : Bool) := g.next hl (left r)
  have r (l : Bool) := g.next hr (right l)
  simp only [updL hi] at l
  simp only [updR] at r
  have f := active_plus hl (left false)
  have e (u : Bool) := active_plus hr (right u)
  simp only [updL hi] at f
  simp only [updR] at e
  have vb := g.valid (patch i true b false)
  have vc := g.valid (patch i false b true)
  have ve := g.valid (patch i true b true)
  rw [f] at vb
  rw [e] at vc
  rw [e,f] at ve
  exact g.rules.cross (g.valid _) vb vc ve (l false) (r false) (r true) (l true)
    hl hr (by simp [left]) (by simp [right]) hi (by omega) (by omega)

open scoped Classical in
noncomputable def entryFrame (i : ℕ) (tie : SetB → SetB → Bool) : Marks.Frame where
  leftSelf := 0
  rightSelf := -(g.w (patch i false true false) i : ℤ)
  leftNeighbour b := if b then
    (g.w (patch i true b false) i : ℤ) - g.w (patch i false b false) i
    else (g.w (patch i false b false) i : ℤ) - g.w (patch i true b false) i
  rightNeighbour b := if b then -(g.w (patch i false b true) i : ℤ)
    else (g.w (patch i false b true) i : ℤ)
  tie := tie
  bonus := decide (n = 191)
  tag l b r := decide (g.mark (patch i l b r) i 85)

theorem frame_width (hi : On N i) (a : Square.Label m) (size : a.width = (O.s i).width)
    (tie : SetB → SetB → Bool) (l b r : Bool) :
    (g.entryFrame i tie).F a l b r = (g.w (patch i l b r) i : ℤ) := by
  have base : g.w (patch i false false false) i = a.width := by
    rw [base_patch,w,g.start,size]
  have u := g.additive hi false
  have v := g.additive hi true
  cases l <;> cases b <;> cases r <;>
    simp only [entryFrame,Marks.Frame.F,Marks.Frame.left,Marks.Frame.right,
      Bool.false_eq_true,↓reduceIte] <;> omega

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/CornerCube
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Every Boolean state of the chain is realized, independently of the
order of the turns. The unturned readings keep more than 31 periods
of complementary space. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
section vertices
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
open Descending (State)
variable {O : Config m} {x y : State}

structure Cube227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) (O : Config m) where
  rules : Rules227 T D hn N p
  v : State → Config m
  reach : ∀ x, Reach227 T D hn N p O (active N x) (v x)

namespace Cube227
variable (g : Cube227 T D hn N p O)

noncomputable def make (R : Rules227 T D hn N p) (h : Valid227 T hn N p ∅ O) :
    Cube227 T D hn N p O :=
  let ex := fun (x : State) => R.reach (s:=active N x) h (fun _ e => (mem_active.mp e).1)
  ⟨R,fun x => (ex x).choose,fun x => (ex x).choose_spec⟩

theorem valid (x : State) : Valid227 T hn N p (active N x) (g.v x) := (g.reach x).valid

theorem start : g.v zero = O := by
  have h := g.reach zero
  rw [active_zero] at h
  have init {s : Finset ℕ} {A} (h : Reach227 T D hn N p O s A) : Valid227 T hn N p ∅ O := by
    induction h with
    | base b => exact b
    | turn _ _ _ _ _ ih => exact ih
  exact h.unique g.rules (.base (init h))

theorem agree (hx : ∀ i, On N i → x i = y i) : g.v x = g.v y := by
  have eq : active N x = active N y := by
    ext i
    simp only [mem_active]
    by_cases hi : On N i
    · rw [hx _ hi]
    · simp [hi]
  have h := g.reach x
  rw [eq] at h
  exact h.unique g.rules (g.reach _)

theorem next (hi : On N i) (hx : x i = false) :
    Step T D hn N p i (g.v x) (g.v (Function.update x i true)) := by
  have ni : i ∉ active N x := by simp [hx]
  obtain ⟨B,vb,e⟩ := g.rules.advance (g.valid x) hi ni
  have h := g.reach (Function.update x i true)
  rw [active_plus hi hx] at h
  have eq := h.unique g.rules (.turn (g.reach x) hi ni vb e)
  rw [eq];exact e

theorem pair (hi : On N i) (x : State) :
    Step T D hn N p i (g.v (Function.update x i false)) (g.v (Function.update x i true)) := by
  simpa only [Function.update_idem] using
    g.next (x:=Function.update x i false) hi (Function.update_self ..)

def w (x : State) (i : ℕ) : ℕ := ((g.v x).s i).width

theorem far (hi : On N i) (hj : On N j) (away : j+1 < i ∨ i+1 < j)
    (x : State) : g.w (Function.update x j false) i = g.w (Function.update x j true) i := by
  have e := g.pair hj x
  unfold w
  rcases away with lt|gt
  · have h := e.right i hi (by omega)
    have a := Front.loss h
    have b := Front.gain h
    simp only [cost,ite_eq_right (show j+1 ≠ i by omega),Span.width_reflect] at a b
    omega
  · have h := e.left i hi (by omega)
    have a := h.loss
    have b := h.gain
    simp only [cost,ite_eq_right (show i+1 ≠ j by omega)] at a b
    omega

open Cube (patch updL updR base_patch)
theorem reduce (hi : On N i) (x : State) :
    g.w x i = g.w (patch i (x (i-1)) (x i) (x (i+1))) i := by
  by_cases h : ∃ j ∈ active N x, j+1 < i ∨ i+1 < j
  · obtain ⟨j,mj,away⟩ := h
    obtain ⟨hj,hx⟩ := mem_active.mp mj
    have eq := g.far hi hj away x
    rw [← hx,Function.update_eq_self] at eq
    rw [← eq,reduce hi (Function.update x j false)]
    rw [Function.update_of_ne (show i-1 ≠ j by omega),Function.update_of_ne (show i ≠ j by omega),
      Function.update_of_ne (show i+1 ≠ j by omega)]
  · have same : g.v x = g.v (patch i (x (i-1)) (x i) (x (i+1))) := by
      apply g.agree
      intro j hj
      simp only [patch]
      split_ifs with e f d
      · rw [e]
      · rw [f]
      · rw [d]
      by_contra! bad
      have y : x j = true := by cases k : x j <;> simp_all
      exact h ⟨j,mem_active.mpr ⟨hj,y⟩,by omega⟩
    exact congrArg (fun v => (v.s i).width) same
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mj


open Descending (SetB)
theorem flatL (off : ¬On N (i-1)) (b r : Bool) :
    g.v (patch i false b r) = g.v (patch i true b r) := by
  apply g.agree;intro j hj
  have ne : j ≠ i-1 := by rintro rfl;contradiction
  simp [patch,ne]

theorem flatR (off : ¬On N (i+1)) (l b : Bool) :
    g.v (patch i l b false) = g.v (patch i l b true) := by
  apply g.agree;intro j hj
  have ne : j ≠ i+1 := by rintro rfl;contradiction
  simp [patch,ne]

theorem additive (hi : On N i) (b : Bool) :
    g.w (patch i true b true) i + g.w (patch i false b false) i =
    g.w (patch i true b false) i + g.w (patch i false b true) i := by
  by_cases hl : On N (i-1)
  swap
  · unfold w;rw [g.flatL hl b true,g.flatL hl b false,add_comm]
  by_cases hr : On N (i+1)
  swap
  · unfold w;rw [g.flatR hr true b,g.flatR hr false b]
  have pos := hi.1
  have left (r : Bool) : patch i false b r (i-1) = false := by simp [patch,show i-1 ≠ i by omega]
  have right (l : Bool) : patch i l b false (i+1) = false := by simp [patch,show i+1 ≠ i-1 by omega]
  have l (r : Bool) := g.next hl (left r)
  have r (l : Bool) := g.next hr (right l)
  simp only [updL hi] at l
  simp only [updR] at r
  have f := active_plus hl (left false)
  have e (u : Bool) := active_plus hr (right u)
  simp only [updL hi] at f
  simp only [updR] at e
  have vb := g.valid (patch i true b false)
  have vc := g.valid (patch i false b true)
  have ve := g.valid (patch i true b true)
  rw [f] at vb
  rw [e] at vc
  rw [e,f] at ve
  exact g.rules.cross (g.valid _) vb vc ve (l false) (r false) (r true) (l true)
    hl hr (by simp [left]) (by simp [right]) hi (by omega) (by omega)

def mark (x : State) (i j : ℕ) : Prop :=
  Marked (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) j

open Classical in
noncomputable def entryFrame (i : ℕ) (tie : SetB → SetB → Bool) : Marks.Frame where
  leftSelf := 0
  rightSelf := -(g.w (patch i false true false) i : ℤ)
  leftNeighbour b := if b then
    (g.w (patch i true b false) i : ℤ) - g.w (patch i false b false) i
    else (g.w (patch i false b false) i : ℤ) - g.w (patch i true b false) i
  rightNeighbour b := if b then -(g.w (patch i false b true) i : ℤ)
    else (g.w (patch i false b true) i : ℤ)
  tie := tie
  bonus := decide (n = 191)
  tag l b r := decide (g.mark (patch i l b r) i 85)

theorem frame_width (hi : On N i) (a : Square.Label m) (size : a.width = (O.s i).width)
    (tie : SetB → SetB → Bool) (l b r : Bool) :
    (g.entryFrame i tie).F a l b r = (g.w (patch i l b r) i : ℤ) := by
  have base : g.w (patch i false false false) i = a.width := by
    rw [base_patch,w,g.start,size]
  have u := g.additive hi false
  have v := g.additive hi true
  cases l <;> cases b <;> cases r <;>
    simp only [entryFrame,Marks.Frame.F,Marks.Frame.left,Marks.Frame.right,
      Bool.false_eq_true,↓reduceIte] <;> omega


theorem turn_room (x : State) (hi : On N i) (hx : x i = false) :
    g.w x i + 31*p i < n*p i :=
  (g.valid x).reserve.turn_room (g.valid x).toOrdered hi (by simp [hx])

theorem covered (ix : Index (nextRoots T hn) N p O) (x : State) :
    Coverage (nextRoots T hn) N (active N x) (g.v x) :=
  (g.reach x).coverage g.rules.selected ix.coverage

include g in
theorem unique (s : Finset ℕ) (on : ∀ i ∈ s, On N i) :
    ∃! A, Reach227 T D hn N p O s A := by
  have init := g.valid zero
  rw [active_zero,g.start] at init
  obtain ⟨A,h⟩ := g.rules.reach init on
  exact ⟨A,h,fun _ other => other.unique g.rules h⟩

end Cube227
end vertices

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}

/-- For example, offset 81 suffices at exponent 225 for the entire
cube, including commutation and the control of untracked readings. -/
theorem geometric_band {W : Wd m} {q : ℕ} (bound : q+144 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D q W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧
      Index (nextRoots T (by omega)) N p O ∧ Nonempty (Cube227 T D (by omega) N p O) := by
  obtain ⟨N,p,O,e,v,_,ix⟩ := initial_band bound sel hx
  exact ⟨N,p,O,e,ix,⟨Cube227.make (rules227 sel) v⟩⟩

theorem geometric227 {W : Wd m} (bound : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧
      Index (nextRoots T (by omega)) N p O ∧ Nonempty (Cube227 T D (by omega) N p O) :=
  geometric_band (q:=83) bound sel hx

end Burnside253.Paths.Track
end
