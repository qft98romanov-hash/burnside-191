module
public import Stage09
public import Stage12
public import Stage13
public import Stage14
public import Stage15
public import Stage16
public import Stage18
public import Stage19
public import Stage20

@[expose] public section

-- Burnside253/RichGap
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! A newly visible mark must have at least one exposed active neighbour.
A protecting run on each active side makes this impossible. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span Rich)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
    {O : Config m} {M : Span} {X : Wd m}

theorem rich_iff_mark : Rich F X r M ↔ Marked F X r M 45 := by
  constructor <;> rintro ⟨x,c,rfl,h,w⟩ <;> exact ⟨x,c,rfl,h,w⟩

end Burnside253.Paths.Track
end

-- Burnside253/NextBudgetSwitch
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The first inequality of the gap budget, with simultaneous reversal
of the long active endpoints. We keep the extra letters from strict coverage. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
open Descending (State)

variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x a b : State}

/-- At the two ends of a gap we count an active endpoint only if
it is not separated from the target by a different output site. -/
def InCut (N M : ℕ) (W Y : Config m) (j t : ℕ) :=
  On M t ∧ Gap N W j (Y.s t)

open scoped Classical in
noncomputable def gapCharge (N M : ℕ) (W Y : Config m) (j t : ℕ) (s : Finset ℕ) : ℕ :=
  (if ∃ u, InCut N M W Y j u ∧ u < t then 0 else sideCount N s j) +
  (if ∃ v, InCut N M W Y j v ∧ t < v then 0 else sideCount N s (j+1))

theorem InCut.between {W : Config m} {F : Roots (Fin m × Bool)}
    (hu : InCut N M W Y j u) (hv : InCut N M W Y j v) (ord : Ordered F M q Y)
    (l : u ≤ t) (r : t ≤ v) : InCut N M W Y j t := by
  have ht : On M t := ⟨lt_of_lt_of_le hu.1.1 l,r.trans hv.1.2⟩
  refine ⟨ht,hu.2.le,?_,?_⟩
  · intro i hi le
    rcases l.eq_or_lt with rfl|lt
    · exact hu.2.left _ hi le
    exact (hu.2.left _ hi le).trans (ord.lt _ _ hu.1 ht lt)
  · intro i hi gt
    rcases r.eq_or_lt with rfl|lt
    · exact hv.2.right _ hi gt
    exact (ord.lt _ _ ht hv.1 lt).trans (hv.2.right _ hi gt)

theorem InCut.missing {W : Config m} (h : InCut N M W Y j t) :
    Missing N M W Y t := by
  refine ⟨h.1,?_⟩
  intro i pair
  rcases le_or_gt i j with le|gt
  · exact (h.2.left _ pair.1 le).ne pair.2.2
  exact (h.2.right _ pair.1 gt).ne pair.2.2.symm

theorem InCut.unturned {W : Config m} (h : InCut N M W Y j t)
    (bits : MatchBits N M W Y a b) : t ∉ active M b := by
  intro act
  obtain ⟨i,hit⟩ := bits.2.2 t h.1 (mem_active.mp act).2
  exact h.missing.2 _ hit

/-- Active images which have fallen below the threshold of the output list. -/
def Cube.shortActive (g : Cube T D hn N p O) (x : State) :=
  (active N x).filter fun i => g.w x i < 51*p i

theorem Cube.mem_shortActive :
    i ∈ g.shortActive x ↔ (On N i ∧ x i = true) ∧ g.w x i < 51*p i := by
  simp [Cube.shortActive]

open scoped Classical in
noncomputable def Cube.unmarkedActive (g : Cube T D hn N p O) (x : State) :=
  (active N x).filter fun i => ¬Square.Rich (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i)

theorem Cube.mem_unmarkedActive :
    i ∈ g.unmarkedActive x ↔ (On N i ∧ x i = true) ∧
      ¬Square.Rich (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) := by
  simp [Cube.unmarkedActive]

theorem Cube.unmarked_short : g.unmarkedActive x ⊆ g.shortActive x := by
  intro i hi
  obtain ⟨a,b⟩ := Cube.mem_unmarkedActive.mp hi
  exact Cube.mem_shortActive.mpr ⟨a,lt_of_not_ge (fun h => b (rich_iff_mark.mpr (Marked.of_long ((g.valid x).bar _ a.1) (by unfold Cube.w at h;omega))))⟩


open scoped Classical in
noncomputable def Cube.unseen (g : Cube T D hn N p O) (x : State) (M : ℕ) (Y : Config m) :=
  (active N x).filter fun i => ∀ v, ¬MatchSites N M (g.v x) Y i v

theorem Cube.mem_unseen :
    i ∈ g.unseen x M Y ↔ (On N i ∧ x i = true) ∧ ∀ v, ¬MatchSites N M (g.v x) Y i v := by
  simp [Cube.unseen]

namespace Contact
variable (c : Contact g f x)
include c

theorem unseen_short (iy : Index (nextRoots T hn) M q Y) :
    g.unseen x M Y ⊆ g.shortActive x := by
  intro i mem
  obtain ⟨act,absent⟩ := Cube.mem_unseen.mp mem
  refine Cube.mem_shortActive.mpr ⟨act,lt_of_not_ge fun big => ?_⟩
  have bar := (g.valid x).bar i act.1
  rw [c.word] at bar
  have full := Marked.of_long (j:=50) bar big
  obtain ⟨v,hv,e,_⟩ := iy.essential (rich_iff_mark.mpr (full.weaken (d:=5))) (.inl full)
  exact absent v ⟨act.1,hv,congrArg Span.start e.symm⟩

/-- Reverse all long active images in the prescribed region. -/
theorem retract_active (_iy : Index (nextRoots T hn) M q Y) (region : ℕ → Prop) :
    ∃ a b : State, MatchBits N M (g.v x) Y a b ∧
      (∀ v, b v = true ↔ ∃ i, MatchSites N M (g.v x) Y i v ∧ region i ∧ x i = true) ∧
      (∀ i, region i → (i ∈ active N (renameBits x a) ↔ i ∈ g.unseen x M Y)) := by
  classical
  let R := MatchSites N M (g.v x) Y
  let b : State := fun v => decide (∃ i, R i v ∧ region i ∧ x i = true)
  have crit v : b v = true ↔ ∃ i, R i v ∧ region i ∧ x i = true := decide_eq_true_iff
  obtain ⟨a,bits⟩ := MatchBits.of_right (A:=g.v x) (N:=N) (b:=b) f.pin_start
    (fun v _ bit => by obtain ⟨i,h,_⟩ := (crit _).mp bit; exact ⟨_,h⟩)
  refine ⟨a,b,bits,crit,?_⟩
  intro i hi
  rw [mem_active,Cube.mem_unseen]
  by_cases on : On N i
  swap
  · simp [on]
  by_cases big : ∃ v, R i v
  · obtain ⟨v,pair⟩ := big
    have neg : ¬ (∀ v, ¬MatchSites N M (g.v x) Y i v) := fun no => no v pair
    have aeq : a i = x i := by
      rw [bits.1 i v pair]
      apply Bool.eq_iff_iff.mpr
      rw [crit]
      constructor
      · rintro ⟨i',h,_,e⟩
        rw [MatchSites.left_unique pair h (g.valid x).toOrdered,e]
      exact fun h => ⟨i,pair,hi,h⟩
    simp [renameBits,aeq,neg]
    intro _; cases x i <;> rfl
  · have aeq : a i = false := by
      cases b' : a i
      · rfl
      obtain ⟨v,h⟩ := bits.2.1 _ on b'
      exact False.elim (big ⟨v,h⟩)
    have no : ∀ v, ¬MatchSites N M (g.v x) Y i v := fun v h => big ⟨v,h⟩
    simp [renameBits,aeq,no]
    intro _; cases x i <;> rfl

end Contact
end Burnside253.Paths.Track
end

-- Burnside253/CoreShield
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! A 45-period reading shielded from all the active turns is either
registered or touches another long reading at one of its two ends. -/
namespace Burnside253.Paths.Track.Cut49
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k r a b d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {X Y : Wd m} {I H J J' K M : Span}

/-- An intervening reading of length at least 45 periods. -/
def Rail (F : Roots (Fin m × Bool)) (X : Wd m) (M J : Span) : Prop :=
  ∃ a I, Bar F X a I ∧ M.start < I.start ∧ I.start < J.start ∧ Marked F X a I 45

theorem Rail.mirror (h : Rail (nextRoots T hn) X M J)
    (sel : D.Rel = Selection.nextRel T k)
    (m : Bar (nextRoots T hn) X r M) (j : Bar (nextRoots T hn) X b J) :
    Rail (nextRoots T hn) (invRev X) (J.reflect X.length) (M.reflect X.length) := by
  obtain ⟨_,_,i,l,u,sz⟩ := h
  exact ⟨_,_,i.mirror sel,(reflect_lt i j).mpr u,(reflect_lt m i).mpr l,sz.mirror (by decide) (i.mirror sel)⟩

theorem Rail.protect (h : Rail (nextRoots T hn) Y M J')
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b X Y J J')
    (mk : Marked (nextRoots T hn) Y r M 45) :
    Marked (nextRoots T hn) X r M 45 ∧ M.start < J.start := by
  obtain ⟨_,_,i,l,u,sz⟩ := h
  have m := of49 mk
  have wd := sz.width
  obtain ⟨old,lt⟩ := protected_front sel ed i m l u (by omega)
  exact ⟨Marked.unchanged sel ed m (l.trans u) old mk,lt⟩

/-- Transport the condition defining a compulsory 45-period occurrence.
A second occurrence between the target and the pivot prevents a large
contact from disappearing in the forward direction. -/
theorem Rail.essential (h : Rail (nextRoots T hn) Y M J')
    (mix : PairMix T) (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (mk : Marked (nextRoots T hn) X r M 45)
    (newM : Marked (nextRoots T hn) Y r M 45)
    (ess : Essential (nextRoots T hn) Y r M) : Essential (nextRoots T hn) X r M := by
  obtain ⟨d,K,newK,l,u,guard⟩ := h
  have sz := guard.width
  obtain ⟨H,oldK,same,lt,gain,full⟩ := Marked.pull sel ed newK u sz
  have order : M.start < H.start := l.trans_eq same.symm
  have oldM := of49 mk
  rcases ess with yes|clean
  · exact .inl (Marked.unchanged sel ed (of49 newM) (l.trans u) oldM yes)
  right
  intro a I mark rich45
  have tag := rich_iff_mark.mp rich45
  constructor
  · intro early
    obtain ⟨new,front⟩ := Corner.prefix_far ed sel mark oldM early (order.trans lt)
      (.inr (mk.weaken (d:=15)))
    have tag' := tag.copy_front new rfl (Marked.take_prefix front.full front.same)
      (by have := tag.width;omega) le_rfl
    exact (clean _ _ new (rich_iff_mark.mpr tag')).1 early
  intro early
  have room : 21*d + H.contact J ≤ H.width := by
    have hit := (oldK.contact (ed.bars sel hn).1 lt).1
    by_cases wide : K.width ≤ H.width
    · omega
    have bound := (cross_two mix ed sel oldK newK lt u same
      (fun i hi => (full _ (by omega)).symm)).1
    unfold Span.contact Span.stop at *
    omega
  rcases lt_or_ge I.start H.start with ltI|eq
  · obtain ⟨new,front⟩ := Corner.prefix_far ed sel mark oldK ltI lt (.inl room)
    have tag' := tag.copy_front new rfl (Marked.take_prefix front.full front.same)
      (by have := tag.width;omega) le_rfl
    exact (clean _ _ new (rich_iff_mark.mpr tag')).2 early
  have small := (clean _ _ newK (rich_iff_mark.mpr guard)).2 l
  unfold Span.contact at *
  omega

/-- A guard on the untouched side is unchanged. -/
theorem Rail.earlier (h : Rail (nextRoots T hn) Y I M)
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b X Y J J')
    (mk : Marked (nextRoots T hn) Y r M 45) (lt : M.start < J'.start)
    (same : H.start = I.start) :
    Rail (nextRoots T hn) X H M := by
  obtain ⟨_,_,bar,before,after,sz⟩ := h
  have keep := (protected_marked sel ed (of49 mk) bar after lt
    (mk.weaken (d:=15))).1
  exact ⟨_,_,keep,same.trans_lt before,after,Marked.unchanged sel ed bar (after.trans lt) keep sz⟩

/-- A guard before another registered site is unchanged. -/
theorem Rail.before (h : Rail (nextRoots T hn) Y M I)
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b X Y J J')
    (mid : Bar (nextRoots T hn) X a K)
    (room : 21*a + K.contact J ≤ K.width ∨ Marked (nextRoots T hn) X a K 30)
    (bound : I.start ≤ K.start) (lt : K.start < J.start)
    (lt' : I.start < J'.start) (same : H.start = I.start) :
    Rail (nextRoots T hn) X M H := by
  obtain ⟨d,L,bar,before,after,sz⟩ := h
  obtain ⟨R,old,e,_,_,_⟩ := Marked.pull sel ed bar (after.trans lt') sz.width
  have now := (Corner.prefix_far ed sel old mid ((e.trans_lt after).trans_le bound) lt room).1
  have eq := (now.inject bar e).1
  subst R
  exact ⟨_,_,old,before,after.trans_eq same.symm,Marked.unchanged sel ed bar (after.trans lt') old sz⟩

end Burnside253.Paths.Track.Cut49
end

-- Burnside253/NextBudgetShort
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Sharp estimates and disjointness for the short active endpoints.
There is no separate exceptional-site hypothesis in this cube interface. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
open Descending (State)

variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x : State}

namespace Cube
variable (g : Cube T D hn N p O)

theorem one_margin (hi : On N i) (l b r : Bool) (off : l = false ∨ r = false) :
    g.w (patch i false b false) i ≤ g.w (patch i l b r) i + 21*p i := by
  have pos := hi.1
  rcases off with rfl | rfl
  · cases r
    · omega
    by_cases on : On N (i+1)
    · have e := g.next (x:=patch i false b false) on (by simp [patch,show i+1 ≠ i-1 by omega])
      rw [updR] at e
      simpa only [w,cost,ite_true] using (e.left i hi (Nat.lt_succ_self _)).loss
    rw [w,g.flatR on]
    exact Nat.le_add_right _ _
  · cases l
    · omega
    by_cases on : On N (i-1)
    · have e := g.next (x:=patch i false b false) on (by simp [patch,show i-1 ≠ i by omega])
      rw [updL hi] at e
      simpa only [w,Span.width_reflect,cost,show i-1+1 = i by omega,ite_true] using
        Front.loss (e.right i hi (by omega))
    rw [w,g.flatL on]
    exact Nat.le_add_right _ _

/-- The effect of a single neighbouring turn and the two letters
saved by the complementary turn give an integer form of (8). -/
theorem endpoint_estimate (hit : i ∈ g.shortActive x)
    (eq : g.w (Function.update x (i-1) false) i = g.w x i ∨
          g.w (Function.update x (i+1) false) i = g.w x i) :
    30*p i + 2 ≤ g.w x i ∧ n*p i + 2 ≤ (O.s i).width + g.w x i + 41*p i ∧
      n*p i + 2 < (O.s i).width + 92*p i := by
  obtain ⟨⟨hi,bit⟩,short⟩ := mem_shortActive.mp hit
  have pos := hi.1
  have loss : g.w (patch i false true false) i ≤ g.w x i + 21*p i := by
    rcases eq with h|h
    · rw [←h,g.reduce hi (Function.update x (i-1) false),Function.update_self,
        Function.update_of_ne (show i ≠ i-1 by omega),bit]
      exact g.one_margin hi _ _ _ (.inl rfl)
    · rw [←h,g.reduce hi (Function.update x (i+1) false),Function.update_self,
        Function.update_of_ne (show i ≠ i+1 by omega),bit]
      exact g.one_margin hi _ _ _ (.inr rfl)
  have sum := ((g.pin_step hi).side.cost g.rules.selected).1
  have v := g.valid zero
  rw [g.start,active_zero] at v
  have upper := v.future g.rules.selected hi (by simp) (g.pin_step hi) (g.valid _).toOrdered
  simp only [debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero] at upper
  unfold w at loss
  unfold w at short ⊢
  omega

/-- Two protected flanks make the reading just as long as the
isolated turn, by the exact four-entry identity in the table. -/
theorem two_protected (hi : On N i) (bit : x i = true)
    (left : g.w (Function.update x (i-1) false) i = g.w x i)
    (right : g.w (Function.update x (i+1) false) i = g.w x i) :
    51*p i ≤ g.w x i := by
  have pos := hi.1
  have h := g.additive hi true
  have lower := g.pin_large hi
  rw [g.reduce hi (Function.update x (i-1) false),Function.update_self,
      Function.update_of_ne (show i ≠ i-1 by omega),
      Function.update_of_ne (show i+1 ≠ i-1 by omega),bit] at left
  rw [g.reduce hi (Function.update x (i+1) false),Function.update_self,
      Function.update_of_ne (show i ≠ i+1 by omega),
      Function.update_of_ne (show i-1 ≠ i+1 by omega),bit] at right
  have original := g.reduce hi x
  rw [bit] at original
  cases e : x (i-1) <;> cases d : x (i+1) <;>
    simp only [e,d] at left right original <;> omega

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/NextBudgetCharge
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Sharp estimates and disjointness for the short active endpoints.
There is no separate exceptional-site hypothesis in this cube interface. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
open Descending (State)

variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x : State}


open scoped Classical in
noncomputable def gapEndpoints (N M : ℕ) (W Y : Config m) (j t : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (if (On N j ∧ j ∈ s) ∧ ¬∃ u, InCut N M W Y j u ∧ u < t then {j} else ∅) ∪
  (if (On N (j+1) ∧ j+1 ∈ s) ∧ ¬∃ v, InCut N M W Y j v ∧ t < v then {j+1} else ∅)

open scoped Classical in
noncomputable def charges (N M : ℕ) (W Y : Config m) (s : Finset ℕ) (t : ℕ) : Finset ℕ :=
  s.filter fun i => ∃ j, InCut N M W Y j t ∧ i ∈ gapEndpoints N M W Y j t s

open scoped Classical
variable {W : Config m} {s : Finset ℕ}

theorem gapEndpoints_mem :
    i ∈ gapEndpoints N M W Y j t s ↔
      (i = j ∧ (On N j ∧ j ∈ s) ∧ ¬∃ u, InCut N M W Y j u ∧ u < t) ∨
      (i = j+1 ∧ (On N (j+1) ∧ j+1 ∈ s) ∧ ¬∃ v, InCut N M W Y j v ∧ t < v) := by
  classical
  unfold gapEndpoints
  split_ifs <;> simp_all

theorem gapEndpoints_card :
    (gapEndpoints N M W Y j t s).card = gapCharge N M W Y j t s := by
  classical
  unfold gapEndpoints gapCharge sideCount
  by_cases a : ∃ u, InCut N M W Y j u ∧ u < t <;>
    by_cases b : ∃ v, InCut N M W Y j v ∧ t < v <;>
    simp only [a,b,not_true_eq_false,and_false,not_false_eq_true,and_true,↓reduceIte] <;>
    (try split_ifs) <;> simp [Finset.singleton_union]

theorem InCut.unique_gap (h : InCut N M W Y j t) (h' : InCut N M W Y i t) : j = i := by
  rcases lt_trichotomy j i with lt|eq|gt
  · have on : On N i := ⟨by omega,h'.2.le⟩
    exact ((h.2.right _ on lt).not_gt (h'.2.left _ on le_rfl)).elim
  · exact eq
  · have on : On N j := ⟨by omega,h.2.le⟩
    exact ((h'.2.right _ on gt).not_gt (h.2.left _ on le_rfl)).elim

theorem InCut.charges_eq (h : InCut N M W Y j t) (s : Finset ℕ) :
    charges N M W Y s t = gapEndpoints N M W Y j t s := by
  ext i
  rw [charges,Finset.mem_filter]
  constructor
  · rintro ⟨_,d,hd,mem⟩
    rwa [h.unique_gap hd]
  · intro mem
    refine ⟨?_,j,h,mem⟩
    rcases gapEndpoints_mem.mp mem with ⟨rfl,a,_⟩|⟨rfl,a,_⟩ <;> exact a.2

namespace Contact
variable (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
include c iy

theorem short_front (h : InCut N M (g.v x) Y j t) (on : On N j) :
    g.w (Function.update x (j+1) false) j = g.w x j := by
  have bar := f.pin_start.bar _ h.1
  rw [←c.word] at bar
  exact congrArg Span.width (g.gap_front bar h.2 (by have := iy.width_lower h.1; omega) on)

theorem short_back (h : InCut N M (g.v x) Y j t) (on : On N (j+1)) :
    g.w (Function.update x (j+1-1) false) (j+1) = g.w x (j+1) := by
  have bar := f.pin_start.bar _ h.1
  rw [←c.word] at bar
  have e := congrArg Span.width (g.gap_back bar h.2 (by have := iy.width_lower h.1; omega) on)
  exact e

theorem charge_cost (hit : i ∈ charges N M (g.v x) Y (g.unseen x M Y) t) :
    30*p i + 2 ≤ g.w x i ∧ n*p i + 2 ≤ (O.s i).width + g.w x i + 41*p i ∧
      n*p i + 2 < (O.s i).width + 92*p i := by
  obtain ⟨mem,j,site,atEnd⟩ := Finset.mem_filter.mp hit
  apply g.endpoint_estimate (c.unseen_short iy mem)
  rcases gapEndpoints_mem.mp atEnd with ⟨rfl,a,_⟩|⟨rfl,a,_⟩
  · exact .inr (c.short_front iy site a.1)
  · exact .inl (c.short_back iy site a.1)

theorem charge_unique (h : i ∈ charges N M (g.v x) Y (g.unseen x M Y) t)
    (h' : i ∈ charges N M (g.v x) Y (g.unseen x M Y) u) : t = u := by
  obtain ⟨mem,j,s,a⟩ := Finset.mem_filter.mp h
  obtain ⟨_,k',s',b⟩ := Finset.mem_filter.mp h'
  obtain ⟨⟨on,bit⟩,lt⟩ := Cube.mem_shortActive.mp (c.unseen_short iy mem)
  rcases gapEndpoints_mem.mp a with ⟨eq,_,l⟩|⟨eq,_,l⟩ <;>
    rcases gapEndpoints_mem.mp b with ⟨eq',_,r⟩|⟨eq',_,r⟩
  · have same : j = k' := by omega
    rw [←same] at s' r
    exact le_antisymm (le_of_not_gt (fun h => l ⟨_,s',h⟩)) (le_of_not_gt (fun h => r ⟨_,s,h⟩))
  · subst j
    subst i
    exact (lt.not_ge (g.two_protected on bit (c.short_back iy s' on) (c.short_front iy s on))).elim
  · subst k'
    subst i
    exact (lt.not_ge (g.two_protected on bit (c.short_back iy s on) (c.short_front iy s' on))).elim
  · have same : j = k' := by omega
    rw [←same] at s' r
    exact le_antisymm (le_of_not_gt (fun h => r ⟨_,s,h⟩)) (le_of_not_gt (fun h => l ⟨_,s',h⟩))


end Contact
end Burnside253.Paths.Track
end

-- Burnside253/CoreRecurse
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Remove the last active site on the right, or the first on the
left. All remaining active sites are still shielded. -/
namespace Burnside253.Paths.Track.Cut49
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N i j r t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {s : Finset ℕ}
    {O A B : Config m} {M K : Span} {x : State}

structure Bracketed (F : Roots (Fin m × Bool)) (s : Finset ℕ) (j : ℕ)
    (A : Config m) (M : Span) : Prop where
  left : ∀ i, i ∈ s → i ≤ j → Rail F A.w (A.s i) M
  right : ∀ i, i ∈ s → j < i → Rail F A.w M (A.s i)

theorem Bracketed.right_step (g : Cube T D hn N p O)
    (buf : Bracketed (nextRoots T hn) (active N x) j (g.v x) M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 45)
    (act : i ∈ active N x) (last : ∀ u ∈ active N x, u ≤ i) (lt : j < i)
    (e : Step T D hn N p i (g.v (Function.update x i false)) (g.v x)) :
    Bracketed (nextRoots T hn) (active N (Function.update x i false)) j
      (g.v (Function.update x i false)) M := by
  have sel := g.rules.selected
  have hi := (mem_active.mp act).1
  have vb := g.valid x
  have va := g.valid (Function.update x i false)
  have post : M.start < ((g.v x).s i).start := by
    obtain ⟨_,_,_,l,u,_⟩ := buf.right i act lt
    exact l.trans u
  constructor
  · intro u hu l
    rw [active_minus,Finset.mem_erase] at hu
    have on := (mem_active.mp hu.2).1
    exact (buf.left u hu.2 l).earlier sel e.side h post (e.left u on (by omega)).same
  · intro u hu l
    rw [active_minus,Finset.mem_erase] at hu
    have ui := (last u hu.2).lt_of_ne hu.1
    have on := (mem_active.mp hu.2).1
    have near : On N (i-1) := ⟨by have := on.1;omega,by have := hi.2;omega⟩
    have ne : i-1 < i := by omega
    have mid := va.bar _ near
    have room := va.reserve.right_guard va.toOrdered near hi (by simp) (by omega)
    have le : ((g.v x).s u).start ≤ ((g.v (Function.update x i false)).s (i-1)).start := by
      rw [(e.left _ near ne).same]
      rcases (show u ≤ i-1 by omega).eq_or_lt with rfl|lt
      · exact le_rfl
      exact (vb.lt _ _ on near lt).le
    exact (buf.right u hu.2 l).before sel e.side mid room le
      (va.lt _ _ near hi ne) (vb.lt _ _ on hi ui) (e.left _ on ui).same

theorem Bracketed.left_step (g : Cube T D hn N p O)
    (buf : Bracketed (nextRoots T hn) (active N x) j (g.v x) M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 45)
    (act : i ∈ active N x) (first : ∀ u ∈ active N x, i ≤ u)
    (only : ∀ u ∈ active N x, u ≤ j)
    (e : Step T D hn N p i (g.v (Function.update x i false)) (g.v x))
    (back : Bar (nextRoots T hn) (g.v (Function.update x i false)).w r K)
    (same : K.reflect (g.v (Function.update x i false)).w.length =
      M.reflect (g.v x).w.length) :
    Bracketed (nextRoots T hn) (active N (Function.update x i false)) j
      (g.v (Function.update x i false)) K := by
  have sel := g.rules.selected
  have hi := (mem_active.mp act).1
  have vb := g.valid x
  have va := g.valid (Function.update x i false)
  constructor
  swap
  · intro u hu l
    rw [active_minus,Finset.mem_erase] at hu
    exact (l.not_ge (only _ hu.2)).elim
  intro u hu l
  rw [active_minus,Finset.mem_erase] at hu
  have iu := (first u hu.2).lt_of_ne hu.1.symm
  have on := (mem_active.mp hu.2).1
  have near : On N (i+1) := ⟨Nat.succ_pos _,by have := on.2;omega⟩
  have mid := (va.bar _ near).mirror sel
  have room := va.reserve.left_guard va.toOrdered near hi (by simp) rfl
  have room' : 21*p (i+1) + (((g.v (Function.update x i false)).s (i+1)).reflect
      (g.v (Function.update x i false)).w.length).contact
      (((g.v (Function.update x i false)).s i).reflect
      (g.v (Function.update x i false)).w.length) ≤ ((g.v (Function.update x i false)).s (i+1)).width ∨
      Marked (nextRoots T hn) (invRev (g.v (Function.update x i false)).w)
        (p (i+1)) (((g.v (Function.update x i false)).s (i+1)).reflect
          (g.v (Function.update x i false)).w.length) 30 := by
    rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ near).bound]
    exact room.imp id (fun c => c.mirror (by decide) mid)
  have le : (((g.v x).s u).reflect (g.v x).w.length).start ≤
      (((g.v (Function.update x i false)).s (i+1)).reflect
        (g.v (Function.update x i false)).w.length).start := by
    rw [Front.same (e.right _ near (by omega))]
    rcases (show i+1 ≤ u by omega).eq_or_lt with rfl|lt
    · exact le_rfl
    exact ((reflect_lt (vb.bar _ near) (vb.bar _ on)).mpr (vb.lt _ _ near on lt)).le
  have prev := (buf.left u hu.2 l).mirror sel (vb.bar _ on) (h.bar (by decide))
  have old := prev.before sel (e.side.mirror sel) mid room' le
    ((reflect_lt (va.bar _ hi) (va.bar _ near)).mpr (va.lt _ _ hi near (Nat.lt_succ_self _)))
    ((reflect_lt (vb.bar _ hi) (vb.bar _ on)).mpr (vb.lt _ _ hi on iu))
    (Front.same (e.right _ on iu))
  rw [←same] at old
  have recover := old.mirror sel (back.mirror sel) ((va.bar _ on).mirror sel)
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice back.bound,
    Span.refl_twice (va.bar _ on).bound] at recover

end Burnside253.Paths.Track.Cut49
end

-- Burnside253/NextBudgetEqual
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


namespace Cube
variable (g : Cube T D hn N p O)

theorem equal_loss (hi : On N i) (hj : On N j)
    (near : i+1 = j ∨ j+1 = i) (same : p i = p j) (x : State) :
    g.w (Function.update x j false) i + 2 ≤ g.w (Function.update x j true) i + 11*p i ∧
    g.w (Function.update x j true) i + 2 ≤ g.w (Function.update x j false) i + 11*p i := by
  have cap : OverlapCap (nextRoots T hn).family (p i) (p j) (p i-1) := by
    intro z w s u hz hw pz pw ne mt
    have := (overlap hz hw ne mt).2.2 (by omega)
    omega
  have step := ((g.pair hj x).near i hi near).edit g.rules.selected
  have lt := step.exact_cost (g.pin_start.bar _ hi).pos cap
  have := (g.pin_start.bar _ hi).pos
  unfold w
  omega

/-- Both one-sided bounds hold with any fixed value of the central bit. -/
theorem equal_patch (hi : On N i) (hl : On N (i-1)) (hr : On N (i+1))
    (pl : p i = p (i-1)) (pr : p i = p (i+1)) (l b r : Bool) :
    let cost := (if l then 11*p i-2 else 0) + (if r then 11*p i-2 else 0)
    g.w (patch i false b false) i ≤ g.w (patch i l b r) i + cost ∧
      g.w (patch i l b r) i ≤ g.w (patch i false b false) i + cost := by
  have pos := hi.1
  have left := g.equal_loss hi hl (.inr (by omega)) pl (patch i l b false)
  have right := g.equal_loss hi hr (.inl rfl) pr (patch i l b r)
  simp only [updL hi] at left
  simp only [updR] at right
  cases l <;> cases r <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega

end Cube

end Burnside253.Paths.Track
end

-- Burnside253/CoreGap
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Track.Cut49
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N i j r t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {s : Finset ℕ}
    {O A B : Config m} {M K : Span}

theorem bracketed_absent (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (mix : PairMix T) (x : State) {M : Span} (gap : Gap N (g.v x) j M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 45)
    (buf : Bracketed (nextRoots T hn) (active N x) j (g.v x) M) :
    ¬Essential (nextRoots T hn) (g.v x).w r M := by
  intro clean
  by_cases ex : (active N x).Nonempty
  swap
  · have eq := initial g (x:=x) (fun t hit => ex ⟨t,hit⟩)
    rw [eq] at gap h clean
    obtain ⟨i,hi,e,_⟩ := ix.essential (rich_iff_mark.mpr h) clean
    rcases le_or_gt i j with le|gt
    · exact (gap.left _ hi le).ne (congrArg Span.start e)
    exact (gap.right _ hi gt).ne (congrArg Span.start e.symm)
  have sel := g.rules.selected
  have vb := g.valid x
  let u := (active N x).max' ex
  have last : ∀ i ∈ active N x, i ≤ u := fun i hit => (active N x).le_max' i hit
  by_cases right : j < u
  · have act : u ∈ active N x := (active N x).max'_mem ex
    obtain ⟨hi,bit⟩ := mem_active.mp act
    have e := g.pair hi x
    rw [←bit,Function.update_eq_self] at e
    have shield := buf.right _ act right
    obtain ⟨old,lt⟩ := shield.protect sel e.side h
    have before := old_gap_left (g.valid _).toOrdered e hi gap right rfl lt
    have buffers := buf.right_step g h act last right e
    have prev := bracketed_absent g ix mix (Function.update x u false) before old buffers
    exact prev (shield.essential mix sel e.side old h clean)
  let t := (active N x).min' ex
  have act : t ∈ active N x := (active N x).min'_mem ex
  have first : ∀ i ∈ active N x, t ≤ i := fun i hit => (active N x).min'_le i hit
  have only : ∀ i ∈ active N x, i ≤ j := fun i hit => (last i hit).trans (le_of_not_gt right)
  obtain ⟨hi,bit⟩ := mem_active.mp act
  let y := Function.update x t false
  have e := g.pair hi x
  rw [←bit,Function.update_eq_self] at e
  have va := g.valid y
  have nw := of49 h
  have shield := (buf.left _ act (only _ act)).mirror sel (vb.bar _ hi) nw
  obtain ⟨old,lt⟩ := shield.protect sel (e.side.mirror sel)
    (h.mirror (by decide) (nw.mirror sel))
  let L := M.reflect (g.v x).w.length
  let K := L.reflect (g.v y).w.length
  have back : Bar (nextRoots T hn) (g.v y).w r K := by
    have rev := (of49 old).mirror sel
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
    exact rev
  have rev : K.reflect (g.v y).w.length = L := by
    have bound := (of49 old).bound
    rw [FreeGroup.invRev_length] at bound
    exact Span.refl_twice bound
  have before := old_gap_right va.toOrdered vb.toOrdered e hi gap (only _ act)
    back nw (congrArg Span.start rev) (by rw [rev];exact lt)
  have buffers := buf.left_step g h act first only e back rev
  have mark : Marked (nextRoots T hn) (g.v y).w r K 45 :=
    Marked.unmirror back (by decide) (by rw [rev];exact old)
  have revOld := shield.essential mix sel (e.side.mirror sel) old
    (h.mirror (by decide) (nw.mirror sel)) (clean.mirror nw)
  change Essential (nextRoots T hn) (invRev (g.v y).w) r L at revOld
  rw [←rev] at revOld
  have prev := revOld.mirror (back.mirror sel)
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice back.bound] at prev
  exact bracketed_absent g ix mix y before mark buffers prev
termination_by (active N x).card
decreasing_by
  all_goals rw [active_minus]; exact Finset.card_erase_lt_of_mem act

#print axioms bracketed_absent
end Burnside253.Paths.Track.Cut49
end

-- Burnside253/Carried
section
-- SPDX-License-Identifier: GPL-3.0-only






namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain State entry live site flat)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {O Y : Config m} {p q : ℕ → ℕ} {A : Chain} {D : RankData m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y}
    {x : State}

/-- Every such occurrence is retained by any admissible registration.
The antecedent excludes a clean 85-period reading in the same row. -/
def Cube.Carried (g : Cube T D hn N p O) (x : State) (i : ℕ) : Prop :=
  (∀ l r, ¬g.mark (Cube.patch i l (x i) r) i 85) → g.mark x i 50 ∨
    (g.mark x i 45 ∧ ∃ l r, 72*p i < g.w (Cube.patch i l (x i) r) i)

theorem Cube.carried_of_long (g : Cube T D hn N p O) (hi : On N i)
    (long : 51*p i ≤ ((g.v x).s i).width) : g.Carried x i :=
  fun _ => .inl (Marked.of_long ((g.valid x).bar _ hi) long)

theorem Cube.carried_tag (g : Cube T D hn N p O) {l r : Bool}
    (mark : g.mark (Cube.patch i l (x i) r) i 85) : g.Carried x i :=
  fun no => False.elim (no l r mark)

theorem Records.untagged_carried (h : Records g A) (hi : On N i) {x : State}
    (lost : ¬g.Carried x i) (l r : Bool) : (entry A i).tag l (x i) r = false := by
  rw [Bool.eq_false_iff,Ne,h.tags _ (h.isOn.mpr hi)]
  exact fun mark => lost (g.carried_tag mark)

theorem Contact.hit_rich [Stable T] (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
    (hi : On N i) (long : g.Carried x i) :
    ∃ j, MatchSites N M (g.v x) Y i j := by
  by_contra! no
  have noTag (l r : Bool) : ¬g.mark (Cube.patch i l (x i) r) i 85 := by
    intro yes
    have known : g.mark x i 45 := by
      let y := Function.update x (i+1) r
      have pos := hi.1
      have mark : g.mark (Function.update y (i-1) l) i 85 := by
        rw [g.mark_reduce hi]
        simp only [y,Function.update_self,Function.update_of_ne (show i ≠ i-1 by omega),
          Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i+1 ≠ i-1 by omega)]
        exact yes
      have mid : g.mark y i 65 := g.mark_slide hi y (j:=i-1) (.inr (by omega)) l (by decide) mark
      exact g.mark_slide hi x (j:=i+1) (.inl rfl) r (by decide) mid
    have bound := g.dropped_row Stable.mix hi f iy c.word
      (fun j hj e => no j ⟨hi,hj,e.symm⟩) known (Cube.patch i l (x i) r) (by simp [Cube.patch])
    have big := Marked.width yes
    unfold Cube.w at bound
    omega
  rcases long noTag with full | ⟨mk,l,r,wide⟩
  swap
  · have small := g.dropped_row Stable.mix hi f iy c.word
      (fun j hj e => no j ⟨hi,hj,e.symm⟩) mk (Cube.patch i l (x i) r) (by simp [Cube.patch])
    exact wide.not_ge small.le
  unfold Cube.mark at full
  rw [c.word] at full
  obtain ⟨j,hj,e,_⟩ := iy.essential (rich_iff_mark.mpr (full.weaken (d:=5))) (.inl full)
  exact no j ⟨hi,hj,congrArg Span.start e.symm⟩

#print axioms Contact.hit_rich
end Burnside253.Paths.Track
end

-- Burnside253/NextBudgetRestore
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


namespace Cube
variable (g : Cube T D hn N p O)


/-- In a single phase, charge at most one equal-period turn on each
side. A protected side has zero cost. -/
theorem restore_loss (hi : On N i) (near : i+1 = j ∨ j+1 = i)
    (eligible : On N j → x j = true →
      p i = p j ∨ g.w (Function.update x j false) i = g.w x i) :
    g.w (Function.update x j false) i + 2 ≤ g.w x i + 11*p i := by
  have pos := (g.pin_start.bar _ hi).pos
  by_cases act : On N j ∧ x j = true
  · rcases eligible act.1 act.2 with same|eq
    · have loss := (g.equal_loss hi act.1 near same x).1
      rw [←act.2,Function.update_eq_self] at loss
      exact loss
    · omega
  have eq : g.v (Function.update x j false) = g.v x := by
    apply g.agree
    intro t ht
    by_cases h : t = j
    · subst t
      rw [Function.update_self]
      exact (Bool.eq_false_iff.mpr (fun b => act ⟨ht,b⟩)).symm
    rw [Function.update_of_ne h]
  unfold w
  rw [eq]
  omega

theorem restore_identity (hi : On N i) (x : State) :
    g.w (patch i false (x i) false) i + g.w x i =
      g.w (Function.update x (i-1) false) i + g.w (Function.update x (i+1) false) i := by
  have pos := hi.1
  rw [g.reduce hi x,g.reduce hi (Function.update x (i-1) false),
    g.reduce hi (Function.update x (i+1) false)]
  simp only [Function.update_self,Function.update_of_ne (show i ≠ i-1 by omega),
    Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i-1 ≠ i+1 by omega),
    Function.update_of_ne (show i+1 ≠ i-1 by omega)]
  have h := g.additive hi (x i)
  cases l : x (i-1) <;> cases r : x (i+1) <;> omega

/-- Input estimate preceding (15). The second assertion is the
one-sided improvement (15), valid for either protected side. -/
theorem restore_source (hi : On N i) (bit : x i = true)
    (left : On N (i-1) → x (i-1) = true →
      p i = p (i-1) ∨ g.w (Function.update x (i-1) false) i = g.w x i)
    (right : On N (i+1) → x (i+1) = true →
      p i = p (i+1) ∨ g.w (Function.update x (i+1) false) i = g.w x i) :
    (n*p i + 6 ≤ (O.s i).width + g.w x i + 42*p i) ∧
    ((g.w (Function.update x (i-1) false) i = g.w x i ∨
      g.w (Function.update x (i+1) false) i = g.w x i) →
     n*p i + 4 ≤ (O.s i).width + g.w x i + 31*p i) := by
  have pos := hi.1
  have l := g.restore_loss hi (.inr (by omega)) left
  have r := g.restore_loss hi (.inl rfl) right
  have eq := g.restore_identity hi x
  rw [bit] at eq
  have sum : n*p i + 2 ≤ (O.s i).width + g.w (patch i false true false) i + 20*p i :=
    ((g.pin_step hi).side.cost g.rules.selected).1
  omega

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/CoreNearest
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain entry live silent)
open Square (Bar Span Rich)
variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x a b : State}

namespace Contact
variable (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
include c iy

theorem left_protected (site : InCut N M (g.v x) Y j t)
    (hi : On N i) (lo : i ≤ j)
    (last : ∀ a ∈ active N x, a ≤ j → a ≤ i) :
    g.w (Function.update x (i+1) false) i = g.w x i := by
  rcases lo.eq_or_lt with rfl|lt
  · exact c.short_front iy site hi
  have on : On N (i+1) := ⟨Nat.succ_pos _,lt.trans_le site.2.le⟩
  have off : x (i+1) = false :=
    Bool.eq_false_iff.mpr fun bit => (Nat.lt_succ_self _).not_ge
      (last _ (mem_active.mpr ⟨on,bit⟩) lt)
  rw [←off,Function.update_eq_self]

theorem right_protected (site : InCut N M (g.v x) Y j t)
    (hi : On N i) (lo : j < i)
    (first : ∀ a ∈ active N x, j < a → i ≤ a) :
    g.w (Function.update x (i-1) false) i = g.w x i := by
  rcases (show j+1 ≤ i from lo).eq_or_lt with e|lt
  · subst i
    exact c.short_back iy site hi
  have on : On N (i-1) := ⟨by omega,by have := hi.2;omega⟩
  have off : x (i-1) = false := Bool.eq_false_iff.mpr fun bit => by
    have := first _ (mem_active.mpr ⟨on,bit⟩) (by omega)
    omega
  rw [←off,Function.update_eq_self]

theorem nearest_left (site : InCut N M (g.v x) Y j t)
    (hit : i ∈ active N x) (lo : i ≤ j) :
    ∃ v, v ∈ active N x ∧ i ≤ v ∧ v ≤ j ∧
      g.w (Function.update x (v+1) false) v = g.w x v := by
  let s := (active N x).filter (fun v => v ≤ j)
  have mem : i ∈ s := Finset.mem_filter.mpr ⟨hit,lo⟩
  have ex : s.Nonempty := ⟨_,mem⟩
  have mx := Finset.mem_filter.mp (s.max'_mem ex)
  exact ⟨_,mx.1,s.le_max' _ mem,mx.2,c.left_protected iy site (mem_active.mp mx.1).1 mx.2
    (fun _ h le => s.le_max' _ (Finset.mem_filter.mpr ⟨h,le⟩))⟩

theorem nearest_right (site : InCut N M (g.v x) Y j t)
    (hit : i ∈ active N x) (lo : j < i) :
    ∃ v, v ∈ active N x ∧ v ≤ i ∧ j < v ∧
      g.w (Function.update x (v-1) false) v = g.w x v := by
  let s := (active N x).filter (fun v => j < v)
  have mem : i ∈ s := Finset.mem_filter.mpr ⟨hit,lo⟩
  have ex : s.Nonempty := ⟨_,mem⟩
  have mx := Finset.mem_filter.mp (s.min'_mem ex)
  exact ⟨_,mx.1,s.min'_le _ mem,mx.2,c.right_protected iy site (mem_active.mp mx.1).1 mx.2
    (fun _ h le => s.min'_le _ (Finset.mem_filter.mpr ⟨h,le⟩))⟩

end Contact
end Burnside253.Paths.Track
end

-- Burnside253/CoreTriple
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain entry live silent)
open Square (Bar Span Rich)
variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x a b : State}

namespace Contact
variable (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
include c iy
theorem protected_triple (mix : PairMix T) (ix : Index (nextRoots T hn) N p O)
    (core : Essential (nextRoots T hn) Y.w (q t) (Y.s t))
    (hu : On M u) (ht : On M t) (hv : On M v) (l : u < t) (r : t < v)
    (miss : Missing N M (g.v x) Y t) :
    ∃ i, On N i ∧ x i = true ∧ (Y.s u).start ≤ ((g.v x).s i).start ∧
      ((g.v x).s i).start ≤ (Y.s v).start ∧
      (g.w (Function.update x (i-1) false) i = g.w x i ∨
       g.w (Function.update x (i+1) false) i = g.w x i) := by
  obtain ⟨j,gap⟩ := (g.valid x).toOrdered.gap (M:=Y.s t)
    (fun i hi e => miss.2 i ⟨hi,ht,e⟩)
  have site : InCut N M (g.v x) Y j t := ⟨ht,gap⟩
  have mk (b) (hb : On M b) : Marked (nextRoots T hn) (g.v x).w (q b) (Y.s b) 45 := by
    rw [c.word]
    exact rich_iff_mark.mp (iy.rich45 hb)
  have d := (iy.strict hu ht l).1
  have e := (iy.strict ht hv r).1
  rw [←c.word] at core
  by_contra! bad
  apply Cut49.bracketed_absent g ix mix x gap (mk t ht) _ core
  constructor
  · intro i act before
    obtain ⟨a,ha,ge,bound,good⟩ := c.nearest_left iy site act before
    obtain ⟨on,bit⟩ := mem_active.mp ha
    have low : ((g.v x).s a).start < (Y.s u).start := by
      by_contra! no
      exact (bad a on bit no ((gap.left _ on bound).trans e).le).2 good
    refine ⟨_,_,Cut49.of49 (mk u hu),?_,d,mk u hu⟩
    rcases ge.eq_or_lt with rfl|lt
    · exact low
    exact ((g.valid x).lt _ _ (mem_active.mp act).1 on lt).trans low
  intro i act after
  obtain ⟨a,ha,le,bound,good⟩ := c.nearest_right iy site act after
  obtain ⟨on,bit⟩ := mem_active.mp ha
  have high : (Y.s v).start < ((g.v x).s a).start := by
    by_contra! no
    exact (bad a on bit (d.trans (gap.right _ on bound)).le no).1 good
  refine ⟨_,_,Cut49.of49 (mk v hv),e,?_,mk v hv⟩
  rcases le.eq_or_lt with rfl|lt
  · exact high
  exact high.trans ((g.valid x).lt _ _ on (mem_active.mp act).1 lt)
end Contact

#print axioms Contact.protected_triple
end Burnside253.Paths.Track
end

-- Burnside253/CoreFee
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain entry live silent)
open Square (Bar Span Rich)
variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x a b : State}

namespace Cube
open scoped Classical in
noncomputable def fee (g : Cube T D hn N p O) (x : State) (M : ℕ) (Y : Config m)
    (t : ℕ) : Finset ℕ :=
  (g.unseen x M Y).filter fun i => On M (t-1) ∧ On M t ∧ On M (t+1) ∧
    (((Y.s (t-1)).start < ((g.v x).s i).start ∧ ((g.v x).s i).start < (Y.s t).start ∧
      g.w (Function.update x (i+1) false) i = g.w x i) ∨
    ((Y.s t).start < ((g.v x).s i).start ∧ ((g.v x).s i).start < (Y.s (t+1)).start ∧
      g.w (Function.update x (i-1) false) i = g.w x i))

theorem fee_protected (pay : i ∈ g.fee x M Y t) :
    g.w (Function.update x (i-1) false) i = g.w x i ∨
    g.w (Function.update x (i+1) false) i = g.w x i := by
  rcases (Finset.mem_filter.mp pay).2.2.2.2 with h|h
  · exact .inr h.2.2
  exact .inl h.2.2

end Cube

namespace Contact
variable (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
include c iy

theorem fee_unique (pay : i ∈ g.fee x M Y t) (pay' : i ∈ g.fee x M Y u) : t = u := by
  obtain ⟨mem,a,b,d,left⟩ := Finset.mem_filter.mp pay
  obtain ⟨_,a',b',d',right⟩ := Finset.mem_filter.mp pay'
  obtain ⟨⟨on,bit⟩,small⟩ := Cube.mem_shortActive.mp (c.unseen_short iy mem)
  rcases left with ⟨ll,lh,e⟩|⟨ll,lh,e⟩ <;> rcases right with ⟨rl,rh,e'⟩|⟨rl,rh,e'⟩
  · have h : ¬ t ≤ u-1 := fun h => (rl.trans lh).not_ge ((iy.le_start b a').mp h)
    have w : ¬ u ≤ t-1 := fun h => (ll.trans rh).not_ge ((iy.le_start b' a).mp h)
    omega
  · exact (small.not_ge (g.two_protected on bit e' e)).elim
  · exact (small.not_ge (g.two_protected on bit e e')).elim
  have h : ¬ t+1 ≤ u := fun h => (rl.trans lh).not_ge ((iy.le_start d b').mp h)
  have w : ¬ u+1 ≤ t := fun h => (ll.trans rh).not_ge ((iy.le_start d' b).mp h)
  omega

theorem free_bounds (site : InCut N M (g.v x) Y j t)
    (hl : On M (t-1)) (hr : On M (t+1)) (free : (g.fee x M Y t).card = 0) :
    (∀ i ∈ active N x, i ≤ j → ((g.v x).s i).start ≤ (Y.s (t-1)).start) ∧
    (∀ i ∈ active N x, j < i → (Y.s (t+1)).start ≤ ((g.v x).s i).start) := by
  have none := Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp free)
  have ht := site.1
  constructor
  · intro i act before
    obtain ⟨a,ha,ge,bound,good⟩ := c.nearest_left iy site act before
    have on := (mem_active.mp ha).1
    have hi := site.2.left _ on bound
    have low : ((g.v x).s a).start ≤ (Y.s (t-1)).start := by
      by_contra! lt
      apply none a
      apply Finset.mem_filter.mpr
      refine ⟨Cube.mem_unseen.mpr ⟨mem_active.mp ha,?_⟩,hl,ht,hr,.inl ⟨lt,hi,good⟩⟩
      intro b h
      have z : ¬ b ≤ t-1 := fun le => lt.not_ge (h.2.2.le.trans ((iy.le_start h.2.1 hl).mp le))
      exact hi.not_ge (((iy.le_start ht h.2.1).mp (by omega)).trans h.2.2.symm.le)
    rcases ge.eq_or_lt with rfl|lt
    · exact low
    exact ((g.valid x).lt _ _ (mem_active.mp act).1 on lt).le.trans low
  intro i act after
  obtain ⟨a,ha,le,bound,good⟩ := c.nearest_right iy site act after
  have on := (mem_active.mp ha).1
  have lo := site.2.right _ on bound
  have high : (Y.s (t+1)).start ≤ ((g.v x).s a).start := by
    by_contra! lt
    apply none a
    apply Finset.mem_filter.mpr
    refine ⟨Cube.mem_unseen.mpr ⟨mem_active.mp ha,?_⟩,hl,ht,hr,.inr ⟨lo,lt,good⟩⟩
    intro b h
    have z : ¬ b ≤ t := fun le => lo.not_ge (h.2.2.le.trans ((iy.le_start h.2.1 ht).mp le))
    exact lt.not_ge (((iy.le_start hr h.2.1).mp (by omega)).trans h.2.2.symm.le)
  rcases le.eq_or_lt with rfl|lt
  · exact high
  exact high.trans ((g.valid x).lt _ _ on (mem_active.mp act).1 lt).le
end Contact
end Burnside253.Paths.Track
end

-- Burnside253/CoreReturn
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain entry live silent)
open Square (Bar Span Rich)
variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x a b : State}

set_option maxHeartbeats 700000
namespace Contact
variable (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
include c iy

theorem free_turn (mix : PairMix T) (ix : Index (nextRoots T hn) N p O)
    (site : InCut N M (g.v x) Y j t)
    (core : Essential (nextRoots T hn) Y.w (q t) (Y.s t))
    (hl : On M (t-1)) (hr : On M (t+1)) (free : (g.fee x M Y t).card = 0) :
    ∃ l r : Bool, (l = true ∨ r = true) ∧
      (l = true ↔ ∃ i, MatchSites N M (g.v x) Y i (t-1) ∧ x i = true) ∧
      (r = true ↔ ∃ i, MatchSites N M (g.v x) Y i (t+1) ∧ x i = true) ∧
      f.w (Cube.patch t l false r) t < 51*q t := by
  obtain ⟨low,high⟩ := c.free_bounds iy site hl hr free
  have ht := site.1
  have pos := ht.1
  have d := (iy.strict hl ht (by omega)).1
  have e := (iy.strict ht hr (by omega)).1
  let use := fun i => ((g.v x).s i).start = (Y.s (t-1)).start ∨
    ((g.v x).s i).start = (Y.s (t+1)).start
  obtain ⟨a,b,bits,crit,rest⟩ := c.retract_active iy use
  have left : b (t-1) = true ↔ ∃ i, MatchSites N M (g.v x) Y i (t-1) ∧ x i = true := by
    rw [crit]
    exact ⟨fun ⟨i,h,_,bit⟩ => ⟨i,h,bit⟩,fun ⟨i,h,bit⟩ => ⟨i,h,.inl h.2.2,bit⟩⟩
  have right : b (t+1) = true ↔ ∃ i, MatchSites N M (g.v x) Y i (t+1) ∧ x i = true := by
    rw [crit]
    exact ⟨fun ⟨i,h,_,bit⟩ => ⟨i,h,bit⟩,fun ⟨i,h,bit⟩ => ⟨i,h,.inr h.2.2,bit⟩⟩
  refine ⟨_,_,?_,left,right,?_⟩
  · obtain ⟨i,on,bit,L,R,_⟩ := c.protected_triple iy mix ix core hl ht hr (by omega)
      (by omega) site.missing
    rcases le_or_gt i j with h|h
    · exact .inl (left.mpr ⟨i,⟨on,hl,le_antisymm (low _ (mem_active.mpr ⟨on,bit⟩) h) L⟩,bit⟩)
    exact .inr (right.mpr ⟨i,⟨on,hr,le_antisymm R (high _ (mem_active.mpr ⟨on,bit⟩) h)⟩,bit⟩)
  have off (u : ℕ) (l : u ≠ t-1) (r : u ≠ t+1) : b u = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨i,m,h,_⟩ := (crit _).mp hit
    rcases h with h|h
    · exact l (m.right_unique ⟨m.1,hl,h⟩ f.pin_start)
    exact r (m.right_unique ⟨m.1,hr,h⟩ f.pin_start)
  have keep (i : ℕ) (act : i ∈ active N (renameBits x a)) :
      i ∈ active N x ∧ ¬use i := by
    have on := (mem_active.mp act).1
    have outside : ¬use i := by
      intro use'
      have absent := (Cube.mem_unseen.mp ((rest _ use').mp act)).2
      rcases use' with h|h
      · exact absent _ ⟨on,hl,h⟩
      exact absent _ ⟨on,hr,h⟩
    have no : a i = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨u,m⟩ := bits.2.1 i on hit
      obtain ⟨i',m',yes,_⟩ := (crit u).mp ((bits.1 i u m).symm.trans hit)
      exact outside (m.left_unique m' (g.valid x).toOrdered ▸ yes)
    have eq := (mem_active.mp act).2
    rw [renameBits,no] at eq
    exact ⟨mem_active.mpr ⟨on,by cases h : x i <;> simp [h,Descending.swap] at eq ⊢⟩,outside⟩
  let z := renameBits x a
  have word := (c.after_iff bits).1
  have mark (u : ℕ) (on : On M u) (adj : u=t-1 ∨ u=t+1) :
      Marked (nextRoots T hn) (g.v z).w (q u) ((f.v b).s u) 45 := by
    unfold z
    rw [word]
    apply rich_iff_mark.mp
    apply f.rich_unmoved iy on
    · simp [off (u-1) (by have := on.1;omega) (by omega)]
    simp [off (u+1) (by omega) (by omega)]
  have gap := (c.gap_iff bits ht j).mp site.2
  have small : f.w b t < 51*q t := by
    by_contra! big
    have full : Marked (nextRoots T hn) (g.v z).w (q t) ((f.v b).s t) 50 := by
      unfold z;rw [word]
      exact Marked.of_long ((f.valid b).bar t ht) big
    apply Cut49.bracketed_absent g ix mix z gap (full.weaken (d:=5)) _ (.inl full)
    constructor
    · intro i act before
      obtain ⟨old,outside⟩ := keep i act
      have lt := (low i old before).lt_of_ne (fun eq => outside (.inl eq))
      have mk := mark _ hl (.inl rfl)
      exact ⟨_,_,Cut49.of49 mk,(c.start_iff bits (mem_active.mp old).1 hl).mp lt,
        (f.valid b).lt _ _ hl ht (by omega),mk⟩
    intro i act after
    obtain ⟨old,outside⟩ := keep i act
    have lt := (high i old after).lt_of_ne (fun eq => outside (.inr eq.symm))
    have mk := mark _ hr (.inr rfl)
    exact ⟨_,_,Cut49.of49 mk,(f.valid b).lt _ _ ht hr (by omega),
      (c.reverse_start_iff bits (mem_active.mp old).1 hr).mp lt,mk⟩
  rw [f.reduce ht b,off t (by omega) (by omega)] at small
  exact small

end Contact
#print axioms Contact.free_turn
end Burnside253.Paths.Track
end

-- Burnside253/ChooseCuts
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! In the product and prefix tests it suffices to track the first or last
letter of each minimal unresolved tenth power. The two retained pieces
can be chosen greedily, with the left piece chosen first. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {C U V A B P M Q F G X : Wd m}

theorem free_iff_minimal (hn : 1 ≤ n) (red : FreeGroup.IsReduced M) :
    FreeMod n (setData T (Step.withRoots T)).Rel 10 (k+1) M ↔
    ∀ a, NewFree T a → MinimalTen T a → ¬ten a <:+: M := by
  refine ⟨fun h a ha _ => h.2 a ha.1 (fun j _ hj => ha.2.2 j hj),fun h => ⟨red,?_⟩⟩
  intro a pa fresh sub
  have ha : NewFree T a :=
    ⟨pa,red.infix ((Selection.square a).trans sub),
      Selection.fresh_of_positive (T:=setData T (Step.withRoots T)) hn pa fresh⟩
  obtain ⟨b,hb,mb,occ⟩ := ha.minimal_sub
  exact h b hb mb (occ.trans sub)

def ReachesLeft (C U F : Wd m) : Prop :=
  ∃ P : Wd m, P <+: C ∧ P <+: U ∧ F.length < P.length

def ReachesRight (C V G : Wd m) : Prop :=
  ∃ Q : Wd m, Q <:+ C ∧ Q <:+ V ∧ G.length < Q.length

def Inherited (T : TowerFull m n 10 0 (k : ℕ∞)) (U V C : Wd m) : Prop :=
  ∀ a, NewFree T a → MinimalTen T a → ∀ F G, C = F++ten a++G →
    ReachesLeft C U F ∨ ReachesRight C V G

private theorem middle_infix (eq : P++M++Q = F++X++G)
    (lp : P.length ≤ F.length) (lq : Q.length ≤ G.length) : X <:+: M := by
  have l : P <+: F++X++G := ⟨M++Q,by rw [← List.append_assoc];exact eq⟩
  have r : Q <:+ F++X++G := ⟨P++M,eq⟩
  obtain ⟨J,rfl⟩ := List.prefix_of_prefix_length_le l
    (show F <+: F++X++G from ⟨X++G,by simp⟩) lp
  obtain ⟨K,rfl⟩ := List.suffix_of_suffix_length_le r (List.suffix_append _ _) lq
  refine ⟨J,K,?_⟩
  apply List.append_cancel_right (bs:=Q)
  apply List.append_cancel_left (as:=P)
  simpa only [List.append_assoc] using eq.symm

theorem inherit_of_cut (e : C=P++M++Q) (p : P <+: U) (q : Q <:+ V)
    (f : FreeMod n (setData T (Step.withRoots T)).Rel 10 (k+1) M) :
    Inherited T U V C := by
  subst C
  intro a ha _ F G eq
  by_cases lp : P.length ≤ F.length
  · by_cases lq : Q.length ≤ G.length
    · exact False.elim (f.2 a ha.1 (fun i _ j => ha.2.2 i j) (middle_infix eq lp lq))
    · exact .inr ⟨Q,List.suffix_append _ _,q,by omega⟩
  · exact .inl ⟨P,⟨M++Q,by simp⟩,p,by omega⟩

private theorem longest (prop : Wd m → Prop) (ok : prop []) (bd : ℕ)
    (bound : ∀ X, prop X → X.length ≤ bd) :
    ∃ Y, prop Y ∧ ∀ X, prop X → X.length ≤ Y.length := by
  classical
  let good := fun i : ℕ => ∃ X, prop X ∧ X.length = i
  let t := Nat.findGreatest good bd
  have exists_max : good t := by
    by_cases zero : t = 0
    · exact ⟨[],ok,zero.symm⟩
    · exact Nat.findGreatest_of_ne_zero (P:=good) (n:=bd) rfl zero
  obtain ⟨Y,hy,e⟩ := exists_max
  refine ⟨Y,hy,fun X hx => ?_⟩
  rw [e]
  by_contra! bad
  exact Nat.findGreatest_is_greatest (P:=good) bad (bound X hx) ⟨X,hx,rfl⟩

theorem Inherited.cut (h : Inherited T U V C) (hn : 1 ≤ n) (red : FreeGroup.IsReduced C) :
    ∃ P M Q, C=P++M++Q ∧ P <+: U ∧ Q <:+ V ∧
      FreeMod n (setData T (Step.withRoots T)).Rel 10 (k+1) M := by
  obtain ⟨P,⟨⟨Y,rfl⟩,pu⟩,maxP⟩ := longest (fun P => P <+: C ∧ P <+: U)
    (by simp) C.length (fun _ e => e.1.length_le)
  obtain ⟨Q,⟨⟨M,rfl⟩,qv⟩,maxQ⟩ := longest (fun Q => Q <:+ Y ∧ Q <:+ V)
    (by simp) Y.length (fun _ e => e.1.length_le)
  refine ⟨P,M,Q,(List.append_assoc _ _ _).symm,pu,qv,
    (free_iff_minimal hn (red.infix (by rw [← List.append_assoc]; exact List.infix_append _ _ _))).mpr ?_⟩
  rintro a ha ma ⟨J,K,rfl⟩
  rcases h a ha ma (P++J) (K++Q) (by simp only [List.append_assoc]) with
    ⟨D,p,d,lt⟩|⟨D,q,d,lt⟩
  · have := maxP D ⟨p,d⟩
    rw [List.length_append] at lt
    omega
  · let Y := J++ten a++K++Q
    have s : Y <:+ P++Y := List.suffix_append _ _
    have len : (K++Q).length < Y.length := by
      have pos := ha.1.length_pos
      simp only [Y,List.length_append,ten,length_flatten_replicate]
      omega
    rw [List.length_append] at lt len
    rcases le_total D.length Y.length with l|l
    · have := maxQ D ⟨List.suffix_of_suffix_length_le q s l,d⟩
      omega
    · have := maxQ Y ⟨List.suffix_refl _,(List.suffix_of_suffix_length_le s q l).trans d⟩
      omega

theorem product_iff_inherited (hn : 1 ≤ n) (red : FreeGroup.IsReduced C) :
    ProductCut T A B C ↔ Inherited T ((T.dec k A B).A'++(T.dec k A B).D₁)
      ((T.dec k A B).D₂++(T.dec k A B).B') C := by
  refine ⟨?_,fun h => h.cut hn red⟩
  rintro ⟨P,M,Q,e,p,q,f⟩
  exact inherit_of_cut e p q f

theorem prefix_iff_inherited (hn : 1 ≤ n) (red : FreeGroup.IsReduced C) :
    PrefixCut T P C ↔ Inherited T P [] C := by
  constructor
  · rintro ⟨X,V,rfl,x,f⟩
    exact inherit_of_cut (List.append_nil _).symm x (List.suffix_refl _) f
  · intro h
    obtain ⟨X,V,Q,e,x,q,f⟩ := h.cut hn red
    have eq : Q = [] := by simpa using q
    rw [eq,List.append_nil] at e
    exact ⟨X,V,e,x,f⟩

end Burnside253.Paths.Hub
end

-- Burnside253/HubRecognition
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Membership can be tested on the full list of the given word,
without choosing any representatives at the next rank. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

open Descending (Chain live entry)
open Incoming (ZeroTest EqualHead)
variable {A B C : Chain}

inductive ChartOf (T : TowerFull m n 10 0 (k : ℕ∞)) : Wd m → Chain → Prop
  | make {N : ℕ} {p : ℕ → ℕ} {O : Config m} {hn : 1 ≤ n} {A : Chain}
      (g : Cube T (withRoots T) hn N p O)
      (ix : Index (nextRoots T hn) N p O) (h : Records g A)
      (tg : ∀ i, live A i → (entry A i).tie = g.priority listCode i) :
      ChartOf T O.w A

namespace ChartOf

theorem of_band (hn : 144 ≤ n) (hx : Strip T (withRoots T) (n-144) X) :
    ∃ A, ChartOf T X A := by
  obtain ⟨_,c⟩ := Computed.of_strip hn hx
  obtain ⟨g,ix,h,tg⟩ := c
  exact ⟨_,.make g ix h tg⟩

theorem of_flexible (hn : 144 ≤ n) (hx : Flexible T (by omega) X) :
    ∃ A, ChartOf T X A := by
  obtain ⟨_,c⟩ := (Computed.domain hn).mpr hx
  obtain ⟨g,ix,h,tg⟩ := c
  exact ⟨_,.make g ix h tg⟩

theorem of_fixed (mem : X ∈ Decided.fixedWords T) : ∃ A, ChartOf T X A := by
  have c : Computed T X X := mem
  have aux {U V} (d : Computed T U V) : ∃ A, ChartOf T U A := by
    obtain ⟨g,ix,h,tg⟩ := d
    exact ⟨_,.make g ix h tg⟩
  exact aux c

theorem membership [Burnside253.Paths.Hub.Stable T] (chart : ChartOf T X A) :
    X ∈ Decided.fixedWords T ↔ ZeroTest A n := by
  obtain ⟨g,ix,h,tg⟩ := chart
  have c := Computed.make g ix h tg
  rw [← Incoming.zero_iff]
  constructor
  · intro m
    have eq := c.functional (show Computed _ _ _ from m) rfl
    funext i
    by_cases hi : live A i
    · exact g.fixed_zero _ eq i (h.isOn.mp hi)
    · exact Incoming.outside hi n
  · intro s
    rw [s,g.start] at c
    exact c

/-- A local two-source splice test. It is permissible to use a
different source for each individual decision. -/
theorem transfer [Burnside253.Paths.Hub.Stable T] (a : ChartOf T X A) (b : ChartOf T Y B) (c : ChartOf T Z C)
    (hx : X ∈ Decided.fixedWords T) (hy : Y ∈ Decided.fixedWords T)
    (cover : ∀ i, live C i → (∃ j, EqualHead A C n j i) ∨ (∃ j, EqualHead B C n j i)) :
    Z ∈ Decided.fixedWords T := by
  apply c.membership.mpr
  intro i hi
  rcases cover i hi with ⟨j,e⟩|⟨j,e⟩
  · exact e.same.symm.trans (a.membership.mp hx j e.liveL)
  · exact e.same.symm.trans (b.membership.mp hy j e.liveL)

end ChartOf
end Burnside253.Paths.Hub
end

-- Burnside253/MirrorFront49
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Front and rear portions of a chart can be chosen independently.
Only complete marks strictly inside the protected portion are prescribed. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar span Label)
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
variable {m n k N M i u d e : ℕ} {F : Roots (Fin m × Bool)}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {X : Wd m} {I : Span} {p q : ℕ → ℕ} {O Y : Config m}

class Forward (ix : Index F N p O) (d : ℕ) : Prop where
  light : ∀ i, On N i → (O.s i).stop < d → LightL F O.w (p i) (O.s i)
  covers : ∀ r I, Square.Rich F O.w r I → I.stop < d → LightL F O.w r I →
    ∃ i, On N i ∧ O.s i = I ∧ p i = r

class Backward (ix : Index F N p O) (d : ℕ) : Prop where
  light : ∀ i, On N i → O.w.length < (O.s i).start + d → LightR F O.w (p i) (O.s i)
  covers : ∀ r I, Square.Rich F O.w r I → O.w.length < I.start + d → LightR F O.w r I →
    ∃ i, On N i ∧ O.s i = I ∧ p i = r

theorem Forward.mono {ix : Index F N p O} (h : Forward ix d) (le : e ≤ d) : Forward ix e :=
  ⟨fun i hi lt => h.light _ hi (lt.trans_le le),
    fun r I z lt => h.covers r I z (lt.trans_le le)⟩

theorem Backward.mono {ix : Index F N p O} (h : Backward ix d) (le : e ≤ d) : Backward ix e :=
  ⟨fun i hi lt => h.light _ hi (by omega),
    fun r I z lt => h.covers r I z (by omega)⟩

theorem Backward.mirror {ix : Index (nextRoots T hn) N p O}
    (h : Backward ix d) (base : Reflected N p q O Y)
    (iy : Index (nextRoots T hn) N q Y) : Forward iy d := by
  constructor
  · intro i hi lt
    have x := hi.reverse
    have eq : N+1-(N+1-i)=i := by have := hi.2;omega
    have a := base.span _ x
    have b := base.period _ x
    have c := base.stop x (ix.bar x).bound
    rw [eq] at a b c
    rw [a,b,base.word]
    exact (h.light _ x (by omega)).mirror (ix.bar x)
  · intro r I reg lt low
    have bar := LetterBlock.bar reg
    have old := low.mirror bar
    have hit := rich_mirror reg
    have bound := bar.bound
    rw [base.word,FreeGroup.invRev_invRev,FreeGroup.invRev_length] at old hit
    rw [base.word,FreeGroup.invRev_length] at bound
    obtain ⟨j,hj,s,per⟩ := h.covers _ _ hit (by simp only [Span.reflect];omega) old
    exact ⟨_,hj.reverse,by rw [base.span _ hj,s,Span.refl_twice bound],
      (base.period _ hj).trans per⟩

def selectEnds (F : Roots (Fin m × Bool)) (X : Wd m) (d e : ℕ) (v : Label m) : Prop :=
  Anchors.Required F X v ∨
    (span v).stop < d ∧ Anchors.Left F X v ∨
    X.length < (span v).start + e ∧ Anchors.Right F X v

theorem selectEnds.policy (F : Roots (Fin m × Bool)) (X : Wd m) (d e : ℕ) :
    Anchors.Policy F X (selectEnds F X d e) := by
  constructor
  · rintro v (req|⟨_,l⟩|⟨_,r⟩)
    · exact (Anchors.required F X).sound _ req
    · exact (Anchors.left F X).sound _ l
    · exact (Anchors.right F X).sound _ r
  · exact fun _ r => .inl r

theorem Index.Chosen.ends {ix : Index F N p O} (h : ix.Chosen (selectEnds F O.w d e))
    (le : d+e ≤ O.w.length) : Forward ix d ∧ Backward ix e := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i hi lt
    obtain ⟨v,hv,a,b,choose⟩ := h.picked i hi
    rw [a] at lt
    rw [a,b]
    apply Anchors.left_iff.mp
    rcases choose with req|l|r
    · exact (Anchors.left F O.w).complete _ req
    · exact l.2
    have := r.1
    unfold Span.stop at lt
    omega
  · intro r I reg lt low
    obtain ⟨z,hz,rfl,rfl⟩ := reg.hit
    exact h.covers _ hz (.inr (.inl ⟨lt,Anchors.left_iff.mpr low⟩))
  · intro i hi lt
    obtain ⟨v,hv,a,b,choose⟩ := h.picked i hi
    rw [a] at lt
    rw [a,b]
    apply Anchors.right_iff.mp
    rcases choose with req|l|r
    · exact (Anchors.right F O.w).complete _ req
    · have := l.1
      unfold Span.stop at this
      omega
    exact r.2
  · intro r I reg lt low
    obtain ⟨z,hz,rfl,rfl⟩ := reg.hit
    exact h.covers _ hz (.inr (.inr ⟨lt,Anchors.right_iff.mpr low⟩))

theorem Index.Chosen.front {ix : Index F N p O} (h : ix.Chosen (Anchors.Left F O.w)) (d : ℕ) :
    Forward ix d := by
  constructor
  · intro i hi _
    obtain ⟨v,_,a,b,c⟩ := h.picked i hi
    rw [a,b]
    exact Anchors.left_iff.mp c
  · intro r I reg _ low
    obtain ⟨z,hz,rfl,rfl⟩ := reg.hit
    exact h.covers _ hz (Anchors.left_iff.mpr low)

open Hub
theorem flex_front (lb : 144 ≤ n) (fl : Flexible T hn X) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m) (A : Chain)
      (g : Cube T (withRoots T) hn N p O) (ix : Index (nextRoots T hn) N p O),
      O.w = X ∧ Records g A ∧
      (∀ i, live A i → (entry A i).tie = g.priority listCode i) ∧
      ∀ d, Forward ix d := by
  obtain ⟨N,p,O,rfl,v,ix,picked⟩ := initial_policy lb fl (Anchors.left _ _)
  let g := Cube.make (Track.rules (D:=withRoots T) rfl) v
  obtain ⟨A,h,tg⟩ := g.frames ix (g.priority listCode)
  exact ⟨_,_,_,_,g,ix,rfl,h,tg,picked.front⟩

theorem front_fixed [st : Stable T] (one : 1 ≤ n) (m : X ∈ Decided.fixedWords T) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config _) (A : Chain)
      (g : Cube T (withRoots T) one N p O) (ix : Index (nextRoots T one) N p O),
      O.w = X ∧ Records g A ∧
      (∀ i, live A i → (entry A i).tie = g.priority listCode i) ∧
      (∀ d, Forward ix d) ∧ Incoming.ZeroTest A n := by
  obtain ⟨N,p,O,A,g,ix,rfl,h,tg,front⟩ := flex_front (hn:=one) (by have := st.lb;omega)
    ((show Computed _ _ _ from m).input (by have := st.lb;omega))
  exact ⟨_,_,_,_,g,ix,rfl,h,tg,front,(ChartOf.make g ix h tg).membership.mp m⟩

theorem flex_ends [st : Stable T] {Z : Wd m} (one : 1 ≤ n)
    (c : Computed T X Z) (le : d+e ≤ X.length) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m) (A : Chain)
      (g : Cube T (withRoots T) one N p O) (ix : Index (nextRoots T one) N p O),
      O.w = X ∧ Records g A ∧
      (∀ i, live A i → (entry A i).tie = g.priority listCode i) ∧
      Forward ix d ∧ Backward ix e ∧ (g.v (Incoming.solve A n)).w = Z := by
  have lb : 144 ≤ n := by have := st.lb;omega
  obtain ⟨N,p,O,rfl,v,ix,picked⟩ := initial_policy lb (c.input lb) (selectEnds.policy _ _ d e)
  let g := Cube.make (Track.rules (D:=withRoots T) rfl) v
  obtain ⟨A,h,tg⟩ := g.frames ix (g.priority listCode)
  exact ⟨_,_,_,_,g,ix,rfl,h,tg,(picked.ends le).1,(picked.ends le).2,
    (Computed.make g ix h tg).functional c rfl⟩

#print axioms flex_ends
end Burnside253.Paths.Track
end

-- Burnside253/GlueMirror
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! # The decision at a single head of a reflected word

The test at the zero state uses a fixed false bit at every larger
neighbour. Ordinary queries commute with reflection for every counter.
Only a tied minimum needs the reflected priority rule. -/

namespace Burnside253.Incoming
open Descending
open Paths (zero)
variable {A B : Chain} {f : ℕ → ℕ} {n : ℤ} {i : ℕ}

theorem mirror_allow_zero (h : Mirror B A f zero true) (hi : live A i) (n : ℤ) (d : Bool) :
    allow A n zero i d = allow B n zero (f i) (!d) := by
  funext b
  have quiet : silent A i d ↔ silent B (f i) (!d) := h.silent_iff hi d
  have ord : f (next i d) = next (f i) (!d) := h.order i hi d
  rw [allow_zero,allow_zero,← ord,h.periods,h.periods]
  simp only [quiet]
  split
  · rfl
  split
  · rfl
  exact mirror_request h _ _ _ _ _

theorem mirror_optimal_zero (h : Mirror B A f zero true) (hi : live A i) (n : ℤ) (s : Bool) :
    optimal (site A i true) (allow A n zero i false) (allow A n zero i true) s ↔
    optimal (site B (f i) true) (allow B n zero (f i) false) (allow B n zero (f i) true) s := by
  have table (l z r : Bool) :
      (site A i true).F l z r = (site B (f i) true).F r z l := h.words i hi true l z r
  rw [mirror_allow_zero h hi,mirror_allow_zero h hi n true]
  simp only [optimal,table,Bool.not_true,Bool.not_false]
  constructor
  · rintro ⟨l,r,hl,hr,best⟩
    exact ⟨r,l,hr,hl,fun u hu v hv b => best v hv u hu b⟩
  · rintro ⟨l,r,hl,hr,best⟩
    exact ⟨r,l,hr,hl,fun u hu v hv b => best v hv u hu b⟩

theorem mirror_pay_optimal_zero (h : Mirror B A f zero true) (hi : live A i) (n : ℤ) (s : Bool) :
    optimal (paySite A i true) (allow A n zero i false) (allow A n zero i true) s ↔
    optimal (paySite B (f i) true) (allow B n zero (f i) false) (allow B n zero (f i) true) s := by
  have table (l z r : Bool) :
      (paySite A i true).F l z r = (paySite B (f i) true).F r z l := by
    have e : (paySite A i true).F l z r = (paySite B (f i) false).F l z r :=
      h.pay_words hi true l z r
    exact e.trans (pay_flip B (f i) false l z r)
  rw [mirror_allow_zero h hi,mirror_allow_zero h hi n true]
  simp only [optimal,table,Bool.not_true,Bool.not_false]
  constructor
  · rintro ⟨l,r,hl,hr,best⟩
    exact ⟨r,l,hr,hl,fun u hu v hv b => best v hv u hu b⟩
  · rintro ⟨l,r,hl,hr,best⟩
    exact ⟨r,l,hr,hl,fun u hu v hv b => best v hv u hu b⟩

theorem Valid.basis_optimal (h : Valid A n) (x : State) :
    optimal (site A i true) (allow A n x i false) (allow A n x i true) (basis A i
      (allow A n x i false) (allow A n x i true)) := by
  let L := allow A n x i false
  let R := allow A n x i true
  obtain ⟨l,r,p⟩ := pick_minimum (site A i true) (L:=L) (R:=R)
    (h.nonempty _ _ _) (h.nonempty _ _ _) ((entry A i).tie L R)
  exact ⟨l,r,p.left,p.right,p.low⟩

theorem mirror_basis_zero (h : Mirror B A f zero true) (ha : Valid A n) (hb : Valid B n)
    (tie : Tie B A f zero true) (hi : live A i) :
    basis B (f i) (allow B n zero (f i) false) (allow B n zero (f i) true) =
      basis A i (allow A n zero i false) (allow A n zero i true) := by
  have eq := mirror_optimal_zero h hi n
  have yes := ha.basis_optimal (i:=i) zero
  have alt := (eq _).mpr (hb.basis_optimal (i:=f i) zero)
  by_contra no
  have both (s : Bool) : optimal (site A i true) (allow A n zero i false)
      (allow A n zero i true) s := by
    have choose : s = basis A i (allow A n zero i false) (allow A n zero i true) ∨
        s = basis B (f i) (allow B n zero (f i) false) (allow B n zero (f i) true) := by
      revert no
      generalize basis A i (allow A n zero i false) (allow A n zero i true) = a
      generalize basis B (f i) (allow B n zero (f i) false) (allow B n zero (f i) true) = b
      cases a <;> cases b <;> cases s <;> decide
    exact choose.elim (fun e => e.symm ▸ yes) (fun e => e.symm ▸ alt)
  have both' := fun s => (eq s).mp (both s)
  have t := tie i hi _ _ both
  simp only [Mirror.mask,zero,ite_self,swap_none,↓reduceIte] at t
  have e : (entry A i).tie (allow A n Paths.zero i false) (allow A n Paths.zero i true) =
      (entry B (f i)).tie (allow B n Paths.zero (f i) false) (allow B n Paths.zero (f i) true) := by
    have l : allow A n zero i false = allow B n zero (f i) true := mirror_allow_zero h hi n false
    have r : allow A n zero i true = allow B n zero (f i) false := mirror_allow_zero h hi n true
    rw [← r,← l]
    exact t
  apply no
  simp only [basis,pick,both,both',e,↓reduceIte]

theorem mirror_step_zero (h : Mirror B A f zero true) (ha : Valid A n) (hb : Valid B n)
    (tie : Tie B A f zero true) (hi : live A i) :
    step B n zero (f i) = step A n zero i := by
  have hj := (h.places i).mp hi
  have fav := mirror_basis_zero h ha hb tie hi
  simp only [step,hj,hi,↓reduceIte,fav,pick,mirror_pay_optimal_zero h hi]

end Burnside253.Incoming

namespace Burnside253.Paths.Track.Records
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (Chain live entry)
variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {A B : Chain} {code : Wd m → ℕ}
    {g : Cube T D hn N p O}

/-- Pointwise, with no hypothesis on the decisions at other sites. -/
theorem reflect_step {f : Cube T D hn N q Y} (h : Records g A) (hf : Records f B)
    (base : Reflected N p q O Y)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) (hi : On N i) :
    Incoming.step B n zero (N+1-i) = Incoming.step A n zero i := by
  have geo : ∀ j, On N j → ReflectedAt g f j (N+1-j) :=
    fun _ hj => g.reflected_at f base hj
  exact Incoming.mirror_step_zero (h.reflect_mirror hf geo) h.force_valid hf.force_valid
    (h.reflect_tie hf geo tg tf) (h.isOn.mpr hi)

end Burnside253.Paths.Track.Records
end

-- Burnside253/ShiftSync
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Two different registrations suffice to check the zero-state
choices. Active bits must be common to the two charts, and the descending
induction can be performed in either chart at a common site. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
open Descending (Chain entry live descending)
open Incoming (solve step)

variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {p q : ℕ → ℕ} {O Y : Config m} {A B : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}

theorem Records.shared_decision [st : Stable T] (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q Y)
    (word : O.w = Y.w)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (cover : ∀ i j, On N i → On M j → O.s i = Y.s j →
      step A n zero i = false ∨ step B n zero j = false) :
    O.w ∈ Decided.fixedWords T := by
  have c : Contact g f zero := ⟨by rw [g.start,word]⟩
  have a := h.force_valid
  have b := hf.force_valid
  have l := c.pin_left208 h a iy st.mix st.lb
  have r := c.edge_right208 st.mix ix hf st.lb
  have eq := c.edge_sync h hf l r listCode_injective st.ho st.hs st.hk tg tf
  have eq' (i j) (e : MatchSites N M (g.v zero) Y i j) :
      solve A n i = solve B n j := by
    have s := eq.solve_eq (a.relabel _) b e
    rw [a.relabel_solve zero (h.isOn.mpr e.1)] at s
    exact s
  have all (i) (hi : live A i) : solve A n i = false := by
    refine descending (A:=A) (P:=fun j => solve A n j = false) ?_ i hi
    intro t ht prior
    by_cases paired : ∃ j, MatchSites N M (g.v zero) Y t j
    swap
    · have d := (l _ ((h.renamed _).mpr (h.isOn.mp ht)) (not_exists.mp paired)).1
      rw [a.relabel_solve _ ht] at d
      exact d
    obtain ⟨j,e⟩ := paired
    have mark := e
    rw [g.start] at mark
    obtain ⟨same,per⟩ := mark.span_period g.pin_start f.pin_start word
    rcases cover t j mark.1 mark.2.1 same with first|last
    · rw [Incoming.solve_eq]
      exact (Incoming.step_congr n prior).trans first
    rw [eq' _ _ e,Incoming.solve_eq]
    refine (Incoming.step_congr n ?_).trans last
    intro v hv high
    by_cases pair : ∃ u, MatchSites N M (g.v zero) Y u v
    swap
    · exact (r _ hv (not_exists.mp pair)).1
    obtain ⟨u,o⟩ := pair
    rw [←eq' _ _ o]
    apply prior u (h.isOn.mpr o.1)
    rw [h.period _ ht,h.period _ (h.isOn.mpr o.1),per]
    rw [hf.period _ (hf.isOn.mpr mark.2.1),hf.period _ hv] at high
    rw [g.start] at o
    rwa [(o.span_period g.pin_start f.pin_start word).2]
  have done : Incoming.solve A n = zero := by
    funext j
    by_cases hj : live A j
    · exact all _ hj
    exact Incoming.outside hj _
  exact (ChartOf.make g ix h tg).membership.mpr (Incoming.zero_iff.mp done)

#print axioms Records.shared_decision
end Burnside253.Paths.Track
end

-- Burnside253/GlueInverse
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Reversing the common power, both outside words and the complete
charts used to recognize a fixed word. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X a : Wd m} {A : Chain}

theorem NewFree.rev (ha : NewFree T a) (hn : 1 ≤ n) : NewFree T (invRev a) := by
  refine ⟨S41.primitive_invRev ha.1,S41.cycRed_invRev ha.2.1,?_⟩
  intro j hj bad
  have back : invRev (List.replicate n (invRev a)).flatten ∈ (setData T (withRoots T)).Rel j := by
    by_cases eq : j = k+1
    · subst j
      exact (selected_ih3 T (withRoots T) hn rfl).2.2.1 _ bad
    exact (setData T (withRoots T)).ih3_inv j (rk_mono (show j ≤ k by omega) le_rfl) _ bad
  rw [S41.invRev_pow,FreeGroup.invRev_invRev] at back
  exact ha.2.2 j hj back

theorem rev_join (a L R : Wd m) (d : ℕ) :
    invRev (joinAt a d L R) = joinAt (invRev a) d (invRev R) (invRev L) := by
  simp only [joinAt,FreeGroup.invRev_append,S41.invRev_pow,List.append_assoc]

end Burnside253.Paths.Hub
end

-- Burnside253/GlueIndex
section
-- SPDX-License-Identifier: GPL-3.0-only






/-! Comparison of the actual complete lists at a common prefix. A
strict end inequality preserves the right blocker. The reverse
comparison rules out inserted marks and hence any change of index. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind Geometry Windows LocalGeometry Hub
open Square (Span Label span)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m}

namespace Index
variable (ix : Index F N p X) (iy : Index F M q Y)
include ix iy

/-- An ordered copy of an interval starting at b cannot end earlier
than the length of the interval permits. The offsets are in letters. -/
theorem interval_lower {b c l r : ℕ} (hb : 0 < b) (start : b ≤ i)
    (hi : On N i) (hj : On M j)
    (pos : (X.s i).start+r = (Y.s j).start+l)
    (all : ∀ t, b ≤ t → t ≤ i → ∃ u, On M u ∧ c ≤ u ∧
      (X.s t).start+r = (Y.s u).start+l) : c+i ≤ b+j := by
  induction i,start using Nat.le_induction generalizing j with
  | base =>
    obtain ⟨u,hu,le,e⟩ := all b le_rfl le_rfl
    have := (iy.le_start hu hj).mpr (by omega)
    omega
  | succ i h ih =>
    obtain ⟨u,hu,le,e⟩ := all i h (by omega)
    have hi' : On N i := ⟨by omega,by have := hi.2;omega⟩
    have bound := ih hi' hu e (fun t ht lt => all t ht (by omega))
    have upper := (ix.strict hi' hi (Nat.lt_succ_self i)).1
    have test := iy.le_start hj hu
    omega

variable [fx : Forward ix P.length] [fy : Forward iy P.length]
include fx fy

theorem prefix_copy (ex : X.w = P++U) (ey : Y.w = P++W) (hi : On N i)
    (before : (X.s i).stop < P.length) :
    ∃ j, On M j ∧ X.s i = Y.s j ∧ p i = q j := by
  have same : SamePrefix X.w Y.w P.length := by
    intro t ht
    rw [ex,ey,List.getElem?_append_left ht,List.getElem?_append_left ht]
  have reg : Square.Rich F Y.w (p i) (X.s i) := by
    obtain ⟨x,c,eq,run,hit⟩ := ix.rich45 hi
    exact ⟨x,c,eq,run.copy same before (by rw [ey,List.length_append];omega),hit⟩
  have low : LightL F Y.w (p i) (X.s i) := by
    rcases fx.light i hi before with full|small
    · obtain ⟨x,c,eq,run,hit⟩ := full
      exact .inl ⟨x,c,eq,run.copy same before (by rw [ey,List.length_append];omega),hit⟩
    right
    intro r I bar rich45 lt
    have earlier := (bar.order (LetterBlock.bar reg) lt).trans before
    have copy : Square.Rich F X.w r I := by
      obtain ⟨x,c,eq,run,hit⟩ := rich45
      exact ⟨x,c,eq,run.copy (fun t h => (same t h).symm) earlier
        (by rw [ex,List.length_append];omega),hit⟩
    exact small _ _ (LetterBlock.bar copy) copy lt
  obtain ⟨j,hj,s,t⟩ := fy.covers _ _ reg before low
  exact ⟨j,hj,s.symm,t.symm⟩

private theorem prefix_lower (ex : X.w = P++U) (ey : Y.w = P++W)
    (hi : On N i) (hj : On M j) (before : (X.s i).stop < P.length)
    (s : X.s i = Y.s j) : i ≤ j := by
  have low : 1+i ≤ 1+j := by
    apply ix.interval_lower iy (l:=0) (r:=0) (by decide) hi.1 hi hj (by rw [s])
    intro t ht lt
    have on : On N t := ⟨ht,lt.trans hi.2⟩
    obtain ⟨u,hu,eq,_⟩ := ix.prefix_copy iy ex ey on ((ix.le_stop on hi lt).trans_lt before)
    exact ⟨u,hu,hu.1,by rw [eq]⟩
  omega

theorem prefix_site (ex : X.w = P++U) (ey : Y.w = P++W) (hi : On N i)
    (before : (X.s i).stop < P.length) : On M i ∧ X.s i = Y.s i ∧ p i = q i := by
  obtain ⟨j,hj,s,per⟩ := ix.prefix_copy iy ex ey hi before
  have a := ix.prefix_lower iy ex ey hi hj before s
  have b := iy.prefix_lower ix ey ex hj hi (by rw [← s];exact before) s.symm
  obtain rfl := le_antisymm a b
  exact ⟨hj,s,per⟩

theorem prefix_sites (ex : X.w = P++U) (ey : Y.w = P++W) (hi : On N i)
    (before : (X.s i).stop < P.length) :
    ∀ j, On N j → j ≤ i → On M j ∧ X.s j = Y.s j ∧ p j = q j :=
  fun _ hj le => ix.prefix_site iy ex ey hj ((ix.le_stop hj hi le).trans_lt before)

end Index
namespace Index
variable (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
include ix

/-- No mark meeting a power of the new free period can cover a full
window of length twice that period. The witness of a canonical tenth
power need not be the word being indexed. -/
theorem stop_in_power {d z : ℕ} (ha : NewFree T a) (old : Z ∈ T.Can k)
    (sub : (List.replicate 10 a).flatten <:+: Z)
    (ex : X.w = L++(List.replicate d a).flatten++U)
    (hi : On N i) (start : (X.s i).start ≤ L.length+z) (room : z+2*a.length ≤ d*a.length) :
    (X.s i).stop < L.length+z+2*a.length := by
  by_contra! bad
  obtain ⟨u,hit,s,_⟩ := ix.label hi
  have good := Marks.mem_iff.mp hit
  have st : (X.s i).start = u.start := by rw [s]; rfl
  have en : (X.s i).stop = u.stop := by rw [s];exact Nat.add_sub_of_le good.run.order
  obtain ⟨b,hb,r,line⟩ := good.current
  let A := (List.replicate d a).flatten
  let V := (A.drop z).take (2*a.length)
  have len : V.length = 2*a.length := by
    unfold V A
    rw [List.length_take,List.length_drop,length_flatten_replicate]
    omega
  have fa : FracPower a V :=
    ⟨d,(List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
  have fb : FracPower b V := by
    apply fracPower_of_letters ((nextRoots T hn).primitive _ hb).length_pos (ρ:=r+(L.length+z))
    intro t ht
    rw [len] at ht
    have bound : z+t < A.length := by unfold A;rw [length_flatten_replicate];omega
    unfold V
    rw [List.getElem?_take_of_lt ht,List.getElem?_drop,← at_middle L A U bound]
    have rd := good.run
    rw [ex,line] at rd
    unfold A
    rw [rd.at_pos _ (by omega) (by omega),lineOf_pw]
    simp only [Nat.add_assoc]
  rw [nextRoots_eq T (Burnside253.Step.withRoots T) hn rfl] at hb
  exact (splice_overlap hn rfl ha.1 ha.2.2 old sub hb fa fb).ne len

end Index
end Burnside253.Paths.Track
end

-- Burnside253/GlueIndexShift
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! In a common internal block both blocking letters must be shared.
Absolute positions can shift in either direction. Within the block the
difference of index numbers stays constant. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind Geometry Windows LocalGeometry
open Square (Span Label span)

namespace Index
variable {m N M i j t u : ℕ} {F : Roots (Fin m × Bool)}
    {X Y : Config m} {p q : ℕ → ℕ} {L R P Q V : Wd m}
    (ix : Index F N p X) (iy : Index F M q Y)
def ReadyBand (_ix : Index F N p X) (l r : ℕ) : Prop :=
  ∀ a I, Square.Rich F X.w a I → l ≤ I.start → I.stop < r →
    ∃ i, On N i ∧ X.s i = I ∧ p i = a

theorem ReadyBand.mono {ix : Index F N p X} {b c d e : ℕ}
    (reg : ix.ReadyBand b c) (le : b ≤ d) (ge : e ≤ c) : ix.ReadyBand d e :=
  fun a I hit l r => reg a I hit (le.trans l) (r.trans_le ge)

include ix iy

theorem internal_site {b c : ℕ} (ex : X.w = L++V++R) (ey : Y.w = P++V++Q)
    (hi : On N i) (left : L.length < (X.s i).start)
    (right : (X.s i).stop < L.length+V.length)
    (reg : iy.ReadyBand b c) (hl : b+L.length ≤ (X.s i).start+P.length)
    (hr : (X.s i).stop+P.length < c+L.length) :
    ∃ j, On M j ∧ (X.s i).start+P.length = (Y.s j).start+L.length ∧
      (X.s i).width = (Y.s j).width ∧ p i = q j := by
  have block : LetterBlock X.w Y.w L.length P.length V.length := by
    refine ⟨by rw [ex,List.length_append,List.length_append];omega,
      by rw [ey,List.length_append,List.length_append];omega,?_⟩
    intro i t li ri e
    have pos : i-L.length < V.length := by omega
    rw [ex,ey,show t = P.length+(i-L.length) by omega,
      show i = L.length+(i-L.length) by omega]
    simp only [Nat.add_sub_cancel_left,at_middle _ _ _ pos]
  let I : Span := ⟨(X.s i).start+P.length-L.length,(X.s i).width⟩
  have eq : (X.s i).start+P.length = I.start+L.length := by simp only [I];omega
  have w : (X.s i).width = I.width := rfl
  have rich45 := block.rich45 (ix.rich45 hi) left right eq w
  obtain ⟨j,hj,s,d⟩ := reg _ _ rich45 (by omega) (by unfold Span.stop at hr ⊢;omega)
  rw [←s] at eq w
  exact ⟨j,hj,eq,w,d.symm⟩

private theorem interior_lower {b c : ℕ}
    (ex : X.w = L++V++R) (ey : Y.w = P++V++Q)
    (hb : On N b) (hc : On M c) (hi : On N i) (hj : On M j) (le : b ≤ i)
    (left : L.length < (X.s b).start) (right : (X.s i).stop < L.length+V.length)
    (anchor : (X.s b).start+P.length = (Y.s c).start+L.length)
    (last : (X.s i).start+P.length = (Y.s j).start+L.length)
    (w : (X.s i).width = (Y.s j).width)
    (reg : iy.ReadyBand (Y.s c).start ((Y.s j).stop+1)) :
    c+i ≤ b+j := by
  apply ix.interval_lower iy hb.1 le hi hj last
  intro t h₁ h₂
  have ht : On N t := ⟨hb.1.trans_le h₁,h₂.trans hi.2⟩
  have st := (ix.le_start hb ht).mp h₁
  have bnd := ix.le_stop ht hi h₂
  obtain ⟨u,hu,eq,_⟩ := ix.internal_site iy ex ey ht (left.trans_le st)
    (bnd.trans_lt right) reg (by omega) (by unfold Span.stop at bnd ⊢;omega)
  exact ⟨u,hu,(iy.le_start hc hu).mpr (by omega),eq⟩

theorem internal_at (ex : X.w = L++V++R) (ey : Y.w = P++V++Q)
    (hi : On N i) (hj : On M j)
    (left : L.length < (X.s i).start)
    (anchor : (X.s i).start+P.length = (Y.s j).start+L.length)
    (ht : On N t) (le : i ≤ t) (right : (X.s t).stop < L.length+V.length)
    (rx : ix.ReadyBand (X.s i).start ((X.s t).stop+1))
    (ry : iy.ReadyBand (Y.s j).start ((X.s t).stop+P.length-L.length+1)) :
    On M (j+(t-i)) ∧ (X.s t).start+P.length = (Y.s (j+(t-i))).start+L.length ∧
      (X.s t).width = (Y.s (j+(t-i))).width ∧ p t = q (j+(t-i)) := by
  have st := (ix.le_start hi ht).mp le
  obtain ⟨u,hu,eq,w,per⟩ := ix.internal_site iy ex ey ht (left.trans_le st) right ry (by omega) (by omega)
  have lower := ix.interior_lower iy ex ey hi hj ht hu le left right anchor eq w
    (ry.mono le_rfl (by unfold Span.stop;omega))
  have upper := iy.interior_lower ix ey ex hj hi hu ht ((iy.le_start hj hu).mpr (by omega))
    (by omega) (by unfold Span.stop at right ⊢;omega) anchor.symm eq.symm w.symm rx
  rw [show j+(t-i) = u by omega]
  exact ⟨hu,eq,w,per⟩

omit iy
variable {a : Wd m} {d s : ℕ}
/-- The same word contains two overlapping copies of the block of
d−1 periods. The first copied mark fixes a positive index shift, and
the comparison of internal intervals determines every remaining index. -/
theorem shift_sites (ex : X.w = L++(List.replicate d a).flatten++R)
    (head : On N t) (left : L.length < (X.s t).start)
    (room : (X.s t).stop+s*a.length < L.length+d*a.length)
    (reg : ix.ReadyBand (X.s t).start ((X.s t).stop+s*a.length+1))
    (pos : 0 < s) (pa : 0 < a.length) :
    ∃ r, 0 < r ∧ On N (t+s*r) ∧ (X.s (t+s*r)).stop = (X.s t).stop+s*a.length ∧
      ∀ j, t ≤ j → j+r ≤ t+s*r →
        (X.s (j+r)).start = (X.s j).start+a.length ∧
        (X.s (j+r)).width = (X.s j).width ∧ p (j+r) = p j := by
  have grow : a.length ≤ s*a.length := Nat.le_mul_of_pos_left _ pos
  have dp : d ≠ 0 := by
    rintro rfl
    rw [Nat.zero_mul] at room
    unfold Span.stop at room
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dp
  have ex₁ : X.w = L++(List.replicate d a).flatten++(a++R) := by
    rw [ex,S71d.pow_succ_eq']
    simp only [List.append_assoc]
  have ex₂ : X.w = (L++a)++(List.replicate d a).flatten++R := by
    rw [ex,S71d.pow_succ_eq]
    simp only [List.append_assoc]
  have al : d.succ*a.length = d*a.length+a.length := Nat.succ_mul _ _
  obtain ⟨u,hu,anchor,_,_⟩ := ix.internal_site ix ex₁ ex₂ head left
    (by rw [length_flatten_replicate];omega) reg
    (by rw [List.length_append];omega) (by rw [List.length_append];omega)
  rw [List.length_append] at anchor
  have tu : t < u := lt_of_not_ge (by
    intro bad
    have := (ix.le_start hu head).mp bad
    omega)
  let r := u-t
  have tr : t+r = u := Nat.add_sub_of_le tu.le
  have step (j : ℕ) (hj : On N j) (lo : t ≤ j)
      (ok : (X.s j).stop+a.length < L.length+d.succ*a.length)
      (cap : (X.s j).stop+a.length ≤ (X.s t).stop+s*a.length) :
      On N (j+r) ∧ (X.s (j+r)).start = (X.s j).start+a.length ∧
        (X.s (j+r)).width = (X.s j).width ∧ p (j+r) = p j := by
    obtain ⟨next,st,w,per⟩ := ix.internal_at ix ex₁ ex₂ head hu left
      (by rw [List.length_append,anchor]) hj lo
      (by rw [length_flatten_replicate];rw [Nat.succ_mul] at ok;omega)
      (reg.mono le_rfl (by omega)) (reg.mono (by omega) (by rw [List.length_append];omega))
    rw [List.length_append] at st
    rw [show j+r = u+(j-t) by omega]
    exact ⟨next,by omega,w.symm,per.symm⟩
  have walk (v : ℕ) (hv : v ≤ s) :
      On N (t+v*r) ∧ (X.s (t+v*r)).stop = (X.s t).stop+v*a.length := by
    induction v with
    | zero => simpa using head
    | succ v ih =>
      obtain ⟨on,st⟩ := ih (by omega)
      have below := Nat.mul_le_mul_right a.length hv
      rw [Nat.succ_mul] at below
      obtain ⟨next,eq,w,_⟩ := step _ on (by omega) (by omega) (by omega)
      rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc]
      refine ⟨next,?_⟩
      unfold Span.stop at st ⊢
      omega
  obtain ⟨last,en⟩ := walk s le_rfl
  refine ⟨r,by omega,last,en,?_⟩
  intro j lo hi
  have on : On N j := ⟨head.1.trans_le lo,by have := last.2;omega⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.succ_mul] at hi room
  obtain ⟨prev,stop⟩ := walk s (by omega)
  have := ix.le_stop on prev (by omega)
  exact (step j on lo (by omega) (by rw [Nat.succ_mul];omega)).2

end Index
end Burnside253.Paths.Track
end
