module
public import Stage37
public import Stage38

@[expose] public section

-- Burnside253/CushSharp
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
    (ss : CushBand T Y v K F.length G.length C t u r)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

theorem edge_cushion [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (absent : Missing N K (g.v (Incoming.solve A n)) Y b)
    (lt : t < b) (gt : b < u) (safe : t+2 ≤ b ∧ b+2 ≤ u) (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c) :
    (t+r+1 ≤ c → U.length < (O.s i).start + 42*p i) ∧
    (c+r+1 ≤ u → (O.s i).stop < U.length+M.length+42*p i) := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := ss.block
  have back := ss.back base hl' tl'
  have lo := ss.first.1.1
  have hi := ss.last.1.2
  have short := last.2.1.2
  have before := ss.before base

  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := hl.isOn.mpr (ss.on j lo hi)
  have miss := ct.no_all_high ix hl il absent lt gt safe (by omega) valid
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  constructor
  · intro late
    by_contra! room
    have peaks := h.cush_high ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2 last room
    exact miss (fun _ lj uj => per.fill_high (fun w l h => (peaks w l h).1) late lj uj)
      (fun _ lj uj => per.fill_loud valid (fun w l h => (peaks w l h).2) late lj uj)
  intro early
  have high : V.length < O.w.length-(O.s i).stop+42*p i := by
    by_contra! room
    have peaks := h.cush_high_right ix tg ct il il' hl' base lb
      (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩
      mr' ss.last.1.reverse before last room
    have on (j) (lj : t ≤ j) (uj : j ≤ u) := ss.on j lj uj
    have pMirror (j) (lj : t ≤ j) (uj : j ≤ u) :
        (entry C' (K+1-j)).p = (entry C j).p := by
      rw [hl'.period _ (hl'.isOn.mpr (on j lj uj).reverse),hl.period _ (valid j lj uj),
        base.period _ (on j lj uj)]
    apply miss
    · intro j lj uj
      have mark := on j lj.le uj.le
      have peak : Incoming.StrongPeak C' n (K+1-j) :=
        back.fill_high (fun w l h => (peaks w l h).1) (by omega) (by omega) (by omega)
      refine ⟨hl.reflect_mean hl' base mark peak.1,?_,?_⟩
      · intro low
        apply peak.2.1
        intro y x
        specialize low x y
        rw [pMirror j lj.le uj.le,hl'.reading _ (hl'.isOn.mpr mark.reverse)]
        rw [hl.reading _ (hl.isOn.mpr mark),l.reflect_width l' base mark] at low
        exact low
      intro x y small low
      apply peak.2.2 y x
      · rw [pMirror j lj.le uj.le,hl'.reading _ (hl'.isOn.mpr mark.reverse)]
        rw [hl.reading _ (hl.isOn.mpr mark),l.reflect_width l' base mark] at small
        exact small
      intro e f
      have q := low f e
      have mirror := hl.reflect_mirror hl' (fun _ h => l.reflected_at l' base h)
      rw [mirror.pay_words (hl.isOn.mpr mark),mirror.pay_words (hl.isOn.mpr mark)] at q
      rw [Incoming.pay_flip C' (K+1-j) true,Incoming.pay_flip C' (K+1-j) true]
      exact q
    · intro j lj uj
      apply (hl.reflect_loud hl' base (on j (by omega) (by omega)) (on _ (by omega) (by omega))).mp
      exact back.fill_loud (fun z l h => hl'.isOn.mpr ⟨by omega,by omega⟩)
        (fun w l h => (peaks w l h).2) (by omega) (by omega) (by omega)
  have bound := (g.pin_start.bar _ last.1).bound
  rw [word,List.length_append,List.length_append] at bound high
  omega

theorem sharp_cushion [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (absent : Missing N K (g.v (Incoming.solve A n)) Y b)
    (lt : t < b) (gt : b < u) (safe : t+2 ≤ b ∧ b+2 ≤ u) (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c)
    (late : t+r+1 ≤ c) (early : c+r+1 ≤ u) :
    U.length < (O.s i).start + 42*p i ∧
    (O.s i).stop < U.length+M.length+42*p i ∧
    Meets U M (O.s i) ∧ (O.s i).width < 115*p i := by
  obtain ⟨low,high⟩ := h.edge_cushion ix tg ct il hl tl (by omega) prep word left right pre suf ml mr ss absent lt gt safe last
  specialize low late
  have up := high early
  have bar := g.pin_start.bar _ last.1
  rw [word] at bar
  have width := ix.width_lower last.1
  refine ⟨low,up,?_,?_⟩
  · unfold Meets Square.Span.stop
    unfold Square.Span.stop at up
    omega
  exact lt_of_not_ge fun wide => up.not_ge ((prep.seam.anchor bar wide).resolve_left low.not_ge)


#print axioms sharp_cushion

end Records
end Burnside253.Paths.Track
end

-- Burnside253/CushFew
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
    (ss : CushBand T Y v K F.length G.length C t u r)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

theorem absent_cushion [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) (mix : Mix T ∨ 211 ≤ n) (len : t+6*r+5 ≤ u) (room : t+2*r+13 ≤ u) : False := by
  have hr := ss.block.pos
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := ss.on j lo hi
  have near : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+3*r+1) (u-(3*r+1)) := by
    intro i j q lo hi
    exact (h.central_cushion ix tg ct il hl tl (by omega) prep word left right pre suf ml mr ss
      q lo (by omega)).2.2.1
  obtain ⟨c,lo,hi,miss⟩ := ct.miss_four il ix word prep.seam
    (valid (t+3*r+1) (by omega) (by omega)) (valid (u-(3*r+1)) (by omega) (by omega)) near (by omega)
  have short : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+r+1) (u-(r+1)) := by
    intro i j q lo' hi'
    exact (h.sharp_cushion ix tg ct il hl tl lb prep word left right pre suf ml mr ss miss (by omega) (by omega) ⟨by omega,by omega⟩ q lo' (by omega)).2.2.1
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have cut := ct.no_twelve il ix word prep.seam
    (valid (t+r+1) (by omega) (by omega)) (valid (u-(r+1)) (by omega) (by omega)) short (fun z lt gt => core z (by omega) (by omega)) h (h.pin_contact ix tg mix (by omega) left right (prep.left.trans pre) (prep.right.trans suf) word) fitL fitR
  omega


#print axioms absent_cushion

end Records
end Burnside253.Paths.Track
end

-- Burnside253/CushPay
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

namespace Contact
variable {x : Descending.State}

theorem no_free_high [Stable T] (ct : Contact g l x)
    (ix : Index (nextRoots T one) N p O)
    (il : Index (nextRoots T one) K v Y) (hl : Records l C)
    (lb : 191 ≤ n) (core : Essential (nextRoots T one) Y.w (v j) (Y.s j))
    (lt : On K (j-1)) (gt : On K (j+1)) (miss : Missing N K (g.v x) Y j)
    (high : Incoming.StrongPeak C n j) (free : (g.fee x K Y j).card = 0) : False := by
  obtain ⟨a,gap⟩ := (g.valid x).toOrdered.gap (M:=Y.s j)
    (fun i hi e => miss.2 i ⟨hi,miss.1,e⟩)
  have site : InCut N K (g.v x) Y a j := ⟨miss.1,gap⟩
  obtain ⟨b,d,yes,left,right,small⟩ := ct.free_turn il Stable.mix ix site core lt gt free
  have live' := hl.isOn.mpr miss.1
  have bound : (entry C j).F b false d < 51*((entry C j).p:ℤ) := by
    rw [hl.reading _ live',hl.period _ live'];exact_mod_cast small
  obtain ⟨e,f,big⟩ : ∃ e f, ((n:ℤ)-44)*((entry C j).p:ℤ) < (entry C j).F e false f + (entry C j).F e false f := by
    by_contra! no
    rcases high.1 with ⟨r,lo⟩|⟨l,lo⟩
    · have := no false r;have := no true r;omega
    have := no l false;have := no l true;omega
  have pos := mul_le_mul_of_nonneg_right (show (191:ℤ) ≤ n by omega)
    (Int.natCast_nonneg (entry C j).p)
  rw [sub_mul] at big
  have tbl := hl.force_valid.table _ live' true
  have loud : ¬ Descending.silent C (j-1) true := by
    intro silent
    have prev := Incoming.silent_reversed (hl.isOn.mpr lt)
      (by rw [Nat.sub_add_cancel miss.1.1];exact live')
    rw [Nat.sub_add_cancel miss.1.1] at prev
    have eq := hl.force_valid.toGood.quiet live' (prev.mpr silent) f false e b
    have le := tbl.col b false f d
    simp only [Descending.site,Bool.false_eq_true,↓reduceIte] at eq le
    omega
  have next : ¬ Descending.silent C j true := by
    intro silent
    have eq := hl.force_valid.toGood.quiet live' silent e false f d
    have le := tbl.row e b false d
    simp only [Descending.site,Bool.false_eq_true,↓reduceIte] at eq le
    omega
  exact ct.no_exposed ix il hl lt gt loud next miss lb high.1
    (fun a b small => high.2.2 a b (by omega))

end Contact
#print axioms Contact.no_free_high
end Burnside253.Paths.Track
end

-- Burnside253/CushPhase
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

namespace Contact
variable {x : Descending.State}

private theorem cush_four {a b c d : ℕ}
    (ab : a ≠ b ∧ a ≤ b + 2 ∧ b ≤ a + 2)
    (ac : a ≠ c ∧ a ≤ c + 2 ∧ c ≤ a + 2)
    (ad : a ≠ d ∧ a ≤ d + 2 ∧ d ≤ a + 2)
    (bc : b ≠ c ∧ b ≤ c + 2 ∧ c ≤ b + 2)
    (bd : b ≠ d ∧ b ≤ d + 2 ∧ d ≤ b + 2)
    (cd : c ≠ d ∧ c ≤ d + 2 ∧ d ≤ c + 2) : False := by omega

theorem no_paid_peak [Stable T] (ct : Contact g l x) (il : Index (nextRoots T one) K v Y)
    (ix : Index (nextRoots T one) N p O) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V) (cost : Cube.ShortCost g U M)
    (fitL : Fits (nextRoots T one).set (n+44) U)
    (fitR : Fits (nextRoots T one).set (n+44) V)
    (hl : Records l C)
    (len : t+15 ≤ u) (lb : 191 ≤ n) (per : Incoming.Repeated C t u 2)
    (valid : ∀ j, t ≤ j → j ≤ u → On K j)
    (near : Centered O N K (g.v x) Y U M (t+3) (u-3))
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (early : b = t+1 ∨ b = t+2) (peak : Incoming.StrongPeak C n b) : False := by
  have step (z) (lo : t < z) (hi : z+2 < u) (peak : Incoming.StrongPeak C n z) :
      Incoming.StrongPeak C n (z+2) := by
    have eq := per.eq z lo hi
    refine ⟨?_,(per.thick_iff lo hi).mpr peak.2⟩
    unfold Incoming.MeanPeak
    rw [eq]
    exact peak.1
  let R := MatchSites N K (g.v x) Y
  let fee := g.fee x K Y
  let pay (j i : ℕ) := On N i ∧ Meets U M (O.s i) ∧ t+3 ≤ j ∧ j+3 ≤ u ∧
    ((∃ c, R i c ∧ c=j) ∨ i ∈ fee j)
  have short {j i : ℕ} (h : i ∈ fee j) : i ∈ g.unseen x K Y := by
    classical
    exact (Finset.mem_filter.mp h).1
  have find (j : ℕ) (lo : t+3 ≤ j) (hi : j+3 ≤ u) (high : Incoming.StrongPeak C n j) : ∃ i, pay j i := by
    by_cases has : ∃ i, R i j
    · obtain ⟨i,r⟩ := has
      exact ⟨i,r.1,near _ _ r lo (by omega),lo,hi,.inl ⟨_,r,rfl⟩⟩
    have miss : Missing N K (g.v x) Y j :=
      ⟨valid _ (by omega) (by omega),fun i h => has ⟨i,h⟩⟩
    have zero : (fee j).card ≠ 0 := ct.no_free_high ix il hl lb (core _ (by omega) (by omega))
      (valid _ (by omega) (by omega)) (valid _ (by omega) (by omega)) miss high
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
  have p1 := step b (by omega) (by omega) peak
  have p2 := step _ (by omega) (by omega) p1
  have p3 := step _ (by omega) (by omega) p2
  have p4 := step _ (by omega) (by omega) p3
  have lower : t+3 ≤ b+2 := by omega
  have upper : b+2+2+2+2+3 ≤ u := by omega
  have f1 := find (b+2) lower (by omega) p1
  have f2 := find (b+2+2) (lower.trans (Nat.le_add_right _ _)) (by clear f1; omega) p2
  have f3 := find (b+2+2+2) (lower.trans (Nat.le_add_right _ 4)) (by clear f1 f2; omega) p3
  have f4 := find (b+2+2+2+2) (lower.trans (Nat.le_add_right _ 6)) upper p4
  obtain ⟨a,ha⟩ := f1
  obtain ⟨b₂,hb⟩ := f2
  obtain ⟨c,hc⟩ := f3
  obtain ⟨d,hd⟩ := f4
  exact cush_four (pair ha hb (by omega)) (pair ha hc (by omega)) (pair ha hd (by omega))
    (pair hb hc (by omega)) (pair hb hd (by omega)) (pair hc hd (by omega))

#print axioms no_paid_peak
end Contact
end Burnside253.Paths.Track
end

-- Burnside253/CushClear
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
    (ss : CushBand T Y v K F.length G.length C t u r)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

theorem edge_weak [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (enough : t+2 ≤ u) (weak : ∀ j, t < j → j < u → ¬ Incoming.StrongPeak C n j) (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c) :
    (t+2 ≤ c → U.length < (O.s i).start + 42*p i) ∧
    (c+2 ≤ u → (O.s i).stop < U.length+M.length+42*p i) := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := ss.block
  have back := ss.back base hl' tl'
  have lo := ss.first.1.1
  have hi := ss.last.1.2
  have short := last.2.1.2
  have before := ss.before base

  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := hl.isOn.mpr (ss.on j lo hi)
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  constructor
  · intro late
    by_contra! room
    have peaks := h.cush_high ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2 last room
    exact weak (t+1) (by omega) (by have := ss.last.1.2;have := ss.first.1.1;exact (show t+1 < u from by omega))
      (peaks _ (by omega) (by omega)).1
  intro early
  have high : V.length < O.w.length-(O.s i).stop+42*p i := by
    by_contra! room
    have peaks := h.cush_high_right ix tg ct il il' hl' base lb
      (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩
      mr' ss.last.1.reverse before last room
    have on (j) (lj : t ≤ j) (uj : j ≤ u) := ss.on j lj uj
    have pMirror (j) (lj : t ≤ j) (uj : j ≤ u) :
        (entry C' (K+1-j)).p = (entry C j).p := by
      rw [hl'.period _ (hl'.isOn.mpr (on j lj uj).reverse),hl.period _ (valid j lj uj),
        base.period _ (on j lj uj)]
    apply weak (u-1) (by omega) (by omega)
    · let j := u-1
      have lj : t < j := by unfold j;omega
      have uj : j < u := by unfold j;omega
      have mark := on j lj.le uj.le
      have peak : Incoming.StrongPeak C' n (K+1-j) :=
        (peaks _ (by omega) (by omega)).1
      refine ⟨hl.reflect_mean hl' base mark peak.1,?_,?_⟩
      · intro low
        apply peak.2.1
        intro y x
        specialize low x y
        rw [pMirror j lj.le uj.le,hl'.reading _ (hl'.isOn.mpr mark.reverse)]
        rw [hl.reading _ (hl.isOn.mpr mark),l.reflect_width l' base mark] at low
        exact low
      intro x y small low
      apply peak.2.2 y x
      · rw [pMirror j lj.le uj.le,hl'.reading _ (hl'.isOn.mpr mark.reverse)]
        rw [hl.reading _ (hl.isOn.mpr mark),l.reflect_width l' base mark] at small
        exact small
      intro e f
      have q := low f e
      have mirror := hl.reflect_mirror hl' (fun _ h => l.reflected_at l' base h)
      rw [mirror.pay_words (hl.isOn.mpr mark),mirror.pay_words (hl.isOn.mpr mark)] at q
      rw [Incoming.pay_flip C' (K+1-j) true,Incoming.pay_flip C' (K+1-j) true]
      exact q
  have bound := (g.pin_start.bar _ last.1).bound
  rw [word,List.length_append,List.length_append] at bound high
  omega


theorem all_two [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    (two : r=2) (size : t+15 ≤ u)
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (absent : Missing N K (g.v (Incoming.solve A n)) Y b) (safe : t+2 ≤ b ∧ b+2 ≤ u) : False := by
  subst r
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := ss.on j lo hi
  have short : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+3) (u-3) := by
    intro i j q lo' hi'
    exact (h.sharp_cushion ix tg ct il hl tl lb prep word left right pre suf ml mr ss absent (by omega) (by omega) safe q (by omega) (by omega)).2.2.1
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have cost := h.pin_contact ix tg mix (by omega) left right (prep.left.trans pre) (prep.right.trans suf) word
  have weak (j) (lo : t < j) (hi : j < u) : ¬Incoming.StrongPeak C n j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases early : j = t+1 ∨ j=t+2
      · exact ct.no_paid_peak il ix word prep.seam cost fitL fitR hl size lb ss.block valid short core early
      intro yes
      apply ih (j-2) (by omega) (by omega) (by omega)
      have eq := ss.block.eq (j-2) (by omega) (by omega)
      have thick := ss.block.thick_iff (j:=j-2) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 2 ≤ j)] at eq thick
      refine ⟨?_,thick.mp yes.2⟩
      unfold Incoming.MeanPeak
      rw [← eq]
      exact yes.1
  have near : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+2) (u-2) := by
    intro i j q lo hi
    obtain ⟨l,r⟩ := h.edge_weak ix tg ct il hl tl lb prep word left right pre suf ml mr ss (by omega) weak q
    specialize l lo
    specialize r (by omega)
    have w := ix.width_lower q.1
    unfold Meets Square.Span.stop
    unfold Square.Span.stop at r
    omega
  have cut := ct.no_twelve il ix word prep.seam
    (valid (t+2) (by omega) (by omega)) (valid (u-2) (by omega) (by omega)) near
    (fun z lt gt => core z (by omega) (by omega)) h cost fitL fitR
  omega
#print axioms all_two
end Records
end Burnside253.Paths.Track
end

-- Burnside253/CushManySeven
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The two pads have total length 5r+1. In seven periods there
are therefore 2r-1 central sites. Four suffice for the argument. -/
namespace Burnside253.Incoming
open Descending
variable {A B : Chain} {a b r d : ℕ}

private theorem at_top (per : Repeated A (a-1) (a+3*r) r)
    (dr : d < r)
    (high : ∀ j, j < r → (entry A (a+j)).p ≤ (entry A (a+d)).p) :
    PeakAt A a r d := by
  have pos := per.start
  refine ⟨dr,?_,?_⟩
  · by_cases eq : d=0
    · subst d
      have prior := per.per (a-1) le_rfl (by omega)
      rw [show a+0-1=a-1 by omega,←prior,show a-1+r=a+(r-1) by omega]
      exact high _ (by omega)
    rw [show a+d-1 = a+(d-1) by omega]
    exact high _ (by omega)
  by_cases last : d+1=r
  · rw [Nat.add_assoc,last,per.per a (by omega) (by omega)]
    exact high 0 (by omega)
  rw [Nat.add_assoc]
  exact high _ (by omega)

private theorem max_at (f : ℕ → ℕ) (r : ℕ) (pos : 0 < r) :
    ∃ d, d < r ∧ ∀ i, i < r → f i ≤ f d := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases z : r=0
    · exact ⟨0,by omega,fun i hi => by rw [show i=0 by omega]⟩
    obtain ⟨d,dr,p⟩ := ih (by omega)
    by_cases high : f d ≤ f r
    · refine ⟨r,by omega,?_⟩
      intro i hi
      by_cases small : i < r
      · exact (p i small).trans high
      rw [show i=r by omega]
    refine ⟨d,by omega,?_⟩
    intro i hi
    by_cases small : i < r
    · exact p _ small
    rw [show i=r by omega]
    exact (lt_of_not_ge high).le

theorem both_peaks (per : Repeated A (a-1) (a+3*r) r) (back : Repeated B (b-1) (b+3*r) r)
    (same : ∀ j, j < r → (entry B (b+j)).p = (entry A (a+(r-1-j))).p) :
    ∃ d e, PeakAt A a r d ∧ PeakAt B b r e ∧ d+e+1=r := by
  obtain ⟨d,dr,high⟩ := max_at (fun j => (entry A (a+j)).p) r per.pos
  refine ⟨d,r-1-d,at_top per dr high,at_top back (by omega) ?_,by omega⟩
  intro j hj
  rw [same j hj,same _ (by omega),show r-1-(r-1-d)=d by omega]
  exact high _ (by omega)

end Burnside253.Incoming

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
    (ss : CushBand T Y v K F.length G.length C t u r)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

set_option maxHeartbeats 1400000 in
theorem no_many7 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    {l₀ u₀ : ℕ}
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (eq : Y.w = P++ten W++Q) (shift : StrictShift Y v K P.length W.length l₀ u₀ r)
    (first : l₀ < t) (last : u < u₀) (len : t+7*r = u+1) (many : 3 ≤ r) : False := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := shift.block eq hl tl
  have back := shift.mirror_block eq base hl' tl'
  have low := shift.first.1.1
  have high := shift.last.1.2
  have pos := ss.block.pos
  have p : Incoming.Repeated C (t-1) (t+3*r) r :=
    ⟨by omega,pos,fun _ l q => per.per _ (by omega) (by omega),
      fun _ l q => per.eq _ (by omega) (by omega)⟩
  have p' : Incoming.Repeated C' (K+1-u-1) (K+1-u+3*r) r :=
    ⟨by omega,pos,fun _ l q => back.per _ (by omega) (by omega),
      fun _ l q => back.eq _ (by omega) (by omega)⟩
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := ss.on j lo hi
  have period (j : ℕ) (lo : t ≤ j) (hi : j+r ≤ u) :=
    ss.block.per j lo hi
  have same (j : ℕ) (lt : j < r) :
      (entry C' (K+1-u+j)).p = (entry C (t+(r-1-j))).p := by
    have on := ss.on (u-j) (by omega) (by omega)
    rw [show K+1-u+j=K+1-(u-j) by omega,hl'.period _ (hl'.isOn.mpr on.reverse),
      base.period _ on,←hl.period _ (hl.isOn.mpr on)]
    let w := t+(r-1-j)
    rw [show u-j=w+r+r+r+r+r+r by unfold w;omega]
    iterate 6 rw [period _ (by unfold w;omega) (by unfold w;omega)]
  obtain ⟨d,d',peak,peak',sum⟩ := Incoming.both_peaks p p' same
  have near : Centered O N K (g.v (Incoming.solve A n)) Y U M
      (t+2*r+d+1) (u-(2*r+d'+1)) := by
    intro i j q lo hi
    exact (h.cush_inner_peaks ix tg ct il hl il' hl' base lb prep word left
      (fixed_rev146 (by omega) right) pre suf ml mr ss.first.1 ss.first.2
      ss.last.1.reverse (ss.before base) p p' peak peak' q lo (by omega)).2.2.1
  obtain ⟨c,lo,hi,miss⟩ := ct.miss_four il ix word prep.seam
    (valid (t+2*r+d+1) (by omega) (by omega)) (valid (u-(2*r+d'+1)) (by omega) (by omega)) near (by omega)
  have short : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+r+1) (u-(r+1)) := by
    intro i j q lo' hi'
    exact (h.sharp_cushion ix tg ct il hl tl lb prep word left right pre suf ml mr ss miss (by omega) (by omega) ⟨by omega,by omega⟩ q lo' (by omega)).2.2.1
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have cut := ct.no_twelve il ix word prep.seam
    (valid (t+r+1) (by omega) (by omega)) (valid (u-(r+1)) (by omega) (by omega)) short (fun z lt gt => core z (by omega) (by omega)) h (h.pin_contact ix tg mix (by omega) left right (prep.left.trans pre) (prep.right.trans suf) word) fitL fitR
  omega


#print axioms no_many7

end Records
end Burnside253.Paths.Track
end

-- Burnside253/CushPair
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
    (ss : CushBand T Y v K F.length G.length C t u r)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

theorem no_dual [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    {l₀ u₀ : ℕ}
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (eq : Y.w = P++ten W++Q) (shift : StrictShift Y v K P.length W.length l₀ u₀ r)
    (first : l₀ < t) (last : u < u₀) (len : t+15 ≤ u) (two : r=2) : False := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := shift.block eq hl tl
  have back := shift.mirror_block eq base hl' tl'
  have low := shift.first.1.1
  have high := shift.last.1.2
  have pos := ss.block.pos
  have p : Incoming.Repeated C (t-1) (t+3*r) r :=
    ⟨by omega,pos,fun _ l q => per.per _ (by omega) (by omega),
      fun _ l q => per.eq _ (by omega) (by omega)⟩
  have p' : Incoming.Repeated C' (K+1-u-1) (K+1-u+3*r) r :=
    ⟨by omega,pos,fun _ l q => back.per _ (by omega) (by omega),
      fun _ l q => back.eq _ (by omega) (by omega)⟩
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := ss.on j lo hi
  have near : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+3*r) (u-3*r) := by
    intro i j q lo hi
    exact (h.cush_inner_pair ix tg ct il hl il' hl' base lb prep word left
      (fixed_rev146 (by omega) right) pre suf ml mr ss.first.1 ss.first.2
      ss.last.1.reverse (ss.before base) p p' q lo (by omega)).2.2.1
  obtain ⟨c,lo,hi,miss⟩ := ct.miss_four il ix word prep.seam
    (valid (t+3*r) (by omega) (by omega)) (valid (u-3*r) (by omega) (by omega)) near (by omega)
  exact h.all_two ix tg ct il hl tl lb prep word left right pre suf ml mr ss two len
    core mix miss ⟨by omega,by omega⟩

end Records

theorem Prepared.unit_block [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n)
    (prep : Prepared T one L E R U M V Y.w)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (dist : F.length=P.length+W.length)
    (room : F.length+8*W.length+G.length ≤ Y.w.length)
    (eq : Y.w = P++ten W++Q) (ha : NewFree T W)
    (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (ss : StrictShift Y v K P.length W.length t u r)
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) :
    r = 1 := by
  have hr := ss.pos
  by_contra! many
  have old := (l.valid zero).can
  rw [l.start] at old
  have size := ss.nine il ha old eq (by omega)
  obtain ⟨b,lo,hi,front,rear⟩ := ss.blocks_padded il (by omega) size dist room
  have band := CushBand.cut (F:=F) (G:=G) (t:=b) (u:=b+8*r-1) ss hl tl eq
    lo.le (by omega) hi.le front rear
  obtain ⟨N,p,O,A,g,ix,word,h,tg,fw,bw,out⟩ := flex_ends one prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  have ct : Contact g l (Incoming.solve A n) := ⟨out⟩
  rcases lt_or_ge r 3 with small|large
  · exact h.no_dual ix tg ct il hl tl lb prep word left right pre suf ml mr band
      (fun z l e => core z (by omega) (by omega)) mix eq ss lo hi (by omega) (by omega)
  exact h.absent_cushion ix tg ct il hl tl lb prep word left right pre suf ml mr band
    (fun z l e => core z (by omega) (by omega)) mix (by omega) (by omega)

#print axioms Prepared.unit_block
end Burnside253.Paths.Track
end

-- Burnside253/UnitSlice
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


structure UnitSlice (T : TowerFull m n 10 0 (k : ℕ∞)) (Y : Config m) (v : ℕ → ℕ) (K l r : ℕ)
    (C : Chain) (t u : ℕ) : Prop extends CushBand T Y v K l r C t u 1 where
  range : ∀ j, t ≤ j ∧ j ≤ u → On K j ∧ True
  move : ∀ j, t ≤ j → j+1 ≤ u → True ∧ (Y.s (j+1)).width=(Y.s j).width ∧ v (j+1)=v j

end Burnside253.Paths.Track
end

-- Burnside253/UnitFree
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
    {L E R U M V F G X Z W : Wd m}


open Descending (State)
variable {x : State}

open Descending (silent)
namespace Contact
variable (ct : Contact g l x) (h : Records g A) (hl : Records l C)
include ct h hl

variable (il : Index (nextRoots T one) K v Y)
    (per : Incoming.Repeated C t u 1)
    (ss : UnitSlice T Y v K F.length W.length C t u)
    {a' b' : Bool}

include il ss per in
theorem unit_pin [Stable T] (ix : Index (nextRoots T one) N p O) (miss : Missing N K (g.v x) Y j)
    (low : t+2 ≤ j) (high : j+2 ≤ u)
    (small : l.w (Cube.patch j a' false b') j < 51*v j)
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (mch : MatchSites N K (g.v x) Y i c) (bit : x i=true)
    (near : j = c-1 ∨ j = c+1) (late : t+2 ≤ c) (early : c+2 ≤ u) :
    g.w (Cube.patch i false true false) i < 73*p i := by
  have on (y : ℕ) (a : t ≤ y) (b : y ≤ u) := (ss.range y ⟨a,b⟩).1
  have live' := hl.isOn.mpr miss.1
  have pos := miss.1.1
  have short : (entry C j).F a' false b' < 51*((entry C j).p:ℤ) := by
    rw [hl.reading _ live',hl.period _ live']
    exact_mod_cast small
  have before := on (c-1) (by omega) (by omega)
  have after := on (c+1) (by omega) (by omega)
  have pl := (ss.move (c-1) (by omega) (by omega)).2.2
  rw [Nat.sub_add_cancel mch.2.1.1] at pl
  have pr := (ss.move c (by omega) (by omega)).2.2.symm
  obtain ⟨left,right⟩ := ct.no_intrusion h hl il pl pr ix mch before after
    (per.one_loud loud (by omega) (by omega)) (per.one_loud loud (by omega) (by omega))
  obtain ⟨a,b,pin⟩ := ct.restore_cell il h hl mch bit before after pl pr left right
    (by rcases near with rfl|rfl;exact .inl miss;exact .inr miss)
  rw [per.one_entry (j:=c) (by omega) (by omega),
    ←per.one_entry (j:=j) (by omega) (by omega)] at pin
  have before' := (per.per (j-1) (by omega) (by omega)).symm
  rw [Nat.sub_add_cancel pos] at before'
  have row := hl.equal_row live' before' (per.per _ (by omega) (by omega)) a false b a' b'
  have eqp : (entry C j).p=p i := by
    rw [per.one_entry (j:=j) (by omega) (by omega),←per.one_entry (j:=c) (by omega) (by omega),
      hl.period _ (hl.isOn.mpr mch.2.1),mch.period (g.valid x).toOrdered l.pin_start ct.word]
  omega

end Contact
end Burnside253.Paths.Track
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


open Descending (State)
variable {x : State}

set_option maxHeartbeats 1200000 in
theorem Contact.cush_free [Stable T] (ct : Contact g l x)
    (h : Records g A) (ix : Index (nextRoots T one) N p O) (il : Index (nextRoots T one) K v Y)
    (hc : Records l C) (per : Incoming.Repeated C t u 1)
    (lb : 191 ≤ n) (ss : UnitSlice T Y v K F.length G.length C t u)
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) (len : t+7 ≤ u) (late : t+2 ≤ j) (early : j+2 ≤ u)
    (narrow : ∀ i c, MatchSites N K (g.v x) Y i c → t+2 ≤ c → c+2 ≤ u →
      (j = c-1 ∨ j = c+1) → (O.s i).width < 98*p i)
    (miss : Missing N K (g.v x) Y j)
    (free : (g.fee x K Y j).card = 0) :
    ∃ i c, MatchSites N K (g.v x) Y i c ∧ x i = true ∧
      (∀ a b, (Missing N K (g.v x) Y (c-1) → a=false) →
        (Missing N K (g.v x) Y (c+1) → b=false) →
        (entry C c).F a false b ≤ 62*(v c:ℤ)) ∧
      ((c=t+1 ∧ j=t+2 ∧
        (∀ (_ : On N (i+1)), x (i+1) = true → (Y.s j).start < ((g.v x).s (i+1)).start)) ∨
       (c+1=u ∧ j+2=u ∧
        (∀ (_ : On N (i-1)), x (i-1) = true → ((g.v x).s (i-1)).start < (Y.s j).start))) := by
  obtain ⟨a,gap⟩ := (g.valid x).toOrdered.gap (M:=Y.s j)
    (fun i hi e => miss.2 i ⟨hi,miss.1,e⟩)
  have site : InCut N K (g.v x) Y a j := ⟨miss.1,gap⟩
  have hl := ((ss.range (j-1)) ⟨by omega,by omega⟩).1
  have hr := ((ss.range (j+1)) ⟨by omega,by omega⟩).1
  obtain ⟨low,high⟩ := ct.free_bounds il site hl hr free
  obtain ⟨b,d,yes,left,right,small⟩ := ct.free_turn il Stable.mix ix site (core _ (by omega) (by omega)) hl hr free
  obtain ⟨_,wl,pl⟩ := ss.move (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at wl pl
  obtain ⟨_,wr,pr⟩ := ss.move j (by omega) (by omega)
  have loss := (l.equal_patch miss.1 hl hr pl pr.symm b false d).1
  have orig : l.w (Cube.patch j false false false) j = (Y.s j).width := by
    rw [Cube.base_patch,Cube.w,l.start]
  rw [orig] at loss
  have above (i : ℕ) (mch : MatchSites N K (g.v x) Y i (j-1))
      (k : ℕ) (act : k ∈ active N x) (le : k ≤ a) : k ≤ i := by
    by_contra! lt
    have later := (g.valid x).lt _ _ mch.1 (mem_active.mp act).1 lt
    rw [mch.2.2] at later
    exact later.not_ge (low _ act le)
  have below (i : ℕ) (mch : MatchSites N K (g.v x) Y i (j+1))
      (k : ℕ) (act : k ∈ active N x) (gt : a < k) : i ≤ k := by
    by_contra! lt
    have later := (g.valid x).lt _ _ (mem_active.mp act).1 mch.1 lt
    rw [mch.2.2] at later
    exact later.not_ge (high _ act gt)
  have far (i c : ℕ) (mch : MatchSites N K (g.v x) Y i c) (bit : x i = true)
      (near : j = c-1 ∨ j = c+1) (lo : t+2 ≤ c) (hi : c+2 ≤ u) : False := by
    have forced := narrow _ _ mch lo hi near
    have bound := Nat.mul_le_mul_right (p i) lb
    by_cases loud : ∃ d, t < d ∧ d+1 < u ∧ ¬ Descending.silent C d true
    swap
    · push Not at loud
      have live' := hc.isOn.mpr miss.1
      have pos := miss.1.1
      have prev := Incoming.silent_reversed (hc.isOn.mpr hl)
        (by rw [Nat.sub_add_cancel pos];exact live')
      rw [Nat.sub_add_cancel pos] at prev
      have left0 := hc.force_valid.toGood.quiet live' (prev.mpr (loud _ (by omega) (by omega)))
        d false b false
      have right0 := hc.force_valid.toGood.quiet live' (loud j (by omega) (by omega))
        false false d false
      simp only [Descending.site,Bool.false_eq_true,↓reduceIte] at left0 right0
      have eq := left0.trans right0
      rw [hc.reading _ live',hc.reading _ live'] at eq
      have flat : (Y.s j).width < 51*v j := by
        rw [←orig,←Int.ofNat_inj.mp eq]
        exact small
      obtain ⟨span,period⟩ := mch.span_period (g.valid _).toOrdered l.pin_start ct.word
      have eqc : c = j-1 ∨ c = j+1 := by omega
      have sh : g.w x i < 51*p i := by
        unfold Cube.w
        rw [span,period]
        rcases eqc with rfl|rfl <;> omega
      have mem := Cube.mem_shortActive.mpr ⟨⟨mch.1,bit⟩,sh⟩
      have safe : g.w (Function.update x (i-1) false) i = g.w x i ∨
          g.w (Function.update x (i+1) false) i = g.w x i := by
        rcases eqc with rfl|rfl
        · apply Or.inr
          apply ct.left_protected il site mch.1 _ (above i mch)
          by_contra! gt
          have := gap.right i mch.1 gt
          rw [mch.2.2] at this
          exact this.not_ge ((il.le_start hl miss.1).mp (by omega))
        apply Or.inl
        apply ct.right_protected il site mch.1 _ (below i mch)
        by_contra! le
        have := gap.left i mch.1 le
        rw [mch.2.2] at this
        exact this.not_ge ((il.le_start miss.1 hr).mp (by omega))
      have tiny : g.w x i < 51*p i := by
        unfold Cube.w
        rw [span,period]
        rcases eqc with rfl|rfl <;> omega
      have := (g.endpoint_estimate mem safe).2.1
      omega
    have oldSmall : l.w (Cube.patch j b false d) j < 51*v j := by omega
    have pin := ct.unit_pin h hc il per ss ix miss late early oldSmall loud mch bit near lo hi
    have sum : n*p i+2 ≤ (O.s i).width + g.w (Cube.patch i false true false) i + 20*p i :=
      ((g.pin_step mch.1).side.cost g.rules.selected).1
    have := Nat.mul_le_mul_right (p i) lb
    have := narrow _ _ mch lo hi near
    omega
  have bl (hb : b = true) : j = t+2 := by
    obtain ⟨i,mch,bit⟩ := left.mp hb
    by_contra! ne
    exact far _ _ mch bit (.inr (by omega)) (by omega) (by omega)
  have br (hd : d = true) : j+2 = u := by
    obtain ⟨i,mch,bit⟩ := right.mp hd
    by_contra! ne
    exact far _ _ mch bit (.inl (by omega)) (by omega) (by omega)

  rcases yes with on|on
  · have loc := bl on
    have off : d = false := Bool.eq_false_iff.mpr (fun h => by have := br h;omega)
    obtain ⟨i,h,bit⟩ := left.mp on
    simp only [on,off,Bool.false_eq_true,↓reduceIte] at loss small
    refine ⟨i,j-1,h,bit,?_,.inl ⟨by omega,loc,?_⟩⟩
    · intro z w _ az
      rw [az (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)])]
      cases z
      · rw [hc.reading _ (hc.isOn.mpr hl),Cube.base_patch,Cube.w,l.start]
        omega
      rw [←per.eq (j-1) (by omega) (by omega),Nat.sub_add_cancel (by omega : 1 ≤ j),
        hc.reading _ (hc.isOn.mpr miss.1)]
      omega
    intro hi act
    apply gap.right _ hi
    by_contra! le
    have := above _ h _ (mem_active.mpr ⟨hi,act⟩) le
    omega
  · have loc := br on
    have off : b = false := Bool.eq_false_iff.mpr (fun h => by have := bl h;omega)
    obtain ⟨i,h,bit⟩ := right.mp on
    simp only [on,off,Bool.false_eq_true,↓reduceIte] at loss small
    refine ⟨i,j+1,h,bit,?_,.inr ⟨by omega,loc,?_⟩⟩
    · intro z w az _
      rw [az (by simpa using miss)]
      cases w
      · rw [hc.reading _ (hc.isOn.mpr hr),Cube.base_patch,Cube.w,l.start]
        omega
      rw [per.eq j (by omega) (by omega),hc.reading _ (hc.isOn.mpr miss.1)]
      omega
    intro hi act
    apply gap.left _ hi
    by_contra! gt
    have := below _ h _ (mem_active.mpr ⟨hi,act⟩) gt
    omega

end Burnside253.Paths.Track
end

-- Burnside253/UnitLarge
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
variable {m n k N K t u i j b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {F G W : Wd m}

namespace Records

variable (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (ct : Contact g l (Incoming.solve A n)) (hl : Records l C)
    (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 191 ≤ n)
    (ss : UnitSlice T Y v K F.length G.length C t u)
    (full : ∀ b, t+2 ≤ b → b+2 ≤ u → ∃ i, MatchSites N K (g.v (Incoming.solve A n)) Y i b)
include hl ss tl in
theorem unit_one_mean_estimate (peak : Incoming.MeanPeak C n b) (lt : t < b) (gt : b < u)
    (lo : t < j) (hi : j < u) (x y : Bool) :
    ((n:ℤ)-77)*((entry C j).p:ℤ)+6 < 2*(entry C j).F x false y := by
  have per := ss.block
  have same : entry C b = entry C j :=
    (per.one_entry lt gt).trans (per.one_entry (j:=j) lo hi).symm
  have left := (per.per (j-1) (by omega) (by omega)).symm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at left
  have right := per.per j lo.le hi
  have hj := hl.isOn.mpr ((ss.range j) ⟨lo.le,hi.le⟩).1
  unfold Incoming.MeanPeak at peak
  rw [same] at peak
  rcases peak with ⟨r,key⟩ | ⟨a,key⟩
  · have first := hl.equal_edge hj true right x false r y
    have second := hl.equal_row hj left right (!x) false r x y
    simp only [site,↓reduceIte] at first
    rw [sub_mul] at key ⊢
    cases x <;> simp only [Bool.not_false,Bool.not_true] at second <;> omega
  have first := hl.equal_edge hj false left y false a x
  have second := hl.equal_row hj left right a false (!y) x y
  simp only [site,Bool.false_eq_true,↓reduceIte] at first
  rw [sub_mul] at key ⊢
  cases y <;> simp only [Bool.not_false,Bool.not_true] at second <;> omega

include hl tl ss ct full

include h
theorem unit_one_neighbors232
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i j)
    (late : t+3 ≤ j) (early : j+3 ≤ u) :
    MatchSites N K (g.v (Incoming.solve A n)) Y (i-1) (j-1) ∧
    MatchSites N K (g.v (Incoming.solve A n)) Y (i+1) (j+1) := by
  let R := fun a b => MatchSites N K (g.v (Incoming.solve A n)) Y b a
  have flip := (ct.paired h hl).flip
  have ord : Incoming.OrderedPairs R := fun _ _ _ _ e f => (ct.order _ _ _ _ e f).symm
  have per := ss.block
  obtain ⟨a,left⟩ := full (j-1) (by omega) (by omega)
  obtain ⟨b,right⟩ := full (j+1) (by omega) (by omega)
  constructor
  · by_contra bad
    have quiet := flip.silent_gap (d:=false) ord last left bad
    have src := hl.isOn.mpr left.2.1
    have dst := hl.isOn.mpr last.2.1
    have silent' := (Incoming.silent_reversed src (by simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using dst)).mp
    apply per.one_loud loud (show t < j-1 by omega) (by omega)
    apply silent'
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]
  · by_contra bad
    exact per.one_loud loud (show t < j by omega) (by omega)
      (flip.silent_gap (d:=true) ord last right bad)


theorem unit_one_estimate232 (peak : Incoming.MeanPeak C n b)
    (lt : t < b) (gt : b < u)
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i j)
    (late : t+3 ≤ j) (early : j+3 ≤ u) :
    ((n:ℤ)-77)*(p i:ℤ)+6 < 2*((O.s i).width:ℤ) := by
  obtain ⟨prev,nxt⟩ := h.unit_one_neighbors232 ct hl tl ss full loud last late early
  have pair := ct.paired h hl
  have per := ss.block
  have same : entry C b = entry C j :=
    (per.one_entry lt gt).trans (per.one_entry (j:=j) (by omega) (by omega)).symm
  have hi := h.isOn.mpr last.1
  have hj := hl.isOn.mpr last.2.1
  have ep : (entry C j).p = p i := by
    rw [hl.period _ hj,← last.period (g.valid _).toOrdered l.pin_start ct.word]
  have ret := pair.return_zero last prev nxt
  rw [h.length_at hi,g.start] at ret
  rw [ret,←ep]
  cases bit : Incoming.solve A n i
  · exact hl.unit_one_mean_estimate tl ss peak lt gt (by omega) (by omega) _ _
  obtain ⟨a,r,high⟩ := pair.return_peak last prev nxt h.force_valid hi bit
  have left := (per.per (j-1) (by omega) (by omega)).symm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at left
  have cost := hl.equal_row hj left (per.per _ (by omega) (by omega)) a
    true r (Incoming.solve A n (i-1)) (Incoming.solve A n (i+1))
  rw [sub_mul] at high ⊢
  omega

include lb in
theorem unit_one_strength (peak : Incoming.MeanPeak C n b)
    (lt : t < b) (gt : b < u)
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i j)
    (late : t+3 ≤ j) (early : j+3 ≤ u) :
    (57*p i < (O.s i).width ∧ (203 ≤ n → 63*p i < (O.s i).width)) ∧ p (i-1) = p i ∧ p (i+1) = p i := by
  obtain ⟨prev,nxt⟩ := h.unit_one_neighbors232 ct hl tl ss full loud last late early
  have w := h.unit_one_estimate232 ct hl tl ss full peak lt gt loud last late early
  have := mul_le_mul_of_nonneg_right (show 114 ≤ (n:ℤ)-77 by omega) (Int.natCast_nonneg (p i))
  refine ⟨⟨by omega,?_⟩,?_⟩
  · intro higher
    have := mul_le_mul_of_nonneg_right (show 126 ≤ (n:ℤ)-77 by omega) (Int.natCast_nonneg (p i))
    omega
  rw [last.period (g.valid _).toOrdered l.pin_start ct.word,
    prev.period (g.valid _).toOrdered l.pin_start ct.word,
    nxt.period (g.valid _).toOrdered l.pin_start ct.word]
  have pl := (ss.move (j-1) (by omega) (by omega)).2.2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at pl
  exact ⟨pl.symm,(ss.move j (by omega) (by omega)).2.2⟩
end Records
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j i' j' u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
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
    (ss : UnitSlice T Y v K F.length G.length C t u)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss


theorem unit_one_peak232 [Forward ix U.length] [Backward ix V.length] [Burnside253.Paths.Hub.Stable T]
    (full : ∀ j, t+2 ≤ j → j+2 ≤ u → ∃ i, MatchSites N K (g.v (Incoming.solve A n)) Y i j)
    (size : t+7 ≤ u) :
    ∃ b, t < b ∧ b < u ∧ Incoming.MeanPeak C n b ∧
      ∃ d, t < d ∧ d+1 < u ∧ ¬Descending.silent C d true := by
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := ((ss.range j) ⟨lo,hi⟩).1
  by_contra no
  have centered : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+2) (u-2) := by
    intro i j last late early
    have low : U.length < (O.s i).start+42*p i := by
      by_contra! room
      obtain ⟨peak,loud⟩ := h.cush_high ix tg ct il hl (by omega) left (prep.left.trans pre)
        ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2 last room
        (t+1) (by omega) (by omega)
      exact no ⟨t+1,by omega,by omega,peak.1,t+1,by omega,by omega,loud⟩
    have high : V.length < O.w.length-(O.s i).stop+42*p i := by
      by_contra! room
      obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
      have lo := ss.first.1.1
      have hi := ss.last.1.2
      have before := ss.before base
      have dst := valid (u-2+1) (by omega) (by omega)
      obtain ⟨peak,loud⟩ := h.cush_high_right ix tg ct il il' hl' base (by omega)
        (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩
        mr' ss.last.1.reverse before last room (K+1-(u-2+1)) (by omega) (by omega)
      exact no ⟨u-2+1,by omega,by omega,hl.reflect_mean hl' base dst peak.1,
        u-2,by omega,by omega,(hl.reflect_loud hl' base (valid _ (by omega) (by omega)) dst).mp loud⟩
    have bound := (g.pin_start.bar _ last.1).bound
    rw [word,List.length_append,List.length_append] at bound high
    have width := ix.width_lower last.1
    unfold Meets Square.Span.stop
    unfold Square.Span.stop at high bound
    omega
  obtain ⟨j,lo,hi,miss⟩ := ct.miss_four il ix word prep.seam
    (valid _ (by omega) (by omega)) (valid _ (by omega) (by omega)) centered (by omega)
  obtain ⟨i,hit⟩ := full j (by omega) (by omega)
  exact miss.2 _ hit

end Records
end Burnside253.Paths.Track
end

-- Burnside253/CushTen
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

namespace Contact
variable {x : Descending.State}

private theorem seven_four {a b c d : ℕ}
    (ab : a ≠ b ∧ a ≤ b + 2 ∧ b ≤ a + 2)
    (ac : a ≠ c ∧ a ≤ c + 2 ∧ c ≤ a + 2)
    (ad : a ≠ d ∧ a ≤ d + 2 ∧ d ≤ a + 2)
    (bc : b ≠ c ∧ b ≤ c + 2 ∧ c ≤ b + 2)
    (bd : b ≠ d ∧ b ≤ d + 2 ∧ d ≤ b + 2)
    (cd : c ≠ d ∧ c ≤ d + 2 ∧ d ≤ c + 2) : False := by omega

theorem no_paid_peak7 [Stable T] (ct : Contact g l x) (il : Index (nextRoots T one) K v Y)
    (ix : Index (nextRoots T one) N p O) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V) (cost : Cube.ShortCost g U M)
    (fitL : Fits (nextRoots T one).set (n+44) U)
    (fitR : Fits (nextRoots T one).set (n+44) V)
    (hl : Records l C)
    (len : t+13 ≤ u) (lb : 191 ≤ n) (per : Incoming.Repeated C t u 2)
    (valid : ∀ j, t ≤ j → j ≤ u → On K j)
    (near : Centered O N K (g.v x) Y U M (t+3) (u-3))
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (early : b = t+1 ∨ b = t+2) (peak : Incoming.StrongPeak C n b) : False := by
  have step (z) (lo : t < z) (hi : z+2 < u) (peak : Incoming.StrongPeak C n z) :
      Incoming.StrongPeak C n (z+2) := by
    have eq := per.eq z lo hi
    refine ⟨?_,(per.thick_iff lo hi).mpr peak.2⟩
    unfold Incoming.MeanPeak
    rw [eq]
    exact peak.1
  let R := MatchSites N K (g.v x) Y
  let fee := g.fee x K Y
  let pay (j i : ℕ) := On N i ∧ Meets U M (O.s i) ∧ t+3 ≤ j ∧ j+3 ≤ u ∧
    ((∃ c, R i c ∧ c=j) ∨ i ∈ fee j)
  have short {j i : ℕ} (h : i ∈ fee j) : i ∈ g.unseen x K Y := by
    classical
    exact (Finset.mem_filter.mp h).1
  have find (j : ℕ) (lo : t+3 ≤ j) (hi : j+3 ≤ u) (high : Incoming.StrongPeak C n j) : ∃ i, pay j i := by
    by_cases has : ∃ i, R i j
    · obtain ⟨i,r⟩ := has
      exact ⟨i,r.1,near _ _ r lo (by omega),lo,hi,.inl ⟨_,r,rfl⟩⟩
    have miss : Missing N K (g.v x) Y j :=
      ⟨valid _ (by omega) (by omega),fun i h => has ⟨i,h⟩⟩
    have zero : (fee j).card ≠ 0 := ct.no_free_high ix il hl lb (core _ (by omega) (by omega))
      (valid _ (by omega) (by omega)) (valid _ (by omega) (by omega)) miss high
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
  have p1 := step b (by omega) (by omega) peak
  have p2 := step _ (by omega) (by omega) p1
  have p3 := step _ (by omega) (by omega) p2
  have p4 := step _ (by omega) (by omega) p3
  have lower : t+3 ≤ b+2 := by omega
  have upper : b+2+2+2+2+3 ≤ u := by omega
  have f1 := find (b+2) lower (by omega) p1
  have f2 := find (b+2+2) (lower.trans (Nat.le_add_right _ _)) (by clear f1; omega) p2
  have f3 := find (b+2+2+2) (lower.trans (Nat.le_add_right _ 4)) (by clear f1 f2; omega) p3
  have f4 := find (b+2+2+2+2) (lower.trans (Nat.le_add_right _ 6)) upper p4
  obtain ⟨a,ha⟩ := f1
  obtain ⟨b₂,hb⟩ := f2
  obtain ⟨c,hc⟩ := f3
  obtain ⟨d,hd⟩ := f4
  exact seven_four (pair ha hb (by omega)) (pair ha hc (by omega)) (pair ha hd (by omega))
    (pair hb hc (by omega)) (pair hb hd (by omega)) (pair hc hd (by omega))

#print axioms no_paid_peak7
end Contact
namespace Contact
variable {x : Descending.State}

private theorem no_dual_middle {d e : ℕ} (ct : Contact g l x)
    (ix : Index (nextRoots T one) N p O) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V) (h : Records g A) (hl : Records l C)
    (lb : 191 ≤ n)
    (mid : MatchSites N K (g.v x) Y i b)
    (prev : MatchSites N K (g.v x) Y (i-1) d)
    (nxt : MatchSites N K (g.v x) Y (i+1) e)
    (left : Meets U M (O.s (i-1))) (right : Meets U M (O.s (i+1)))
    (a₁ : x (i-1) = true) (a₂ : x i = true) (a₃ : x (i+1) = true)
    (gap : d+1 < b) (gap' : b+1 < e)
    (low : (entry C b).F false false false < 72*((entry C b).p:ℤ)) : False := by
  have cp := ct.paired h hl
  have liveA := h.isOn.mpr mid.1
  have liveC := hl.isOn.mpr mid.2.1
  have eq := cp.at_zero mid true
  have flatL := cp.flat_of_gap (d:=false) mid prev (by omega) (by omega) false true
  have flatR := cp.flat_of_gap (d:=true) mid nxt (by omega) (by omega) true true
  change (entry (Incoming.relabel A x) i).F false true false =
    (entry (Incoming.relabel A x) i).F true true false at flatL
  change (entry (Incoming.relabel A x) i).F true true false =
    (entry (Incoming.relabel A x) i).F true true true at flatR
  rw [flatL,flatR,Incoming.relabel_entry (cp.places _ _ mid).1] at eq
  simp only [Incoming.relabelEntry,a₁,a₂,a₃,Descending.swap,↓reduceIte,Bool.not_true] at eq
  have old := h.length_at liveA zero
  rw [g.start] at old
  change (entry A i).F false false false = ((O.s i).width:ℤ) at old
  rw [old] at eq
  have sum := ((hl.force_valid.table _ liveC true).sum false false false).1
  simp only [Adaptive.Site.H,Descending.site,↓reduceIte,Bool.not_false] at sum
  have per : (entry C b).p = p i := by
    rw [hl.period _ liveC,mid.period (g.valid _).toOrdered l.pin_start ct.word]
  rw [per] at sum low
  have scale := mul_le_mul_of_nonneg_right (show (191:ℤ) ≤ n by omega)
    (Int.natCast_nonneg (p i))
  have wide : 99*p i < (O.s i).width := by omega
  have bar := g.pin_start.bar _ mid.1
  have pos := bar.pos
  have cl := ((g.pin_start.bar _ prev.1).contact bar
    (ix.strict prev.1 mid.1 (by have := mid.1.1;omega)).1).2
  have cr := (bar.contact (g.pin_start.bar _ nxt.1) (ix.strict mid.1 nxt.1 (by omega)).1).1
  have low := left.1
  have high := right.2
  obtain ⟨_,_,recog⟩ := seam.recognize
  rw [word] at bar
  have cover : max (O.s i).start U.length + 31*p i <
      min (O.s i).stop (U.length+M.length) := by
    unfold Square.Span.contact Square.Span.stop at cl cr
    unfold Square.Span.stop at low ⊢
    omega
  have := (recog bar cover).2.2
  omega

private theorem dual_pair_marks {pay : ℕ → ℕ → Prop}
    (pair : ∀ {a b i j}, pay a i → pay b j → a+2 < b →
      i ≠ j ∧ i ≤ j+2 ∧ j ≤ i+2)
    (marks : ∀ {a b i j}, pay a i → pay b j → i ≤ j+2)
    {α β γ δ ε ζ : ℕ}
    (pa : pay (t+3) α) (pb : pay (t+6) β) (pc : pay (t+9) γ)
    (pd : pay (t+10) δ) (pe : pay (t+7) ε) (pf : pay (t+4) ζ) :
    α = ζ ∧ β = ε ∧ γ = δ := by
  have ab := pair pa pb (by omega)
  have ac := pair pa pc (by omega)
  have bc := pair pb pc (by omega)
  have ad := pair pa pd (by omega)
  have bd := pair pb pd (by omega)
  have cd := marks pc pd
  have dc := marks pd pc
  have gd : γ = δ := by omega
  subst δ
  have ae := pair pa pe (by omega)
  have ec := pair pe pd (by omega)
  have be := marks pb pe
  have eb := marks pe pb
  have bv : β = ε := by omega
  subst ε
  have fb := pair pf pe (by omega)
  have fc := pair pf pc (by omega)
  have af := marks pa pf
  have fa := marks pf pa
  exact ⟨by omega,rfl,rfl⟩

set_option maxHeartbeats 1600000 in
private theorem no_ten_dual [Stable T] (ct : Contact g l x)
    (il : Index (nextRoots T one) K v Y) (ix : Index (nextRoots T one) N p O)
    (word : O.w = U++M++V) (seam : Seam (nextRoots T one) U M V)
    (h : Records g A) (hl : Records l C) (cost : Cube.ShortCost g U M)
    (len : t+13 ≤ u) (lb : 191 ≤ n) (per : Incoming.Repeated C t u 2)
    (valid : ∀ j, t ≤ j → j ≤ u → On K j)
    (near : Centered O N K (g.v x) Y U M (t+2) (u-2))
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) : False := by
  let R := MatchSites N K (g.v x) Y
  let fee := g.fee x K Y
  let pay (j i : ℕ) := On N i ∧ Meets U M (O.s i) ∧
    ((∃ c, R i c ∧ c ≤ j+1 ∧ j ≤ c+1 ∧ (c ≠ j → x i = true)) ∨ i ∈ fee j)
  have short {j i : ℕ} (m : i ∈ fee j) : i ∈ g.unseen x K Y := by
    classical
    exact (Finset.mem_filter.mp m).1
  have fee_meets {j i : ℕ} (m : i ∈ fee j) : Meets U M (O.s i) := by
    obtain ⟨⟨oi,bit⟩,small⟩ := Cube.mem_shortActive.mp (ct.unseen_short il (short m))
    exact cost.protected_high oi bit (Cube.fee_protected m) (ct.unseen_not50 il (short m))
  have restore (j) (lo : t+3 ≤ j) (hi : j+3 ≤ u)
      (miss : ∀ i, ¬R i j) (free : (fee j).card = 0) :
      ∃ l' r : Bool, (l' = true ∨ r = true) ∧
        (l' = true ↔ ∃ i, R i (j-1) ∧ x i = true) ∧
        (r = true ↔ ∃ i, R i (j+1) ∧ x i = true) ∧
        (entry C j).F l' false r < 51*((entry C j).p:ℤ) := by
    have on := valid j (by omega) (by omega)
    obtain ⟨a,gap⟩ := (g.valid x).toOrdered.gap (M:=Y.s j)
      (fun i hi e => miss i ⟨hi,on,e⟩)
    have site : InCut N K (g.v x) Y a j := ⟨on,gap⟩
    obtain ⟨b,d,yes,left,right,small⟩ := ct.free_turn il Stable.mix ix site
      (core j (by omega) (by omega)) (valid _ (by omega) (by omega))
      (valid _ (by omega) (by omega)) free
    refine ⟨b,d,yes,left,right,?_⟩
    rw [hl.reading _ (hl.isOn.mpr on),hl.period _ (hl.isOn.mpr on)]
    exact_mod_cast small
  have find (j : ℕ) (lo : t+3 ≤ j) (hi : j+3 ≤ u) : ∃ i, pay j i := by
    by_cases has : ∃ i, R i j
    · obtain ⟨i,r⟩ := has
      exact ⟨i,r.1,near _ _ r (by omega) (by omega),.inl ⟨_,r,by omega,by omega,by simp⟩⟩
    by_cases zero : (fee j).card = 0
    · obtain ⟨b,d,yes,left,right,_⟩ := restore j lo hi (not_exists.mp has) zero
      obtain ⟨i,c,hit,bit,adj⟩ : ∃ i c, R i c ∧ x i = true ∧ (c=j-1 ∨ c=j+1) := by
        rcases yes with l|r
        · obtain ⟨i,e,s⟩ := left.mp l
          exact ⟨i,_,e,s,.inl rfl⟩
        obtain ⟨i,e,s⟩ := right.mp r
        exact ⟨i,_,e,s,.inr rfl⟩
      exact ⟨i,hit.1,near _ _ hit (by omega) (by omega),
        .inl ⟨c,hit,by omega,by omega,fun _ => bit⟩⟩
    obtain ⟨i,atI⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero zero)
    have on := (Cube.mem_shortActive.mp (ct.unseen_short il (short atI))).1.1
    exact ⟨i,on,fee_meets atI,.inr atI⟩
  have apart {j i c : ℕ} (m : R i c) (f : i ∈ fee j) : False :=
    (Cube.mem_unseen.mp (short f)).2 _ m
  have marks {a b i j : ℕ} (pa : pay a i) (pb : pay b j) : i ≤ j+2 :=
    seam.three ix word pb.1 pa.1 pb.2.1 pa.2.1
  have pair {a b i j : ℕ} (ha : pay a i) (hb : pay b j) (lt : a+2 < b) :
      i ≠ j ∧ i ≤ j + 2 ∧ j ≤ i + 2 := by
    refine ⟨?_,marks ha hb,marks hb ha⟩
    rintro rfl
    rcases ha.2.2 with ⟨c,m,lc,hc,_⟩|f <;> rcases hb.2.2 with ⟨e,m',le,he,_⟩|f'
    · have := MatchSites.right_unique m m' l.pin_start
      omega
    · exact apart m f'
    · exact apart m' f
    · have := ct.fee_unique il f f'
      omega
  have both {a b i : ℕ} (ha : pay a i) (hb : pay b i) (adj : a+1=b) :
      ∃ c, R i c ∧ x i = true ∧ a ≤ c ∧ c ≤ b := by
    rcases ha.2.2 with ⟨c,m,lc,hc,bc⟩|f <;> rcases hb.2.2 with ⟨e,m',le,he,be⟩|f'
    · have := MatchSites.right_unique m m' l.pin_start
      refine ⟨c,m,?_,by omega,by omega⟩
      by_cases h : c=a
      · exact be (by omega)
      exact bc h
    · exact (apart m f').elim
    · exact (apart m' f).elim
    · have := ct.fee_unique il f f'
      omega
  obtain ⟨α,pa⟩ := find (t+3) (by omega) (by omega)
  obtain ⟨β,pb⟩ := find (t+6) (by omega) (by omega)
  obtain ⟨γ,pc⟩ := find (t+9) (by omega) (by omega)
  obtain ⟨δ,pd⟩ := find (t+10) (by omega) (by omega)
  obtain ⟨ε,pe⟩ := find (t+7) (by omega) (by omega)
  obtain ⟨ζ,pf⟩ := find (t+4) (by omega) (by omega)
  obtain ⟨af,be,cd⟩ := dual_pair_marks (pay:=pay) (t:=t) pair marks pa pb pc pd pe pf
  subst ζ ε δ
  obtain ⟨a,ma,ba,la,ha⟩ := both pa pf rfl
  obtain ⟨b,mb,bb,lb',hb⟩ := both pb pe rfl
  obtain ⟨c,mc,bc,lc,hc⟩ := both pc pd rfl
  have ab := (ct.order _ _ _ _ ma mb).mpr (by omega)
  have bc' := (ct.order _ _ _ _ mb mc).mpr (by omega)
  have ac := marks pc pa
  have only (i : ℕ) (on : On N i) (m : Meets U M (O.s i)) : i=α ∨ i=β ∨ i=γ := by
    have := seam.three ix word ma.1 on pa.2.1 m
    have := seam.three ix word on mc.1 m pc.2.1
    omega
  have hits {j i : ℕ} (lo : t+2 ≤ j) (hi : j+2 ≤ u) (m : R i j) :
      j=a ∨ j=b ∨ j=c := by
    rcases only _ m.1 (near _ _ m lo (by omega)) with rfl|rfl|rfl
    · exact .inl (MatchSites.right_unique m ma l.pin_start)
    · exact .inr (.inl (MatchSites.right_unique m mb l.pin_start))
    · exact .inr (.inr (MatchSites.right_unique m mc l.pin_start))
  have free (j : ℕ) : (fee j).card = 0 := by
    by_contra neq
    obtain ⟨i,fi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero neq)
    have on := (Cube.mem_shortActive.mp (ct.unseen_short il (short fi))).1.1
    rcases only i on (fee_meets fi) with rfl|rfl|rfl
    · exact apart ma fi
    · exact apart mb fi
    · exact apart mc fi
  have covers (j) (lj : t+3 ≤ j) (hj : j+3 ≤ u) :
      ∃ d, (d=a ∨ d=b ∨ d=c) ∧ j ≤ d+1 ∧ d ≤ j+1 := by
    obtain ⟨i,hi⟩ := find j lj hj
    rcases hi.2.2 with ⟨d,m,ld,hd,bit⟩|f
    · exact ⟨d,hits (by omega) (by omega) m,hd,ld⟩
    have := Finset.card_pos.mpr ⟨i,f⟩
    exact (this.ne' (free j)).elim
  have small (j : ℕ) (lj : t+3 ≤ j) (hj : j+3 ≤ u)
      (miss : j ≠ a ∧ j ≠ b ∧ j ≠ c)
      (off : (j-1 ≠ a ∧ j-1 ≠ b ∧ j-1 ≠ c) ∨ (j+1 ≠ a ∧ j+1 ≠ b ∧ j+1 ≠ c)) :
      (entry C j).F false false false < 72*((entry C j).p:ℤ) := by
    obtain ⟨y,z,yes,left,right,low⟩ := restore j lj hj (fun i m => by
      have := hits (by omega) (by omega) m
      omega) (free j)
    have tbl := hl.force_valid.table _ (hl.isOn.mpr (valid j (by omega) (by omega))) true
    rcases off with off|off
    · have zero : y=false := by
        apply Bool.eq_false_iff.mpr
        intro bit
        obtain ⟨i,m,_⟩ := left.mp bit
        have := hits (by omega) (by omega) m
        omega
      rw [zero] at low
      have row := tbl.col false false false z
      simp only [Descending.site,↓reduceIte] at row
      omega
    have zero : z=false := by
      apply Bool.eq_false_iff.mpr
      intro bit
      obtain ⟨i,m,_⟩ := right.mp bit
      have := hits (by omega) (by omega) m
      omega
    rw [zero] at low
    have row := tbl.row false y false false
    simp only [Descending.site,↓reduceIte] at row
    omega
  have weak : (entry C b).F false false false < 72*((entry C b).p:ℤ) := by
    have eq (j : ℕ) (lj : t < j) (hj : j+4 < u) : entry C (j+4) = entry C j :=
      (per.eq (j+2) (by omega) (by omega)).trans (per.eq j lj (by omega))
    by_cases first : b=t+6
    · obtain ⟨d,hd,ld,ud⟩ := covers (t+8) (by omega) (by omega)
      have nine : c=t+9 := by omega
      have w := small (t+10) (by omega) (by omega) (by omega) (.inr (by omega))
      rw [eq (t+6) (by omega) (by omega),← first] at w
      exact w
    obtain ⟨d,hd,ld,ud⟩ := covers (t+5) (by omega) (by omega)
    have four : a=t+4 := by omega
    have seven : b=t+7 := by omega
    rw [seven,eq (t+3) (by omega) (by omega)]
    exact small (t+3) (by omega) (by omega) (by omega) (.inl (by omega))
  have al : α=β-1 := by omega
  have gr : γ=β+1 := by omega
  subst α γ
  exact ct.no_dual_middle ix word seam h hl lb mb ma mc pa.2.1 pc.2.1
    ba bb bc (by omega) (by omega) weak

end Contact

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
    (ss : CushBand T Y v K F.length G.length C t u r)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

theorem all_two7 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    (two : r=2) (size : t+13 ≤ u)
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (absent : Missing N K (g.v (Incoming.solve A n)) Y b) (safe : t+2 ≤ b ∧ b+2 ≤ u) : False := by
  subst r
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := ss.on j lo hi
  have short : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+3) (u-3) := by
    intro i j q lo' hi'
    exact (h.sharp_cushion ix tg ct il hl tl lb prep word left right pre suf ml mr ss absent (by omega) (by omega) safe q (by omega) (by omega)).2.2.1
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have cost := h.pin_contact ix tg mix (by omega) left right (prep.left.trans pre) (prep.right.trans suf) word
  have weak (j) (lo : t < j) (hi : j < u) : ¬Incoming.StrongPeak C n j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases early : j = t+1 ∨ j=t+2
      · exact ct.no_paid_peak7 il ix word prep.seam cost fitL fitR hl size lb ss.block valid short core early
      intro yes
      apply ih (j-2) (by omega) (by omega) (by omega)
      have eq := ss.block.eq (j-2) (by omega) (by omega)
      have thick := ss.block.thick_iff (j:=j-2) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 2 ≤ j)] at eq thick
      refine ⟨?_,thick.mp yes.2⟩
      unfold Incoming.MeanPeak
      rw [← eq]
      exact yes.1
  have near : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+2) (u-2) := by
    intro i j q lo hi
    obtain ⟨l,r⟩ := h.edge_weak ix tg ct il hl tl lb prep word left right pre suf ml mr ss (by omega) weak q
    specialize l lo
    specialize r (by omega)
    have w := ix.width_lower q.1
    unfold Meets Square.Span.stop
    unfold Square.Span.stop at r
    omega
  exact ct.no_ten_dual il ix word prep.seam h hl cost size lb ss.block valid near core
#print axioms all_two7
end Records
end Burnside253.Paths.Track
end

-- Burnside253/UnitMeet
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
    (ss : UnitSlice T Y v K F.length G.length C t u)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss


theorem cush_meets [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (mix : Mix T ∨ 211 ≤ n) (absent : Missing N K (g.v (Incoming.solve A n)) Y b)
    (lt : t+2 ≤ b) (gt : b+2 ≤ u) (len : t+7 ≤ u)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c)
    (bit : Incoming.solve A n i = true) (small : ∀ a b, (Missing N K (g.v (Incoming.solve A n)) Y (c-1) → a=false) →
        (Missing N K (g.v (Incoming.solve A n)) Y (c+1) → b=false) →
        (entry C c).F a false b ≤ 62*(v c:ℤ))
    (miss : Missing N K (g.v (Incoming.solve A n)) Y j)
    (sides : (c=t+1 ∧ j=t+2 ∧
        (∀ (_ : On N (i+1)), Incoming.solve A n (i+1) = true → (Y.s j).start < ((g.v (Incoming.solve A n)).s (i+1)).start)) ∨
       (c+1=u ∧ j+2=u ∧
        (∀ (_ : On N (i-1)), Incoming.solve A n (i-1) = true → ((g.v (Incoming.solve A n)).s (i-1)).start < (Y.s j).start))) :
    Meets U M (O.s i) := by
  have hbw := h.edge_cushion ix tg ct il hl tl (by omega) prep word left right pre suf ml mr ss.toCushBand absent (by omega) (by omega) ⟨lt,gt⟩ last
  have pos := last.1.1
  have wid := ix.width_lower last.1
  have bound := (g.pin_start.bar _ last.1).bound
  rw [word,List.length_append,List.length_append] at bound
  have mid : t < c ∧ c < u := by rcases sides with ⟨e,_,_⟩|⟨e,_,_⟩ <;> omega
  have valid (z) (lo : t ≤ z) (hi : z ≤ u) := (ss.range z ⟨lo,hi⟩).1
  have hl' := valid (c-1) (by omega) (by omega)
  have hr' := valid (c+1) (by omega) (by omega)
  have pl := (ss.move (c-1) (by omega) (by omega)).2.2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at pl
  have pr := (ss.move c (by omega) (by omega)).2.2.symm
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  by_contra no
  have finish (a : On N (i-1) → Incoming.solve A n (i-1) = true →
      ((g.v (Incoming.solve A n)).s (i-1)).start ≤ (Y.s (c-1)).start)
      (d : On N (i+1) → Incoming.solve A n (i+1) = true →
      (Y.s (c+1)).start ≤ ((g.v (Incoming.solve A n)).s (i+1)).start)
      (e : j=c-1 ∨ j=c+1) : False := by
    obtain ⟨x,y,ax,ay,loss⟩ := ct.directed_cell il h hl last bit hl' hr' pl pr a d
      (by rcases e with rfl|rfl;exact .inl miss;exact .inr miss)
    specialize small x y ax ay
    rw [←last.period (g.valid _).toOrdered l.pin_start ct.word,←loss] at small
    have np := Nat.mul_le_mul_right (p i) lb
    apply no
    constructor
    · by_contra! bad
      have pin := g.pin_beforeMix mix (by omega) ix left (show U <+: O.w from ⟨M++V,by rw [word,List.append_assoc]⟩)
        (prep.left.trans pre) last.1 bad
      omega
    by_contra! bad
    have pin := h.pin_afterMix mix (by omega) ix tg (by omega) right (show V <:+ O.w from ⟨U++M,word.symm⟩)
      (prep.right.trans suf) last.1 (by rw [word,List.length_append,List.length_append];omega)
    omega

  unfold Meets Square.Span.stop at no
  rcases sides with ⟨a,d,far⟩|⟨a,d,far⟩
  · have up := hbw.2 (by omega)
    unfold Square.Span.stop at up
    apply finish _ (fun on yes => by rw [show c+1=j by omega];exact (far on yes).le) (.inr (by omega))
    intro on act
    have wide := h.long_before ix (by omega) left
      (show U <+: O.w from ⟨M++V,by rw [word,List.append_assoc]⟩)
      (prep.left.trans pre) on last.1 (by omega) (by omega) (x:=Incoming.solve A n) act
    obtain ⟨z,q⟩ := ct.hit_rich il on wide
    have le := (ct.order _ _ _ _ q last).mp (by omega)
    rw [q.2.2]
    rcases (show z ≤ c-1 by omega).eq_or_lt with e|e
    · rw [e]
    exact (il.strict q.2.1 hl' e).1.le
  · have lo := hbw.1 (by omega)
    unfold Square.Span.stop at bound
    apply finish (fun on yes => by rw [show c-1=j by omega];exact (far on yes).le) _ (.inl (by omega))
    intro on act
    have wide := Records.long_after (g:=g) ix (by omega) right
      (show V <:+ O.w from ⟨U++M,word.symm⟩)
      (prep.right.trans suf) on last.1 (by omega) (by
        rw [word,List.length_append,List.length_append]
        unfold Square.Span.stop
        omega) (x:=Incoming.solve A n) act
    obtain ⟨z,q⟩ := ct.hit_rich il on wide
    have le := (ct.order _ _ _ _ last q).mp (by omega)
    rw [q.2.2]
    rcases (show c+1 ≤ z by omega).eq_or_lt with e|e
    · rw [e]
    exact (il.strict hr' q.2.1 e).1.le

end Records
end Burnside253.Paths.Track
end

-- Burnside253/UnitFull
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
    (ss : UnitSlice T Y v K F.length G.length C t u)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss


set_option maxHeartbeats 800000 in
theorem cush_full [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) (mix : Mix T ∨ 211 ≤ n) (len : t+7 ≤ u) :
    ∀ b, t+2 ≤ b → b+2 ≤ u → ∃ i, MatchSites N K (g.v (Incoming.solve A n)) Y i b := by
  intro b lt gt
  by_contra! lost
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := (ss.range j ⟨lo,hi⟩).1
  have absent : Missing N K (g.v (Incoming.solve A n)) Y b := ⟨valid b (by omega) (by omega),lost⟩
  have mid {i c : ℕ} := h.sharp_cushion (i:=i) (c:=c) ix tg ct il hl tl (by omega) prep word left right pre suf ml mr ss.toCushBand absent (by omega) (by omega) ⟨lt,gt⟩
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have cost := h.pin_contact ix tg mix (by omega) left right (prep.left.trans pre) (prep.right.trans suf) word
  let R' := MatchSites N K (g.v (Incoming.solve A n)) Y
  let fee := g.fee (Incoming.solve A n) K Y
  have get (j : ℕ) (late : t+2 ≤ j) (early : j+2 ≤ u)
      (miss : Missing N K (g.v (Incoming.solve A n)) Y j) (free : (fee j).card = 0)
      (narrow : ∀ i c, R' i c → t+2 ≤ c → c+2 ≤ u → (j = c-1 ∨ j = c+1) →
        (O.s i).width < 98*p i) :
      ∃ i c, R' i c ∧ Meets U M (O.s i) ∧ ((c=t+1 ∧ j=t+2) ∨ (c+1=u ∧ j+2=u)) := by
    obtain ⟨i,c,mch,bit,small,sides⟩ := ct.cush_free h ix il hl (ss.block) (by omega) ss core len late early
      narrow miss free
    refine ⟨i,c,mch,h.cush_meets ix tg ct il hl tl lb prep word left right pre suf ml mr ss mix
      absent lt gt len mch bit small miss sides,?_⟩
    exact sides.imp (fun a => ⟨a.1,a.2.1⟩) (fun a => ⟨a.1,a.2.1⟩)
  apply ct.no_four_pay il ix word prep.seam cost fitL fitR len valid
    (fun _ _ m lc rc => (mid m (by omega) (by omega)).2.2.1)
  intro j late early miss free
  apply get _ late early miss free
  intro i c hit lo up _
  by_contra! wide
  -- Such a wide central mark straddles both ends of the seam. No second
  -- source can meet it. A central site two shifts away must have one.
  obtain ⟨lw,rw',_,_⟩ := mid hit lo up
  have center := g.pin_start.bar _ hit.1
  have room : (O.s i).start + 11*p i < U.length ∧
      U.length + M.length + 11*p i < (O.s i).stop := by
    obtain ⟨_,_,recog⟩ := prep.seam.recognize
    rw [word] at center
    have hp := center.pos
    by_contra bad
    have := (recog center (by unfold Square.Span.stop at *;omega)).2.2
    omega
  have alone (q : ℕ) (on : On N q) (meets : Meets U M (O.s q)) : i = q := by
    unfold Meets at meets
    rcases lt_trichotomy i q with lt|eq|gt
    · have := (center.contact (g.pin_start.bar _ on) (ix.strict hit.1 on lt).1).1
      unfold Square.Span.contact at this
      omega
    · exact eq
    have := ((g.pin_start.bar _ on).contact center (ix.strict on hit.1 gt).1).2
    unfold Square.Span.contact at this
    omega
  have unique (q k' : ℕ) (m : R' q k') (meets : Meets U M (O.s q)) : c = k' := by
    have := alone _ m.1 meets
    subst q
    exact MatchSites.right_unique hit m l.pin_start
  obtain ⟨d,dl,dh,far⟩ : ∃ d, t+2 ≤ d ∧ d+2 ≤ u ∧ (d+2 ≤ c ∨ c+2 ≤ d) := by
    by_cases e : c ≤ t+3
    · exact ⟨u-2,by omega,by omega,by omega⟩
    exact ⟨t+2,by omega,by omega,by omega⟩
  have missing : Missing N K (g.v (Incoming.solve A n)) Y d := by
    refine ⟨valid _ (by omega) (by omega),?_⟩
    intro q m
    have := unique _ _ m (mid m dl dh).2.2.1
    omega
  have none : (fee d).card = 0 := by
    classical
    by_contra ne
    obtain ⟨q,atQ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ne)
    have mem := (Finset.mem_filter.mp atQ).1
    obtain ⟨⟨on,bit⟩,small⟩ := Cube.mem_shortActive.mp (ct.unseen_short il mem)
    have meets : Meets U M (O.s q) :=
      cost.protected_high on bit (Cube.fee_protected atQ) (ct.unseen_not50 il mem)
    have := alone q on meets
    subst q
    exact (Cube.mem_unseen.mp mem).2 _ hit
  obtain ⟨q,e,m,meet,side⟩ := get d dl dh missing none (by
    intro q e m el eh near
    have := unique _ _ m (mid m el eh).2.2.1
    omega)
  have := unique q e m meet
  omega

end Records
end Burnside253.Paths.Track
end

-- Burnside253/UnitCase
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
    (ss : UnitSlice T Y v K F.length G.length C t u)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

theorem no_unit [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    {l₀ u₀ : ℕ}
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (eq : Y.w = P++ten W++Q) (shift : StrictShift Y v K P.length W.length l₀ u₀ 1)
    (first : l₀ < t) (last : u < u₀) (len : t+7 ≤ u) (structured : SplitCenter (nextRoots T one) M) : False := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := shift.block eq hl tl
  have back := shift.mirror_block eq base hl' tl'
  have low := shift.first.1.1
  have high := shift.last.1.2
  have pos := ss.block.pos
  have pA : Incoming.Repeated C (t-1) (t+3*1) 1 :=
    ⟨by omega,pos,fun _ l q => per.per _ (by omega) (by omega),
      fun _ l q => per.eq _ (by omega) (by omega)⟩
  have pB : Incoming.Repeated C' (K+1-u-1) (K+1-u+3*1) 1 :=
    ⟨by omega,pos,fun _ l q => back.per _ (by omega) (by omega),
      fun _ l q => back.eq _ (by omega) (by omega)⟩
  have full := h.cush_full ix tg ct il hl tl lb prep word left right pre suf ml mr ss core mix len
  obtain ⟨b,lt,gt,peak,loud⟩ := h.unit_one_peak232 ix tg ct il hl tl (by omega) prep word left right pre suf ml mr ss full len
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  let j := t+3
  have lj : t+3 ≤ j := by unfold j;omega
  have uj : j+1+3 ≤ u := by unfold j;omega
  obtain ⟨i,first⟩ := full j (by omega) (by omega)
  obtain ⟨i',last⟩ := full (j+1) (by omega) (by omega)
  have data {i a : ℕ} := h.unit_one_strength (i:=i) (j:=a) ct hl tl (by omega) ss full peak lt gt loud
  obtain ⟨w,pl,_⟩ := data first (by omega) (by omega)
  obtain ⟨w',_,pr⟩ := data last (by omega) (by omega)
  have low : U.length < (O.s i).start+32*p i := by
    by_contra! room
    have cut := h.pair_unit_tight ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2 pA first pl room
    omega
  have high : (O.s i').stop < U.length+M.length+32*p i' := by
    by_contra! room
    have lim := (g.pin_start.bar _ last.1).bound
    rw [word,List.length_append,List.length_append] at lim
    have nxt := (h.unit_one_neighbors232 ct hl tl ss full loud last
      (by omega) (by omega)).2.1
    have cut := h.pair_unit_right_tight ix tg ct il il' hl' base lb
      (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩ mr'
      ss.last.1.reverse (ss.before base) pB last nxt pr (by rw [word,List.length_append,List.length_append];omega)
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
  exact structured.not_pair32 bar bar' f₁ f₂ (by have := w.1;omega) (by have := w'.1;omega) low high
#print axioms no_unit

end Records
end Burnside253.Paths.Track
end

-- Burnside253/UnitReject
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

theorem Prepared.reject_anchored [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n)
    {D : Wd m} {I : Square.Span} {q : ℕ}
    (prep : Prepared T one L E R U M V D)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (room : F.length+8*W.length+G.length ≤ D.length)
    (eq : D = P++ten W++Q) (ha : NewFree T W)
    (structured : SplitCenter (nextRoots T one) M)
    (bar : Square.Bar (nextRoots T one) D q I) (wide : 51*q ≤ I.width)
    (start : I.start = P.length+1)
    (under : I.start+21*q ≤ F.length)
    (above : F.length+21*q ≤ I.stop+W.length)
    (held : I.stop < P.length+W.length) : False := by
  have fl := (show Computed T D D from prep.fixed).input (by omega)
  obtain ⟨K,v,Y,C,l,il,ey,hl,tl,atlas⟩ := Orbit.chart (by omega) fl ha eq
  rw [←ey] at prep ml mr eq room bar
  have ri := rich_iff_mark.mpr (Marked.of_long bar (by omega))
  have ph : Orbit.Phase (nextRoots T one) Y.w P.length W.length q I := by
    intro J _ same rj _ _
    obtain ⟨z,mark,rfl,rfl⟩ := rj.hit
    exact .inl (Marked.of_long (Square.marked_bar mark) (by omega))
  obtain ⟨i,site,si,vi⟩ := atlas.find ri ⟨by omega,by omega⟩ ph
  obtain ⟨t,u,r,rfl,ss,core⟩ := atlas.anchored site (si ▸ start)
  rw [←si,←vi] at under above
  rw [←si] at held
  obtain ⟨b,lo,hi,front,rear⟩ := ss.blocks_anchored il under above held room
  have hr := ss.pos
  have band := CushBand.cut (F:=F) (G:=G) (t:=b) (u:=b+8*r-1) ss hl tl eq
    lo.le (by omega) hi.le front rear
  obtain ⟨N,p,O,A,g,ix,word,h,tg,fw,bw,out⟩ := flex_ends one prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  have ct : Contact g l (Incoming.solve A n) := ⟨out⟩
  by_cases single : r=1
  · subst r
    have slice : UnitSlice T Y v K F.length G.length C b (b+8*1-1) := by
      refine ⟨band,fun j hj => ⟨band.on j hj.1 hj.2,trivial⟩,?_⟩
      intro j lj hj
      exact ⟨trivial,(ss.move j (by omega) (by omega)).2⟩
    exact h.no_unit ix tg ct il hl tl lb prep word left right pre suf ml mr slice
      (fun z l e => core z (by omega) (by omega)) mix eq ss lo hi (by omega) structured
  rcases lt_or_ge r 3 with small|large
  · exact h.no_dual ix tg ct il hl tl lb prep word left right pre suf ml mr band
      (fun z l e => core z (by omega) (by omega)) mix eq ss lo hi (by omega) (by omega)
  exact h.absent_cushion ix tg ct il hl tl lb prep word left right pre suf ml mr band
    (fun z l e => core z (by omega) (by omega)) mix (by omega) (by omega)

#print axioms Prepared.reject_anchored

end Burnside253.Paths.Track
end
