module
public import LateBand
public import Stage07
public import Stage10
public import Stage20
public import Stage21
public import Stage33
public import Stage34
public import Stage35
public import Stage36

@[expose] public section

-- Burnside253/DonorLowExpose
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! A central payer restores to one entry in the repeated table. -/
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

theorem no_intrusion [Stable T] (il : Index (nextRoots T one) K v Y) (pl : v c = v (c-1)) (pr : v c = v (c+1)) (ix : Index (nextRoots T one) N p O) (hit : MatchSites N K (g.v x) Y i c)
    (lo : On K (c-1)) (up : On K (c+1))
    (left : ¬silent C (c-1) true) (right : ¬silent C c true) :
    (On N (i-1) → x (i-1)=true → ((g.v x).s (i-1)).start ≤ (Y.s (c-1)).start) ∧
    (On N (i+1) → x (i+1)=true → (Y.s (c+1)).start ≤ ((g.v x).s (i+1)).start) := by
  let R := fun a b => MatchSites N K (g.v x) Y b a
  have flip := (ct.paired h hl).flip
  have ord : Incoming.OrderedPairs R := fun _ _ _ _ e f => (ct.order _ _ _ _ e f).symm
  have pos := hit.1.1
  have cpos := hit.2.1.1
  constructor
  · intro on _
    by_contra! gt
    apply left
    by_cases miss : Missing N K (g.v x) Y (c-1)
    · have mid := ct.no_hidden_edge (i:=i-1) (t:=c-1) il (by rw [Nat.sub_add_cancel cpos];exact pl.symm) ix hl lo
      rw [Nat.sub_add_cancel cpos] at mid
      exact (mid hit.2.1 (.inl miss) on gt
        (((g.valid x).lt _ _ on hit.1 (by omega)).trans_eq hit.2.2)).1
    have live' := hl.isOn.mpr lo
    have yes := (Incoming.silent_reversed live'
      (by rw [Nat.sub_add_cancel cpos];exact hl.isOn.mpr hit.2.1)).mp
    apply yes
    rw [Nat.sub_add_cancel cpos]
    obtain ⟨b,q⟩ : ∃ b, MatchSites N K (g.v x) Y b (c-1) := by
      by_contra! no
      exact miss ⟨lo,no⟩
    exact flip.silent_gap (d:=false) ord hit q (fun m => gt.ne' m.2.2)
  intro on _
  by_contra! lt
  apply right
  by_cases miss : Missing N K (g.v x) Y (c+1)
  · exact (ct.no_hidden_edge (t:=c) il pr ix hl hit.2.1 up (.inr miss) on
      (hit.2.2.symm.trans_lt ((g.valid x).lt _ _ hit.1 on (by omega))) lt).1
  obtain ⟨b,q⟩ : ∃ b, MatchSites N K (g.v x) Y b (c+1) := by
    by_contra! no
    exact miss ⟨up,no⟩
  exact flip.silent_gap (d:=true) ord hit q (fun m => lt.ne m.2.2)

variable (il : Index (nextRoots T one) K v Y)
    (per : Incoming.Repeated C t u 1)
    (ss : StrictShift Y v K F.length W.length t u 1)
    {a' b' : Bool}

include il ss per in
theorem central_pin [Stable T] (ix : Index (nextRoots T one) N p O) (miss : Missing N K (g.v x) Y j)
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
end

-- Burnside253/DonorLowFull
section
-- SPDX-License-Identifier: GPL-3.0-only









/-! Matching all interior indices in the sole surviving phase, with a
relative peak in place of the absolute bound of 95 periods. -/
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
theorem Contact.edge_of_free232 [Stable T] (ct : Contact g l x)
    (h : Records g A) (ix : Index (nextRoots T one) N p O) (il : Index (nextRoots T one) K v Y)
    (hc : Records l C) (per : Incoming.Repeated C t u 1)
    (lb : 191 ≤ n) (ss : StrictShift Y v K F.length W.length t u 1)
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
    have pin := ct.central_pin h hc il per ss ix miss late early oldSmall loud mch bit near lo hi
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


theorem edge_bounds232 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (absent : Missing N K (g.v (Incoming.solve A n)) Y b)
    (lt : t < b) (gt : b < u) (safe : t+2 ≤ b ∧ b+2 ≤ u) (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c) :
    (t+r+1 ≤ c → U.length < (O.s i).start + 42*p i) ∧
    (c+r+1 ≤ u → (O.s i).stop < U.length+M.length+42*p i) := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := ss.block eq hl tl
  have back := ss.mirror_block eq base hl' tl'
  have lo := ss.first.1.1
  have hi := ss.last.1.2
  have short := last.2.1.2
  have before := (ss.mirror_inside eq base (j:=K+1-u) le_rfl (by omega)).2.1
  rw [FreeGroup.invRev_length] at before

  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := hl.isOn.mpr ((ss.range j ⟨lo,hi⟩).1)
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
    have peaks := h.cover_high ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2.1.le last room
    exact miss (fun _ lj uj => per.fill_high (fun w l h => (peaks w l h).1) late lj uj)
      (fun _ lj uj => per.fill_loud valid (fun w l h => (peaks w l h).2) late lj uj)
  intro early
  have high : V.length < O.w.length-(O.s i).stop+42*p i := by
    by_contra! room
    have peaks := h.cover_high_right ix tg ct il il' hl' base lb
      (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩
      mr' ss.last.1.reverse before.le last room
    have on (j) (lj : t ≤ j) (uj : j ≤ u) := (ss.range j ⟨lj,uj⟩).1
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

theorem sharper232 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (absent : Missing N K (g.v (Incoming.solve A n)) Y b)
    (lt : t < b) (gt : b < u) (safe : t+2 ≤ b ∧ b+2 ≤ u) (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c)
    (late : t+r+1 ≤ c) (early : c+r+1 ≤ u) :
    U.length < (O.s i).start + 42*p i ∧
    (O.s i).stop < U.length+M.length+42*p i ∧
    Meets U M (O.s i) ∧ (O.s i).width < 115*p i := by
  obtain ⟨low,high⟩ := h.edge_bounds232 ix tg ct il hl tl (by omega) prep word left right pre suf ml mr eq ss absent lt gt safe last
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

end Records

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


theorem edge_meets233 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (mix : Mix T ∨ 211 ≤ n) (absent : Missing N K (g.v (Incoming.solve A n)) Y b)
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
  have hbw := h.edge_bounds232 ix tg ct il hl tl (by omega) prep word left right pre suf ml mr eq ss absent (by omega) (by omega) ⟨lt,gt⟩ last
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

theorem single_phase232 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) (mix : Mix T ∨ 211 ≤ n) (ha : NewFree T W) : r = 1 := by
  have hr := ss.pos
  by_contra! many
  have old := (l.valid zero).can
  rw [l.start] at old
  have size := ss.nine il ha old eq (by omega)
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := (ss.range j ⟨lo,hi⟩).1
  have near : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+3*r+1) (u-(3*r+1)) := by
    intro i j q lo hi
    exact (h.central ix tg ct il hl tl (by omega) prep word left right pre suf ml mr eq ss
      q lo (by omega)).2.2.1
  obtain ⟨c,lo,hi,miss⟩ := ct.miss_four il ix word prep.seam
    (valid (t+3*r+1) (by omega) (by omega)) (valid (u-(3*r+1)) (by omega) (by omega)) near (by omega)
  have short : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+r+1) (u-(r+1)) := by
    intro i j q lo' hi'
    exact (h.sharper232 ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss miss (by omega) (by omega) ⟨by omega,by omega⟩ q lo' (by omega)).2.2.1
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have cut := ct.no_twelve il ix word prep.seam
    (valid (t+r+1) (by omega) (by omega)) (valid (u-(r+1)) (by omega) (by omega)) short (fun z lt gt => core z (by omega) (by omega)) h (h.pin_contact ix tg mix (by omega) left right (prep.left.trans pre) (prep.right.trans suf) word) fitL fitR
  omega

end Records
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


set_option maxHeartbeats 800000 in
theorem one_full233 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) (mix : Mix T ∨ 211 ≤ n) (len : t+7 ≤ u) :
    ∀ b, t+2 ≤ b → b+2 ≤ u → ∃ i, MatchSites N K (g.v (Incoming.solve A n)) Y i b := by
  intro b lt gt
  by_contra! lost
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := (ss.range j ⟨lo,hi⟩).1
  have absent : Missing N K (g.v (Incoming.solve A n)) Y b := ⟨valid b (by omega) (by omega),lost⟩
  have mid {i c : ℕ} := h.sharper232 (i:=i) (c:=c) ix tg ct il hl tl (by omega) prep word left right pre suf ml mr eq ss absent (by omega) (by omega) ⟨lt,gt⟩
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
    obtain ⟨i,c,mch,bit,small,sides⟩ := ct.edge_of_free232 h ix il hl (ss.block eq hl tl) (by omega) ss core len late early
      narrow miss free
    refine ⟨i,c,mch,h.edge_meets233 ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss mix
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

-- Burnside253/DonorLowGain
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! The previous contact is already part of the old width. When
adding a neighbouring change, subtract this contact before
charging the new one. For a repeated single phase, one end
therefore costs less than the step of the phase plus 11 periods. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k p q r j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I I' J J' K : Span}


theorem Side.gain_minus_left (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (same : I.start = I'.start)
    (big : 31*p ≤ I.width) :
    I'.width + I.contact J < I.width + 10*p + I'.contact J' := by
  have early := old.order (ed.bars sel hn).1 lt
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,st',wd,_⟩ := ed
  obtain ⟨y,z,l,c,d,_,change,_,hc,_,_⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  rw [st] at lt
  change I.stop < J.start + J.width at early
  rw [st,wd] at early
  obtain ⟨f,run,_,start,keep,_,_,unchanged⟩ := one_end_aux (r:=10) (by decide)
    change read cx lt early (by unfold Span.stop;omega)
  obtain ⟨wide,u,_,pu,sight⟩ := now
  have pos := x.pos
  have same_line := eq_of_one (run.common sight.toReads (l:=I.start) (r:=I.start+x.p)
    le_rfl same.ge (by omega) (by unfold Span.stop;omega)) pu.symm (by omega)
  subst u
  have stop := (run.coincide sight (by omega) (by unfold Span.stop;omega)).2
  have cut := change.oldCut
  by_cases short : I.stop < l
  · have := unchanged short
    unfold Span.contact
    unfold Span.stop at stop this short ⊢
    omega
  have mid := change.newCut
  have side := change.newSide.bound cx
    (run.restrict (a:=l) (b:=min f c) (by omega) (by omega) (by omega))
    le_rfl (min_le_right ..)
  unfold Span.contact
  unfold Span.stop at stop short ⊢
  omega

/-- The same estimate for a turn of the left neighbour. -/
theorem Side.gain_minus_right (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : J.start < I.start) (same : A.length-I.stop = B.length-I'.stop)
    (big : 31*p ≤ I.width) :
    I'.width + J.contact I < I.width + 10*p + J'.contact I' := by
  have lt' : (I.reflect A.length).start < (J.reflect A.length).start := by
    have := (ed.bars sel hn).1.order old lt
    have := old.bound
    unfold Span.reflect
    simp only
    omega
  have e := (ed.mirror sel).gain_minus_left sel (old.mirror sel) (now.mirror sel) lt' same big
  have ob := old.bound
  have oj := (ed.bars sel hn).1.bound
  have := (ed.bars sel hn).2.bound
  have := now.bound
  rw [Span.width_reflect,Span.width_reflect,Span.contact,Span.end_refl ob,Span.contact,Span.end_refl now.bound] at e
  simp only [Span.reflect] at e
  unfold Span.contact
  unfold Span.stop at *
  omega

end Burnside253.Paths.Square

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
variable {m n k N K t u i j b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) hn N p O}
    {F G W : Wd m}

private theorem Ordered.gain_contact (ord : Ordered (nextRoots T hn) N p Y)
    (on : On N i) (after : On N j) (lt : i < j) (same : p i = p j) :
    (Y.s i).contact (Y.s j) < p j := by
  have early := ord.lt _ _ on after lt
  have left := ord.bar _ on
  have right := ord.bar _ after
  have late := left.order right early
  obtain ⟨_,x,_,px,rx⟩ := left
  obtain ⟨_,y,_,py,ry⟩ := right
  have pos := y.pos
  by_contra! bad
  unfold Span.contact at bad
  have same' : x = y :=
    eq_of_one (rx.common ry.toReads (l:=(Y.s j).start) (r:=(Y.s i).stop)
      early.le le_rfl le_rfl late.le) (by omega) (by omega)
  exact (rx.distinct ry early late (by omega)) same'


open Cube (patch)

namespace StrictShift
variable (ss : StrictShift Y v K F.length W.length t u 1) (l : Cube T (withRoots T) hn K v Y)
include ss l

theorem right_gain (lo : t ≤ j) (hi : j < u) (a : Bool) :
    l.w (patch j false false a) j < W.length + 11*v j := by
  obtain ⟨st,_,pr⟩ := ss.move j lo hi
  have on := ((ss.range j) ⟨lo,hi.le⟩).1
  have nxt := ((ss.range (j+1)) ⟨by omega,hi⟩).1
  have b := l.pin_start.bar _ on
  have pos := b.pos
  cases a
  · rw [Cube.base_patch,Cube.w,l.start]
    have := l.pin_start.gain_contact on nxt (by omega) pr.symm
    unfold Span.contact Span.stop at this
    omega
  have step := l.pin_step nxt
  have equal : patch j false false true = patch (j+1) false true false := by
    funext x
    unfold patch
    split_ifs <;> first | rfl | omega
  rw [equal,Cube.w]
  have now := (l.valid (patch (j+1) false true false)).toOrdered
  have small := now.gain_contact on nxt (by omega) pr.symm
  have old := (l.valid zero).low j on
  simp only [active_zero,debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero,l.start] at old
  have key := step.side.gain_minus_left l.rules.selected b (now.bar j on)
    (l.pin_start.lt _ _ on nxt (by omega)) (step.left _ on (by omega)).same (by omega)
  unfold Span.contact Span.stop at key small
  omega

theorem left_gain (lo : t < j) (hi : j ≤ u) (a : Bool) :
    l.w (patch j a false false) j < W.length + 11*v j := by
  obtain ⟨st,wd,pr⟩ := ss.move (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at st wd pr
  have on := ((ss.range j) ⟨lo.le,hi⟩).1
  have prev := ((ss.range (j-1)) ⟨by omega,by omega⟩).1
  have b := l.pin_start.bar _ on
  have pos := b.pos
  cases a
  · rw [Cube.base_patch,Cube.w,l.start]
    have := l.pin_start.gain_contact prev on (by omega) pr.symm
    unfold Span.contact Span.stop at this
    omega
  have step := l.pin_step prev
  have equal : patch j true false false = patch (j-1) false true false := by
    funext x
    unfold patch
    split_ifs <;> first | rfl | omega
  rw [equal,Cube.w]
  have now := (l.valid (patch (j-1) false true false)).toOrdered
  have small := now.gain_contact prev on (by omega) pr.symm
  have old := (l.valid zero).low j on
  simp only [active_zero,debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero,l.start] at old
  have key := step.side.gain_minus_right l.rules.selected b (now.bar j on)
    (l.pin_start.lt _ _ prev on (by omega)) (Front.same (step.right _ on (by omega))) (by omega)
  unfold Span.contact Span.stop at key small
  omega

end StrictShift
end Burnside253.Paths.Track
end

-- Burnside253/SingleGate
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! A single ten-period separator suffices at the first site of a
repeated block when one of the width and stride is small.  It protects
the unturned central reading, precisely the sign tested by MeanPeak. -/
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



private theorem read_piece {A : Config m} {p : ℕ → ℕ} {j s d : ℕ} {H : Roots (Fin m × Bool)}
    (bar : Bar H A.w (p j) (A.s j)) (start : (A.s j).start ≤ s)
    (stop : s + d ≤ (A.s j).stop) :
    FracPower (A.phase p j) ((A.w.drop s).take d) := by
  have pos := bar.pos
  apply fracPower_of_letters (by rw [Config.bar_length bar];exact pos)
    (ρ:=s-(A.s j).start)
  intro z hz
  rw [List.length_take] at hz
  rw [List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop,
      show s+z=(A.s j).start+(s-(A.s j).start+z) by omega]
  exact Config.bar_letter bar (by unfold Span.stop at stop;omega)

/-- Consecutive copies have identical initial phases. Once the second
one turns, their common letters occupy less than half a period. -/
theorem half_contact (l : Cube T (withRoots T) one K v Y)
    (on : On K j) (nxt : On K (j+1)) (same : Y.phase v j = Y.phase v (j+1)) :
    let A := l.v (Cube.patch (j+1) false true false)
    2*(A.s j).contact (A.s (j+1)) < v j := by
  let x := Cube.patch (j+1) false true false
  let A := l.v x
  have ord : Ordered (nextRoots T one) K v A := (l.valid x).toOrdered
  have lt := ord.lt _ _ on nxt (by omega)
  have left := ord.bar _ on
  have right := ord.bar _ nxt
  have late := left.order right lt
  let d := (A.s j).contact (A.s (j+1))
  let X := (A.w.drop (A.s (j+1)).start).take d
  change 2*d < v j
  have pos := left.pos
  by_cases small : (A.s j).stop ≤ (A.s (j+1)).start
  · unfold d Span.contact; omega
  have sz : X.length=d := by
    have := left.bound
    unfold X d Span.contact
    rw [List.length_take,List.length_drop];omega
  have f : FracPower (A.phase v j) X := read_piece left lt.le (by unfold d Span.contact;omega)
  have g : FracPower (A.phase v (j+1)) X := read_piece right le_rfl (by unfold d Span.contact;omega)
  have ha : A.phase v j = Priority.phase (Y.phase v j) (l.coord x j) := by
    rw [show A = l.v x by rfl,l.vertex_phase on x]
    simp [signedRoot,x,Cube.patch]
  have hb : A.phase v (j+1) = invRev (Priority.phase (Y.phase v (j+1)) (l.coord x (j+1))) := by
    rw [show A = l.v x by rfl,l.vertex_phase nxt x]
    simp [signedRoot,x,Cube.patch]
  rw [ha] at f
  rw [hb,←same,←neg_neg (l.coord x (j+1)),←Priority.phase_neg] at g
  unfold Priority.phase at f g
  have bound := WindowTurn.inverse_intersection (l.phase_root on)
    (S44b.frac_of_rotate _ f) (S44b.frac_of_rotate _ g)
  rwa [l.phase_length on,sz] at bound


namespace StrictShift
variable (ss : StrictShift Y v K F.length W.length t u 1)
include ss


private theorem edge_door_single (il : Index (nextRoots T one) K v Y)
    (eq : Y.w = F++ten W++G) (wide' : F.length+W.length+21*v t ≤ (Y.s t).stop)
    {d : ℕ} (hd : d + 10*v t ≤ 21*v t) :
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


open Cube (patch)
theorem right_gain_half (il : Index (nextRoots T one) K v Y) (l : Cube T (withRoots T) one K v Y)
    (eq : Y.w = F++ten W++G) (a : Bool) :
    2*l.w (patch t false false a) t < 2*W.length + 21*v t ∧
    2*l.w (patch t false false a) t < 2*(Y.s t).width + 21*v t := by
  have lo : t ≤ t := le_rfl
  have hi : t < u := ss.room
  obtain ⟨st,_,pr⟩ := ss.move t lo hi
  have on := ((ss.range t) ⟨lo,hi.le⟩).1
  have nxt := ((ss.range (t+1)) ⟨by omega,hi⟩).1
  have b := l.pin_start.bar _ on
  have pos := b.pos
  cases a
  · rw [Cube.base_patch,Cube.w,l.start]
    have := ss.phase_width il
    omega
  have step := l.pin_step nxt
  have equal : patch t false false true = patch (t+1) false true false := by
    funext x
    unfold patch
    split_ifs <;> first | rfl | omega
  rw [equal,Cube.w]
  have now := (l.valid (patch (t+1) false true false)).toOrdered
  have low := ((ss.range t) ⟨lo,hi.le⟩).2.1
  have high := ((ss.range (t+1)) ⟨by omega,hi⟩).2.2
  have large := (l.pin_start.bar _ nxt).large
  unfold Span.stop at high
  have ph : Y.phase v t = Y.phase v (t+1) :=
    (Y.vertex_period T (q:=10) (z:=(Y.s t).start-F.length) eq
      (by omega) (by omega) pr.symm (by omega)).1
  have small := half_contact l on nxt ph
  dsimp only at small
  have old := (l.valid zero).low t on
  simp only [active_zero,debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero,l.start] at old
  have key := step.side.gain_minus_left l.rules.selected b (now.bar t on)
    (l.pin_start.lt _ _ on nxt (by omega)) (step.left _ on (by omega)).same (by omega)
  unfold Span.contact Span.stop at key small
  omega

theorem edge_flat_zero (il : Index (nextRoots T one) K v Y) (hl : Records l C)
    (eq : Y.w = F++ten W++G) (prev : On K (t-1))
    (early : (Y.s (t-1)).stop < F.length+11*v t)
    (wide : F.length+21*v t ≤ (Y.s t).start)
    (wide' : F.length+W.length+21*v t ≤ (Y.s t).stop) (a b : Bool) :
    (entry C t).F a false b = (entry C t).F false false b := by
  obtain ⟨r,hr,cut⟩ := ss.edge_door_single il eq wide' (d:=11*v t) (by omega)
  let z := F.length+11*v t
  let P := Y.w.take z
  let R := Y.w.drop z
  have first : R = ten r ++ R.drop (10*v t) := by
    rw [←cut]
    exact (List.take_append_drop _ _).symm
  have word : Y.w = P++ten r++R.drop (10*v t) := by
    rw [List.append_assoc,←first]
    exact (List.take_append_drop _ _).symm
  have cap := (l.pin_start.bar _ ss.first.1).bound
  unfold Span.stop at cap
  have start : P.length = F.length+11*v t := by
    unfold P z
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have finish := List.length_take_le (10*v t) (Y.w.drop z)
  change (Y.w.drop z).take (10*v t) = ten r at cut
  rw [cut] at finish
  have step := l.next (x:=patch t false false false) prev (by simp [patch])
  rw [Cube.updL ss.first.1,Cube.base_patch,l.start] at step
  have mid : l.w (patch t false false false) t = l.w (patch t true false false) t := by
    rw [Cube.base_patch,Cube.w,l.start]
    exact step.keeps_width l.rules.selected l.pin_start (l.valid _).toOrdered
      word hr (by omega) ss.first.1 (by have := ss.first.1.1;omega) (by rw [List.length_append];omega)
  have add := l.additive ss.first.1 false
  rw [hl.reading _ (hl.isOn.mpr ss.first.1),hl.reading _ (hl.isOn.mpr ss.first.1)]
  cases a <;> cases b <;> omega

theorem mean_edge_big (il : Index (nextRoots T one) K v Y) (hl : Records l C)
    (lb : 191 ≤ n)
    (eq : Y.w = F++ten W++G) (prev : On K (t-1))
    (early : (Y.s (t-1)).stop < F.length+11*v t)
    (wide : F.length+21*v t ≤ (Y.s t).start)
    (wide' : F.length+W.length+21*v t ≤ (Y.s t).stop)
    (peak : Incoming.MeanPeak C n t) : 62*v t < (Y.s t).width ∧ 63*v t < W.length := by
  have ti := hl.isOn.mpr ss.first.1
  have ty := hl.period _ ti
  have p : (entry C (t+1)).p = (entry C t).p := by
    rw [hl.period _ (hl.isOn.mpr ((ss.range (t+1)) ⟨by omega,ss.room⟩).1),ty]
    exact (ss.move t le_rfl ss.room).2.2
  have base : (entry C t).F false false false = ((Y.s t).width:ℤ) := by
    rw [hl.reading _ ti,Cube.base_patch,Cube.w,l.start]
  have less (a b : Bool) :
      (entry C t).F a false b < ((Y.s t).width:ℤ) + 11*v t ∧
      2*(entry C t).F a false b < 2*(W.length:ℤ) + 21*v t := by
    rw [ss.edge_flat_zero il hl eq prev early wide wide']
    constructor
    · have h := hl.equal_edge ti true p false false b false
      simp only [Descending.site,↓reduceIte,base,ty] at h
      omega
    rw [hl.reading _ ti]
    exact_mod_cast (ss.right_gain_half il l eq b).1
  have bound := mul_le_mul_of_nonneg_right (show 147 ≤ (n:ℤ)-44 by omega) (Int.natCast_nonneg (v t))
  unfold Incoming.MeanPeak at peak
  rw [ty] at peak
  rcases peak with ⟨r,h⟩|⟨a,h⟩
  · have := less true r
    have := less false r
    omega
  have := less a false
  have := less a true
  omega


theorem edge_margin_size (il : Index (nextRoots T one) K v Y) (hl : Records l C)
    (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 191 ≤ n) (eq : Y.w = F++ten W++G) (enough : t+2 ≤ u)
    (prev : On K (t-1)) (prior : (Y.s (t-1)).start ≤ F.length) (loud : ¬Descending.silent C (t-1) true)
    (ne : Incoming.atSite C t true ≠ Incoming.atSite C (t+1) true)
    (peak : Incoming.MeanPeak C n t) :
    (Y.s t).start-F.length < W.length-(Y.s t).width+marginSize (Y.s t).width W.length (v t) := by
  unfold marginSize
  split
  · exact ss.edge_margin il hl tl (by omega) eq enough prev prior loud ne
  rename_i low
  by_contra! high
  have wide : F.length+21*v t ≤ (Y.s t).start := by have := ss.first.2.1;omega
  have wide' : F.length+W.length+21*v t ≤ (Y.s t).stop := by unfold Span.stop;omega
  have late : F.length+11*v t ≤ (Y.s (t-1)).stop :=
    le_of_not_gt fun e => low (ss.mean_edge_big il hl lb eq prev e wide wide' peak)
  obtain ⟨stop,per⟩ := ss.edge_stop il hl eq prev prior late wide wide'
  obtain ⟨q,Z,B,f,base,iz,_,_⟩ := l.reversed_chart il (by omega)
  exact ne (ss.edge_cell hl f base eq prev per enough (by omega) stop)

end StrictShift
end Burnside253.Paths.Track
end

-- Burnside253/DonorLowMargin
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! For one phase a matched source visible through 32 periods is
sufficient to stop the periodic run after three steps and to give the
strict margin bound when that limit is attained. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N K u a b c : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {L U F X : Wd m}

/-- The comparison chart is only required to pass the zero test.
The fit is used on the shared prefix alone. -/
theorem Records.cover_edge_chart32 [Burnside253.Paths.Hub.Stable T] {M : ℕ} {q : ℕ → ℕ} {B : Chain} {O' : Config m}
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
    (per : Incoming.Repeated C a b 1) (enough : a+4 ≤ b)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c) (late : a+3 ≤ c) (equal : p (u-1) = p u)
    (room : (O.s u).start+32*p u ≤ L.length) :
    c = a+3 ∧ On K (a-1) ∧ ¬Descending.silent C (a-1) true ∧
      Incoming.atSite C a true ≠ Incoming.atSite C (a+1) true ∧ Incoming.MeanPeak C n a := by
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
  have cut (d : ℕ) (le : d ≤ b) : Incoming.Repeated C a d 1 :=
    ⟨per.start,per.pos,fun _ l q => per.per _ l (q.trans le),fun _ l q => per.eq _ l (q.trans_le le)⟩
  have limit := pref.block_limit_tight key zero (h.head first) first.1.1 pair ct.order
    full sound h.force_valid (ct.paidBlock h hl) (Nat.le_add_right _ _) align last le_rfl
    (r:=1) (cut _ (by omega))
  obtain rfl : c = a+3 := by omega
  have edge := pref.edge_four key zero (h.head first) first.1.1 pair ct.order full sound
    h.force_valid (ct.paidBlock h hl) hit sa last (cut _ (by omega))
  obtain ⟨sa',prev,loud,ne⟩ := edge
  refine ⟨rfl,hl.isOn.mp prev,loud,ne,?_⟩
  have before := Incoming.PrefixMatch.follow_closed pair ct.order full sound
    le_rfl hit (show i+(a-1-s) ≤ z+1 by omega)
  have after' := Incoming.PrefixMatch.follow_closed pair ct.order full sound
    le_rfl hit (show i+(a+1-s) ≤ z+1 by omega)
  rw [Nat.add_sub_of_le (by omega : s ≤ a-1),show i+(a-1-s)=i+(a-s)-1 by omega] at before
  rw [Nat.add_sub_of_le (by omega : s ≤ a+1),show i+(a+1-s)=i+(a-s)+1 by omega] at after'
  have small : i+(a-s) < z := by omega
  exact pair.meanPeak align before after'
    (pref.seen_mean h.force_valid hf.force_valid zero (by have := first.1.1;omega) small
      (pref.seen_all zero first.1.1 (h.head first) (Nat.le_add_right ..) small))


end Burnside253.Paths.Track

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

theorem Records.cover_margin32 [Burnside253.Paths.Hub.Stable T] {d : ℕ} (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 191 ≤ n)
    (fixed : X ∈ Decided.fixedWords T) (left : L <+: X) (pre : L <+: O.w)
    (miss : ¬ReachesLeft Y.w L F) (eq : Y.w = F++ten W++G)
    (ss : StrictShift Y v K F.length W.length t u 1)
    (prior : On K (t-1) → ¬Descending.silent C (t-1) true → (Y.s (t-1)).start ≤ F.length) (enough : t+4 ≤ u)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i d) (late : t+3 ≤ d) (equal : p (i-1) = p i)
    (room : (O.s i).start+32*p i ≤ L.length) :
    d = t+3 ∧ (Y.s t).start-F.length < (W.length-(Y.s t).width)+marginSize (Y.s t).width W.length (v t) := by
  have all := ss.block eq hl tl
  have fit := (TailChart.fixed_strip (by omega) fixed).2.infix left.isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fit
  obtain ⟨N',q,Q,B,f,iy,word,hf,tf,front,zero⟩ := front_fixed one fixed
  haveI := front L.length
  rw [←word] at left
  obtain ⟨same,prev,loud,ne,peak⟩ := h.cover_edge_chart32 ix tg ct il hl lb hf iy tf zero fit left pre miss
    ss.first.1 ss.first.2.1.le all enough last late equal room
  exact ⟨same,ss.edge_margin_size il hl tl (by omega) eq (by omega) prev (prior prev loud) loud ne peak⟩

end Burnside253.Paths.Track
end

-- Burnside253/DonorLowLarge
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! One-phase matching uses only relative peaks. Neighbouring sources
then have equal periods and every internal source is longer than 63
periods, enough for the 32-period version of the comparison. -/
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
    (eq : Y.w = F++ten W++G) (ss : StrictShift Y v K F.length W.length t u 1)
    (full : ∀ b, t+2 ≤ b → b+2 ≤ u → ∃ i, MatchSites N K (g.v (Incoming.solve A n)) Y i b)
include hl eq ss tl in
theorem one_mean_estimate (peak : Incoming.MeanPeak C n b) (lt : t < b) (gt : b < u)
    (lo : t < j) (hi : j < u) (x y : Bool) :
    ((n:ℤ)-77)*((entry C j).p:ℤ)+6 < 2*(entry C j).F x false y := by
  have per := ss.block eq hl tl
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

include hl eq ss tl lb in
theorem one_mean_width (peak : Incoming.MeanPeak C n b) (lt : t < b) (gt : b < u)
    (lo : t < j) (hi : j < u) : 57*v j < (Y.s j).width := by
  have long := hl.one_mean_estimate tl eq ss peak lt gt lo hi false false
  have hj := hl.isOn.mpr ((ss.range j) ⟨lo.le,hi.le⟩).1
  rw [hl.reading _ hj,Cube.base_patch,Cube.w,l.start,hl.period _ hj] at long
  have := mul_le_mul_of_nonneg_right (show 114 ≤ (n:ℤ)-77 by omega) (Int.natCast_nonneg (v j))
  omega

/- A relative peak forces a long stride even if consecutive bars
overlap. In each sum compare the two readings differing at one
neighbour and bound the cheaper one using the original contact. -/
include hl eq ss tl lb in
theorem one_mean_stride (peak : Incoming.MeanPeak C n b) (lt : t < b) (gt : b < u)
    (lo : t < j) (hi : j < u) : 57*v j < W.length := by
  have per := ss.block eq hl tl
  have same : entry C b = entry C j :=
    (per.one_entry lt gt).trans (per.one_entry (j:=j) lo hi).symm
  have left := (per.per (j-1) (by omega) (by omega)).symm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at left
  have right := per.per j lo.le hi
  have hj := hl.isOn.mpr ((ss.range j) ⟨lo.le,hi.le⟩).1
  have bound := mul_le_mul_of_nonneg_right (show 147 ≤ (n:ℤ)-44 by omega) (Int.natCast_nonneg (v j))
  unfold Incoming.MeanPeak at peak
  rw [same,hl.period _ hj] at peak
  rcases peak with ⟨r,key⟩ | ⟨a,key⟩
  · have first : (entry C j).F false false r < (W.length:ℤ)+11*v j := by
      rw [hl.reading _ hj]
      exact_mod_cast ss.right_gain l lo.le hi r
    have second := hl.equal_edge hj false left r false true false
    simp only [site,Bool.false_eq_true,↓reduceIte,hl.period _ hj] at second
    omega
  have first : (entry C j).F a false false < (W.length:ℤ)+11*v j := by
    rw [hl.reading _ hj]
    exact_mod_cast ss.left_gain l lo hi.le a
  have second := hl.equal_edge hj true right a false true false
  simp only [site,↓reduceIte,hl.period _ hj] at second
  omega

include hl tl eq ss ct full

include h
theorem one_neighbors232
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i j)
    (late : t+3 ≤ j) (early : j+3 ≤ u) :
    MatchSites N K (g.v (Incoming.solve A n)) Y (i-1) (j-1) ∧
    MatchSites N K (g.v (Incoming.solve A n)) Y (i+1) (j+1) := by
  let R := fun a b => MatchSites N K (g.v (Incoming.solve A n)) Y b a
  have flip := (ct.paired h hl).flip
  have ord : Incoming.OrderedPairs R := fun _ _ _ _ e f => (ct.order _ _ _ _ e f).symm
  have per := ss.block eq hl tl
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


theorem one_estimate232 (peak : Incoming.MeanPeak C n b)
    (lt : t < b) (gt : b < u)
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i j)
    (late : t+3 ≤ j) (early : j+3 ≤ u) :
    ((n:ℤ)-77)*(p i:ℤ)+6 < 2*((O.s i).width:ℤ) := by
  obtain ⟨prev,nxt⟩ := h.one_neighbors232 ct hl tl eq ss full loud last late early
  have pair := ct.paired h hl
  have per := ss.block eq hl tl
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
  · exact hl.one_mean_estimate tl eq ss peak lt gt (by omega) (by omega) _ _
  obtain ⟨a,r,high⟩ := pair.return_peak last prev nxt h.force_valid hi bit
  have left := (per.per (j-1) (by omega) (by omega)).symm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at left
  have cost := hl.equal_row hj left (per.per _ (by omega) (by omega)) a
    true r (Incoming.solve A n (i-1)) (Incoming.solve A n (i+1))
  rw [sub_mul] at high ⊢
  omega

include lb in
theorem one_strength (peak : Incoming.MeanPeak C n b)
    (lt : t < b) (gt : b < u)
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i j)
    (late : t+3 ≤ j) (early : j+3 ≤ u) :
    (57*p i < (O.s i).width ∧ (203 ≤ n → 63*p i < (O.s i).width)) ∧ p (i-1) = p i ∧ p (i+1) = p i := by
  obtain ⟨prev,nxt⟩ := h.one_neighbors232 ct hl tl eq ss full loud last late early
  have w := h.one_estimate232 ct hl tl eq ss full peak lt gt loud last late early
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
    (eq : Y.w = F++ten W++G) (ss : StrictShift Y v K F.length W.length t u 1)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss


theorem one_peak232 [Forward ix U.length] [Backward ix V.length] [Burnside253.Paths.Hub.Stable T]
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
      obtain ⟨peak,loud⟩ := h.cover_high ix tg ct il hl (by omega) left (prep.left.trans pre)
        ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2.1.le last room
        (t+1) (by omega) (by omega)
      exact no ⟨t+1,by omega,by omega,peak.1,t+1,by omega,by omega,loud⟩
    have high : V.length < O.w.length-(O.s i).stop+42*p i := by
      by_contra! room
      obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
      have lo := ss.first.1.1
      have hi := ss.last.1.2
      have before := (ss.mirror_inside eq base (j:=K+1-u) le_rfl (by omega)).2.1
      rw [FreeGroup.invRev_length] at before
      have dst := valid (u-2+1) (by omega) (by omega)
      obtain ⟨peak,loud⟩ := h.cover_high_right ix tg ct il il' hl' base (by omega)
        (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩
        mr' ss.last.1.reverse before.le last room (K+1-(u-2+1)) (by omega) (by omega)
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

-- Burnside253/CushFirst
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Track
open Square (Span Bar)
open Descending (State)
variable {m n k N i j d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A : Descending.Chain} {X : Wd m} {one : 1 ≤ n} {p : ℕ → ℕ} {O : Config m}
    {L U F : Wd m} {I : Span} {x : State}

/-- A fixed comparison word supplies the opposite column for every active
source strictly before the last visible mark, even at the lower exponent. -/
theorem cushed_left_fixed [Burnside253.Paths.Hub.Stable T] {g : Cube T (Burnside253.Step.withRoots T) one N p O}
    (h : Records g A) (ix : Index (nextRoots T one) N p O)
    [Forward ix U.length] (hn : 191 ≤ n) (fixed : X ∈ Decided.fixedWords T) (left : U <+: X)
    (pre : U <+: O.w)
    (miss : ¬ ReachesLeft (g.v x).w U F) (hi : On N i)
    (room : (O.s i).start+31*p i ≤ U.length)
    (long : Square.Rich (nextRoots T one) (g.v x).w (p i) ((g.v x).s i))
    (after : F.length ≤ ((g.v x).s i).start) :
    ∃ j, FirstTurn N x j ∧ j ≤ i ∧ (j = i ∨ g.Carried x j) ∧
      ∀ {d I}, Bar (nextRoots T one) (g.v x).w d I →
        21*d ≤ I.width → F.length + 21*d ≤ I.stop → ((g.v x).s j).start ≤ I.start := by
  obtain ⟨Z,ez⟩ := pre
  have base := g.valid zero
  rw [g.start] at base
  have yes : ∃ j, On N j ∧ j ≤ i ∧ x j = true := by
    by_contra! none
    have past : ∀ t ∈ active N x, i < t := by
      intro t h
      obtain ⟨on,bit⟩ := mem_active.mp h
      exact lt_of_not_ge fun le => (none t on le) bit
    obtain ⟨st,_,copy⟩ := g.first32 hi x past
    have per := (base.bar i hi).pos
    have len : (O.s i).start+25*p i ≤ U.length := by omega
    rw [← ez,List.take_append_of_le_length len] at copy
    apply miss
    refine ⟨_,List.take_prefix ((O.s i).start+25*p i) (g.v x).w,?_,?_⟩
    · rw [copy];exact List.take_prefix _ _
    rw [copy,List.length_take]
    omega
  obtain ⟨t,ht,le,bit⟩ := yes
  obtain ⟨j,first⟩ := first_turn (x:=x) ⟨t,ht,bit⟩
  have ji : j ≤ i := by
    by_contra! late
    rw [first.2.2 t ht (le.trans_lt late)] at bit
    contradiction
  have start := (base.lt j i first.1 hi)
  have early : (O.s j).start ≤ U.length := by
    rcases ji.eq_or_lt with rfl|lt
    · omega
    exact (start lt).le.trans (by omega)
  refine ⟨j,first,ji,?_,?_⟩
  · rcases ji.eq_or_lt with rfl|lt
    · exact .inl rfl
    apply Or.inr
    exact h.long_before ix hn fixed ⟨Z,ez⟩ left first.1 hi lt (by omega) first.2.1
  · intro d I h w r
    by_contra! lt
    have loss := first.loss g miss (by rw [← ez,List.take_append_of_le_length early]) h lt
    unfold Span.stop at r loss
    omega

end Burnside253.Paths.Hub
end

-- Burnside253/CushLeft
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
theorem Records.cush_limit_chart_tight [Burnside253.Paths.Hub.Stable T] {M : ℕ} {q : ℕ → ℕ} {B : Chain} {O' : Config m}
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
  exact high.not_gt (h.viewer_limit_tight hf ix iy ex.symm ey.symm tg tf (by omega)
    zero first last.1 room ct il hl (Nat.le_add_right _ _) matched last le_rfl per)


theorem Records.cush_limit_tight [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 191 ≤ n)
    (fixed : X ∈ Decided.fixedWords T) (left : L <+: X) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (per : Incoming.Repeated C a (a+3*r+1) r)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) : c < a+3*r+1 := by
  have fit := (TailChart.fixed_strip (by omega) fixed).2.infix left.isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fit
  obtain ⟨N',q,Q,B,f,iy,word,hf,tf,front,zero⟩ := front_fixed one fixed
  haveI := front L.length
  rw [←word] at left
  exact h.cush_limit_chart_tight ix tg ct il hl lb hf iy tf zero fit left pre miss
    onA after per last room

open FreeGroup (invRev)

/-- Right-hand version. The reflected output list may be chosen
independently. The hypothesis on its repeated entries is stated in its
own indexing, while the matched site is given in the original list. -/
theorem Records.cush_limit_right_tight [Burnside253.Paths.Hub.Stable T] {v' : ℕ → ℕ} {C' : Chain} {Y' : Config m}
    {l' : Cube T (withRoots T) one K v' Y'}
    (h : Records g A) (ix : Index (nextRoots T one) N p O) [back : Backward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (final : Reflected K v v' Y Y') (lb : 191 ≤ n)
    (fixed : invRev X ∈ Decided.fixedWords T) (right : L <:+ X) (suf : L <:+ O.w)
    (miss : ¬ ReachesRight Y.w L F)
    (onA : On K a) (after : F.length + 21*v' a ≤ (Y'.s a).stop)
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
  exact hf.cush_limit_tight iz tf contact il' hl' lb fixed (prefix_invRev_of_suffix right)
    (by rw [old];exact prefix_invRev_of_suffix suf) absent onA
    (by rwa [FreeGroup.invRev_length]) per edge
    (by rw [base.start last.1,base.period _ last.1,FreeGroup.invRev_length];exact room)


end Burnside253.Paths.Track
end

-- Burnside253/CushHigh
section
-- SPDX-License-Identifier: GPL-3.0-only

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
theorem Records.cush_high_chart [Burnside253.Paths.Hub.Stable T] {M : ℕ} {q : ℕ → ℕ} {B : Chain} {O' : Config m}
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

theorem Records.cush_high [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [Forward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (lb : 191 ≤ n)
    (fixed : X ∈ Decided.fixedWords T) (left : L <+: X) (pre : L <+: O.w)
    (miss : ¬ ReachesLeft Y.w L F)
    (onA : On K a) (after : F.length + 21*v a ≤ (Y.s a).stop)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y u c)
    (room : (O.s u).start+42*p u ≤ L.length) :
    ∀ j, a < j → j < c → Incoming.StrongPeak C n j ∧ ¬ Descending.silent C j true := by
  have fit := (TailChart.fixed_strip (by omega) fixed).2.infix left.isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fit
  obtain ⟨N',q,Q,B,f,iy,word,hf,tf,front,zero⟩ := front_fixed one fixed
  haveI := front L.length
  rw [←word] at left
  exact h.cush_high_chart ix tg ct il hl lb hf iy tf zero fit left pre miss
    onA after last room

open FreeGroup (invRev)

/-- Right-hand version. The reflected output list may be chosen
independently. The row bound is stated in its own indexing, while the matched site is given in the original list. -/
theorem Records.cush_high_right [Burnside253.Paths.Hub.Stable T] {v' : ℕ → ℕ} {C' : Chain} {Y' : Config m}
    {l' : Cube T (withRoots T) one K v' Y'}
    (h : Records g A) (ix : Index (nextRoots T one) N p O) [back : Backward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (final : Reflected K v v' Y Y') (lb : 191 ≤ n)
    (fixed : invRev X ∈ Decided.fixedWords T) (right : L <:+ X) (suf : L <:+ O.w)
    (miss : ¬ ReachesRight Y.w L F)
    (onA : On K a) (after : F.length + 21*v' a ≤ (Y'.s a).stop)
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
  exact hf.cush_high iz tf contact il' hl' lb fixed (prefix_invRev_of_suffix right)
    (by rw [old];exact prefix_invRev_of_suffix suf) absent onA
    (by rwa [FreeGroup.invRev_length]) edge
    (by rw [base.start last.1,base.period _ last.1,FreeGroup.invRev_length];exact room)



end Burnside253.Paths.Track
end

-- Burnside253/CushMid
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

theorem Records.cush_inner_source_tight [Burnside253.Paths.Hub.Stable T] (h : Records g A)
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
    exact late.not_gt (h.cush_limit_tight ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' onA after per last room)
  have hi : V.length < O.w.length - (O.s u).stop + 42*p u := by
    apply lt_of_not_ge
    intro room
    exact early.not_gt (h.cush_limit_right_tight ix tg ct il il' hl' rev lb right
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

-- Burnside253/CushBand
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


structure CushBand (T : TowerFull m n 10 0 (k : ℕ∞)) (Y : Config m) (v : ℕ → ℕ) (K l r : ℕ)
    (C : Chain) (t u s : ℕ) : Prop where
  first : On K t ∧ l + 21*v t ≤ (Y.s t).stop
  last : On K u ∧ (Y.s u).start + 21*v u + r ≤ Y.w.length
  block : Incoming.Repeated C t u s
  back : ∀ {v' : ℕ → ℕ} {Y' : Config m} {C' : Chain} {one : 1 ≤ n}
      {l' : Cube T (withRoots T) one K v' Y'},
      Reflected K v v' Y Y' → Records l' C' →
      (∀ j, live C' j → (entry C' j).tie = l'.priority listCode j) →
      Incoming.Repeated C' (K+1-u) (K+1-t) s

theorem CushBand.on (ss : CushBand (T:=T) Y v K F.length G.length C t u r) (j) (lo : t ≤ j) (hi : j ≤ u) :
    On K j := ⟨ss.first.1.1.trans_le lo,hi.trans ss.last.1.2⟩

theorem CushBand.before (ss : CushBand (T:=T) Y v K F.length G.length C t u r)
    (base : Reflected K v v' Y Y') : G.length + 21*v' (K+1-u) ≤ (Y'.s (K+1-u)).stop := by
  unfold Square.Span.stop
  rw [base.start ss.last.1,base.period _ ss.last.1,base.width ss.last.1]
  unfold Square.Span.stop
  have := ss.last.2
  omega

theorem CushBand.cut {l₀ u₀ : ℕ} (ss : StrictShift Y v K P.length W.length l₀ u₀ r)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (eq : Y.w=P++ten W++Q)
    (lo : l₀ ≤ t) (ord : t ≤ u) (hi : u ≤ u₀)
    (front : F.length + 21*v t ≤ (Y.s t).stop) (rear : (Y.s u).start+21*v u+G.length ≤ Y.w.length) :
    CushBand (T:=T) Y v K F.length G.length C t u r := by
  have a := (ss.range t ⟨lo,by omega⟩).1
  have b := (ss.range u ⟨by omega,hi⟩).1
  have p := ss.block eq hl tl
  refine ⟨⟨a,front⟩,⟨b,rear⟩,⟨a.1,ss.pos,fun j l h => p.per _ (by omega) (by omega),
    fun j l h => p.eq _ (by omega) (by omega)⟩,?_⟩
  intro v' Y' C' one' l' base hl' tl'
  have p' := ss.mirror_block eq base hl' tl'
  exact ⟨b.reverse.1,ss.pos,fun j l h => p'.per _ (by omega) (by omega),
    fun j l h => p'.eq _ (by omega) (by omega)⟩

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

theorem central_cushion [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c)
    (late : t+3*r+1 ≤ c) (early : c+3*r+1 ≤ u) :
    U.length < (O.s i).start + 42*p i ∧
    (O.s i).stop < U.length+M.length+42*p i ∧
    Meets U M (O.s i) ∧ (O.s i).width < 115*p i := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := ss.block
  have back := ss.back base hl' tl'
  have lo := ss.first.1.1
  have hi := ss.last.1.2
  have short := last.2.1.2
  have before := ss.before base
  have reduce {B : Chain} {d e : ℕ} (b : Incoming.Repeated B d e r)
      (len : d+3*r+1 ≤ e) : Incoming.Repeated B d (d+3*r+1) r :=
    ⟨b.start,b.pos,fun _ l q => b.per _ l (q.trans len),fun _ l q => b.eq _ l (q.trans_le len)⟩
  exact h.cush_inner_source_tight ix tg ct il hl il' hl' base lb prep word left
    (fixed_rev146 (by omega) right) pre suf ml mr ss.first.1 ss.first.2
    ss.last.1.reverse before (reduce per (by omega)) (reduce back (by omega)) last late (by omega)


#print axioms central_cushion

end Records
end Burnside253.Paths.Track
end
