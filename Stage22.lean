module
public import CyclicBase
public import Stage03
public import Stage05
public import Stage07
public import Stage09
public import Stage14
public import Stage17
public import Stage18
public import Stage19
public import Stage20
public import Stage21

@[expose] public section

-- Burnside253/GlueHeads
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! One-sided tests for a common prefix of complete charts. Interior
starts at the head itself require the clock only at zero. Earlier
starts can enter the periodic interval at arbitrary clock values.
The very last site is used only for its period. -/
namespace Burnside253.Incoming
open Descending
open Paths (zero)
variable {A B : Chain} {n : ℤ} {i j t r u : ℕ}

structure PrefixMatch (A B : Chain) (u : ℕ) : Prop where
  lastA : live A u
  lastB : live B u
  per : ∀ j, 0 < j → j ≤ u → (entry A j).p = (entry B j).p
  eq : ∀ j, 0 < j → j < u → entry A j = entry B j

structure Repeated (A : Chain) (t u r : ℕ) : Prop where
  start : 0 < t
  pos : 0 < r
  per : ∀ j, t ≤ j → j+r ≤ u → (entry A (j+r)).p = (entry A j).p
  eq : ∀ j, t < j → j+r < u → entry A (j+r) = entry A j

private theorem pd (i : ℕ) (d : Bool) : next i d ≤ i+1 ∧ i ≤ next i d + 1 := by
  cases d <;> simp [next] <;> omega

theorem payment_same (eq : entry A i = entry B j)
    (nb : ∀ d, (entry A (next i d)).p = (entry B (next j d)).p) (d : Bool) :
    paySite A i d = paySite B j d := by
  have sites (v : Bool) : site A i v = site B j v := by
    simp only [site,eq,nb]
  have iff : eligible A i ↔ eligible B j := by
    simp only [eligible,proposed,sites,orientedTag,eq]
  by_cases ok : eligible A i
  · unfold paySite
    simp only [ite_eq_left ok,ite_eq_left (iff.mp ok),proposed,sites,orientedTag,eq,nb]
  rw [pay_plain ok,pay_plain (mt iff.mpr ok),sites]

theorem Repeated.cell (b : Repeated A t u r) (lo : t < i) (hi : i+r < u) :
    atSite A (i+r) true = atSite A i true := by
  have nb (v : Bool) : (entry A (next (i+r) v)).p = (entry A (next i v)).p := by
    have := pd i v
    rw [show next (i+r) v = next i v+r by cases v <;> simp [next] <;> omega]
    exact b.per _ (by omega) (by omega)
  unfold atSite
  rw [payment_same (b.eq i lo hi) nb,nb]

namespace PrefixMatch
variable (h : PrefixMatch A B u)
include h

theorem liveA (lo : 0 < i) (hi : i ≤ u) : live A i := ⟨lo,hi.trans h.lastA.2⟩
theorem liveB (lo : 0 < i) (hi : i ≤ u) : live B i := ⟨lo,hi.trans h.lastB.2⟩

theorem read (hi : i < u) : entry A i = entry B i := by
  by_cases lo : 0 < i
  · exact h.eq _ lo hi
  simp [entry,live,lo]

theorem period (hi : i ≤ u) : (entry A i).p = (entry B i).p := by
  rcases hi.eq_or_lt with e|e
  · exact h.per _ (e.symm ▸ h.lastA.1) hi
  · rw [h.read e]

theorem cell (hi : i < u) (d : Bool) : atSite A i d = atSite B i d := by
  have := pd i d
  have := pd i (!d)
  have nb (v : Bool) : (entry A (next i v)).p = (entry B (next i v)).p :=
    h.period (by have := pd i v;omega)
  unfold atSite
  rw [payment_same (h.read hi) nb,nb]

theorem left (hi : i < u) : walk A i false = walk B i false := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk_eq (h.liveA (by omega : 0 < i+1) hi.le),walk_eq (h.liveB (by omega) hi.le),
        h.cell hi,show next (i+1) false = i by simp [next],ih (by omega)]

theorem quiet (hi : i+1 < u) (d : Bool) : silent A i d ↔ silent B i d := by
  have le := pd i d
  have a := h.lastA.2
  have b := h.lastB.2
  have l : live A (next i d) ↔ live B (next i d) := by unfold live;omega
  unfold silent flat site
  rw [l,h.read (i:=i) (by omega),h.read (i:=next i d) (by omega)]


theorem head (lo : 0 < i) (hi : i+1 < u)
    (q : ∀ s, request n (walk A (i+1) true) 0 s = request n (walk B (i+1) true) 0 s) :
    EqualHead A B n i i := by
  have same := h.eq _ lo (by omega)
  have sets : ∀ d, allow A n zero i d = allow B n zero i d := by
    intro d
    funext s
    have test : request n (walk A (next i d) d) 0 s = request n (walk B (next i d) d) 0 s := by
      cases d
      · have := pd i false
        rw [h.left (i:=next i false) (by omega)]
      · exact q s
    have := pd i d
    simp only [allow_zero,h.quiet hi,same,h.read (i:=next i d) (by omega),test]
  exact ⟨h.liveA lo (by omega),h.liveB lo (by omega),sets,by rw [same],congrArg (fun c => c.t.F) (h.cell (i:=i) (by omega) true),by rw [same,sets,sets]⟩

theorem interior (v : Valid A n) (b : Repeated A t u r) (space : t+2*r < u) :
    EqualHead A B n t t := by
  have := b.pos
  apply h.head b.start (by omega)
  intro s
  apply v.request_two (d:=true) (e:=true) b.pos (fun j => t+j) (fun j => t+j)
    (fun _ _ => rfl) (fun _ _ => rfl)
  · intro j lo hi
    exact ⟨h.liveA (by omega) (by omega),h.liveB (by omega) (by omega),h.cell (by omega) _⟩
  · intro j lo hi
    rw [← Nat.add_assoc]
    exact b.cell (by omega) (by omega)


theorem shield (v : Valid A n) (b : Repeated A t u r) (space : t+3*r < u)
    (idx : ℕ) (s : Bool) :
    request n (walk A (t+1) true) idx s = request n (walk B (t+1) true) idx s := by
  let z := fun i => t+1+i
  let F := fun i => atSite A (z i) true
  have hr := b.pos
  have per : ∀ j, j < 2*r → F (j+r) = F j := by
    intro j hj
    simp only [F,z,← Nat.add_assoc]
    exact b.cell (by omega) (by omega)
  have linked : Linked F r := by
    intro j _
    change (entry A (next (z j) true)).p = (entry A (z (j+1))).p ∧
      (entry A (next (z (j+1)) false)).p = (entry A (z j)).p
    simp [z,next,← Nat.add_assoc]
  have good : ∀ j, j < 2*r → (F j).t.Good n := by
    intro j hj
    exact pay_good v.toGood (i:=t+1+j) (h.liveA (by omega) (by omega)) true
  obtain ⟨l,hl⟩ := segment_at (A:=A) (d:=true) z F 0 (3*r) (fun _ _ _ => rfl) (by
    intro j _ hj
    exact ⟨h.liveA (by unfold z;omega) (by unfold z;omega),rfl⟩)
  obtain ⟨m,hm⟩ := segment_at (A:=B) (d:=true) z F 0 (3*r) (fun _ _ _ => rfl) (by
    intro j _ hj
    exact ⟨h.liveB (by unfold z;omega) (by unfold z;omega),
      (h.cell (i:=z j) (by unfold z;omega) _).symm⟩)
  change request n (walk A (z 0) true) idx s = request n (walk B (z 0) true) idx s
  rw [hl,hm]
  exact independent hr per linked good l m idx s


theorem back (hi : i ≤ t) (space : t+1 < u)
    (q : ∀ j s, request n (walk A (t+1) true) j s = request n (walk B (t+1) true) j s)
    (idx : ℕ) (s : Bool) :
    request n (walk A (i+1) true) idx s = request n (walk B (i+1) true) idx s := by
  induction hi using Nat.decreasingInduction generalizing idx s with
  | self => exact q idx s
  | of_succ i hi ih =>
    rw [walk_eq (h.liveA (by omega : 0 < i+1) (by omega)),walk_eq (h.liveB (by omega) (by omega)),
      h.cell (by omega),request,request,show next (i+1) true = i+1+1 from rfl,ih]

theorem before (v : Valid A n) (b : Repeated A t u r) (space : t+3*r < u)
    (lo : 0 < i) (hi : i ≤ t) : EqualHead A B n i i := by
  have hr := b.pos
  exact h.head lo (by omega) (h.back hi (by omega) (h.shield v b space) 0)

end PrefixMatch
end Burnside253.Incoming
end

-- Burnside253/GlueFlat
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # A final common table independent of its right neighbour

An ordinary request arriving at this table always terminates there.
At the head itself the allowed sets on the right can differ, since
both select the same column of costs. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B : Chain} {n : ℤ} {i u : ℕ}

theorem request_flat {c : Cell} (flatC : flat c.t) (tail : List Cell)
    (n : ℤ) (j : ℕ) (s : Bool) :
    request n (c::tail) j s = c.calc.pass n (phase c j) s true := by
  rw [request,calc_flat flatC,ite_eq_left rfl]

theorem optimal_flat {t u : Site} {L R S : SetB} (hr : ∃ r, R r = true)
    (hs : ∃ r, S r = true) (table : ∀ l z r r', t.F l z r = u.F l z r') (s : Bool) :
    optimal t L R s ↔ optimal u L S s := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨b,hb⟩ := hs
  constructor
  · rintro ⟨l,a,hl,ha,best⟩
    refine ⟨l,b,hl,hb,?_⟩
    intro x hx y _ z
    rw [← table l s a b,← table x z r y]
    exact best x hx r hr z
  · rintro ⟨l,a,hl,ha,best⟩
    refine ⟨l,r,hl,hr,?_⟩
    intro x hx y _ z
    rw [table l s r a,table x z y b]
    exact best x hx b hb z

theorem paid_is_flat {C : Chain} {j : ℕ} (h : flat (site C j true)) :
    flat (paySite C j true) := by
  intro l s
  by_cases e : eligible C j
  · rw [pay_as e,pay_as e]
    exact (e true l s false true).2.2 (h _ _) (h _ _)
  rw [pay_plain e];exact h _ _

private theorem eligible_of_flat {C E : Chain} {v : ℕ}
    (same : entry C v = entry E v)
    (prev : (entry C (next v false)).p = (entry E (next v false)).p)
    (fl : flat (site C v true)) (e : eligible C v) : eligible E v := by
  intro d l s a b
  have h := e d l s a b
  cases d
  · simpa only [proposed,site,orientedTag,same,prev] using h
  · have fix (t : Bool) : (site C v true).F l t a = (site C v true).F l t b := by
      cases a <;> cases b <;> first | rfl | exact fl _ _ | exact (fl _ _).symm
    have eq := h.2.2 (fix s) (fix (!s))
    have pos := (e true l s a a).1
    simp only [proposed,site,orientedTag,same] at eq h pos ⊢
    exact ⟨h.1,fun _ => by omega,h.2.2⟩


namespace PrefixMatch
variable (h : PrefixMatch A B u)
include h

theorem paid_flat (same : entry A u = entry B u) (flatA : flat (site A u true)) :
    (paySite A u true).F = (paySite B u true).F := by
  have prev := h.period (i:=next u false) (by simp [next])
  have flatB : flat (site B u true) := by
    simpa only [flat,site,same] using flatA
  by_cases e : eligible A u
  · have f := eligible_of_flat same prev flatA e
    funext l s b
    rw [pay_as e,pay_as f]
    simp only [proposed,site,orientedTag,same]
  have no := mt (eligible_of_flat same.symm prev.symm flatB) e
  rw [pay_plain e,pay_plain no]
  simp only [site,same]

theorem last_request (F : (entry A u).F = (entry B u).F)
    (paid : (paySite A u true).F = (paySite B u true).F) (flatA : flat (site A u true))
    (n : ℤ) (j : ℕ) (s : Bool) :
    request n (walk A u true) j s = request n (walk B u true) j s := by
  have flatB : flat (site B u true) := by
    change ∀ l z, (entry B u).F l z false = (entry B u).F l z true
    rw [← F]
    exact flatA
  rw [walk_eq h.lastA,walk_eq h.lastB,request_flat (c:=atSite A u true) (paid_is_flat flatA),
    request_flat (c:=atSite B u true) (paid_is_flat flatB)]
  have prev : next u (!true) ≤ u := by simp [next]
  have eq : phase (atSite A u true) j = phase (atSite B u true) j := by
    simp only [phase,atSite,paySite,h.period (i:=u) le_rfl,h.period prev]; rfl
  rw [eq]
  apply calc_same (h.period le_rfl) (h.period prev)
  intro l z
  change (paySite A u true).F l z true = (paySite B u true).F l z true
  rw [paid]

/-- A shared column gives the same averaged query test at every counter. -/
theorem shared_test (col : ∀ l s, (paySite A u true).F l s false = (paySite B u true).F l s false)
    (n : ℤ) (j : ℕ) (s : Bool) :
    (atSite A u true).calc.pass n (phase (atSite A u true) j) s false =
    (atSite B u true).calc.pass n (phase (atSite B u true) j) s false := by
  have prev : next u (!true) ≤ u := by simp [next]
  have eq : phase (atSite A u true) j = phase (atSite B u true) j := by
    simp only [phase,atSite,paySite,h.period (i:=u) le_rfl,h.period prev]; rfl
  rw [eq]
  exact calc_same (h.period le_rfl) (h.period prev) col

/-- Every request from the common prefix, including at an arbitrary clock. -/
theorem flat_request (F : (entry A u).F = (entry B u).F)
    (paid : (paySite A u true).F = (paySite B u true).F) (flatA : flat (site A u true))
    (lo : 0 < i) (hi : i ≤ u) (n : ℤ) (j : ℕ) (s : Bool) :
    request n (walk A i true) j s = request n (walk B i true) j s := by
  induction hi using Nat.decreasingInduction generalizing j s with
  | self => exact h.last_request F paid flatA n j s
  | of_succ i hi ih =>
    rw [walk_eq (h.liveA lo (by omega)),walk_eq (h.liveB lo (by omega)),
      h.cell (by omega),request,request,show next i true = i+1 from rfl,ih (by omega)]

private theorem table (F : (entry A u).F = (entry B u).F) (hi : i ≤ u) :
    (entry A i).F = (entry B i).F := by
  rcases hi.eq_or_lt with rfl|lt
  · exact F
  · rw [h.read lt]

theorem quiet_through (F : (entry A u).F = (entry B u).F) (hi : i ≤ u) {d : Bool}
    (hn : next i d ≤ u) : silent A i d ↔ silent B i d := by
  have a := h.lastA.2
  have b := h.lastB.2
  have same : live A (next i d) ↔ live B (next i d) := by unfold live;omega
  unfold silent flat site
  rw [same,h.table F hi,h.table F hn]

theorem allow_left (F : (entry A u).F = (entry B u).F) (lo : 0 < i) (hi : i ≤ u) (n : ℤ) :
    allow A n zero i false = allow B n zero i false := by
  have prev : next i false < u := by simp [next];omega
  funext b
  simp only [allow_zero,h.quiet_through F hi prev.le,h.period hi,h.period prev.le,h.left prev]

theorem flat_head (F : (entry A u).F = (entry B u).F)
    (paid : (paySite A u true).F = (paySite B u true).F) (flatA : flat (site A u true))
    (lo : 0 < i) (hi : i < u) : EqualHead A B n i i := by
  have sets (d : Bool) : allow A n zero i d = allow B n zero i d := by
    cases d
    · exact h.allow_left F lo hi.le _
    · have nxt : next i true ≤ u := hi
      funext b
      simp only [allow_zero,h.quiet_through F hi.le nxt,h.period hi.le,h.period nxt,
        h.flat_request F paid flatA (show 0 < next i true from Nat.succ_pos _) nxt]
  exact ⟨h.liveA lo hi.le,h.liveB lo hi.le,sets,h.table F hi.le,congrArg (fun c => c.t.F) (h.cell hi true),by rw [h.read hi,sets,sets]⟩

theorem flat_last (v : Valid A n) (w : Valid B n) (F : (entry A u).F = (entry B u).F)
    (paid : (paySite A u true).F = (paySite B u true).F) (flatA : flat (site A u true))
    (tie : ∀ L R R' : SetB, (∃ l, L l = true) → (∃ r, R r = true) → (∃ r, R' r = true) →
      (entry A u).tie L R = (entry B u).tie L R') :
    step A n zero u = step B n zero u := by
  have left := h.allow_left F h.lastA.1 le_rfl n
  have eq := tie _ _ _ (v.nonempty zero u false) (v.nonempty zero u true)
    (w.nonempty zero u true)
  have tab (l z r r' : Bool) : (site A u true).F l z r = (site B u true).F l z r' := by
    change (entry A u).F l z r = (entry B u).F l z r'
    rw [← F]
    cases r <;> cases r'
    · rfl
    · exact flatA _ _
    · exact (flatA _ _).symm
    · rfl
  have best := optimal_flat (L:=allow A n zero u false) (v.nonempty zero u true)
    (w.nonempty zero u true) tab
  have tab' (l z r r' : Bool) : (paySite A u true).F l z r = (paySite B u true).F l z r' := by
    rw [←paid]
    cases r <;> cases r' <;> first | rfl | exact paid_is_flat flatA _ _ | exact (paid_is_flat flatA _ _).symm
  have best' := optimal_flat (L:=allow A n zero u false) (v.nonempty zero u true)
    (w.nonempty zero u true) tab'
  simp only [step,basis,h.lastA,h.lastB,↓reduceIte,← left,eq,pick,best,best']

theorem flat_step (v : Valid A n) (w : Valid B n) (F : (entry A u).F = (entry B u).F)
    (paid : (paySite A u true).F = (paySite B u true).F) (flatA : flat (site A u true))
    (tie : ∀ L R R' : SetB, (∃ l, L l = true) → (∃ r, R r = true) → (∃ r, R' r = true) →
      (entry A u).tie L R = (entry B u).tie L R') (lo : 0 < i) (hi : i ≤ u) :
    step A n zero i = step B n zero i := by
  rcases hi.eq_or_lt with rfl|lt
  · exact h.flat_last v w F paid flatA tie
  · exact (h.flat_head F paid flatA lo lt).same

end PrefixMatch
end Burnside253.Incoming
end

-- Burnside253/GlueCommon
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! From the geometry of maximal readings to head comparison. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Incoming (PrefixMatch Repeated EqualHead)
variable {m n k N M t j i u r s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m} {A B : Chain}
    {g : Cube T D hn N p X} {f : Cube T D' hn M q Y} {code : Wd m → ℕ}
namespace Records

theorem prefix_match (h : Records g A) (hf : Records f B) (ix : Index F N p X)
    (iy : Index F M q Y) [Forward ix P.length] [Forward iy P.length] (ex : X.w = P++U) (ey : Y.w = P++W)
    (endOn : On N u) (last : (X.s u).stop < P.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority code j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority code j) : PrefixMatch A B u := by
  have mks (j : ℕ) (lo : 0 < j) (hi : j ≤ u) :=
    ix.prefix_sites iy ex ey endOn last j ⟨lo,hi.trans endOn.2⟩ hi
  refine ⟨h.isOn.mpr endOn,hf.isOn.mpr (mks u endOn.1 le_rfl).1,?_,?_⟩
  · intro j lo hi
    obtain ⟨oy,_,per⟩ := mks j lo hi
    rw [h.period _ (h.isOn.mpr ⟨lo,hi.trans endOn.2⟩),hf.period _ (hf.isOn.mpr oy),per]
  · intro j lo hi
    have nxt : On N (j+1) := ⟨by omega,Nat.le_trans hi endOn.2⟩
    have b := (ix.le_stop nxt endOn hi).trans last.le
    apply h.prefix_entry hf ⟨lo,hi.le.trans endOn.2⟩ nxt (mks (j+1) nxt.1 hi).1 _ _ tg tf
    · rw [ex,ey,List.take_append_of_le_length b,List.take_append_of_le_length b]
    · exact fun a l z => (mks a l (z.trans hi)).2

end Records
end Burnside253.Paths.Track
end

-- Burnside253/ShiftLast
section
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Incoming (PrefixMatch Repeated EqualHead)
variable {m n k N M t j i u r s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m} {A B : Chain}
    {g : Cube T D hn N p X} {f : Cube T D' hn M q Y} {code : Wd m → ℕ}
namespace Index

theorem final_before (X : Config m) (hi : On N i) (st : (X.s i).start ≤ u) :
    ∃ t, i ≤ t ∧ On N t ∧ (X.s t).start ≤ u ∧
      (On N (t+1) → u < (X.s (t+1)).start) := by
  have h := hi.2
  induction h using Nat.decreasingInduction with
  | self =>
    exact ⟨_,le_rfl,hi,st,fun ha => by have := ha.2;omega⟩
  | of_succ j lt ih =>
    by_cases le : (X.s (j+1)).start ≤ u
    · obtain ⟨t,l,r⟩ := ih ⟨by omega,lt⟩ le
      exact ⟨t,by omega,r⟩
    exact ⟨_,le_rfl,hi,st,fun _ => Nat.lt_of_not_ge le⟩

end Index

theorem hidden_two_tens {Z : Wd m} {I : Square.Span}
    (bar : Square.Bar (nextRoots T hn) Z d I) (lg : 45*d ≤ I.width) :
    ∃ H c e R : Wd m, Selection.Root T k c ∧ Selection.Root T k e ∧
      Z = H++ten c++[]++ten e++R ∧ H.length = I.start+11*d ∧
      (H++ten c++[]++ten e).length = I.start+31*d := by
  obtain ⟨H,c,U,hc,lc,lh,s⟩ := Bridge.block (d:=11*d) (e:=0) bar (by omega)
  obtain ⟨K,e,R,he,le,lk,z⟩ := Bridge.block (d:=21*d) (e:=0) bar (by omega)
  have m : H++ten c <+: Z := ⟨U,s.symm⟩
  have n : K <+: Z := ⟨ten e++R,by rw [← List.append_assoc];exact z.symm⟩
  have eq : H++ten c = K := by
    rw [List.prefix_iff_eq_take.mp m,List.prefix_iff_eq_take.mp n]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,lc]
    omega
  rw [← eq] at z
  refine ⟨H,c,e,R,hc,he,by rw [List.append_nil];exact z,lh,?_⟩
  rw [List.append_nil,eq,List.length_append,ten,length_flatten_replicate,le]
  omega



end Burnside253.Paths.Track
end

-- Burnside253/PaidFront49
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! Comparing the full list of a changed prefix with its extension. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (Chain entry site orientedTag)
open Incoming (paySite pay_as proposed)
open Cube (patch)
variable {m n k N M u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

theorem Records.paid_column_of_tags (h : Records g A) (hf : Records f B)
    (pref : Incoming.PrefixMatch A B u)
    (cols : ∀ l s, g.w (patch u l s false) u = f.w (patch u l s false) u)
    (tags : ∀ l s, g.mark (patch u l s false) u 85 ↔ f.mark (patch u l s false) u 85)
    (l s : Bool) :
    (paySite A u true).F l s false = (paySite B u true).F l s false := by
  have tag (b : Bool) : (entry A u).tag l b false = (entry B u).tag l b false :=
    Bool.eq_iff_iff.mpr ((h.tags _ pref.lastA _ _ _).trans
      ((tags _ _).trans (hf.tags _ pref.lastB _ _ _).symm))
  rw [pay_as (h.eligible h.force_valid pref.lastA),pay_as (hf.eligible hf.force_valid pref.lastB)]
  simp only [proposed,site,orientedTag,↓reduceIte,tag,h.reading _ pref.lastA,
    hf.reading _ pref.lastB,h.boost _ pref.lastA,hf.boost _ pref.lastB,cols,pref.period (i:=u) le_rfl]

end Burnside253.Paths.Track
end

-- Burnside253/FastLoss
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O} {L Z R : Wd m} {I : Span}

theorem Records.full_loss (h : Records g A) (fixed : Incoming.ZeroTest A n)
    (hi : On N i)
    :
    (O.s i).width ≤ ((g.v (Function.update zero i true)).s i).width + 24*p i := by
  have v := h.force_valid
  have li := h.isOn.mpr hi
  have pos : 0 < (entry A i).p := (v.table _ li true).pos
  obtain ⟨a,b,best⟩ := v.best li
  have act (d) : Incoming.Usable A n i d false := by
    have use := v.actual i d
    rwa [Incoming.zero_iff.mpr fixed] at use
  have lo := (v.pay_rectangle li (act false) (act true) best).2.1 true
  have row := (v.pay_rectangle li (act false) (act true) best).1
  rw [Incoming.zero_iff.mpr fixed] at row
  have l : i-1 ≠ i := by have := hi.1;omega
  have htrue := h.length_at li (Function.update zero i true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self, Function.update_of_ne l, Function.update_of_ne
    (show i+1 ≠ i by omega)] at htrue
  change (entry A i).F false true false = _ at htrue
  have width : (entry A i).F false false false = ((O.s i).width:ℤ) := by
    rw [← g.start];exact h.length_at li zero
  rw [Incoming.zero_iff.mpr fixed] at lo
  have no := Incoming.pay_band A i true false false false
  have yes := Incoming.pay_band A i true false true false
  have per : (Incoming.paySite A i true).p = p i := h.period _ li
  simp only [per,zero] at lo row
  simp only [site,↓reduceIte,Bool.not_false,Bool.not_true,h.period _ li] at no yes
  omega

end Burnside253.Paths.Track
end

-- Burnside253/FastWidth
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track
open Burnside253.Step (withRoots)
open Descending (Chain entry live site)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X : Wd m}

theorem TailChart.fixed_strip38 [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 162 ≤ n) (mem : X ∈ Decided.fixedWords T) :
    Strip T (withRoots T) 28 X := by
  obtain ⟨C,c⟩ := ChartOf.of_fixed mem
  have test := c.membership.mp mem
  obtain @⟨N,p,O,hn,_,g,ix,h,_⟩ := c
  rw [← g.start]
  apply h.state_fit ix (by omega)
  intro i hi
  have on := h.isOn.mp hi
  have f := h.full_loss test on
  have v := (g.next on (x:=zero) rfl).side.cost8 mix (by omega) g.rules.selected
  rw [g.start] at v
  have t : 2*(O.s i).width ≤ (n+28)*p i := by rw [Nat.add_mul];omega
  unfold Sweep.bound
  rw [h.length_at hi,g.start]
  change 2 * ((O.s i).width : ℤ) ≤ (↑n + 28) * ((entry C i).p : ℤ)
  rw [h.period i hi]
  exact_mod_cast t

theorem TailChart.fixed_strip35 [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 162 ≤ n) (odd : n%2=1) (mem : X ∈ Decided.fixedWords T) :
    Strip T (withRoots T) 27 X := by
  obtain ⟨C,c⟩ := ChartOf.of_fixed mem
  have test := c.membership.mp mem
  obtain @⟨N,p,O,hn,_,g,ix,h,_⟩ := c
  rw [← g.start]
  apply h.state_fit ix (by omega)
  intro i hi
  have on := h.isOn.mp hi
  let j := (n+25)/2
  have v := (g.next on (x:=zero) rfl).side.cost8 mix (by omega) g.rules.selected
  rw [g.start] at v
  have half := h.fixed_half (Incoming.zero_iff.mpr test) on (j:=j) (by unfold j;omega) (by unfold j;omega) (by omega)
  have eq := Nat.mul_le_mul_right (p i) (show (j+1)+(j+1) ≤ n+27 by unfold j;omega)
  rw [Nat.add_mul,Nat.add_mul n] at eq
  have t : 2*(O.s i).width ≤ (n+27)*p i := by rw [Nat.add_mul];omega
  unfold Sweep.bound
  rw [h.length_at hi,g.start]
  change 2 * ((O.s i).width : ℤ) ≤ (↑n + 27) * ((entry C i).p : ℤ)
  rw [h.period i hi]
  exact_mod_cast t
end Burnside253.Paths.Hub
end

-- Burnside253/ShiftHidden
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Square (Span Bar)
variable {m n k N M i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m} {A B : Chain} {I : Span}
    {g : Cube T D hn N p X} {f : Cube T D' hn M q Y} {code : Wd m → ℕ}

theorem rich_copy (ex : X.w = P++U) (ey : Y.w = P++W)
    (rich45 : Square.Rich F X.w d I) (lt : I.stop < P.length) :
    Square.Rich F Y.w d I := by
  have same : SamePrefix X.w Y.w P.length := by
    intro t ht
    rw [ex,ey,List.getElem?_append_left ht,List.getElem?_append_left ht]
  obtain ⟨x,c,eq,run,hit⟩ := rich45
  exact ⟨x,c,eq,run.copy same lt (by rw [ey,List.length_append];omega),hit⟩

theorem Records.hidden_prefix (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    [Forward ix P.length] [Forward iy P.length]
    (ex : X.w = P++U) (ey : Y.w = P++W)
    (head : On N i) (rich45 : Square.Rich (nextRoots T hn) X.w d I)
    (left : (X.s i).start < I.start) (right : I.stop < P.length)
    (absent : ∀ j, On N j → (X.s j).start ≠ I.start)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority code j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority code j) :
    Incoming.step A n zero i = Incoming.step B n zero i := by
  obtain ⟨t,it,ot,front,back⟩ := Index.final_before X (u:=I.start-1) head (by omega)
  have bar := LetterBlock.bar rich45
  have before : (X.s t).start < I.start := by omega
  have last := ((ix.bar ot).order bar before).trans right
  obtain ⟨ot',st,_⟩ := ix.prefix_site iy ex ey ot last
  have pref := h.prefix_match hf ix iy ex ey ot last tg tf
  have mks (j : ℕ) (l : 0 < j) (u : j ≤ t) :=
    (ix.prefix_sites iy ex ey ot last j ⟨l,u.trans ot.2⟩ u).2
  have after (on : On N (t+1)) : I.start < (X.s (t+1)).start := by
    have := back on
    have := absent _ on
    omega
  have hit := rich_copy ex ey rich45 right
  have bar' := LetterBlock.bar hit
  have next (on : On M (t+1)) : I.start < (Y.s (t+1)).start := by
    by_contra! bad
    have short : (Y.s (t+1)).stop < P.length := by
      rcases bad.eq_or_lt with eq|lt
      · rw [((iy.bar on).inject bar' eq).1]
        exact right
      exact ((iy.bar on).order bar' lt).trans right
    obtain ⟨on',eq,_⟩ := iy.prefix_site ix ey ex on short
    exact bad.not_gt (by rw [eq];exact after on')
  have size := rich45.width
  obtain ⟨H,c,e,R,hc,he,s,lh,le⟩ := hidden_two_tens bar size
  have pre : H++ten c++[]++ten e <+: P := List.prefix_of_prefix_length_le
    (show H++ten c++[]++ten e <+: X.w from ⟨R,s.symm⟩) ⟨U,ex.symm⟩
    (by unfold Span.stop at right;omega)
  obtain ⟨R',s'⟩ := pre.trans (show P <+: Y.w from ⟨W,ey.symm⟩)
  have a := ((ix.bar ot).contact bar before).2
  have b (on : On N (t+1)) := (bar.contact (ix.bar on) (after on)).1
  have c' (on : On M (t+1)) := (bar'.contact (iy.bar on) (next on)).1
  obtain ⟨same,flat,tie⟩ := h.barrier_entry hf ot ot' s s'.symm hc he
    (by unfold Span.contact at a;omega)
    (fun on => by have aux := b on;unfold Span.contact Span.stop at aux;omega)
    (fun on => by have aux := c' on;unfold Span.contact Span.stop at aux;omega) mks tg tf
  exact pref.flat_step h.force_valid hf.force_valid (by rw [same]) (pref.paid_flat same flat)
    flat (fun l r v _ _ _ => tie l r v) head.1 it

#print axioms Records.hidden_prefix
end Burnside253.Paths.Track
end

-- Burnside253/TailChart
section
-- SPDX-License-Identifier: GPL-3.0-only






/-! Old normalization of a prefix of a fixed word gives another
complete chart. Only the last mark can meet the replacement. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry Windows
open Burnside253.Step (withRoots)
open Track
open Descending (Chain live entry)
variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {P Q L U V X : Wd m} {hn : 1 ≤ n} {O O' : Config m} {p q : ℕ → ℕ}

structure TailChart (T : TowerFull m n 10 0 (k : ℕ∞)) (P L U V : Wd m) : Prop where
  source : P = L++U
  target : T.can k P = L++V
  triangle : CanTriAt n 10 T.Rel k k U [] V
  short_left : Fits (roots (withRoots T) n) 20 U
  short_right : Fits (roots (withRoots T) n) 20 V
  strip : Strip T (withRoots T) 64 (T.can k P)

namespace TailChart

theorem fixed_strip (lb : 146 ≤ n) (mem : X ∈ Decided.fixedWords T) :
    Strip T (withRoots T) 44 X := by
  have out {Z W} (c : Computed T Z W) : Strip T (withRoots T) 44 W := by
    obtain ⟨_,ix,h,_⟩ := c
    exact h.solve_strip ix lb
  exact out (show Computed T X X from mem)

theorem of_strip (lb : 146 ≤ n) (hx : Strip T (withRoots T) 44 X)
    (sub : P <+: X) : ∃ L U V, TailChart T P L U V := by
  let D := withRoots T
  obtain ⟨L,U,V,t,e,z⟩ := T.ih12 k le_rfl _ _ hx.1 sub
  have h3 := selected_ih3 T D (by omega) rfl
  have rel : ∀ j, j ≤ k → (setData T D).Rel j = T.Rel j :=
    fun _ hj => setData_rel_of_le T D hj
  have tri := (canTriAt_congr rel rel U [] V).mpr t
  obtain ⟨a,_,b⟩ := (setData T D).toTower.sideFree_zero k h3 _ _ _ tri
  have bound (Z : Wd m) (hz : (setData T D).toTower.Free k Z) :
      Fits (roots D n) 20 Z := by
    rw [← rt_eq T D]
    intro a ha u hin fr
    have := Sec72.Free.bnd (rt_rot _ h3) ha ((tfree_iff _ _ _).mp hz) u hin fr
    omega
  refine ⟨L,U,V,e,z,t,bound _ a,bound _ b,T.toTower.can_mem k le_rfl _,?_⟩
  rw [z]
  have left : L <+: X := (show L <+: P from ⟨U,e.symm⟩).trans sub
  exact ((hx.2.infix left.isInfix).append (bound _ b)).mono (by omega)

theorem exists_cut (lb : 146 ≤ n) (mem : X ∈ Decided.fixedWords T)
    (sub : P <+: X) : ∃ L U V, TailChart T P L U V :=
  of_strip lb (fixed_strip lb mem) sub

theorem band (t : TailChart T P L U V) (lb : 210 ≤ n) :
    Strip T (withRoots T) (n-144) (T.can k P) := widen t.strip (by omega)

theorem chart (t : TailChart T P L U V) (lb : 210 ≤ n) :
    ∃ A, ChartOf T (T.can k P) A := ChartOf.of_band (by omega) (t.band lb)

theorem source_prefix (t : TailChart T P L U V) : L <+: P := ⟨U,t.source.symm⟩

theorem old_free (t : TailChart T P L U V) : PrefixCut T P (T.can k P) :=
  ⟨L,V,t.target,t.source_prefix,free_next T _ t.triangle.2.2.1⟩

theorem short (t : TailChart T P L U V) (hn : 1 ≤ n) :
    Fits (nextRoots T hn).set 20 V := by
  rw [nextRoots_eq T (withRoots T) hn rfl]
  exact t.short_right

end TailChart


namespace TailChart
variable (t : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
   (iy : Index (nextRoots T hn) M q O')
include t ix

theorem reach (ex : O.w = T.can k P) (hi : On N i) :
    (O.s i).start+35*p i ≤ L.length ∧ (O.s i).stop ≤ L.length+10*p i := by
  obtain ⟨u,hu,si,pi⟩ := ix.label hi
  have gu := Marks.mem_iff.mp hu
  have en : (O.s i).stop = u.stop := by
    rw [si];exact Nat.add_sub_of_le gu.run.order
  rw [en,si,pi]
  change u.start+35*u.line.p ≤ L.length ∧ _
  have lo := gu.long
  have pos := u.line.pos
  have ru := gu.run
  rw [ex,t.target] at ru
  have := tail_bound (t.short hn) _ _ _ gu.current ru
  omega

theorem earlier {j : ℕ} (ex : O.w = T.can k P) (hi : On N i) (hj : On N j)
    (lt : i < j) : (O.s i).stop + 25*p j < L.length := by
  have top := (t.reach ix ex hj).2
  obtain ⟨u,hu,si,_⟩ := ix.label hi
  obtain ⟨v,hv,sj,pj⟩ := ix.label hj
  have gu := Marks.mem_iff.mp hu
  have gv := Marks.mem_iff.mp hv
  have st : u.start < v.start := by
    have h := (ix.strict hi hj lt).1
    rw [si,sj] at h;exact h
  have en : (O.s i).stop = u.stop := by
    rw [si];exact Nat.add_sub_of_le gu.run.order
  have en' : (O.s j).stop = v.stop := by
    rw [sj];exact Nat.add_sub_of_le gv.run.order
  have := (gu.spacing gv st).2
  omega

theorem before_last (ex : O.w = T.can k P) (hi : On N i) (lt : i < N) :
    (O.s i).stop < L.length := by
  have := t.earlier ix ex hi (j:=N) ⟨by omega,le_rfl⟩ lt
  omega

include iy

theorem shared [Forward ix L.length] [Forward iy L.length] (ex : O.w = T.can k P) (ey : O'.w = P++Q) (hi : On N i)
    (before : (O.s i).stop < L.length) :
    On M i ∧ O.s i = O'.s i ∧ p i = q i :=
  ix.prefix_site iy (ex.trans t.target) (ey.trans (t.source ▸ List.append_assoc L U Q)) hi before

theorem all_but_last [Forward ix L.length] [Forward iy L.length] (ex : O.w = T.can k P) (ey : O'.w = P++Q)
    (hi : On N i) (lt : i < N) :
    On M i ∧ O.s i = O'.s i ∧ p i = q i :=
  t.shared ix iy ex ey hi (t.before_last ix ex hi lt)

theorem tables [Forward ix L.length] [Forward iy L.length] {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}
    {A B : Chain} (h : Records g A) (hf : Records f B)
    (ex : O.w = T.can k P) (ey : O'.w = P++Q) (hi : On N i)
    (before : (O.s i).stop < L.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j) :
    Incoming.PrefixMatch A B i := by
  have src : O'.w = L++(U++Q) := by rw [ey,t.source,List.append_assoc]
  exact h.prefix_match hf ix iy (ex.trans t.target) src hi before tg tf

end TailChart

theorem prefix_band (lb : 210 ≤ n) (mem : X ∈ Decided.fixedWords T) (sub : P <+: X) :
    Strip T (withRoots T) (n-144) (T.can k P) := by
  obtain ⟨_,_,_,t⟩ := TailChart.exists_cut (by omega) mem sub
  exact t.band lb

theorem ChartOf.prefix_exists (lb : 210 ≤ n) (mem : X ∈ Decided.fixedWords T)
    (sub : P <+: X) : ∃ A, ChartOf T (T.can k P) A :=
  of_band (by omega) (prefix_band lb mem sub)

end Burnside253.Paths.Hub
end

-- Burnside253/NextLeftChart
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Comparison of two arbitrary extensions of a common prefix.
The endpoint u may lie inside the list. No control on either suffix
is required. The unindexed case exposes the two ten-period blocks
that make the right column on the fixed side independent. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain entry live site flat)
open Burnside253.Step (withRoots)
variable {m n k N M u j i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' : Config m} {p q : ℕ → ℕ}

namespace Index
private theorem index_bar {F : Roots (Fin m × Bool)} {i : ℕ}
    (ix : Index F N p O) (hi : On N i) :
    Bar F O.w (p i) (O.s i) := by
  obtain ⟨u,h,s,d⟩ := ix.label hi
  rw [s,d]
  exact Square.marked_bar h


variable (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
include ix

theorem viewer_earlier (hu : On N u) (hj : On N j) (lt : j < u) :
    (O.s j).stop < (O.s u).start + 11*p u := by
  have gap := ((index_bar ix hj).contact (index_bar ix hu) (ix.strict hj hu lt).1).2
  unfold Span.contact at gap
  omega

include ex ey
/-- Copy the visible part of the last mark with its left blocker,
then extend on exactly the same line in the second word. -/
theorem viewer_bar (hi : On N u)
    (left : (O.s u).start+42*p u ≤ L.length) :
    ∃ I, Bar (nextRoots T hn) O'.w (p u) I ∧ I.start = (O.s u).start ∧
      min L.length (O.s u).stop ≤ I.stop := by
  have width := ix.width_lower hi
  have same : SamePrefix O.w O'.w L.length := by
    intro i h
    rw [ex,ey,
      List.getElem?_append_left h,List.getElem?_append_left h]
  have len : L.length ≤ O'.w.length := by
    rw [ey,List.length_append]
    omega
  obtain ⟨_,x,hx,per,run⟩ := index_bar ix hi
  have vis := (run.restrict (a:=(O.s u).start) (b:=min L.length (O.s u).stop)
    le_rfl (by unfold Span.stop;omega) (min_le_right ..)).copy same (min_le_left ..) len
  obtain ⟨e,le,rr⟩ := extend_right vis (by
    intro i hi
    rw [←same i (by omega)]
    exact run.left i hi)
  have stop : (⟨(O.s u).start,e-(O.s u).start⟩ : Span).stop = e :=
    Nat.add_sub_of_le rr.order
  refine ⟨⟨(O.s u).start,e-(O.s u).start⟩,Bar.of_long ?_ hx per ?_,rfl,by rw [stop];exact le⟩
  · change 11*p u ≤ e-(O.s u).start
    unfold Span.stop at le
    omega
  rw [stop]
  exact rr

include iy

/-- A missing last mark still leaves a maximal bar in the full word.
It reaches the boundary of the common prefix, and less than 11 periods
of it can meet the following mark. -/
theorem viewer_view [Forward ix L.length] [Forward iy L.length] (hi : On N u)
    (left : (O.s u).start+42*p u ≤ L.length) :
    (On M u ∧ (O.s u).start = (O'.s u).start ∧ p u = q u) ∨
    ∃ I, Bar (nextRoots T hn) O'.w (p u) I ∧ I.start = (O.s u).start ∧
      L.length ≤ I.stop ∧ I.width < 52*p u ∧
      ∀ _ : On M u, I.stop < (O'.s u).start+11*p u := by
  by_cases ok : On M u ∧ (O.s u).start = (O'.s u).start ∧ p u = q u
  · exact .inl ok
  obtain ⟨I,bar,start,room⟩ := ix.viewer_bar ex ey hi left
  have sep (hm : On M u) : I.stop < (O'.s u).start+11*p u := by
    have other := index_bar iy hm
    rcases lt_trichotomy I.start (O'.s u).start with lt|eq|gt
    · have h := (bar.contact other lt).1
      unfold Span.contact at h
      omega
    · exact (ok ⟨hm,start.symm.trans eq,(bar.inject other eq).2⟩).elim
    have h := (other.contact bar gt).2
    unfold Span.contact at h
    have shared := (iy.prefix_site ix ey ex hm (by omega)).2.1
    rw [shared, start] at gt
    exact (lt_irrefl _ gt).elim
  have short : I.width < 52*p u := by
    by_contra! long
    obtain ⟨label,hit,pu,su⟩ := bar.hit long
    obtain ⟨j,hj,sj,_⟩ := iy.locate hit (.inl (by
      rw [Anchors.Full,pu]
      change I = Square.span label at su
      rw [←su]
      exact Marked.of_long bar (by omega)))
    have st : I.start = (O'.s j).start := by rw [su];exact sj.symm
    have ge : u ≤ j := by
      by_contra! lt
      have h : On N j := ⟨hj.1,lt.le.trans hi.2⟩
      have early := ix.viewer_earlier hi h lt
      have copy := (ix.prefix_site iy ex ey h (by omega)).2.1
      have strict := (ix.strict h hi lt).1
      rw [copy] at strict
      omega
    have hm : On M u := ⟨hi.1,ge.trans hj.2⟩
    have h := sep hm
    have := (iy.le_start hm hj).mp ge
    unfold Span.stop at h
    omega
  refine .inr ⟨I,bar,start,?_,short,sep⟩
  by_contra! early
  have prev : (O.s u).stop < L.length := by omega
  obtain ⟨on,eq,per⟩ := ix.prefix_site iy ex ey hi prev
  exact ok ⟨on,by rw [eq],per⟩

theorem viewer_cases [Forward ix L.length] [Forward iy L.length] (hi : On N u)
    (left : (O.s u).start+42*p u ≤ L.length) :
    (On M u ∧ (O.s u).start = (O'.s u).start ∧ p u = q u) ∨
    (L.length < (O.s u).start+52*p u ∧
      ∀ _ : On M u, (O.s u).start+31*p u < (O'.s u).start) := by
  rcases ix.viewer_view iy ex ey hi left with ok|⟨I,_,st,vis,short,sep⟩
  · exact .inl ok
  unfold Span.stop at vis
  refine .inr ⟨by omega,fun hm => ?_⟩
  have gap := sep hm
  unfold Span.stop at gap
  omega


end Index

variable {A B : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}

namespace Records
variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
include h hf ix iy ex ey tg tf

theorem viewer_full [Forward ix L.length] [Forward iy L.length] (hu : On N u) (room : (O.s u).start+11*p u ≤ L.length)
    (present : On M u) (same : (O.s u).start = (O'.s u).start) (per : p u = q u) :
    Incoming.PrefixMatch A B u := by
  have shared (a : ℕ) (l : 0 < a) (v : a ≤ u) :
      On M a ∧ (O.s a).start = (O'.s a).start ∧ p a = q a ∧
      (O.s a).start+p a ≤ L.length := by
    rcases v.eq_or_lt with rfl|lt
    · exact ⟨present,same,per,by omega⟩
    have on : On N a := ⟨l,lt.le.trans hu.2⟩
    have early := ix.viewer_earlier hu on lt
    obtain ⟨on',e,w⟩ := ix.prefix_site iy ex ey on (by omega)
    have := ix.width_lower on
    unfold Span.stop at early
    exact ⟨on',congrArg Span.start e,w,by omega⟩
  refine ⟨h.isOn.mpr hu,hf.isOn.mpr present,?_,?_⟩
  · intro a l v
    obtain ⟨on,_,eq,_⟩ := shared a l v
    rw [h.period _ (h.isOn.mpr ⟨l,v.trans hu.2⟩),hf.period _ (hf.isOn.mpr on),eq]
  intro a l v
  obtain ⟨on,_,eq,_⟩ := shared a l v.le
  have hA : On N a := ⟨l,v.le.trans hu.2⟩
  apply h.entry_of_data hf hA on eq _ tg tf
  apply g.prefix_vertices f hA
  intro j hj ja
  obtain ⟨on',eq',r,last⟩ := shared j hj (by omega)
  have start : (O.s j).start ≤ L.length := by omega
  refine ⟨⟨hj,Nat.le_trans (by omega) hu.2⟩,on',?_,?_⟩
  · simp only [Config.phase,ex,ey,← eq',← r,List.take_drop,List.take_append_of_le_length last]
  · simp only [Config.pre,ex,ey,← eq',List.take_append_of_le_length start]

omit ix iy h hf ex ey tg tf in
private theorem two_tens {Z : Wd m} {I : Span}
    (bar : Bar (nextRoots T hn) Z d I) (lg : 45*d ≤ I.width) :
    ∃ H c e R : Wd m, Selection.Root T k c ∧ Selection.Root T k e ∧
      Z = H++ten c++[]++ten e++R ∧ H.length = I.start+11*d ∧
      (H++ten c++[]++ten e).length = I.start+31*d := by
  obtain ⟨H,c,U,hc,lc,lh,s⟩ := Bridge.block (d:=11*d) (e:=0) bar (by omega)
  obtain ⟨K,e,R,he,le,lk,z⟩ := Bridge.block (d:=21*d) (e:=0) bar (by omega)
  have m : H++ten c <+: Z := ⟨U,s.symm⟩
  have n : K <+: Z := ⟨ten e++R,by rw [← List.append_assoc];exact z.symm⟩
  have eq : H++ten c = K := by
    rw [List.prefix_iff_eq_take.mp m,List.prefix_iff_eq_take.mp n]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,lc]
    omega
  rw [← eq] at z
  refine ⟨H,c,e,R,hc,he,by rw [List.append_nil];exact z,lh,?_⟩
  rw [List.append_nil,eq,List.length_append,ten,length_flatten_replicate,le]
  omega


/-- A trimmed last table with identical zero column and an independent
right bit in the comparison word. -/
structure Trimmed (A B : Chain) (u : ℕ) : Prop where
  pref : Incoming.PrefixMatch A B u
  col : ∀ l b, (entry A u).F l b false = (entry B u).F l b false
  flatB : flat (site B u true)
  tie : ∀ l r v, (entry A u).tie l r = (entry B u).tie l v
  payCol : ∀ l b, (Incoming.paySite A u true).F l b false = (Incoming.paySite B u true).F l b false

omit h hf ix iy ex ey tg tf in
theorem Trimmed.payFlat (trim : Trimmed A B u) : flat (Incoming.paySite B u true) :=
  Incoming.paid_is_flat trim.flatB

theorem viewer_tables [Forward ix L.length] [Forward iy L.length] (hu : On N (u+1)) (pos : 0 < u)
    (room : (O.s (u+1)).start+42*p (u+1) ≤ L.length) :
    Incoming.PrefixMatch A B (u+1) ∨ Trimmed A B u := by
  rcases ix.viewer_cases iy ex ey hu room with ⟨on,same,per⟩|⟨_,late⟩
  · exact .inl (h.viewer_full hf ix iy ex ey tg tf hu (by omega) on same per)
  have on : On N u := ⟨pos,(Nat.le_succ _).trans hu.2⟩
  have before := ix.viewer_earlier hu on (Nat.lt_succ_self _)
  have match' := h.prefix_match hf ix iy ex ey on (by omega) tg tf
  have mks (j : ℕ) (l : 0 < j) (s : j ≤ u) :=
    (ix.prefix_sites iy ex ey on (by omega) j ⟨l,s.trans on.2⟩ s).2
  obtain ⟨H,c,e,R,hc,he,s,lh,le⟩ := two_tens (g.pin_start.bar _ hu) (ix.width_lower hu)
  have pre : H++ten c++[]++ten e <+: L := List.prefix_of_prefix_length_le
    (show H++ten c++[]++ten e <+: O.w from ⟨R,s.symm⟩) ⟨U,ex.symm⟩ (by omega)
  have sub : L <+: O'.w := ⟨Q,ey.symm⟩
  obtain ⟨R',s'⟩ := pre.trans sub
  have on' := hf.isOn.mp match'.lastB
  obtain ⟨cols,ties,tags⟩ := g.barrier_tag_column f on on' s s'.symm hc he (by omega) mks listCode
  refine .inr ⟨match',?_,?_,?_,?_⟩
  · intro l b
    rw [h.reading _ match'.lastA,hf.reading _ match'.lastB,cols]
  · intro l b
    change (entry B u).F l b false = (entry B u).F l b true
    rw [hf.reading _ match'.lastB,hf.reading _ match'.lastB,
      f.barrier_flat on' s'.symm hc he (by rw [← (mks u pos le_rfl).1];omega)
        (fun z => by have := late z;omega)]
  · intro l r v
    rw [tg _ match'.lastA,tf _ match'.lastB,ties];rfl
  · exact h.paid_column_of_tags hf match' cols tags

end Records
end Burnside253.Paths.Track
end

-- Burnside253/ShiftSeven
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Inside the auxiliary ten-copy chart every missing site in the seventh
copy has an earlier missing copy. The large left contact translates with
it, since its own start is strictly inside the power. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Square (Span Bar)
variable {m n k N M i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m} {A B : Chain} {I : Span}
    {g : Cube T D hn N p X} {f : Cube T D' hn M q Y} {code : Wd m → ℕ}

theorem raw_stop {d z p : ℕ} {I : Span} (ha : NewFree T a) (old : Z ∈ T.Can k)
    (sub : (List.replicate 10 a).flatten <:+: Z)
    (ex : X.w = L++(List.replicate d a).flatten++U)
    (reg : Square.Rich (nextRoots T hn) X.w p I) (start : I.start ≤ L.length+z) (room : z+2*a.length ≤ d*a.length) :
    I.stop < L.length+z+2*a.length := by
  by_contra! bad
  obtain ⟨u,hit,_,s⟩ := reg.hit
  have good := Marks.mem_iff.mp hit
  have st : I.start = u.start := by rw [s]
  have en : I.stop = u.stop := by rw [s];exact Nat.add_sub_of_le good.run.order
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



theorem Index.seventh (ix : Index (nextRoots T hn) N p X)
    (front : ∀ d, Forward ix d)
    (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 10 a).flatten++U)
    (pos : d ≤ L.length+3*a.length)
    (six : ix.ReadyBand (d+1) (L.length+6*a.length)) :
    ix.ReadyBand (d+1) (L.length+7*a.length) := by
  intro r I reg left right
  rcases lt_or_ge I.stop (L.length+6*a.length) with early|late
  · exact six r I reg left early
  have deep : L.length+4*a.length < I.start := by
    by_contra! low
    have := raw_stop ha old sub ex reg low (by omega)
    omega
  have bl := Index.block_shift ex (by decide)
  let J : Span := ⟨I.start-a.length,I.width⟩
  have js : J.start+a.length = I.start := by simp only [J];omega
  have jw : J.width = I.width := rfl
  have je : J.stop+a.length = I.stop := by unfold Span.stop;omega
  have hit : Square.Rich (nextRoots T hn) X.w r J :=
    bl.symm.rich45 reg (by omega) (by omega) (by omega) jw.symm
  obtain ⟨j,hj,s,v⟩ := six r J hit (by omega) (by omega)
  have small := (front (J.stop+1)).light j hj (by rw [s];omega)
  rw [s,v] at small
  apply (front (I.stop+1)).covers _ _ reg (by omega)
  rcases small with big|small
  · exact .inl (bl.marked big (by omega) (by omega) (by omega) jw)
  right
  intro b H bar rich45 lt
  by_contra! heavy
  have hb : H.stop < I.stop := bar.order (LetterBlock.bar reg) lt
  have deep' : L.length+2*a.length < H.start := by
    by_contra! low
    have := raw_stop ha old sub ex rich45 low (by omega)
    have := (LetterBlock.bar reg).pos
    unfold Span.contact at heavy
    omega
  let K : Span := ⟨H.start-a.length,H.width⟩
  have ks : K.start+a.length = H.start := by simp only [K];omega
  have kw : K.width = H.width := rfl
  have ke : K.stop+a.length = H.stop := by unfold Span.stop;omega
  have copy : Square.Rich (nextRoots T hn) X.w b K :=
    bl.symm.rich45 rich45 (by omega) (by omega) (by omega) kw.symm
  have stop := small _ _ (LetterBlock.bar copy) copy (by omega)
  unfold Span.contact at stop heavy
  omega

theorem Records.complete_or_hidden (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    (front : ∀ d, Forward ix d) (dest : ∀ d, Forward iy d)
    (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 10 a).flatten++U)
    (ey : Y.w = L++(List.replicate 6 a).flatten++W)
    (head : On N i) (room : (X.s i).start+(X.s i).stop ≤ 2*L.length+6*a.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority code j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority code j) :
    Incoming.step A n zero i = Incoming.step B n zero i ∨
    ix.ReadyBand (X.s i).start (L.length+7*a.length) := by
  have middle : (X.s i).start ≤ L.length+3*a.length := by unfold Span.stop at room;omega
  have ex' : X.w = L++(List.replicate 6 a).flatten++((List.replicate 4 a).flatten++U) := by
    rw [ex,show 10=6+4 by decide,flatten_replicate_add]
    simp only [List.append_assoc]
  by_cases six : ix.ReadyBand ((X.s i).start+1) (L.length+6*a.length)
  · right
    intro r I reg left right
    rcases left.eq_or_lt with eq|lt
    · obtain ⟨e,w⟩ := (ix.bar head).inject (LetterBlock.bar reg) eq
      exact ⟨i,head,e,w⟩
    exact ix.seventh front ha old sub ex middle six r I reg lt right
  left
  unfold Index.ReadyBand at six
  push Not at six
  obtain ⟨r,I,reg,left,right,miss⟩ := six
  letI := front (L++(List.replicate 6 a).flatten).length
  letI := dest (L++(List.replicate 6 a).flatten).length
  apply h.hidden_prefix hf ix iy ex' ey head reg left
    (by rw [List.length_append,length_flatten_replicate];omega) _ tg tf
  intro j hj eq
  obtain ⟨s,w⟩ := (ix.bar hj).inject (LetterBlock.bar reg) eq
  exact miss j hj s w

#print axioms Records.complete_or_hidden
end Burnside253.Paths.Track
end

-- Burnside253/TailChartTurn
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A nonempty set of turns changes the original prefix by the
eleventh period of its first changed site. This point still lies
strictly before the old normalizing cut. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Descending (State)
open Square (Bar Span)
open Burnside253.Step (withRoots)
variable {m n k d i j N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {P Q L U V W Y : Wd m} {p : ℕ → ℕ}
    {I J : Span} {F : Roots (Fin m × Bool)}

private theorem take_small {a b : ℕ} (h : W.take a = Y.take a) (le : b ≤ a) :
    W.take b = Y.take b := by
  simpa only [List.take_take,Nat.min_eq_left le] using congrArg (List.take b) h

/-- A full period in the common prefix identifies the two phased
lines. The left blocker of the later-starting run is then visible. -/
theorem Square.Bar.overlap_start (h : Bar F W d I) (f : Bar F Y d J)
    (large : 11*d ≤ I.width) (old : J.start < I.start+10*d) (late : I.start+d ≤ J.stop)
    (same : W.take (I.start+11*d) = Y.take (I.start+11*d)) : I.start = J.start := by
  have pre : SamePrefix W Y (I.start+11*d) := by
    intro a ha
    rw [← List.getElem?_take_of_lt ha,same,List.getElem?_take_of_lt ha]
  obtain ⟨s,x,_,px,u⟩ := h
  obtain ⟨t,y,_,py,v⟩ := f
  have eq : x = y := by
    apply eq_of_one (s:=max I.start J.start) (n:=d) _ (px.trans py.symm) px.le
    intro z l r
    unfold Span.stop at late
    apply Option.some.inj
    rw [← u.at_pos z (by omega) (by unfold Span.stop;omega),pre _ (by omega)]
    exact v.at_pos z (by omega) (by unfold Span.stop;omega)
  subst y
  rcases lt_trichotomy I.start J.start with lt|eq|lt
  · apply False.elim
    apply v.left (J.start-1) (by omega)
    rw [← pre _ (by omega)]
    exact u.at_pos _ (by omega) (by unfold Span.stop;omega)
  · exact eq
  · apply False.elim
    apply u.left (I.start-1) (by omega)
    rw [pre _ (by omega)]
    exact v.at_pos _ (by omega) (by omega)

namespace Track
variable {O Z : Config m} {s : Finset ℕ}

theorem Reach.before_cost (r : Reach T D hn N p O s Z) (hi : On N i)
    (past : ∀ j ∈ s, i < j) :
    Front (p i) (if i+1 ∈ s then 21*p i else 0) O.w Z.w (O.s i) (Z.s i) := by
  induction r with
  | base _ => exact ⟨rfl,by omega,by omega,rfl,rfl⟩
  | @turn s A B j prev hj fresh _ move ih =>
    have lt := past j (Finset.mem_insert_self j s)
    have f := ih (fun j h => past _ (Finset.mem_insert_of_mem h))
    apply f.compose (move.left _ hi lt)
    by_cases h : i+1 = j
    · simp [cost,h,fresh]
    simp [cost,h]

namespace Cube
variable (g : Cube T D hn N p O)

theorem first_change11 (x : State) (hi : On N i) (bit : x i = true)
    (before : ∀ j, On N j → j < i → x j = false) :
    O.w.take ((O.s i).start+11*p i) ≠ (g.v x).w.take ((O.s i).start+11*p i) := by
  intro same
  let y := Function.update x i false
  have past : ∀ j ∈ active N y, i < j := by
    intro j hj
    obtain ⟨on,t⟩ := mem_active.mp hj
    rcases lt_trichotomy j i with lt|rfl|gt
    · rw [show y j = x j from Function.update_of_ne lt.ne _ _,before j on lt] at t
      contradiction
    · simp [y] at t
    · exact gt
  obtain ⟨st,_,pre⟩ := g.first32 hi y past
  have side := (g.pair hi x).side
  rw [← bit,Function.update_eq_self] at side
  have key : (g.v y).w.take (((g.v y).s i).start+10*p i) =
      (g.v x).w.take (((g.v y).s i).start+10*p i) := by
    rw [st]
    exact (take_small pre (by omega)).trans (take_small same (by omega))
  obtain ⟨early,late⟩ := side.overlap_prefix g.rules.selected key
  unfold y at st
  rw [st] at early late
  have old := (g.valid zero).bar i hi
  rw [g.start] at old
  have large := (g.valid zero).low i hi
  rw [g.start,active_zero] at large
  simp [debt] at large
  have eq := old.overlap_start ((g.valid x).bar i hi) (by omega) early late.le same
  have identical : (g.v x).phase p i = O.phase p i := by
    rw [Config.phase,Config.phase,← eq,List.take_drop,List.take_drop,
      take_small same (by omega : (O.s i).start+p i ≤ (O.s i).start+11*p i)]
  have rt := g.phase_root hi
  have ph := g.vertex_phase hi x
  rw [bit] at ph
  exact Hub.rotate_ne_invRev rt.prim rt.red 0
    ((g.coord x i) % ((O.phase p i).length:ℤ)).toNat
    ((List.rotate_zero _).trans (identical.symm.trans ph))

end Cube
end Track


namespace Hub
open Track

def FirstTurn (N : ℕ) (x : State) (i : ℕ) : Prop :=
  On N i ∧ x i = true ∧ ∀ j, On N j → j < i → x j = false

theorem first_turn {x : State} (active : ∃ i, On N i ∧ x i = true) :
    ∃ i, FirstTurn N x i := by
  classical
  obtain ⟨hi,bit⟩ := Nat.find_spec active
  refine ⟨Nat.find active,hi,bit,?_⟩
  intro j hj lt
  cases h : x j
  · rfl
  exact (Nat.find_min active lt ⟨hj,h⟩).elim

namespace TailChart
variable {O : Config m} {g : Cube T D hn N p O} {x : State}
    (t : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
    (ex : O.w = T.can k P)
include t ix ex

theorem first_cut (first : FirstTurn N x i)
    (left : W <+: P) (right : W <+: (g.v x).w) :
    W.length < (O.s i).start+11*p i := by
  have top := (t.reach ix ex first.1).1
  let a := (O.s i).start+11*p i
  have old : O.w.take a = P.take a := by
    rw [ex,t.target,t.source,List.take_append_of_le_length (by unfold a;omega),
      List.take_append_of_le_length (by unfold a;omega)]
  by_contra! bad
  apply g.first_change11 x first.1 first.2.1 first.2.2
  exact old.trans (take_small ((List.prefix_iff_eq_take.mp left).symm.trans
    (List.prefix_iff_eq_take.mp right)) bad)

/-- The changed common prefix is strictly inside L, independently
of how many later bits have also been changed. -/
theorem changed_common (active : ∃ i, On N i ∧ x i = true)
    (left : W <+: P) (right : W <+: (g.v x).w) : W.length < L.length := by
  obtain ⟨i,first⟩ := first_turn active
  have := t.first_cut ix ex first left right
  have := (t.reach ix ex first.1).1
  omega

theorem reduce (x : State) (g : Cube T D hn N p O) :
    PrefixCut T P (g.v x).w ↔ PrefixCut T L (g.v x).w := by
  constructor
  · intro ok
    by_cases active : ∃ i, On N i ∧ x i = true
    · obtain ⟨W,H,w,left,free⟩ := ok
      have bound := t.changed_common ix ex active left (show W <+: (g.v x).w from ⟨H,w.symm⟩)
      exact ⟨_,_,w,List.prefix_of_prefix_length_le left t.source_prefix bound.le,free⟩
    have eq : g.v x = g.v zero := by
      apply g.agree
      intro j hj
      cases bit : x j
      · rfl
      exact (active ⟨j,hj,bit⟩).elim
    rw [eq,g.start,ex]
    exact ⟨_,_,t.target,List.prefix_refl _,free_next T _ t.triangle.2.2.1⟩
  · rintro ⟨W,H,w,left,free⟩
    exact ⟨_,_,w,left.trans t.source_prefix,free⟩

theorem retained_before (first : FirstTurn N x i) (g : Cube T D hn N p O)
    (hj : On N j) (lt : j < i) :
    ∃ W, W <+: L ∧ W <+: (g.v x).w ∧ W.length = (O.s j).stop - cost j i (p j) := by
  have past (d : ℕ) (hd : d ∈ Track.active N x) : i ≤ d := by
    obtain ⟨on,yes⟩ := mem_active.mp hd
    exact Nat.le_of_not_gt (fun e => by rw [first.2.2 _ on e] at yes;contradiction)
  have front := (g.reach x).before_cost hj (fun d hd => lt.trans_le (past _ hd))
  have eq : j+1 ∈ Track.active N x ↔ j+1 = i := by
    constructor
    · intro h
      have := past _ h
      omega
    intro h
    rw [h]
    exact mem_active.mpr ⟨first.1,first.2.1⟩
  have pre := front.keep
  rw [ex,t.target,if_congr eq rfl rfl] at pre
  have top := t.earlier ix ex hj first.1 lt
  rw [List.take_append_of_le_length (by omega)] at pre
  let d := (O.s j).stop - cost j i (p j)
  refine ⟨L.take d,List.take_prefix _ _,?_,by rw [List.length_take,Nat.min_eq_left
    (by unfold d;omega)]⟩
  exact pre.symm ▸ List.take_prefix d (g.v x).w


/-- A possible unresolved tenth power must begin past all protected
old marks. The immediate predecessor may lose up to 21 periods. -/
theorem failure_iff (x : State) (g : Cube T D hn N p O) :
    ¬ PrefixCut T P (g.v x).w ↔
      ∃ i, FirstTurn N x i ∧ ∃ a F G, NewFree T a ∧ MinimalTen T a ∧
        (g.v x).w = F++ten a++G ∧ ¬ ReachesLeft (g.v x).w L F ∧
        (∀ j, On N j → j < i → (O.s j).stop ≤ F.length + cost j i (p j)) := by
  have red := T.toTower.mem_can_isReduced le_rfl (g.valid x).can
  rw [t.reduce ix ex x g]
  constructor
  · intro bad
    have active : ∃ i, On N i ∧ x i = true := by
      by_contra none
      have eq : g.v x = g.v zero := by
        apply g.agree
        intro j hj
        cases bit : x j
        · rfl
        exact (none ⟨j,hj,bit⟩).elim
      rw [eq,g.start,ex] at bad
      exact bad ⟨_,_,t.target,List.prefix_refl _,free_next T _ t.triangle.2.2.1⟩
    obtain ⟨i,first⟩ := first_turn active
    have no := mt (prefix_iff_inherited hn red).mpr bad
    unfold Inherited at no
    push Not at no
    obtain ⟨a,ha,ma,F,G,w,miss,_⟩ := no
    refine ⟨i,first,a,F,G,ha,ma,w,miss,?_⟩
    intro j hj lt
    obtain ⟨W,l,r,len⟩ := t.retained_before ix ex first g hj lt
    by_contra! short
    exact miss ⟨W,r,l,by omega⟩
  · rintro ⟨_,_,a,F,G,ha,ma,w,miss,_⟩ ok
    obtain ⟨R,_,r,lt⟩ := ((prefix_iff_inherited hn red).mp ok a ha ma F G w).resolve_left miss
    have := r.length_le
    rw [List.length_nil] at this
    omega

end TailChart

theorem tail_free_iff {S : Set (Wd m)} {f : Wd m → Wd m} :
    TailFree T {carrier T S with can := f} P ↔ PrefixCut T P (f P) := by
  constructor
  · rintro ⟨L,V,p,e,h⟩
    exact ⟨L,V,e,p,h⟩
  · rintro ⟨L,V,e,p,h⟩
    exact ⟨L,V,p,e,h⟩

open Descending (Chain live entry)

end Hub
end Burnside253.Paths
end

-- Burnside253/TailChartSeven
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Seven copies in common with a fixed chart prevent any winning
turn on their left, even after all larger periods have been decided. -/
namespace Burnside253.Incoming
open Descending
open Paths (zero)
variable {A : Chain} {n : ℤ} {i j : ℕ}

theorem segment_zero (hj : live A j)
    (test : ∀ t, 0 < t → t ≤ j → step A n zero t = false)
    (last : silent A j true ∨ (entry A (j+1)).p ≤ (entry A j).p)
    (lo : 0 < i) (hi : i ≤ j) : solve A n i = false := by
  refine descending (A:=A) (P:=fun t => t ≤ j → solve A n t = false) ?_ i
    ⟨lo,hi.trans hj.2⟩ hi
  intro t ht ih le
  have agree (d : Bool) : allow A n (solve A n) t d = allow A n zero t d := by
    funext b
    unfold allow
    split
    · rfl
    next sound =>
      split
      next larger =>
        have on : live A (next t d) := by
          by_contra h
          exact sound (.inl h)
        have within : next t d ≤ j := by
          cases d
          · simp [next];omega
          rcases le.lt_or_eq with lt|rfl
          · exact lt
          exact ((last.resolve_left sound).not_gt larger).elim
        rw [ih _ on larger within]
        rfl
      · rfl
  rw [solve_eq,← test t ht.1 le]
  unfold step
  rw [agree,agree]

theorem drop_between {a b : ℕ} {p : ℕ → ℕ} (lt : a < b) (same : p b = p a) :
    ∃ j, a ≤ j ∧ j < b ∧ p (j+1) ≤ p j := by
  by_contra! up
  have grow (j : ℕ) (lo : a < j) (hi : j ≤ b) : p a < p j := by
    induction j,lo using Nat.le_induction with
    | base => exact up a le_rfl lt
    | succ j lo ih => exact (ih (by omega)).trans (up j (by omega) hi)
  exact (grow b lt le_rfl).ne same.symm

end Burnside253.Incoming
end

-- Burnside253/ViewPath
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Propagation of a first nonzero choice in a common initial list.
A larger neighbour is consulted directly. From the first non-increase
onwards we have an ordinary request whose answer differs. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}

/-- The choice differs and all dependencies to the left agree. -/
def HeadChange (A : Chain) (n : ℤ) (i : ℕ) : Prop :=
  solve A n i = true ∧ ((entry A (i-1)).p ≤ (entry A i).p ∨ solve A n (i-1) = false)

def TestChange (A B : Chain) (n : ℤ) (i : ℕ) : Prop :=
  ∃ k s, request n (walk A i true) k s ≠ request n (walk B i true) k s

def Seen (A B : Chain) (n : ℤ) (i : ℕ) : Prop :=
  HeadChange A n i ∨ TestChange A B n i

theorem paid_of_flat {d : Bool} (h : flat (site A i d)) : flat (paySite A i d) := by
  intro l s
  by_cases ok : eligible A i
  · rw [pay_as ok,pay_as ok]
    exact (ok d l s false true).2.2 (h l s) (h l (!s))
  rw [pay_plain ok]
  exact h _ _

namespace PrefixMatch
variable (h : PrefixMatch A B u)
include h

theorem paidAt (hi : i < u) : paySite A i true = paySite B i true :=
  congrArg Cell.t (h.cell hi true)

theorem test_more (lo : 0 < i) (hi : i < u) (diff : TestChange A B n i) :
    (∃ k s, (atSite A i true).calc.Continues n (phase (atSite A i true) k) s) ∧
    TestChange A B n (i+1) ∧ ¬silent A i true := by
  obtain ⟨k,s,diff⟩ := diff
  rw [walk_eq (h.liveA lo hi.le),walk_eq (h.liveB lo hi.le),← h.cell hi] at diff
  have cont : (atSite A i true).calc.Continues n (phase (atSite A i true) k) s := by
    intro e
    simp only [request,e,↓reduceIte] at diff
    exact diff rfl
  refine ⟨⟨k,s,cont⟩,?_,?_⟩
  · unfold Site.Continues at cont
    simp only [request,cont,↓reduceIte] at diff
    exact ⟨_,_,diff⟩
  · intro bad
    have flatA := (bad.resolve_left (not_not.mpr (h.liveA (Nat.succ_pos i) hi))).1
    rw [request_flat (c:=atSite A i true) (paid_of_flat flatA),request_flat (c:=atSite A i true) (paid_of_flat flatA)] at diff
    exact diff rfl

theorem head_more (fixed : ZeroTest B n) (lo : 0 < i) (hi : i+1 < u)
    (ch : HeadChange A n i) :
    ¬silent A i true ∧
      (((entry A i).p < (entry A (i+1)).p ∧ HeadChange A n (i+1)) ∨
        TestChange A B n (i+1)) := by
  have left : allow A n (solve A n) i false = allow B n zero i false := by
    have prev : next i false < u := by simp [next];omega
    funext s
    rw [allow_zero,allow]
    simp only [h.quiet hi,h.left prev,← h.read prev,← h.read (by omega : i < u)]
    rw [show next i false = i-1 from rfl]
    split
    · rfl
    split
    · next gt => rw [ch.2.resolve_left gt.not_ge];cases s <;> rfl
    · rfl
  have diff : allow A n (solve A n) i true ≠ allow B n zero i true := by
    intro eq
    have opp : step A n (solve A n) i = step B n zero i := by
      simp only [step,h.liveA lo (by omega),h.liveB lo (by omega),↓reduceIte,left,eq,
        pick,optimal,basis,site,h.paidAt (i:=i) (by omega),h.read (i:=i) (by omega)]
    rw [← solve_eq,ch.1,fixed _ (h.liveB lo (by omega))] at opp
    contradiction
  have cmp (b : Bool) : allow B n zero i true b = if silent A i true then !b
      else if (entry A i).p < (entry A (i+1)).p then !b else
        request n (walk B (i+1) true) 0 b := by
    simp only [allow_zero,← h.quiet hi,← h.read (i:=i) (by omega),← h.read (i:=next i true) hi]
    rfl
  have snd : ¬silent A i true := by
    intro e
    apply diff
    funext b
    rw [cmp,allow,ite_eq_left e,ite_eq_left e]
  refine ⟨snd,?_⟩
  by_cases gt : (entry A i).p < (entry A (i+1)).p
  · left
    refine ⟨gt,?_,.inl (by simpa only [Nat.add_sub_cancel] using gt.le)⟩
    apply Bool.eq_true_of_not_eq_false
    intro no
    apply diff
    funext b
    rw [cmp,allow,ite_eq_right snd,ite_eq_right snd,show next i true = i+1 from rfl,ite_eq_left gt,ite_eq_left gt,no]
    cases b <;> rfl
  · right
    by_contra none
    apply diff
    funext b
    rw [cmp,allow,ite_eq_right snd,ite_eq_right snd,show next i true = i+1 from rfl,ite_eq_right gt,ite_eq_right gt]
    exact not_ne_iff.mp fun ne => none ⟨0,b,ne⟩

theorem seen_next (fixed : ZeroTest B n) (lo : 0 < i) (hi : i+1 < u)
    (ch : Seen A B n i) :
    ¬silent A i true ∧ Seen A B n (i+1) ∧
      ((entry A (i+1)).p ≤ (entry A i).p → TestChange A B n (i+1)) := by
  rcases ch with head|test
  · obtain ⟨snd,(⟨gt,next⟩|test)⟩ := h.head_more fixed lo hi head
    · exact ⟨snd,.inl next,fun le => (gt.not_ge le).elim⟩
    · exact ⟨snd,.inr test,fun _ => test⟩
  obtain ⟨_,more,snd⟩ := h.test_more lo (by omega) test
  exact ⟨snd,.inr more,fun _ => more⟩

theorem seen_all (fixed : ZeroTest B n) (lo : 0 < i) (head : HeadChange A n i)
    (start : i ≤ j) (stop : j < u) : Seen A B n j := by
  induction j,start using Nat.le_induction with
  | base => exact .inl head
  | succ j le ih => exact (h.seen_next fixed (by omega) stop (ih (by omega))).2.1

end PrefixMatch
end Burnside253.Incoming
end

-- Burnside253/ViewSeal
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! A periodic window after the final mark in the old prefix chart
can force every decision in that chart to be zero. Four common copies
suffice when each contains a full selected tenth power. -/
namespace Burnside253.Paths.Hub.TailChart
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Track
open Burnside253.Step (withRoots)
open Descending (Chain live entry)
variable {m n k N d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a b Z : Wd m} {O : Config m} {p : ℕ → ℕ}
    {g : Cube T (withRoots T) hn N p O} {A : Chain}

variable (t : TailChart T P L U V) (mem : P++Q ∈ Decided.fixedWords T)
    (ix : Index (nextRoots T hn) N p O) (h : Records g A)
    (ex : O.w = T.can k P)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (last : On N N)
include t mem ix h ex tg last

/-- The first two common copies supply two separators. A mark of
the fixed word beginning before the end of these copies would end
strictly inside the shared four copies and survive in the prefix chart. -/
theorem seal_four [Burnside253.Paths.Hub.Stable T] (front : ∀ d, Forward ix d) (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (hb : Selection.Root T k b) (part : ten b <:+: a)
    (e : L = F++(List.replicate 4 a).flatten++G)
    (after : (O.s N).stop ≤ F.length) : Incoming.solve A n = zero := by
  obtain ⟨M,q,Y',B,f,iy,word,hf,tf,dest,fixed⟩ := front_fixed hn mem
  letI := front (F++(List.replicate 4 a).flatten).length
  letI := dest (F++(List.replicate 4 a).flatten).length
  have x : O.w = F++(List.replicate 4 a).flatten++(G++V) := by
    rw [ex,t.target,e,List.append_assoc (F++_)]
  have y : Y'.w = F++(List.replicate 4 a).flatten++(G++U++Q) := by
    simp only [word,t.source,e,List.append_assoc]
  have early : (O.s N).stop < (F++(List.replicate 4 a).flatten).length := by
    have pos := ha.1.length_pos
    rw [List.length_append,length_flatten_replicate]
    omega
  have ab := h.prefix_match hf ix iy x y last early tg tf
  have mks (j : ℕ) (lo : 0 < j) (hi : j ≤ N) :=
    (ix.prefix_sites iy x y last early j ⟨lo,hi⟩ hi).2
  have later (j : On M (N+1)) : F.length+2*a.length < (Y'.s (N+1)).start := by
    by_contra! bad
    have bound := iy.stop_in_power ha old sub y j bad (by omega)
    have no := (iy.prefix_site ix y x j (by
      rw [List.length_append,length_flatten_replicate];omega)).1.2
    omega
  obtain ⟨H,K,dec⟩ := part
  have cut : F++(List.replicate 4 a).flatten =
      F++H++ten b++(K++H)++ten b++(K++a++a) := by
    rw [← dec]
    simp only [List.replicate_succ,List.flatten_cons,List.replicate_zero,List.flatten_nil,
      List.append_nil,List.append_assoc]
  have ends : (F++H++ten b++(K++H)++ten b).length ≤ F.length+2*a.length := by
    rw [← dec]
    simp only [List.length_append]
    omega
  rw [cut,List.append_assoc (F++H++ten b++(K++H)++ten b)] at x y
  obtain ⟨same,flat,tie⟩ := h.barrier_entry hf last (hf.isOn.mp ab.lastB) x y hb hb
    (by rw [List.length_append];omega) (fun j => by have := j.2;omega)
    (fun j => ends.trans (later j).le) mks tg tf
  apply Incoming.zero_iff.mpr
  intro i hi
  have j := h.isOn.mp hi
  have eq := ab.flat_step h.force_valid hf.force_valid (by rw [same]) (ab.paid_flat same flat) flat
    (fun l r v _ _ _ => tie l r v) j.1 j.2
  exact eq.trans (fixed i (ab.liveB j.1 j.2))

/-- A fifth copy in the old normal form forces the first four
into the unchanged prefix, since V cannot absorb the separator. -/
theorem seal_five [Burnside253.Paths.Hub.Stable T] (front : ∀ d, Forward ix d) (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (hb : Selection.Root T k b) (part : ten b <:+: a)
    (e : O.w = F++(List.replicate d a).flatten++G)
    (after : (O.s N).stop ≤ F.length) (hd : 5 ≤ d) : Incoming.solve A n = zero := by
  let W := F++(List.replicate 4 a).flatten
  let R := (List.replicate (d-5) a).flatten++G
  have full : O.w = W++(a++R) := by
    rw [e,show d=4+((d-5)+1) by omega,flatten_replicate_add]
    simp only [W,R,List.replicate_succ,List.flatten_cons,List.append_assoc]
  have total := ex.trans t.target
  have len : W.length ≤ L.length := by
    by_contra! bad
    have s : a++R <:+ O.w := ⟨W,full.symm⟩
    have o : V <:+ O.w := ⟨L,total.symm⟩
    have cmp := congrArg List.length (total.symm.trans full)
    rw [List.length_append,List.length_append] at cmp
    have tail := List.suffix_of_suffix_length_le s o (by omega)
    exact t.triangle.2.2.1.2 b hb.prim (fun i _ hi => hb.fresh i hi)
      (part.trans ((List.prefix_append _ _).isInfix.trans tail.isInfix))
  obtain ⟨K,pre⟩ := List.prefix_of_prefix_length_le
    (show W <+: O.w from ⟨_,full.symm⟩) (show L <+: O.w from ⟨V,total.symm⟩) len
  exact t.seal_four mem ix h ex tg last front ha old sub hb part pre.symm after

end Burnside253.Paths.Hub.TailChart
end

-- Burnside253/TrimVisit
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The periodic obstruction reaches the actual boundary match,
even when its input entry was trimmed. The final differing query
must continue at the same counter, and the relabeling transports
that continuation without changing the counter. -/
namespace Burnside253.Paths.Track.Records.Trimmed
open Descending Adaptive Incoming
variable {A B : Chain} {n : ℤ} {u : ℕ} (t : Trimmed A B u)
include t
theorem continues_at {k : ℕ} {s : Bool}
    (diff : request n (walk A u true) k s ≠ request n (walk B u true) k s) :
    (atSite A u true).calc.Continues n (phase (atSite A u true) k) s := by
  intro same
  have cmp := t.pref.shared_test t.payCol n k s
  have f : flat (atSite B u true).t := t.payFlat
  have eq := calc_flat (n:=n) (c:=atSite B u true) f (phase (atSite B u true) k) s
  apply diff
  rw [walk_eq t.pref.lastA,walk_eq t.pref.lastB,request_flat (c:=atSite B u true) f,
    request,ite_eq_left same]
  exact cmp.trans eq


end Burnside253.Paths.Track.Records.Trimmed
end

-- Burnside253/DonorLowViewer
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! In a single phase previous and current marks have the same period.
Their overlap is strictly shorter than one period. Consequently a
visible length of 32 periods suffices for two intervening separators,
including the 11-period allowance on the unknown right-hand side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain entry live site flat)
open Burnside253.Step (withRoots)
variable {m n k N M u j i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' : Config m} {p q : ℕ → ℕ}

namespace Index
private theorem DonorLowViewer_index_bar {F : Roots (Fin m × Bool)} {i : ℕ}
    (ix : Index F N p O) (hi : On N i) :
    Bar F O.w (p i) (O.s i) := by
  obtain ⟨u,h,s,d⟩ := ix.label hi
  rw [s,d]
  exact Square.marked_bar h


variable (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
include ix

include ex ey
/-- Copy the visible part of the last mark with its left blocker,
then extend on exactly the same line in the second word. -/
theorem viewer_bar32 (hi : On N u)
    (left : (O.s u).start+29*p u ≤ L.length) :
    ∃ I, Bar (nextRoots T hn) O'.w (p u) I ∧ I.start = (O.s u).start ∧
      min L.length (O.s u).stop ≤ I.stop := by
  have width := ix.width_lower hi
  have same : SamePrefix O.w O'.w L.length := by
    intro i h
    rw [ex,ey,
      List.getElem?_append_left h,List.getElem?_append_left h]
  have len : L.length ≤ O'.w.length := by
    rw [ey,List.length_append]
    omega
  obtain ⟨_,x,hx,per,run⟩ := DonorLowViewer_index_bar ix hi
  have vis := (run.restrict (a:=(O.s u).start) (b:=min L.length (O.s u).stop)
    le_rfl (by unfold Span.stop;omega) (min_le_right ..)).copy same (min_le_left ..) len
  obtain ⟨e,le,rr⟩ := extend_right vis (by
    intro i hi
    rw [←same i (by omega)]
    exact run.left i hi)
  have stop : (⟨(O.s u).start,e-(O.s u).start⟩ : Span).stop = e :=
    Nat.add_sub_of_le rr.order
  refine ⟨⟨(O.s u).start,e-(O.s u).start⟩,Bar.of_long ?_ hx per ?_,rfl,by rw [stop];exact le⟩
  · change 11*p u ≤ e-(O.s u).start
    unfold Span.stop at le
    omega
  rw [stop]
  exact rr

include iy

/-- A missing last mark still leaves a maximal bar in the full word.
It reaches the boundary of the common prefix, and less than 11 periods
of it can meet the following mark. -/
theorem viewer_view32 [Forward ix L.length] [Forward iy L.length] (hi : On N u)
    (left : (O.s u).start+29*p u ≤ L.length) :
    (On M u ∧ (O.s u).start = (O'.s u).start ∧ p u = q u) ∨
    ∃ I, Bar (nextRoots T hn) O'.w (p u) I ∧ I.start = (O.s u).start ∧
      L.length ≤ I.stop ∧ I.width < 52*p u ∧
      ∀ _ : On M u, I.stop < (O'.s u).start+11*p u := by
  by_cases ok : On M u ∧ (O.s u).start = (O'.s u).start ∧ p u = q u
  · exact .inl ok
  obtain ⟨I,bar,start,room⟩ := ix.viewer_bar32 ex ey hi left
  have sep (hm : On M u) : I.stop < (O'.s u).start+11*p u := by
    have other := DonorLowViewer_index_bar iy hm
    rcases lt_trichotomy I.start (O'.s u).start with lt|eq|gt
    · have h := (bar.contact other lt).1
      unfold Span.contact at h
      omega
    · exact (ok ⟨hm,start.symm.trans eq,(bar.inject other eq).2⟩).elim
    have h := (other.contact bar gt).2
    unfold Span.contact at h
    have shared := (iy.prefix_site ix ey ex hm (by omega)).2.1
    rw [shared, start] at gt
    exact (lt_irrefl _ gt).elim
  have short : I.width < 52*p u := by
    by_contra! long
    obtain ⟨label,hit,pu,su⟩ := bar.hit long
    obtain ⟨j,hj,sj,_⟩ := iy.locate hit (.inl (by
      rw [Anchors.Full,pu]
      change I = Square.span label at su
      rw [←su]
      exact Marked.of_long bar (by omega)))
    have st : I.start = (O'.s j).start := by rw [su];exact sj.symm
    have ge : u ≤ j := by
      by_contra! lt
      have h : On N j := ⟨hj.1,lt.le.trans hi.2⟩
      have early := ix.viewer_earlier hi h lt
      have copy := (ix.prefix_site iy ex ey h (by omega)).2.1
      have strict := (ix.strict h hi lt).1
      rw [copy] at strict
      omega
    have hm : On M u := ⟨hi.1,ge.trans hj.2⟩
    have h := sep hm
    have := (iy.le_start hm hj).mp ge
    unfold Span.stop at h
    omega
  refine .inr ⟨I,bar,start,?_,short,sep⟩
  by_contra! short
  obtain ⟨on,e,per⟩ := ix.prefix_site iy ex ey hi (by omega)
  exact ok ⟨on,congrArg Span.start e,per⟩

theorem viewer_cases32 [Forward ix L.length] [Forward iy L.length] (hi : On N u)
    (left : (O.s u).start+32*p u ≤ L.length) :
    (On M u ∧ (O.s u).start = (O'.s u).start ∧ p u = q u) ∨
    (L.length < (O.s u).start+52*p u ∧
      ∀ _ : On M u, (O.s u).start+21*p u < (O'.s u).start) := by
  rcases ix.viewer_view32 iy ex ey hi (by omega) with ok|⟨I,_,st,vis,short,sep⟩
  · exact .inl ok
  unfold Span.stop at vis
  refine .inr ⟨by omega,fun hm => ?_⟩
  have gap := sep hm
  unfold Span.stop at gap
  omega


end Index

variable {A B : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}

namespace Records
variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
include h hf ix iy ex ey tg tf

omit ix iy h hf ex ey tg tf in
private theorem DonorLowViewer_two_tens {Z : Wd m} {I : Span}
    (bar : Bar (nextRoots T hn) Z d I) (lg : 45*d ≤ I.width) :
    ∃ H c e R : Wd m, Selection.Root T k c ∧ Selection.Root T k e ∧
      Z = H++ten c++[]++ten e++R ∧ H.length = I.start+d ∧
      (H++ten c++[]++ten e).length = I.start+21*d := by
  obtain ⟨H,c,U,hc,lc,lh,s⟩ := Bridge.block (d:=d) (e:=0) bar (by omega)
  obtain ⟨K,e,R,he,le,lk,z⟩ := Bridge.block (d:=11*d) (e:=0) bar (by omega)
  have m : H++ten c <+: Z := ⟨U,s.symm⟩
  have n : K <+: Z := ⟨ten e++R,by rw [← List.append_assoc];exact z.symm⟩
  have eq : H++ten c = K := by
    rw [List.prefix_iff_eq_take.mp m,List.prefix_iff_eq_take.mp n]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,lc]
    omega
  rw [← eq] at z
  refine ⟨H,c,e,R,hc,he,by rw [List.append_nil];exact z,lh,?_⟩
  rw [List.append_nil,eq,List.length_append,ten,length_flatten_replicate,le]
  omega


theorem viewer_tables32 [Forward ix L.length] [Forward iy L.length] (hu : On N (u+1)) (pos : 0 < u)
    (equal : p (u+1-1) = p (u+1))
    (room : (O.s (u+1)).start+32*p (u+1) ≤ L.length) :
    Incoming.PrefixMatch A B (u+1) ∨ Trimmed A B u := by
  rcases ix.viewer_cases32 iy ex ey hu room with ⟨on,same,per⟩|⟨_,late⟩
  · exact .inl (h.viewer_full hf ix iy ex ey tg tf hu (by omega) on same per)
  have on : On N u := ⟨pos,(Nat.le_succ _).trans hu.2⟩
  have before : (O.s u).stop < (O.s (u+1)).start + p (u+1) := by
    obtain ⟨_,x,cx,px,rx⟩ := g.pin_start.bar _ on
    obtain ⟨_,y,cy,py,ry⟩ := g.pin_start.bar _ hu
    have lt := ix.strict on hu (Nat.lt_succ_self _)
    rw [Nat.add_sub_cancel] at equal
    have ov := (rx.ordered_overlap ry cx cy lt.1 lt.2).2.2.2 (by omega)
    omega
  have match' := h.prefix_match hf ix iy ex ey on (by omega) tg tf
  have mks (j : ℕ) (l : 0 < j) (s : j ≤ u) :=
    (ix.prefix_sites iy ex ey on (by omega) j ⟨l,s.trans on.2⟩ s).2
  obtain ⟨H,c,e,R,hc,he,s,lh,le⟩ := DonorLowViewer_two_tens (g.pin_start.bar _ hu) (ix.width_lower hu)
  have pre : H++ten c++[]++ten e <+: L := List.prefix_of_prefix_length_le
    (show H++ten c++[]++ten e <+: O.w from ⟨R,s.symm⟩) ⟨U,ex.symm⟩ (by omega)
  have sub : L <+: O'.w := ⟨Q,ey.symm⟩
  obtain ⟨R',s'⟩ := pre.trans sub
  have on' := hf.isOn.mp match'.lastB
  obtain ⟨cols,ties,tags⟩ := g.barrier_tag_column f on on' s s'.symm hc he (by omega) mks listCode
  refine .inr ⟨match',?_,?_,?_,?_⟩
  · intro l b
    rw [h.reading _ match'.lastA,hf.reading _ match'.lastB,cols]
  · intro l b
    change (entry B u).F l b false = (entry B u).F l b true
    rw [hf.reading _ match'.lastB,hf.reading _ match'.lastB,
      f.barrier_flat on' s'.symm hc he (by rw [← (mks u pos le_rfl).1];omega)
        (fun z => by have := late z;omega)]
  · intro l r v
    rw [tg _ match'.lastA,tf _ match'.lastB,ties];rfl
  · exact h.paid_column_of_tags hf match' cols tags

end Records
end Burnside253.Paths.Track
end

-- Burnside253/OrbitBase
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A phase is retained if every occurrence with a complete mark on both
sides is mandatory. This test is invariant under translations within the
given tenth power. The first and last occurrences may require optional
marks. -/
namespace Burnside253.Paths.Track.Orbit
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich Label span)
variable {m n k N l v d q r i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {F : Roots (Fin m × Bool)} {L R a Z W : Wd m} {X : Config m} {p : ℕ → ℕ}
    {I J K : Span}

def inner (l v : ℕ) (I : Span) : Prop := l < I.start ∧ I.stop < l+10*v

def before (F : Roots (Fin m × Bool)) (W : Wd m) (l : ℕ) (I : Span) : Prop :=
  ∃ q J, Rich F W q J ∧ l < J.start ∧ J.start < I.start

def after (F : Roots (Fin m × Bool)) (W : Wd m) (e : ℕ) (I : Span) : Prop :=
  ∃ q J, Rich F W q J ∧ I.start < J.start ∧ J.stop < e

def OpenAt (F : Roots (Fin m × Bool)) (W : Wd m) (l v : ℕ) (I : Span) : Prop :=
  before F W l I ∧ after F W (l+10*v) I

def Phase (F : Roots (Fin m × Bool)) (W : Wd m) (l v q : ℕ) (I : Span) : Prop :=
  ∀ J : Span, J.start % v = I.start % v → J.width = I.width →
    Rich F W q J → inner l v J → OpenAt F W l v J → Essential F W q J

def select (F : Roots (Fin m × Bool)) (W : Wd m) (l v : ℕ) (z : Label m) : Prop :=
  Anchors.Required F W z ∨ Anchors.Admissible F W z ∧ inner l v (span z) ∧
    Phase F W l v z.line.p (span z)

theorem policy (F : Roots (Fin m × Bool)) (W : Wd m) (l v : ℕ) :
    Anchors.Policy F W (select F W l v) := by
  constructor
  · rintro z (m|a)
    · exact (Anchors.required F W).sound z m
    exact a.1
  · exact fun _ h => .inl h

theorem Phase.core (h : Phase F W l v q I) (ri : Rich F W q I) (it : inner l v I)
    (guard : OpenAt F W l v I) : Essential F W q I := h I rfl rfl ri it guard

theorem Phase.same (h : Phase F W l v q I) (st : J.start = I.start+v)
    (wd : J.width = I.width) : Phase F W l v q J := by
  unfold Phase at *
  simp only [st, Nat.add_mod_right, wd]
  exact h

theorem Phase.prev (h : Phase F W l v q J) (st : J.start = I.start+v)
    (wd : J.width = I.width) : Phase F W l v q I := by
  unfold Phase at *
  simp only [st, Nat.add_mod_right, wd] at h
  exact h

structure Slide (W : Wd m) (l v : ℕ) : Prop where
  pos : 0 < v
  block : LetterBlock W W l (l+v) (10*v-v)

theorem slide (ha : NewFree T a) (ex : X.w = L++ten a++R) :
    Slide X.w L.length a.length :=
  ⟨ha.1.length_pos,Index.block_shift (q:=10) ex (by decide)⟩

namespace Slide
variable (h : Slide W l v)
include h

theorem next (ri : Rich F W q I) (it : inner l v I) (room : I.stop+v < l+10*v) :
    ∃ J, Rich F W q J ∧ inner l v J ∧ J.start = I.start+v ∧ J.width = I.width := by
  let J : Span := ⟨I.start+v,I.width⟩
  unfold inner at it
  exact ⟨J,h.block.rich45 ri it.1 (by omega) (by simp only [J];omega) rfl,
    by simp only [inner,J,Span.stop] at *;omega,rfl,rfl⟩

theorem prev (ri : Rich F W q I) (it : inner l v I) (room : l+v < I.start) :
    ∃ J, Rich F W q J ∧ inner l v J ∧ I.start = J.start+v ∧ I.width = J.width := by
  let J : Span := ⟨I.start-v,I.width⟩
  unfold inner at it
  exact ⟨J,h.block.symm.rich45 ri room (by omega) (by simp only [J];omega) rfl,
    by simp only [inner,J,Span.stop] at *;omega,by simp only [J];omega,rfl⟩

theorem right (ri : Rich F W q I) (rj : Rich F W q J)
    (it : inner l v I) (jt : inner l v J)
    (st : J.start = I.start+v) (wd : J.width = I.width)
    (core : Essential F W q I) (post : after F W (l+10*v) J) :
    LightR F W q J := by
  have cap : I.stop < l+(10*v-v) := by unfold inner Span.stop at *;omega
  have s : I.start+(l+v)=J.start+l := by omega
  rcases core with full|low
  · exact .inl (h.block.marked full it.1 cap s wd.symm)
  right
  exact h.block.low_right it.1 cap s wd.symm ri (fun _ _ b r => (low _ _ b r).2)
    (by rw [show l+v+(10*v-v)=l+10*v by omega]; exact post)

theorem left (ri : Rich F W q I) (rj : Rich F W q J)
    (it : inner l v I) (jt : inner l v J)
    (st : J.start = I.start+v) (wd : J.width = I.width)
    (core : Essential F W q J) (pre : before F W l I) :
    LightL F W q I := by
  have cap : J.stop < l+v+(10*v-v) := by unfold inner at jt;omega
  have high : l+v < J.start := by have := it.1;omega
  have s : J.start+l=I.start+(l+v) := by omega
  rcases core with full|low
  · exact .inl (h.block.symm.marked full high cap s wd)
  right
  exact h.block.symm.low_left high cap s wd rj (fun _ _ b r => (low _ _ b r).1) pre

end Slide
end Burnside253.Paths.Track.Orbit
end

-- Burnside253/ExtraSixDoors
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Two separators inside a power of length six. If the left and right
marks each consume a separator, their periods force two short shifts of
the long stream, which contradict primitivity. -/
namespace Burnside253.Geometry
open BurnsideOdd
variable {α : Type} {x y z : Line α} {s u t v j : ℕ}

private theorem shift_one (h : Match x y s u) (j : ℕ) (d : ℕ) (hd : y.p+d=x.p) :
    ∀ i, s+j*x.p+y.p ≤ i → i < s+j*x.p+u → x.letter (i+d) = x.letter i := by
  intro i lo hi
  let a := i-j*x.p-y.p
  have eq : i = a+y.p+j*x.p := by unfold a;omega
  rw [eq,Nat.add_right_comm,periodic_add_mul x.periodic,periodic_add_mul x.periodic,
    Nat.add_assoc,hd,x.periodic]
  rw [h a (by omega) (by omega),h (a+y.p) (by omega) (by omega),y.periodic]

theorem six_shifts (h : Match x y s u) (g : Match x z t v)
    (p : y.p < x.p) (q : z.p < x.p) (len : t+v = s+6*x.p)
    (both : 3*x.p < u+v) : False := by
  have short : v < x.p+z.p := by
    by_contra! bad
    have := congrArg Line.p (eq_of_sum g bad)
    omega
  let d := x.p-y.p
  let e := x.p-z.p
  have hd : y.p+d=x.p := Nat.add_sub_of_le p.le
  have he : z.p+e=x.p := Nat.add_sub_of_le q.le
  have := x.two_shifts (by omega : 0 < d) (by omega : 0 < e)
    (shift_one h 5 d hd) (shift_one g 0 e he) (by omega) (by omega) (by omega)
  have := y.pos
  omega

end Burnside253.Geometry

namespace Burnside253.Paths.Track.Index
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
variable {m n k i j N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m}
    {a b U V L Z D B C H K : Wd m} {x : Line (Fin m × Bool)} {s t : ℕ}

private theorem reads_ten (cx : (nextRoots T hn).family.current x) (rd : Reads U x s t)
    (hb : Selection.Root T k b) (eq : U = H++ten b++K) (lo : s ≤ H.length)
    (hi : H.length+(ten b).length ≤ t) : x.p < 10*b.length := by
  obtain ⟨r,run⟩ := (frac_iff hb.prim H (ten b) K).mp ⟨10,List.infix_refl _⟩
  rw [eq] at rd
  have hit := run.common rd le_rfl lo le_rfl hi
  rw [Nat.add_sub_cancel_left,ten,length_flatten_replicate] at hit
  have cur : (nextRoots T hn).family.current (lineOf b hb.prim r) := ⟨b,hb,r,rfl⟩
  by_contra! bad
  exact (nextRoots T hn).family.exclude cur cx bad H.length H.length
    (fun i h => hit _ (by omega) (by change i < 10*b.length at h;omega))

theorem split_six (ix : Index (nextRoots T hn) N p O) (ha : Primitive a)
    (ex : O.w = L++(List.replicate 6 a).flatten++U)
    (hb : Selection.Root T k b)
    (eq : (List.replicate 3 a).flatten = D++ten b++B++ten b++C)
    (len : (ten b++B).length = a.length)
    (left : On N i) (right : On N j)
    (start : (O.s i).start ≤ L.length)
    (stop : L.length+6*a.length ≤ (O.s j).stop)
    (first : L.length+a.length+D.length < (O.s i).stop) :
    L.length+3*a.length+D.length+(ten b).length ≤ (O.s j).start := by
  by_contra! bad
  obtain ⟨u,hit,si,_⟩ := ix.label left
  obtain ⟨w,hit',sj,_⟩ := ix.label right
  obtain ⟨_,y,cy,_,ry⟩ := Square.marked_bar hit
  obtain ⟨_,z,cz,_,rz⟩ := Square.marked_bar hit'
  rw [si] at start first
  rw [sj] at stop bad
  have l := congrArg List.length eq
  simp only [List.length_append,length_flatten_replicate] at l len
  have eb : (ten b).length = 10*b.length := length_flatten_replicate _ _
  have p : y.p < a.length := by
    apply lt_of_lt_of_le _ (show 10*b.length ≤ a.length by omega)
    apply reads_ten cy ry.toReads hb (H:=L++D)
      (K:=B++ten b++C++(List.replicate 3 a).flatten++U)
    · rw [ex,show 6 = 3+3 by decide,flatten_replicate_add]
      conv => lhs; arg 1;arg 2;arg 1; rw [eq]
      simp only [List.append_assoc]
    · rw [List.length_append];omega
    · rw [List.length_append];omega
  have q : z.p < a.length := by
    apply lt_of_lt_of_le _ (show 10*b.length ≤ a.length by omega)
    apply reads_ten cz rz.toReads hb (H:=L++(List.replicate 3 a).flatten++D++ten b++B)
      (K:=C++U)
    · rw [ex,show 6 = 3+3 by decide,flatten_replicate_add]
      conv => lhs; arg 1;arg 2;arg 2; rw [eq]
      simp only [List.append_assoc]
    · simp only [List.length_append,length_flatten_replicate];omega
    · simp only [List.length_append,length_flatten_replicate];omega
  obtain ⟨r,rd⟩ := (frac_iff ha L (List.replicate 6 a).flatten U).mp ⟨6,List.infix_refl _⟩
  rw [←ex,length_flatten_replicate] at rd
  let E := L.length+6*a.length
  let u := min E (Square.span u).stop
  let t := max L.length (Square.span w).start
  have a₀ := rd.common ry.toReads (l:=L.length) (r:=u) le_rfl start (min_le_left ..) (min_le_right ..)
  have b₀ := rd.common rz.toReads (l:=t) (r:=E) (le_max_left ..) (le_max_right ..) le_rfl stop
  apply six_shifts a₀ b₀ p q
  · change t + (E-t) = L.length + 6*a.length
    unfold t E
    omega
  · change 3*a.length < u-L.length+(E-t)
    unfold u t E
    omega

end Burnside253.Paths.Track.Index
end
