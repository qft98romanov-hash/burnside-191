module
public import CyclicBase
public import Stage01
public import Stage03
public import Stage04
public import Stage06

@[expose] public section

-- Burnside253/SharpEdit
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Endpoint cost in letters with an explicit overlap allowance.
In addition to the overlap, at most 10p - 1 letters can be lost or
gained inside a side of the old triangle. -/
namespace Burnside253.Geometry
variable {α : Type} {S : Family α} {p q c : ℕ} {X Y : ℤ}

def OverlapCap (S : Family α) (p q c : ℕ) : Prop :=
  ∀ {x y : Line α} {s u : ℕ}, S.current x → S.current y →
    x.p = p → y.p = q → x ≠ y → Match x y s u → u ≤ c

theorem Edit.exact_cost (hp : 0 < p) (cap : OverlapCap S p q c)
    (ed : Edit S p q X Y) : X < Y+10*(p:ℤ)+c ∧ Y < X+10*(p:ℤ)+c := by
  rcases ed with eq|⟨w,v,x,y,z,s,e,a,b,l,c',d,f,rfl,rfl,h,g,hx,hs,he,hl,g',eq⟩
  · omega
  obtain ⟨u,gu,stop,stay,keep,_,_,same⟩ :=
    one_end_paid h g hx hs he hl
  have ef : f = u := by
    rcases lt_trichotomy f u with less|eq|more
    · exact (g'.right (gu.at_pos f g'.order less)).elim
    · exact eq
    · exact (gu.right (g'.at_pos u gu.order more)).elim
  subst u
  by_cases early : e < l
  · have := same early;omega
  have left := h.oldCut
  have right := h.newCut
  have short := h.oldSide.bound hx
    (g.restrict (a := l) (b := min e a) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  have short' := h.newSide.bound hx
    (g'.restrict (a := l) (b := min f c') (by omega) (by omega) (by omega))
    (by omega) (by omega)
  have before : e ≤ a+c := by
    by_cases le : a ≤ e
    · have m : Match x y a (e-a) := g.common h.old.toReads (by omega) (by omega)
        (by omega) (by omega)
      have := cap hx h.oldCurrent rfl rfl (g.distinct h.old hs he le) m
      omega
    · omega
  have after : f ≤ c'+c := by
    by_cases le : c' ≤ f
    · have ne : x ≠ z := by
        rintro rfl
        exact (g'.right (h.newRead.at_pos f le stop)).elim
      have m : Match x z c' (f-c') := g'.common h.newRead (by omega)
        (by omega) (by omega) (by omega)
      have := cap hx h.newCurrent rfl h.lengthEq.symm ne m
      omega
    · omega
  omega

theorem OverlapCap.large (h : 10*p ≤ q) : OverlapCap S p q (10*p-1) := by
  intro x y s u hx hy px py ne hxy
  subst p q
  by_contra! bad
  exact S.exclude hx hy h s s (fun j hj => hxy _ (by omega) (by omega))

end Burnside253.Geometry
end

-- Burnside253/IncomingPeriod
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Interior periodicity of the descending choice.

Three copies in a direction shield a request from every possible
continuation, by Incoming.independent. A dependency on a larger
period cannot reach a translate of the original site. Thus four
copies on each side of a comparison suffice. -/
namespace Burnside253.Incoming
open Descending

variable {A : Chain} {n : ℤ} {i j e r : ℕ}

/-- The sites i,...,e agree with their translates. Both windows are
live and the equality includes the rule for breaking ties. -/
structure Repetition (A : Chain) (i e r : ℕ) : Prop where
  pos : 0 < r
  first : live A i
  last : live A (e+r)
  same : ∀ t, i ≤ t → t ≤ e → entry A t = entry A (t+r)

namespace Repetition

private theorem living (p : Repetition A i e r) (lo : i ≤ j) (hi : j ≤ e+r) :
    live A j := ⟨p.first.1.trans_le lo,hi.trans p.last.2⟩

private theorem next_add (pos : 0 < j) (r : ℕ) (d : Bool) :
    next (j+r) d = next j d + r := by
  cases d <;> simp only [next,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem next_back (pos : 1 < j) (d : Bool) :
    next (next j d) (!d) = j := by
  cases d <;> simp only [next,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem next_bounds (j : ℕ) (d : Bool) :
    next j d ≤ j+1 ∧ j ≤ next j d + 1 := by
  cases d <;> simp only [next,Bool.false_eq_true,↓reduceIte] <;> omega

theorem site_eq (p : Repetition A i e r) (lo : i < j) (hi : j < e) (d : Bool) :
    site A j d = site A (j+r) d := by
  have := next_bounds j d
  unfold site
  rw [next_add (by omega : 0 < j),
    ← p.same j (by omega) (by omega),← p.same (next j d) (by omega) (by omega)]

theorem pay_eq (p : Repetition A i e r) (lo : i < j) (hi : j < e) (d : Bool) :
    paySite A j d = paySite A (j+r) d := by
  have ge (d) : next (j+r) d = next j d + r := next_add (by omega) r d
  have nb (d) : entry A (next (j+r) d) = entry A (next j d) := by
    have := next_bounds j d
    rw [ge,←p.same (next j d) (by omega) (by omega)]
  have same : eligible A j ↔ eligible A (j+r) := by
    simp only [eligible,proposed,p.site_eq lo hi,orientedTag,p.same j lo.le hi.le]
  by_cases ok : eligible A j
  · unfold paySite
    simp only [ite_eq_left ok,ite_eq_left (same.mp ok),proposed,p.site_eq lo hi,orientedTag,
      p.same j lo.le hi.le,nb]
  rw [pay_plain ok,pay_plain (mt same.mpr ok),p.site_eq lo hi]

theorem cell_eq (p : Repetition A i e r) (lo : i < j) (hi : j < e) (d : Bool) :
    atSite A j d = atSite A (j+r) d := by
  have := next_bounds j (!d)
  unfold atSite
  rw [p.pay_eq lo hi,next_add (by omega : 0 < j),
    ← p.same (next j (!d)) (by omega) (by omega)]

theorem silent_iff (p : Repetition A i e r) (lo : i+1 < j) (hi : j+1 < e) (d : Bool) :
    silent A j d ↔ silent A (j+r) d := by
  have := next_bounds j d
  have left : live A (next j d) := p.living (by omega) (by omega)
  have right : live A (next j d+r) := p.living (by omega) (by omega)
  unfold silent
  rw [next_add (by omega : 0 < j),p.site_eq (by omega : i < j) (by omega),
    p.site_eq (by omega : i < next j d) (by omega)]
  simp only [left,right]

/-- Read the first m cells of a walk in the order in which the request
sees them. Nothing about the remaining walk is needed. -/
private theorem walk_segment (d : Bool) (z : ℕ → ℕ) (F : ℕ → Cell)
    (successor : ∀ t, z (t+1) = next (z t) d)
    (a m : ℕ) (good : ∀ t, a ≤ t → t < a+m → live A (z t) ∧ atSite A (z t) d = F t) :
    ∃ tail, walk A (z a) d = seg F a m ++ tail := by
  induction m generalizing a with
  | zero => exact ⟨_,by rw [seg,List.nil_append]⟩
  | succ m ih =>
    obtain ⟨ha,eq⟩ := good a le_rfl (by omega)
    obtain ⟨tail,h⟩ := ih (a+1) (fun t l u => good t (by omega) (by omega))
    exact ⟨tail,by rw [walk_eq ha,eq,← successor,h,seg,List.cons_append]⟩

private def along (j : ℕ) (d : Bool) (t : ℕ) : ℕ :=
  if d then j+(t+1) else j-(t+1)

private theorem along_start (j : ℕ) (d : Bool) : along j d 0 = next j d := rfl

private theorem along_next (j : ℕ) (d : Bool) (t : ℕ) :
    along j d (t+1) = next (along j d t) d := by
  cases d <;> simp only [along,next,Bool.false_eq_true,↓reduceIte] <;> omega

/-- Every request starting at a neighbour gets the same answer on
the translated walk, for an arbitrary counter and requested bit. -/
theorem request_eq (p : Repetition A i e r) (h : Valid A n)
    (lo : i+3*r < j) (hi : j+3*r < e) (d : Bool) (idx : ℕ) (s : Bool) :
    request n (walk A (next j d) d) idx s =
      request n (walk A (next (j+r) d) d) idx s := by
  let z := along j d
  let F := fun t => atSite A (z t) d
  have interior (t : ℕ) (ht : t < 3*r) : i < z t ∧ z t < e := by
    unfold z along
    split <;> omega
  have shifted (t : ℕ) (ht : t < 3*r) : along (j+r) d t = z t + r := by
    unfold z along
    split <;> omega
  have same (t : ℕ) (ht : t < 2*r) : F (t+r) = F t := by
    have a := interior t (by omega)
    have b := interior (t+r) (by omega)
    unfold F
    cases d
    · have eq : z (t+r)+r = z t := by
        simp only [z,along,Bool.false_eq_true,↓reduceIte] at *;omega
      exact (p.cell_eq b.1 b.2 false).trans (by rw [eq])
    · have eq : z (t+r) = z t+r := by
        simp only [z,along,↓reduceIte];omega
      rw [eq]
      exact (p.cell_eq a.1 a.2 true).symm
  have linked : Linked F r := by
    intro t ht
    have a := interior t (by omega)
    have ip := p.first.1
    have back : next (z (t+1)) (!d) = z t := by
      rw [show z (t+1) = next (z t) d from along_next _ _ _,next_back (by omega)]
    change (entry A (next (z t) d)).p = (entry A (z (t+1))).p ∧
      (entry A (next (z (t+1)) (!d))).p = (entry A (z t)).p
    rw [back,show z (t+1) = next (z t) d from along_next _ _ _]
    exact ⟨rfl,rfl⟩
  have good (t : ℕ) (ht : t < 2*r) : (F t).t.Good n := by
    have a := interior t (by omega)
    exact pay_good h.toGood (p.living a.1.le (by omega)) d
  obtain ⟨left,l⟩ := walk_segment (A:=A) d z F (along_next j d) 0 (3*r) (by
    intro t _ u
    have a := interior t (by omega)
    exact ⟨p.living a.1.le (by omega),rfl⟩)
  obtain ⟨right,b⟩ := walk_segment (A:=A) d (along (j+r) d) F (along_next _ _) 0 (3*r) (by
    intro t _ u
    have a := interior t (by omega)
    rw [shifted t (by omega)]
    exact ⟨p.living (by omega) (by omega),(p.cell_eq a.1 a.2 d).symm⟩)
  rw [← along_start,← along_start (j+r),l,b]
  exact independent p.pos same linked good left right idx s


/-- If the only possible direct dependencies (strictly larger neighbours)
agree, the translated admissible sets agree. -/
theorem allow_eq (p : Repetition A i e r) (h : Valid A n)
    (lo : i+3*r < j) (hi : j+3*r < e)
    (larger : ∀ d, (entry A j).p < (entry A (next j d)).p →
      solve A n (next j d) = solve A n (next j d+r)) (d : Bool) :
    allow A n (solve A n) j d = allow A n (solve A n) (j+r) d := by
  funext b
  have := p.pos
  have bounds := next_bounds j d
  have quiet := p.silent_iff (by omega : i+1 < j) (by omega) d
  have query := p.request_eq h lo hi d 0 b
  have shift := next_add (by omega : 0 < j) r d
  rw [shift] at query
  unfold allow
  rw [shift,← p.same j (by omega) (by omega),← p.same (next j d) (by omega) (by omega)]
  by_cases silent : Descending.silent A j d
  · rw [ite_eq_left silent,ite_eq_left (quiet.mp silent)]
  rw [ite_eq_right silent,ite_eq_right (mt quiet.mpr silent),query]
  by_cases bigger : (entry A j).p < (entry A (next j d)).p
  · rw [larger d bigger]
  rw [ite_eq_right bigger,ite_eq_right bigger]

theorem solve_step (p : Repetition A i e r) (h : Valid A n)
    (lo : i+3*r < j) (hi : j+3*r < e)
    (larger : ∀ d, (entry A j).p < (entry A (next j d)).p →
      solve A n (next j d) = solve A n (next j d+r)) :
    solve A n j = solve A n (j+r) := by
  have hj : live A j := p.living (by omega) (by omega)
  have hj' : live A (j+r) := p.living (by omega) (by omega)
  rw [solve_eq A n j,solve_eq A n (j+r)]
  simp only [step,basis,hj,hj',↓reduceIte]
  rw [p.allow_eq h lo hi larger false,p.allow_eq h lo hi larger true,
    p.site_eq (by omega : i < j) (by omega),p.pay_eq (by omega : i < j) (by omega),p.same j (by omega) (by omega)]

/-- An induction on the heights of entries stays in the open interval
(j-r,j+r). Either boundary has the same period as j, so neither can
be a strictly larger successor of a site of period at least p(j). -/
theorem solve_shift (p : Repetition A i e r) (h : Valid A n)
    (lo : i+4*r ≤ j) (hi : j+4*r ≤ e) :
    solve A n j = solve A n (j+r) := by
  have pos := p.pos
  let P : ℕ → Prop := fun t =>
    j < t+r → t < j+r → (entry A j).p ≤ (entry A t).p →
    solve A n t = solve A n (t+r)
  have aux : ∀ t, live A t → P t := by
    apply descending
    intro t _ ih left right ge
    apply p.solve_step h (by omega) (by omega)
    intro d tall
    have sides := next_bounds t d
    have above := lt_of_le_of_lt ge tall
    have active : live A (next t d) := p.living (by omega) (by omega)
    apply ih (next t d) active tall _ _ above.le
    · by_contra! bad
      have eq : next t d+r = j := by omega
      have per := p.same (next t d) (by omega) (by omega)
      rw [eq] at per
      rw [per] at above
      exact (lt_irrefl _ above)
    · by_contra! bad
      have eq : next t d = j+r := by omega
      rw [eq,← p.same j (by omega) (by omega)] at above
      exact (lt_irrefl _ above)
  exact aux j (p.living (by omega) (by omega)) (by omega) (by omega) le_rfl

end Repetition

/-- Pointwise periodicity with four full copies guarding each side.
The hypothesis covers the indices i,...,e and the translated indices
i+r,...,e+r. There are no assumptions on the exterior of that window. -/
theorem Valid.solve_periodic (h : Valid A n) (hr : 0 < r)
    (li : live A i) (le : live A (e+r))
    (same : ∀ t, i ≤ t → t ≤ e → entry A t = entry A (t+r))
    (lo : i+4*r ≤ j) (hi : j+4*r ≤ e) :
    solve A n j = solve A n (j+r) :=
  (show Repetition A i e r from ⟨hr,li,le,same⟩).solve_shift h lo hi

/-- Eighteen shifts of room suffice for nine shifts of comparisons,
including both endpoints, hence ten identical successive blocks. -/
theorem Valid.solve_ten (h : Valid A n) (hr : 0 < r)
    (li : live A i) (le : live A (i+18*r))
    (same : ∀ t, i ≤ t → t+r ≤ i+18*r → entry A t = entry A (t+r)) :
    ∀ j, i+4*r ≤ j → j ≤ i+13*r → solve A n j = solve A n (j+r) := by
  intro t lo hi
  exact h.solve_periodic (e:=i+17*r) hr li (by rw [show i+17*r+r = i+18*r by omega];exact le)
    (fun u l b => same u l (by omega)) lo (by omega)

/-- The slightly wider window used when one additional site or copy
must be reserved at a cut. -/
theorem Valid.solve21 (h : Valid A n) (hr : 0 < r)
    (li : live A i) (le : live A (i+21*r))
    (same : ∀ t, i ≤ t → t+r ≤ i+21*r → entry A t = entry A (t+r)) :
    ∀ j, i+5*r ≤ j → j ≤ i+14*r → solve A n j = solve A n (j+r) := by
  intro t lo hi
  exact h.solve_periodic (e:=i+20*r) hr li (by rw [show i+20*r+r = i+21*r by omega];exact le)
    (fun u l b => same u l (by omega)) (by omega) (by omega)

end Burnside253.Incoming
end

-- Burnside253/Sync
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A relation of matched sites after relabeling. Comparisons never
inspect the unused columns at a boundary where a bit is fixed to zero.
No monotonicity, functionality or bijectivity of the relation is required. -/
namespace Burnside253.Incoming
open Descending Adaptive

def Joint (R : ℕ → ℕ → Prop) (i j : ℕ) (d : Bool) : Prop :=
  R (next i d) (next j d)

def FixedEdge (A : Chain) (n : ℤ) (i : ℕ) (d : Bool) : Prop :=
  silent A i d ∨ (live A (next i d) ∧ solve A n (next i d) = false ∧
    ∀ k b, request n (walk A (next i d) d) k b = !b)

structure Sync (A B : Chain) (n : ℤ) (R : ℕ → ℕ → Prop) : Prop where
  places : ∀ i j, R i j → live A i ∧ live B j
  period : ∀ i j, R i j → (entry A i).p = (entry B j).p
  table : ∀ i j, R i j → ∀ l s r,
    (¬Joint R i j false → l = false) → (¬Joint R i j true → r = false) →
    (entry A i).F l s r = (entry B j).F l s r
  paid : ∀ i j, R i j → ∀ l s r,
    (¬Joint R i j false → l = false) → (¬Joint R i j true → r = false) →
    (paySite A i true).F l s r = (paySite B j true).F l s r
  quiet : ∀ i j, R i j → ∀ d, Joint R i j d → (silent A i d ↔ silent B j d)
  fixed : ∀ i j, R i j → ∀ d, ¬Joint R i j d → FixedEdge A n i d ∧ FixedEdge B n j d
  tie : ∀ i j, R i j → ∀ L U : SetB, (∃ l, L l = true) → (∃ r, U r = true) →
    (¬Joint R i j false → L true = false) → (¬Joint R i j true → U true = false) →
    (entry A i).tie L U = (entry B j).tie L U

variable {A B : Chain} {n : ℤ} {R : ℕ → ℕ → Prop} {i j : ℕ} {d : Bool}

theorem FixedEdge.allow_zero (f : FixedEdge A n i d) (b : Bool) :
    allow A n (solve A n) i d b = !b := by
  rcases f with quiet|⟨_,fixed,stop⟩
  · simp [allow,quiet]
  unfold allow
  rw [fixed,stop]
  cases b <;> simp

theorem FixedEdge.stop (f : FixedEdge A n i d) (g : Valid A n) (hi : live A i)
    (k : ℕ) (s : Bool) :
    request n (walk A i d) k s =
      (atSite A i d).calc.pass n (phase (atSite A i d) k) s false := by
  rw [walk_eq hi,request]
  rcases f with quiet|⟨_,_,endpt⟩
  · have eq : (atSite A i d).calc.pass n (phase (atSite A i d) k) s false =
        (atSite A i d).calc.pass n (phase (atSite A i d) k) s true := by
      exact calc_flat (fun l b => pay_quiet g.toGood hi quiet l b false true) _ _
    rw [ite_eq_left eq]
  · rw [endpt]
    cases (atSite A i d).calc.pass n (phase (atSite A i d) k) s false <;>
      cases (atSite A i d).calc.pass n (phase (atSite A i d) k) s true <;> decide

theorem FixedEdge.of_short (ga : Valid A n) (hn : 210 ≤ n)
    (hi : live A (next i d)) {l r : Bool}
    (low : (entry A (next i d)).F l false r < 52*(entry A (next i d)).p) :
    FixedEdge A n i d := by
  obtain ⟨bit,stop⟩ := ga.forced53 (l:=l) (s:=false) (b:=r) hi hn low
  refine .inr ⟨hi,bit,fun k b => ?_⟩
  rw [stop]
  cases b <;> rfl

namespace Sync
variable (h : Sync A B n R)
include h

theorem back (e : R i j) (d : Bool) : Joint R (next i d) (next j d) (!d) := by
  have l := (h.places _ _ e).1.1
  have r := (h.places _ _ e).2.1
  have undo (z : ℕ) (hz : 0 < z) : next (next z d) (!d) = z := by
    cases d <;> simp [next]
    omega
  rw [Joint,undo i l,undo j r]
  exact e

theorem phase_eq (e : R i j) (inc : Joint R i j (!d)) (k : ℕ) :
    phase (atSite A i d) k = phase (atSite B j d) k := by
  simp only [phase,atSite,paySite,h.period _ _ e,h.period _ _ (show R _ _ from inc)]
  rfl

theorem pass_eq (e : R i j) (inc : Joint R i j (!d)) (k : ℕ) (s b : Bool)
    (ok : ¬Joint R i j d → b = false) :
    (atSite A i d).calc.pass n (phase (atSite A i d) k) s b =
      (atSite B j d).calc.pass n (phase (atSite B j d) k) s b := by
  have p : (atSite A i d).t.p = (atSite B j d).t.p := h.period _ _ e
  have eq (l z : Bool) : (atSite A i d).t.F l z b = (atSite B j d).t.F l z b := by
    cases d
    · rw [atSite,atSite];dsimp only
      rw [pay_flip A i false,pay_flip B j false]
      exact h.paid _ _ e b z l ok (fun no => (no inc).elim)
    · exact h.paid _ _ e l z b (fun no => (no inc).elim) ok
  rw [h.phase_eq e inc]
  exact calc_same p (h.period _ _ (show R _ _ from inc)) eq

theorem request_eq (ga : Valid A n) (gb : Valid B n)
    (e : R i j) (inc : Joint R i j (!d)) (k : ℕ) (s : Bool) :
    request n (walk A i d) k s = request n (walk B j d) k s := by
  suffices aux : ∀ m i j, room A i d < m → R i j → Joint R i j (!d) → ∀ k s,
      request n (walk A i d) k s = request n (walk B j d) k s from
    aux (room A i d+1) _ _ (by omega) e inc k s
  intro m
  induction m with
  | zero => intros;omega
  | succ m ih =>
    intro u v len pair prev z bit
    obtain ⟨hu,hv⟩ := h.places _ _ pair
    by_cases following : Joint R u v d
    · have small : room A (next u d) d < m := by
        unfold live at hu
        cases d <;> simp [room,next] at len ⊢ <;> omega
      have clock : tick (atSite A u d) = tick (atSite B v d) := by
        simp only [tick,atSite,paySite,h.period _ _ pair,h.period _ _ (show R _ _ from prev),
          h.period _ _ (show R _ _ from following)]
        rfl
      have same (b : Bool) := h.pass_eq pair prev z bit b (fun no => (no following).elim)
      rw [walk_eq hu,walk_eq hv,request,request,same,same,clock,
        ih _ _ small following (h.back pair d)]
    · obtain ⟨f,g⟩ := h.fixed u v pair d following
      rw [f.stop ga hu,g.stop gb hv]
      exact h.pass_eq pair prev z bit false (fun _ => rfl)


theorem allow_eq (ga : Valid A n) (gb : Valid B n) (e : R i j)
    (higher : ∀ d, Joint R i j d → (entry A i).p < (entry A (next i d)).p →
      solve A n (next i d) = solve B n (next j d)) (d : Bool) :
    allow A n (solve A n) i d = allow B n (solve B n) j d := by
  funext b
  by_cases out : Joint R i j d
  · have quiet := h.quiet i j e d out
    have query := h.request_eq ga gb out (h.back e d) 0 b
    have q := h.period _ _ (show R _ _ from out)
    by_cases sa : silent A i d
    · simp only [allow,sa,quiet.mp sa,↓reduceIte]
    simp only [allow,sa,mt quiet.mpr sa,↓reduceIte]
    rw [← h.period _ _ e,← q,query]
    split
    · next gt => rw [higher d out gt]
    · rfl
  · obtain ⟨f,g⟩ := h.fixed i j e d out
    rw [f.allow_zero,g.allow_zero]

theorem pick_eq (e : R i j) (L U : SetB) (neL : ∃ l, L l = true) (neU : ∃ r, U r = true)
    (lo : ¬Joint R i j false → L true = false) (hi : ¬Joint R i j true → U true = false) :
    pick (site A i true) L U ((entry A i).tie L U) =
      pick (site B j true) L U ((entry B j).tie L U) := by
  have eq (l b : Bool) (hl : L l = true) (hb : U b = true) (s : Bool) :
      (site A i true).F l s b = (site B j true).F l s b := by
    apply h.table _ _ e
    · intro no
      cases l
      · rfl
      · rw [lo no] at hl
        contradiction
    · intro no
      cases b
      · rfl
      · rw [hi no] at hb
        contradiction
  have opt (s : Bool) : optimal (site A i true) L U s ↔ optimal (site B j true) L U s := by
    constructor
    · rintro ⟨l,b,hl,hb,low⟩
      refine ⟨l,b,hl,hb,fun a ha c hc y => ?_⟩
      rw [← eq _ _ hl hb,← eq _ _ ha hc]
      exact low a ha c hc y
    · rintro ⟨l,b,hl,hb,low⟩
      refine ⟨l,b,hl,hb,fun a ha c hc y => ?_⟩
      rw [eq _ _ hl hb,eq _ _ ha hc]
      exact low a ha c hc y
  rw [h.tie i j e L U neL neU lo hi]
  by_cases good : optimal (site A i true) L U ((entry B j).tie L U)
  · simp only [pick,good,(opt _).mp good,↓reduceIte]
  · simp only [pick,good,mt (opt _).mpr good,↓reduceIte]

theorem full_pick_eq (e : R i j) (L U : SetB) (neL : ∃ l, L l = true) (neU : ∃ r, U r = true)
    (lo : ¬Joint R i j false → L true = false) (hi : ¬Joint R i j true → U true = false) :
    pick (paySite A i true) L U (basis A i L U) =
      pick (paySite B j true) L U (basis B j L U) := by
  have eq (l b : Bool) (hl : L l = true) (hb : U b = true) (s : Bool) :
      (paySite A i true).F l s b = (paySite B j true).F l s b := by
    apply h.paid _ _ e
    · intro no
      cases l
      · rfl
      · rw [lo no] at hl
        contradiction
    · intro no
      cases b
      · rfl
      · rw [hi no] at hb
        contradiction
  have opt (s : Bool) : optimal (paySite A i true) L U s ↔ optimal (paySite B j true) L U s := by
    constructor
    · rintro ⟨l,b,hl,hb,low⟩
      refine ⟨l,b,hl,hb,fun a ha c hc y => ?_⟩
      rw [← eq _ _ hl hb,← eq _ _ ha hc]
      exact low a ha c hc y
    · rintro ⟨l,b,hl,hb,low⟩
      refine ⟨l,b,hl,hb,fun a ha c hc y => ?_⟩
      rw [eq _ _ hl hb,eq _ _ ha hc]
      exact low a ha c hc y
  rw [show basis A i L U = basis B j L U from h.pick_eq e L U neL neU lo hi]
  by_cases good : optimal (paySite A i true) L U (basis B j L U)
  · simp only [pick,good,(opt _).mp good,↓reduceIte]
  · simp only [pick,good,mt (opt _).mpr good,↓reduceIte]

theorem solve_step (ga : Valid A n) (gb : Valid B n) (e : R i j)
    (higher : ∀ d, Joint R i j d → (entry A i).p < (entry A (next i d)).p →
      solve A n (next i d) = solve B n (next j d)) :
    solve A n i = solve B n j := by
  obtain ⟨a,b⟩ := h.places i j e
  rw [Incoming.solve_eq A n i,Incoming.solve_eq B n j]
  simp only [step,a,b,↓reduceIte]
  rw [← h.allow_eq ga gb e higher false,← h.allow_eq ga gb e higher true]
  exact h.full_pick_eq e _ _ (ga.nonempty _ _ _) (ga.nonempty _ _ _)
    (fun no => (h.fixed i j e false no).1.allow_zero true)
    (fun no => (h.fixed i j e true no).1.allow_zero true)

/-- Equality of the selected bits on the entire relation. -/
theorem solve_eq (ga : Valid A n) (gb : Valid B n) {i j : ℕ} (e : R i j) :
    solve A n i = solve B n j := by
  refine descending (A:=A) (P:=fun a => ∀ b, R a b → solve A n a = solve B n b)
    ?_ i (h.places _ _ e).1 j e
  intro a _ ih b ab
  apply h.solve_step ga gb ab
  intro d joint gt
  exact ih _ (h.places _ _ joint).1 gt _ joint

end Sync
end Burnside253.Incoming
end

-- Burnside253/ChooseForce
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Rigidity of small configurations on matching tables. The two chains
may have different boundaries, lengths and tie functions. Only the first
chain is required to satisfy the cost bounds. -/
namespace Burnside253.Incoming
open Descending Sweep
variable {A B : Chain} {n : ℤ} {x y : State} {i j l r m t : ℕ}

/-- A match ignores priorities, and it need not identify the neighbouring periods. -/
structure MatchAt (A B : Chain) (j l : ℕ) : Prop where
  first : live A j
  second : live B l
  per : (entry A j).p = (entry B l).p
  tab : ∀ a s b, (entry A j).F a s b = (entry B l).F a s b

def Peak (A : Chain) (j : ℕ) : Prop :=
  (entry A (j-1)).p ≤ (entry A j).p ∧ (entry A (j+1)).p ≤ (entry A j).p

/-- Opposite bits at matching small sites would require a length change
strictly greater than 24 periods. -/
theorem Valid.small_gap (h : Valid A n) (hx : Width A n (-44) x)
    (hy : Width B n (-44) y) (e : MatchAt A B j l) (ne : x j ≠ y l) :
    (entry A j).F (y (l-1)) (y l) (y (l+1)) + 24*(entry A j).p <
      (entry A j).F (x (j-1)) (y l) (x (j+1)) := by
  have left := hx j e.first
  have right := hy l e.second
  have sum := ((h.table j e.first true).sum (x (j-1)) (x j) (x (j+1))).1
  have eq : (!x j) = y l := by cases a : x j <;> cases b : y l <;> simp_all
  simp only [bound,len,site,↓reduceIte,Adaptive.Site.H,add_mul] at left right sum
  rw [← e.tab,← e.per] at right
  rw [eq] at sum
  omega

theorem Valid.small_neighbors (h : Valid A n) (hx : Width A n (-44) x)
    (hy : Width B n (-44) y) (e : MatchAt A B j l) (ne : x j ≠ y l) :
    x (j-1) ≠ y (l-1) ∧ x (j+1) ≠ y (l+1) := by
  have gap := h.small_gap hx hy e ne
  have table := h.table j e.first true
  constructor
  · intro eq
    rw [eq] at gap
    have v := table.col (y (l-1)) (y l) (x (j+1)) (y (l+1))
    simp only [site,↓reduceIte] at v
    omega
  · intro eq
    rw [eq] at gap
    have v := table.row (x (j-1)) (y (l-1)) (y l) (y (l+1))
    simp only [site,↓reduceIte] at v
    omega

theorem Valid.small_peak (h : Valid A n) (hx : Width A n (-44) x)
    (hy : Width B n (-44) y) (e : MatchAt A B j l) (peak : Peak A j) :
    x j = y l := by
  by_contra ne
  have gap := h.small_gap hx hy e ne
  have a := (h.table j e.first false).small peak.1 (x (j+1)) (y l) (x (j-1)) (y (l-1))
  have b := (h.table j e.first true).small peak.2 (y (l-1)) (y l) (x (j+1)) (y (l+1))
  simp only [site,Bool.false_eq_true,↓reduceIte] at a b
  omega

/-- Agreement at any one interior point propagates in both directions. -/
theorem Valid.small_propagate (h : Valid A n) (hx : Width A n (-44) x)
    (hy : Width B n (-44) y)
    (matchesAt : ∀ z, i < z → z < t → MatchAt A B z (z+r))
    (left : i < m) (right : m < t) (hit : x m = y (m+r))
    (lo : i < j) (hi : j < t) : x j = y (j+r) := by
  suffices aux : ∀ k z, i < z → z < t → z ≤ m+k → m ≤ z+k → x z = y (z+r) from
    aux (j+m) j lo hi (by omega) (by omega)
  intro k
  induction k with
  | zero =>
    intro z _ _ a b
    rwa [show z = m by omega]
  | succ k ih =>
    intro z iz zt a b
    by_contra ne
    obtain ⟨l,u⟩ := h.small_neighbors hx hy (matchesAt z iz zt) ne
    rcases lt_trichotomy z m with lt|eq|gt
    · apply u
      rw [show z+r+1 = z+1+r by omega]
      exact ih _ (by omega) (by omega) (by omega) (by omega)
    · exact ne (eq.symm ▸ hit)
    · apply l
      rw [show z+r-1 = z-1+r by omega]
      exact ih _ (by omega) (by omega) (by omega) (by omega)

theorem Valid.small_block (h : Valid A n) (hx : Width A n (-44) x)
    (hy : Width B n (-44) y)
    (matchesAt : ∀ z, i < z → z < t → MatchAt A B z (z+r))
    (peak : ∃ z, i < z ∧ z < t ∧ Peak A z)
    (lo : i < j) (hi : j < t) : x j = y (j+r) := by
  obtain ⟨z,l,u,p⟩ := peak
  exact h.small_propagate hx hy matchesAt l u (h.small_peak hx hy (matchesAt z l u) p) lo hi

private theorem peak_between (A : Chain) (i r : ℕ) (hr : 0 < r)
    (start : (entry A i).p = (entry A (i+r)).p)
    (stop : (entry A (i+1)).p = (entry A (i+1+r)).p) :
    ∃ z, i < z ∧ z ≤ i+r ∧ Peak A z := by
  suffices aux : ∀ d, 0 < d → ∃ z, i < z ∧ z ≤ i+d ∧
      ∀ v, i < v → v ≤ i+d → (entry A v).p ≤ (entry A z).p by
    obtain ⟨z,l,u,best⟩ := aux r hr
    refine ⟨z,l,u,?_,?_⟩
    · by_cases eq : z-1 = i
      · rw [eq,start]
        exact best _ (by omega) le_rfl
      · exact best _ (by omega) (by omega)
    · by_cases eq : z = i+r
      · rw [eq,show i+r+1 = i+1+r by omega,← stop,← eq]
        exact best _ (by omega) (by omega)
      · exact best _ (by omega) (by omega)
  intro d
  induction d with
  | zero => omega
  | succ d ih =>
    intro _
    by_cases zero : d = 0
    · refine ⟨i+1,by omega,by omega,fun v l u => ?_⟩
      rw [show v=i+1 by omega]
    obtain ⟨z,l,u,best⟩ := ih (by omega)
    rcases le_total (entry A (i+(d+1))).p (entry A z).p with old|new
    · refine ⟨z,l,by omega,fun v a b => ?_⟩
      by_cases eq : v=i+(d+1)
      · exact eq.symm ▸ old
      · exact best _ a (by omega)
    · refine ⟨i+(d+1),by omega,le_rfl,fun v a b => ?_⟩
      by_cases eq : v=i+(d+1)
      · rw [eq]
      · exact (best _ a (by omega)).trans new

/-- Two translates suffice. Only the period of the boundary site is needed,
not its table or any rule for ties. -/
theorem Valid.small_periodic (h : Valid A n) (hx : Width A n (-44) x)
    (hy : Width B n (-44) y) (hr : 0 < r) (length : i+r < t)
    (start : (entry A i).p = (entry A (i+r)).p)
    (stop : (entry A (i+1)).p = (entry A (i+1+r)).p)
    (matchesAt : ∀ z, i < z → z < t → MatchAt A B z (z+r))
    (lo : i < j) (hi : j < t) : x j = y (j+r) := by
  obtain ⟨z,l,u,p⟩ := peak_between A i r hr start stop
  exact h.small_block hx hy matchesAt ⟨z,l,by omega,p⟩ lo hi

end Burnside253.Incoming
end

-- Burnside253/PriceForce
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Incoming
open Adaptive Descending
variable {A : Chain} {n : ℤ} {i : ℕ} {d b r s l : Bool} {x : State}

variable {c : Cell}

theorem paid_column (ht : c.t.Good n) (j : ℕ) (x : Bool)
    (cheap : c.a ≤ c.t.p →
     c.t.F false s b + c.t.F true s b ≤ (n-44)*c.t.p)
    (other : c.t.p < c.a → ∀ l, c.t.F l s b < c.t.F l (!s) b) :
    c.calc.pass n (phase c j) x b = (x == s) := by
  have low (l : Bool) : c.calc.R n l s b + c.calc.level n (phase c j) < 2*c.calc.H n := by
    rcases le_or_gt c.a c.t.p with le|gt
    · have u := cheap le
      rw [sub_mul] at u
      have := (ht.sum false s b).1
      have := (ht.sum true s b).1
      have := ht.pos
      rw [Cell.calc,ite_eq_left le,mixed_R,Site.level,mixed_H]
      simp only [show (mixed c.t).p=c.t.p+c.t.p from rfl,Nat.cast_add,Site.R,Site.H] at *
      split <;> omega
    · have u := other gt l
      have v := u
      simp only [phase,Cell.calc,gt.not_ge,Site.level,Site.R,Site.H,↓reduceIte] at v ⊢
      omega
  by_cases e : x = s
  · subst x
    rw [beq_self_eq_true]
    apply (Site.pass_iff _).mpr
    refine ⟨false,?_⟩
    have h := low false
    unfold Site.level at *
    split at * <;> omega
  · have other : x = !s := by cases x <;> cases s <;> simp_all
    have no : (x == s) = false := by simp [e]
    rw [no,other]
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,ha⟩ := (Site.pass_iff _).mp yes
    have := low a
    have := Site.complement c.calc n a s b
    omega

theorem paid_one (ht : c.t.Good n) (cheap : Cheap c) (hn : 191 ≤ n)
    (small : c.a ≤ c.t.p → ∃ l, c.t.F l s b ≤ 67*c.t.p)
    (large : c.t.p < c.a → ∀ l, c.t.F l s b < c.t.F l (!s) b)
    (j : ℕ) (x : Bool) : c.calc.pass n (phase c j) x b = (x == s) := by
  apply paid_column ht j x _ large
  intro le
  have cst := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg c.t.p)
  obtain ⟨l,hl⟩ := small le
  have p := cheap le (!l) l s b
  rw [sub_mul]
  cases l <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega

def Spread (A : Chain) (i : ℕ) : Prop :=
  ∀ {s l b : Bool}, (entry A i).F l s b ≤ 45*(entry A i).p →
    ∀ a r, (paySite A i true).F a s r < (paySite A i true).F a (!s) r

theorem Spread.relabelled (h : Spread A i) (hi : live (relabel A x) i) :
    Spread (relabel A x) i := by
  intro s l b small a r
  rw [relabel_entry hi] at small
  rw [(relabel_mirror A x).pay_words hi,(relabel_mirror A x).pay_words hi,swap_not]
  exact h (s:=swap (x i) s) (l:=swap (x (i-1)) l) (b:=swap (x (i+1)) b) small _ _

theorem Spread.dir (h : Spread A i) (small : (site A i d).F l s b ≤ 45*(site A i d).p)
    (a r : Bool) : (paySite A i d).F a s r < (paySite A i d).F a (!s) r := by
  cases d
  · rw [pay_flip A i false,pay_flip A i false]
    exact h (l:=b) (b:=l) (s:=s) small r a
  · exact h (l:=l) (b:=b) (s:=s) small a r

theorem Valid.force92 (h : Valid A n) (hi : live A i) (hn : 191 ≤ n)
    (small : (site A i d).F l s b ≤ 46*(site A i d).p)
    (all : ∀ a r, (paySite A i d).F a s r < (paySite A i d).F a (!s) r)
    (j : ℕ) (y z : Bool) :
    (atSite A i d).calc.pass n (phase (atSite A i d) j) y z = (y == s) := by
  have ht := pay_good h.toGood hi d
  have paid : (paySite A i d).F l s b ≤ 46*(paySite A i d).p := by
    change _ ≤ (46:ℤ)*(site A i d).p
    have := pay_band A i d l s b
    dsimp only at this
    omega
  apply paid_one ht (cheap_at h.toGood hi d) hn _ (fun _ a => all a z) j y
  intro _
  have := ht.col l s z b
  exact ⟨l,by simp only [atSite];omega⟩

theorem Valid.force208 (h : Valid A n) (hi : live A i) (hn : 191 ≤ n)
    (spread : Spread A i) (small : (site A i d).F l s b ≤ 45*(site A i d).p)
    (j : ℕ) (y z : Bool) :
    (atSite A i d).calc.pass n (phase (atSite A i d) j) y z = (y == s) := by
  exact h.force92 hi hn (l:=l) (b:=b) (by omega) (spread.dir small) j y z

theorem Valid.forced92 (h : Valid A n) (hi : live A i) (hn : 191 ≤ n)
    (small : (entry A i).F l s b ≤ 46*(entry A i).p)
    (bound : ∀ a r, (paySite A i true).F a s r < (paySite A i true).F a (!s) r) :
    solve A n i = s ∧ ∀ d j z, request n (walk A i d) j z = (z == s) := by
  have all (d : Bool) (j : ℕ) (z : Bool) : request n (walk A i d) j z = (z == s) := by
    have eq (a : Bool) : (atSite A i d).calc.pass n (phase (atSite A i d) j) z a =
        (z == s) := by
      cases d
      · exact h.force92 hi hn (d:=false) (l:=b) (b:=l) (s:=s) small (fun u v => by
          rw [pay_flip A i false,pay_flip A i false];exact bound v u) j z a
      · exact h.force92 hi hn (d:=true) (l:=l) (b:=b) (s:=s) small bound j z a
    rw [walk_eq hi d,request,eq,eq];simp
  have yes := h.accepted hi true
  rw [all] at yes
  exact ⟨beq_iff_eq.mp yes,all⟩

theorem Valid.forced208 (h : Valid A n) (hi : live A i) (hn : 191 ≤ n)
    (spread : Spread A i) (small : (entry A i).F l s b ≤ 45*(entry A i).p) :
    solve A n i = s ∧ ∀ d j z, request n (walk A i d) j z = (z == s) := by
  exact h.forced92 hi hn (l:=l) (b:=b) (by omega) (spread small)

theorem Valid.long208 (h : Valid A n) (hi : live A i) (hn : 191 ≤ n)
    (spread : Spread A i) {j : ℕ} {y : Bool}
    (hc : (atSite A i d).calc.Continues n (phase (atSite A i d) j) y) (l s b : Bool) :
    45*(site A i d).p < (site A i d).F l s b := by
  by_contra! low
  exact hc ((h.force208 hi hn spread low j y false).trans (h.force208 hi hn spread low j y true).symm)

end Burnside253.Incoming
end

-- Burnside253/Price72
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Incoming
open Adaptive Descending
variable {A : Chain} {n : ℤ} {i : ℕ} {s d : Bool}

theorem Valid.force72 (h : Valid A n) (hi : live A i) (hn : 188 ≤ n)
    (small : ∀ a b, (site A i d).F a s b ≤ 72*(site A i d).p)
    (j : ℕ) (y z : Bool) :
    (atSite A i d).calc.pass n (phase (atSite A i d) j) y z = (y == s) := by
  have ht := pay_good h.toGood hi d
  have paid (a : Bool) : (paySite A i d).F a s z ≤ 72*(paySite A i d).p := by
    change _ ≤ (72:ℤ)*(site A i d).p
    have := pay_band A i d a s z
    dsimp only at this
    have := small a z
    omega
  have cst := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (paySite A i d).p)
  apply paid_column ht j y
  · intro _
    simp only [atSite,sub_mul]
    have := paid true
    have := paid false
    omega
  · intro _ a
    have low := (ht.sum a s z).1
    have pos := ht.pos
    unfold Site.H at low
    have := paid a
    simp only [atSite]
    omega

theorem Valid.forced72 (h : Valid A n) (hi : live A i) (hn : 188 ≤ n)
    (small : ∀ a b, (entry A i).F a s b ≤ 72*(entry A i).p) :
    solve A n i = s ∧ ∀ d j z, request n (walk A i d) j z = (z == s) := by
  have all (d : Bool) (j : ℕ) (z : Bool) : request n (walk A i d) j z = (z == s) := by
    have eq (a : Bool) : (atSite A i d).calc.pass n (phase (atSite A i d) j) z a =
        (z == s) := by
      cases d
      · exact h.force72 hi hn (d:=false) (s:=s) (fun u v => small v u) j z a
      · exact h.force72 hi hn (d:=true) (s:=s) small j z a
    rw [walk_eq hi d,request,eq,eq];simp
  have yes := h.accepted hi true
  rw [all] at yes
  exact ⟨beq_iff_eq.mp yes,all⟩

#print axioms Valid.forced72
end Burnside253.Incoming
end

-- Burnside253/PriceSecond
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! At the second site of a run with equal periods the clock reads one.
We can therefore compare the two row sums directly. -/
namespace Burnside253.Incoming
open BurnsideOdd Adaptive Descending
variable {A : Chain} {n : ℤ} {i : ℕ}

def FineRow (A : Chain) (i : ℕ) : Prop :=
  ∀ z, (entry A i).F true false z < (entry A i).F false false z + 11*(entry A i).p

/-- A bound on the whole first row, from either a short entry or
a visible following occurrence of the same period. -/
def NarrowCol (A : Chain) (i : ℕ) : Prop :=
  ∀ z, (entry A i).F false false z < 80*(entry A i).p

theorem Valid.narrow_of_short (h : Valid A n) (hi : live A i)
    (small : (entry A i).F false false false < 59*(entry A i).p) :
    NarrowCol A i := by
  intro z
  have col := (h.table i hi true).col false false z false
  simp only [site,↓reduceIte] at col
  omega

theorem Valid.narrow_of_small (h : Valid A n) (hi : live A i)
    (small : (entry A i).F false false false < 64*(entry A i).p)
    (right : (entry A (i+1)).p ≤ (entry A i).p) :
    NarrowCol A i := by
  intro z
  have col := (h.table i hi true).small right false false z false
  simp only [site,↓reduceIte] at col
  omega

theorem Valid.second_low (h : Valid A n) (hi : live A i) (lb : 191 ≤ n)
    (equal : (entry A (i-1)).p = (entry A i).p)
    (small : NarrowCol A i)
    (fine : FineRow A i)
    (s : Bool) : request n (walk A i true) 1 s = (s == false) := by
  let c := atSite A i true
  have cheap : c.a ≤ c.t.p := equal.le
  have tm1 : tm 1 = true := by simpa [tm_zero] using tm_two_mul_add_one 0
  have clock : phase c 1 = true := by rw [phase,ite_eq_left cheap,tm1]
  have ht : c.t.Good n := pay_good h.toGood hi _
  have lower (z : Bool) : c.calc.F false false z < c.calc.F false true z := by
    have col := small z
    change (site A i true).F false false z < 80*(site A i true).p at col
    have raw := fine z
    have band := pay_band A i true false false z
    have band' := pay_band A i true true false z
    dsimp only at band band'
    change (site A i true).F true false z <
      (site A i true).F false false z + 11*(site A i true).p at raw
    have same : c.t = paySite A i true := rfl
    have pe : (site A i true).p = c.t.p := rfl
    rw [←same,pe] at band band'
    rw [pe] at raw col
    have second : c.t.F true false z < 91*c.t.p := by omega
    have bound := mul_le_mul_of_nonneg_right lb (Int.natCast_nonneg c.t.p)
    have sum := (ht.sum false false z).1
    have sum' := (ht.sum true false z).1
    rw [Cell.calc,ite_eq_left cheap]
    simp only [mixed,Bool.not_false,Site.H] at sum sum' ⊢
    omega
  have decide (z : Bool) : c.calc.pass n (phase c 1) s z = (s == false) := by
    have low := lower z
    rw [clock]
    cases s
    · rw [beq_self_eq_true]
      apply (Site.pass_iff _).mpr
      refine ⟨false,?_⟩
      simp only [Site.R,Site.level,↓reduceIte,Bool.not_false]
      omega
    · apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨l,hl⟩ := (Site.pass_iff _).mp yes
      simp only [Site.R,Site.level,↓reduceIte,Bool.not_true,Cell.calc,ite_eq_left cheap,mixed] at hl low
      omega
  rw [walk_eq hi true,request,decide,decide,ite_eq_left rfl]

variable {B : Chain}

theorem Valid.two_equal (h : Valid A n) (hf : Valid B n) (lb : 191 ≤ n)
    (a : live A (i+1)) (b : live B (i+1)) (u : live A (i+2)) (v : live B (i+2))
    (same : atSite A (i+1) true = atSite B (i+1) true)
    (left : (entry A i).p = (entry A (i+1)).p)
    (eq : (entry A (i+2)).p = (entry A (i+1)).p)
    (eq' : (entry B (i+2)).p = (entry B (i+1)).p)
    (small : NarrowCol A (i+2))
    (small' : NarrowCol B (i+2))
    (fine : FineRow A (i+2)) (fine' : FineRow B (i+2))
    (s : Bool) : request n (walk A (i+1) true) 0 s = request n (walk B (i+1) true) 0 s := by
  have clock : tick (atSite A (i+1) true) = 1 := ite_eq_left (And.intro left.le eq.le)
  rw [walk_eq a,walk_eq b,←same,request,request]
  split
  · rfl
  · rw [clock]
    exact (h.second_low u lb eq.symm small fine _).trans (hf.second_low v lb eq'.symm small' fine' _).symm

end Burnside253.Incoming
end

-- Burnside253/PinGap
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # Freezing consecutive unmatched sites

A falling threshold at a site depends on its incoming period. The
outgoing cell of an unmatched neighbour can be frozen to false by
induction along the query ray. -/
namespace Burnside253.Incoming
open Adaptive Descending
variable {A : Chain} {n w : ℤ} {E : ℕ → Prop}

namespace Valid

/-- Exact local test. Only a false outgoing bit is tested if the
outgoing neighbour also belongs to the gap. -/
theorem pin_pass (h : Valid A n) (liveE : ∀ i, E i → live A i)
    (pass : ∀ i, E i → ∀ d k b r, (E (next i d) → r = false) →
      (atSite A i d).calc.pass n (phase (atSite A i d) k) b r = !b) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  have along (d : Bool) (i : ℕ) (e : E i) (k : ℕ) (b : Bool) :
      request n (walk A i d) k b = !b := by
    induction i using WellFounded.induction (measure (fun i => room A i d)).wf generalizing k b with
    | h i ih =>
      have hi := liveE _ e
      rw [walk_eq hi d,request]
      have z := pass i e d k b false (fun _ => rfl)
      by_cases nextE : E (next i d)
      · have lt : room A (next i d) d < room A i d := by
          unfold live at hi
          cases d <;> simp [room,next] <;> omega
        have tail := ih (next i d) lt nextE
        rw [z]
        split
        · rfl
        · next ne =>
          rw [tail]
          cases b <;> cases v : (atSite A i d).calc.pass n (phase (atSite A i d) k) _ true <;>
            simp_all
      · have o := pass i e d k b true (fun a => (nextE a).elim)
        rw [z,o,ite_eq_left rfl]
  intro i e
  have chosen := h.accepted (liveE i e) true
  rw [along _ _ e] at chosen
  exact ⟨by simpa using chosen,fun d => along d i e⟩

private theorem small_paid (h : Valid A n) (hn : 2*w+44 ≤ n) {i : ℕ} {d l r : Bool}
    (hi : live A i) (small : (site A i d).F l false r ≤ w*(entry A i).p) :
    (paySite A i d).F l false r ≤ w*(entry A i).p := by
  have bound := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (entry A i).p)
  rw [add_mul,mul_assoc] at bound
  have := (h.table _ hi d).sum l false r
  have := pay_band A i d l false r
  have ep : (site A i d).p = (entry A i).p := rfl
  simp only [Site.H,ep] at *
  omega

theorem pass_outgoing (h : Valid A n) (hn : 2*w + 44 ≤ n)
    {i k : ℕ} {d b r : Bool} (hi : live A i)
    (small : ∀ l, (site A i d).F l false r ≤ w*(entry A i).p) :
    (atSite A i d).calc.pass n (phase (atSite A i d) k) b r = !b := by
  have bound := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (entry A i).p)
  rw [add_mul,mul_assoc] at bound
  rw [force_column (s:=false) (pay_good h.toGood hi d)]
  · cases b <;> rfl
  · intro _
    have := h.small_paid hn hi (small false)
    have := h.small_paid hn hi (small true)
    change (paySite A i d).F _ _ _ + (paySite A i d).F _ _ _ ≤ (n-44)*(entry A i).p
    rw [sub_mul]
    omega
  · intro _ l
    have := h.small_paid hn hi (small l)
    change 2*(paySite A i d).F _ _ _ ≤ (n-20)*(entry A i).p
    rw [sub_mul]
    omega

theorem pin_outgoing_at (h : Valid A n) (hn : 2*w + 44 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ d l r, (E (next i d) → r = false) →
      (site A i d).F l false r ≤ w*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  apply h.pin_pass liveE
  intro i e d k b r hr
  exact h.pass_outgoing hn (liveE _ e) (fun l => small i e d l r hr)

theorem pin_outgoing (h : Valid A n) (hn : 234 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ d l r, (E (next i d) → r = false) →
      (site A i d).F l false r ≤ 95*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b :=
  h.pin_outgoing_at (w:=95) (by omega) liveE small

theorem pass_row62 (h : Valid A n) (hn : 2*w + 62 ≤ n)
    {i k : ℕ} {d b r : Bool} (hi : live A i)
    (small : ∃ l, (site A i d).F l false r ≤ w*(entry A i).p) :
    (atSite A i d).calc.pass n (phase (atSite A i d) k) b r = !b := by
  have bound := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (site A i d).p)
  rw [add_mul,mul_assoc] at bound
  obtain ⟨l,s⟩ := small
  have t := h.small_paid (w:=w) (by omega) hi s
  have ep : (paySite A i d).p = (site A i d).p := rfl
  change (paySite A i d).F l false r ≤ w*(paySite A i d).p at t
  rw [←ep] at bound
  rw [force_column (s:=false) (pay_good h.toGood hi d)]
  · cases b <;> rfl
  · intro le
    have e : (paySite A i d).F (!l) false r < (paySite A i d).F l false r + 12*(paySite A i d).p :=
      cheap_at h.toGood hi d le (!l) l false r
    change (paySite A i d).F _ _ _ + (paySite A i d).F _ _ _ ≤ (n-44)*(paySite A i d).p
    rw [sub_mul]
    cases l <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
  · intro _ a
    have e := (pay_good h.toGood hi d).row a l false r
    change 2*(paySite A i d).F _ _ _ ≤ (n-20)*(paySite A i d).p
    rw [sub_mul]
    omega

theorem pass_row (h : Valid A n) (hn : 2*w + 68 ≤ n)
    {i k : ℕ} {d b r : Bool} (hi : live A i)
    (small : ∃ l, (site A i d).F l false r ≤ w*(entry A i).p) :
    (atSite A i d).calc.pass n (phase (atSite A i d) k) b r = !b :=
  h.pass_row62 (w:=w) (by omega) hi small

/-- Existence of a single short incoming row suffices. The larger
incoming period uses the central level, the smaller one pays only 12. -/
theorem pin_row_at (h : Valid A n) (hn : 2*w + 68 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ d r, (E (next i d) → r = false) →
      ∃ l, (site A i d).F l false r ≤ w*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  apply h.pin_pass liveE
  intro i e d k b r hr
  exact h.pass_row hn (liveE _ e) (small i e d r hr)

theorem pin_gap_at (h : Valid A n) (hn : 2*w + 68 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ l r, (E (i-1) → l = false) → (E (i+1) → r = false) →
      (entry A i).F l false r ≤ w*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  apply h.pin_row_at hn liveE
  intro i e d r hr
  refine ⟨false,?_⟩
  cases d
  · exact small i e r false hr (fun _ => rfl)
  · exact small i e false r (fun _ => rfl) hr

theorem pin_gap (h : Valid A n) (hn : 258 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ l r, (E (i-1) → l = false) → (E (i+1) → r = false) →
      (entry A i).F l false r ≤ 95*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b :=
  h.pin_gap_at (w:=95) (by omega) liveE small

/-- On a side with an unmatched incoming neighbour only its false
row is known. This is the only side that needs the smaller bound r. -/
theorem pin_mixed_at {r : ℤ} (h : Valid A n) (hn : 2*w+44 ≤ n) (hr : 2*r+68 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ l b, (E (i-1) → l = false) → (E (i+1) → b = false) →
      (entry A i).F l false b ≤ w*(entry A i).p)
    (tight : ∀ i, E i → ∀ d b, E (next i (!d)) → (E (next i d) → b = false) →
      (site A i d).F false false b ≤ r*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  apply h.pin_pass liveE
  intro i e d k s b hb
  by_cases prev : E (next i (!d))
  · exact h.pass_row hr (liveE _ e) ⟨false,tight i e d b prev hb⟩
  apply h.pass_outgoing hn (liveE _ e)
  intro l
  cases d
  · exact small i e b l hb (fun a => (prev a).elim)
  · exact small i e l b (fun a => (prev a).elim) hb

theorem pin_mixed {r : ℤ} (h : Valid A n) (hn : 234 ≤ n) (hr : 2*r+68 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ l b, (E (i-1) → l = false) → (E (i+1) → b = false) →
      (entry A i).F l false b ≤ 95*(entry A i).p)
    (tight : ∀ i, E i → ∀ d b, E (next i (!d)) → (E (next i d) → b = false) →
      (site A i d).F false false b ≤ r*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b :=
  h.pin_mixed_at (w:=95) (by omega) hr liveE small tight

/-- Undirected spelling: at an isolated index use 95, elsewhere r.
The matched side of a pair is allowed to be true. -/
theorem pin_mixed_lr {r : ℤ} (h : Valid A n) (hn : 234 ≤ n) (hr : 2*r+68 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ l b, (E (i-1) → l = false) → (E (i+1) → b = false) →
      (entry A i).F l false b ≤ 95*(entry A i).p)
    (tight : ∀ i, E i → (E (i-1) ∨ E (i+1)) →
      ∀ l b, (E (i-1) → l = false) → (E (i+1) → b = false) →
      (entry A i).F l false b ≤ r*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  apply h.pin_mixed hn hr liveE small
  intro i e d b prev out
  cases d
  · exact tight i e (.inr prev) b false out (fun _ => rfl)
  · exact tight i e (.inl prev) false b (fun _ => rfl) out

theorem pin_isolated (h : Valid A n) (hn : 234 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (isolated : ∀ i, E i → ¬ E (i+1))
    (small : ∀ i, E i → ∀ l r, (E (i-1) → l = false) → (E (i+1) → r = false) →
      (entry A i).F l false r ≤ 95*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  apply h.pin_outgoing hn liveE
  intro i e d l r _
  have right := isolated i e
  have left : ¬ E (i-1) := by
    intro a
    apply isolated _ a
    rw [Nat.sub_add_cancel (liveE _ e).1]
    exact e
  cases d
  · exact small i e r l (fun h => (left h).elim) (fun h => (right h).elim)
  · exact small i e l r (fun h => (left h).elim) (fun h => (right h).elim)

end Valid

/-! The bounds for the response part are sharp under the abstract
table hypotheses alone. These examples do not assert realizability
by marked words. Both have two letters of slack in the lower sum. -/
namespace GapBoundary

def first : Entry := ⟨4,fun _ s _ => if s then 522 else 380,fun _ _ => false,fun _ _ _ => false,false⟩
def second : Entry :=
  ⟨4,fun l s _ => if s then (if l then 475 else 522)
                   else (if l then 427 else 380),fun _ _ => false,fun _ _ _ => false,false⟩

def pair : Chain := [first,second]

private theorem choices {i : ℕ} (hi : live pair i) : i = 1 ∨ i = 2 := by
  have : 1 ≤ i ∧ i ≤ 2 := hi
  omega

theorem pair_valid : Valid pair 245 := by
  refine ⟨⟨?_,?_,by intro i hi;rcases choices hi with rfl|rfl <;> decide⟩⟩
  · intro i hi d
    rcases choices hi with rfl|rfl <;> cases d <;>
      refine ⟨by decide,?_,?_,?_,?_⟩
    all_goals
      first
      | (intro (_ : _ ≤ _) l s b c; cases l <;> cases s <;> cases b <;> cases c <;> decide)
      | (intro l s b c; cases l <;> cases s <;> cases b <;> cases c <;> decide)
      | (intro l s b; cases l <;> cases s <;> cases b <;> decide)
  · intro i hi d no
    rcases choices hi with rfl|rfl <;> cases d
    · exact fun _ _ => rfl
    · exact absurd (by decide) no
    · exact absurd (by decide) no
    · exact fun _ _ => rfl

theorem pair_small (i : ℕ) (hi : live pair i) (l r : Bool)
    (left : live pair (i-1) → l = false) (_right : live pair (i+1) → r = false) :
    (entry pair i).F l false r ≤ 95*(entry pair i).p := by
  rcases choices hi with rfl|rfl
  · exact (by decide : (380:ℤ) ≤ 95*4)
  rw [left (by decide)]
  exact (by decide : (380:ℤ) ≤ 95*4)

theorem pair_obstruction : request 245 (walk pair 2 true) 0 true = true := by
  change request 245 [atSite pair 2 true] 0 true = true
  rw [request,phase]
  simp only [show (atSite pair 2 true).a ≤ (atSite pair 2 true).t.p by decide,
    ↓reduceIte,BurnsideOdd.tm_zero]
  decide

def singleton : Chain := [⟨2,fun _ s _ => if s then 238 else 190,fun _ _ => false,fun _ _ _ => false,false⟩]

theorem singleton_valid : Valid singleton 233 := by
  refine ⟨⟨?_,?_,by
      intro i hi
      obtain rfl : i = 1 := by have : 1 ≤ i ∧ i ≤ 1 := hi; omega
      decide⟩⟩
  · intro i hi d
    have : 1 ≤ i ∧ i ≤ 1 := hi
    obtain rfl : i = 1 := by omega
    cases d <;> refine ⟨by decide,?_,?_,?_,?_⟩
    all_goals
      first
      | (intro (_ : _ ≤ _) l s b c; cases l <;> cases s <;> cases b <;> cases c <;> decide)
      | (intro l s b c; cases l <;> cases s <;> cases b <;> cases c <;> decide)
      | (intro l s b; cases l <;> cases s <;> cases b <;> decide)
  · intro i hi d _
    have : 1 ≤ i ∧ i ≤ 1 := hi
    obtain rfl : i = 1 := by omega
    cases d <;> exact fun _ _ => rfl

theorem singleton_small (i : ℕ) (hi : live singleton i) (d l r : Bool) :
    (site singleton i d).F l false r ≤ 95*(entry singleton i).p := by
  have : 1 ≤ i ∧ i ≤ 1 := hi
  obtain rfl : i = 1 := by omega
  cases d <;> exact (by decide : (190:ℤ) ≤ 95*2)

theorem singleton_obstruction : request 233 (walk singleton 1 true) 0 true = true := by
  change request 233 [atSite singleton 1 true] 0 true = true
  rw [request,phase]
  simp only [show (atSite singleton 1 true).a ≤ (atSite singleton 1 true).t.p by decide,
    ↓reduceIte,BurnsideOdd.tm_zero]
  decide

end GapBoundary
end Burnside253.Incoming
end

-- Burnside253/Pin231Weak
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # Unmatched labels seen only across edges with a nonconstant table

A silent edge already stops a request in the preceding table. Its
successor needs no restriction on requests from that direction. -/

namespace Burnside253.Incoming
open Adaptive Descending
variable {A : Chain} {n : ℤ} {i : ℕ} {d : Bool} {R : ℕ → ℕ → Prop}

def WeakPinned (A : Chain) (n : ℤ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ i, live A i → (∀ j, ¬R i j) → solve A n i = false ∧
    ∀ d, ¬silent A i (!d) → ∀ k b, request n (walk A i d) k b = !b

theorem not_silent_back (hi : live A i) (edge : ¬silent A i d) :
    ¬silent A (next i d) (!d) := by
  have pos := hi.1
  have back : next (next i d) (!d) = i := by
    cases d <;> simp [next]
    omega
  unfold silent
  rw [back,Bool.not_not]
  rintro (no|⟨out,inc⟩)
  · exact no hi
  · exact edge (.inr ⟨inc,out⟩)

namespace Valid

theorem quiet_solve (h : Valid A n) (hn : 229 ≤ n) (hi : live A i)
    (l : silent A i false) (r : silent A i true)
    (small : (entry A i).F false false false ≤ 94*(entry A i).p) :
    solve A n i = false := by
  obtain ⟨a,b,best⟩ := h.best hi
  unfold Best at best
  have ha := best.left
  have hb := best.right
  simp [allow,l] at ha
  simp [allow,r] at hb
  subst a b
  have bound := best.low false best.left false best.right false
  rw [pay_unchanged h.toGood hi (by omega)] at bound
  have ht := h.table i hi true
  have sum := (ht.sum false false false).1
  have hn' := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (entry A i).p)
  apply Bool.eq_false_iff.mpr
  intro yes
  simp only [site,yes,Site.H,Bool.not_false,↓reduceIte] at bound sum
  omega

theorem weak_pin_pass (h : Valid A n) (hn : 229 ≤ n)
    (pass : ∀ i, live A i → (∀ j, ¬R i j) → ∀ d, ¬silent A i (!d) →
      ∀ k b r, ((∀ j, ¬R (next i d) j) → r = false) →
      (atSite A i d).calc.pass n (phase (atSite A i d) k) b r = !b)
    (low : ∀ i, live A i → (∀ j, ¬R i j) → silent A i false → silent A i true →
      (entry A i).F false false false ≤ 94*(entry A i).p) :
    WeakPinned A n R := by
  have along (d : Bool) (i : ℕ) (hi : live A i) (e : ∀ j, ¬R i j)
      (inc : ¬silent A i (!d)) (k : ℕ) (b : Bool) :
      request n (walk A i d) k b = !b := by
    induction i using WellFounded.induction (measure (fun i => room A i d)).wf generalizing k b with
    | h i ih =>
      rw [walk_eq hi d,request]
      have z := pass i hi e d inc k b false (fun _ => rfl)
      by_cases quiet : silent A i d
      · have eq : (atSite A i d).calc.pass n (phase (atSite A i d) k) b false =
            (atSite A i d).calc.pass n (phase (atSite A i d) k) b true := by
          exact calc_flat (fun l z => pay_quiet h.toGood hi quiet l z false true) _ _
        rw [ite_eq_left eq,z]
      by_cases prev : ∀ j, ¬R (next i d) j
      · have liveN : live A (next i d) := by
          by_contra off
          exact quiet (.inl off)
        have lt : room A (next i d) d < room A i d := by
          unfold live at hi
          cases d <;> simp [room,next] <;> omega
        have tail := ih _ lt liveN prev (not_silent_back hi quiet)
        rw [z]
        split
        · rfl
        · next ne =>
          rw [tail]
          cases b <;> cases v : (atSite A i d).calc.pass n (phase (atSite A i d) k) _ true <;>
            simp_all
      · have o := pass i hi e d inc k b true (fun a => (prev a).elim)
        rw [z,o,ite_eq_left rfl]
  intro i hi e
  refine ⟨?_,fun d => along d i hi e⟩
  have fromSide (d : Bool) (inc : ¬silent A i (!d)) : solve A n i = false := by
    have yes := h.accepted hi d
    rw [along d i hi e inc] at yes
    simpa using yes
  by_cases left : silent A i false
  · by_cases right : silent A i true
    · exact h.quiet_solve hn hi left right (low i hi e left right)
    · exact fromSide false right
  · exact fromSide true left

end Valid
end Burnside253.Incoming
end

-- Burnside253/IncomingShort
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # A query starting at counter zero stops within two copies

Unlike a general factor of Thue–Morse, the prefix cannot be a square.
The ordered cells of one period give a positive counter increment d.
If the query passes twice through them, the continuing tables at the
advances force a square prefix of length 2*d. -/

namespace Burnside253.Incoming
open BurnsideOdd Adaptive Descending
variable {k : ℕ} {T : ℕ → Cell} {n : ℤ}

/-- An odd period would translate the equal pair at 1 and 2 to
an even position, where consecutive values are always opposite. -/
theorem no_square_prefix (d : ℕ) (hd : 0 < d) (sq : ∀ j, j < d → tm j = tm (j+d)) :
    False := by
  induction d using Nat.strongRecOn with
  | _ d ih =>
    obtain ⟨r, rfl | rfl⟩ : ∃ r, d = 2*r ∨ d = 2*r+1 := ⟨d/2,by omega⟩
    · apply ih r (by omega) (by omega)
      intro j hj
      have eq := sq (2*j) (by omega)
      rw [← Nat.mul_add,tm_two_mul,tm_two_mul] at eq
      exact eq
    · by_cases zero : r = 0
      · subst r
        have := odd_of_tm_eq_succ (k:=0) (sq 0 (by omega))
        omega
      · have eq : tm (1+(2*r+1)) = tm (1+(2*r+1)+1) := by
          rw [show 1+(2*r+1)+1 = 2+(2*r+1) by omega,
            ← sq 1 (by omega),← sq 2 (by omega)]
          exact (tm_two_mul 1).symm
        have := odd_of_tm_eq_succ eq
        omega

private theorem first_tick {j m : ℕ} (hj : j < idx T 0 m) :
    ∃ i, i < m ∧ idx T 0 i = j ∧
      (T i).a ≤ (T i).t.p ∧ (T i).t.q ≤ (T i).t.p := by
  induction m with
  | zero => simp [idx] at hj
  | succ m ih =>
    by_cases h : j < idx T 0 m
    · obtain ⟨i,lt,eq,le⟩ := ih h
      exact ⟨i,by omega,eq,le⟩
    · refine ⟨m,by omega,?_⟩
      rw [idx,tick] at hj
      split at hj <;> omega

theorem no_two (hk : 0 < k) (same : ∀ i, i < k → T (i+k) = T i)
    (linked : Linked T k) (good : ∀ i, i < k → (T i).t.Good n)
    (cont : ∀ i, i < 2*k → ∃ s, (T i).calc.Continues n (phase (T i) (idx T 0 i)) s) :
    False := by
  have he := same 0 hk
  rw [Nat.zero_add] at he
  have pos : 0 < idx T 0 k := advances hk he linked (J:=idx T 0) (fun _ _ => rfl)
  have shift : ∀ i, i ≤ k → idx T 0 (i+k) = idx T 0 i + idx T 0 k := by
    intro i
    induction i with
    | zero => simp [idx]
    | succ i ih =>
      intro hi
      rw [show i+1+k = i+k+1 by omega,idx,idx,same i hi,ih (by omega)]
      omega
  apply no_square_prefix _ pos
  intro j hj
  obtain ⟨i,hi,eq,ha,hq⟩ := first_tick hj
  obtain ⟨s,hc⟩ := cont i (by omega)
  obtain ⟨s',hc'⟩ := cont (i+k) (by omega)
  rw [same i hi,shift i hi.le] at hc'
  simp only [phase,ha,↓reduceIte,eq] at hc hc'
  exact Site.unique (good_calc (good i hi)) (small_calc hq) hc hc'

theorem independent_two (hk : 0 < k) (same : ∀ i, i < k → T (i+k) = T i)
    (linked : Linked T k) (good : ∀ i, i < k → (T i).t.Good n)
    (left right : List Cell) (s : Bool) :
    request n (seg T 0 (2*k) ++ left) 0 s =
    request n (seg T 0 (2*k) ++ right) 0 s := by
  by_contra h
  exact no_two hk same linked good fun i hi =>
    continues_of_ne (a:=0) (j:=0) h i (Nat.zero_le i) (by omega)

theorem independent_short (hk : 0 < k) (same : ∀ i, i < 2*k-1 → T (i+k) = T i)
    (linked : Linked T k) (good : ∀ i, i < 2*k-1 → (T i).t.Good n)
    (left right : List Cell) (s : Bool) :
    request n (seg T 0 (3*k-1) ++ left) 0 s =
    request n (seg T 0 (3*k-1) ++ right) 0 s := by
  by_contra h
  apply no_two hk (fun i hi => same i (by omega)) linked (fun i hi => good i (by omega))
  exact fun i hi => continues_of_ne (a:=0) (j:=0) h i (Nat.zero_le i) (by omega)

variable {A B : Chain} {d e : Bool}

theorem segment_at (z : ℕ → ℕ) (F : ℕ → Cell) (a m : ℕ)
    (succ : ∀ t, a ≤ t → t+1 < a+m → z (t+1) = next (z t) d)
    (present : ∀ t, a ≤ t → t < a+m → live A (z t) ∧ atSite A (z t) d = F t) :
    ∃ tail, walk A (z a) d = seg F a m ++ tail := by
  induction m generalizing a with
  | zero => exact ⟨_,by rw [seg,List.nil_append]⟩
  | succ m ih =>
    obtain ⟨ha,eq⟩ := present a le_rfl (by omega)
    by_cases zero : m = 0
    · subst m
      exact ⟨walk A (next (z a) d) d,by rw [walk_eq ha,eq,seg,seg];rfl⟩
    obtain ⟨tail,h⟩ := ih (a+1) (fun t l u => succ t (by omega) (by omega))
      (fun t l u => present t (by omega) (by omega))
    exact ⟨tail,by rw [walk_eq ha,eq,← succ a le_rfl (by omega),h,seg,List.cons_append]⟩

/-- Index zero here denotes the first cell queried. Only consecutive edges
inside the two matching blocks are required. The two directions may differ. -/
theorem Valid.request_two_from (h : Valid A n) (hk : 0 < k) (z w : ℕ → ℕ)
    (sz : ∀ t, t+1 < 2*k → z (t+1) = next (z t) d)
    (sw : ∀ t, t+1 < 2*k → w (t+1) = next (w t) e)
    (agree : ∀ t, t < 2*k → live A (z t) ∧ live B (w t) ∧ atSite A (z t) d = atSite B (w t) e)
    (per : ∀ t, t < k → atSite A (z (t+k)) d = atSite A (z t) d) (s : Bool) :
    request n (walk A (z 0) d) 0 s = request n (walk B (w 0) e) 0 s := by
  let F := fun t => atSite A (z t) d
  have linked : Linked F k := by
    intro t ht
    have step := sz t (by omega)
    have pos := (agree t (by omega)).1.1
    have back : next (z (t+1)) (!d) = z t := by
      rw [step]
      cases d <;> simp [next]
      omega
    change (entry A (next (z t) d)).p = (entry A (z (t+1))).p ∧
      (entry A (next (z (t+1)) (!d))).p = (entry A (z t)).p
    rw [back,step]
    exact ⟨rfl,rfl⟩
  have good : ∀ t, t < k → (F t).t.Good n :=
    fun t ht => pay_good h.toGood (agree t (by omega)).1 d
  obtain ⟨left,l⟩ := segment_at (A:=A) (d:=d) z F 0 (2*k)
    (fun t _ u => sz t (by omega)) (fun t _ u => ⟨(agree t (by omega)).1,rfl⟩)
  obtain ⟨right,r⟩ := segment_at (A:=B) (d:=e) w F 0 (2*k)
    (fun t _ u => sw t (by omega)) (by
      intro t _ u
      obtain ⟨_,hb,eq⟩ := agree t (by omega)
      exact ⟨hb,eq.symm⟩)
  rw [l,r]
  exact independent_two hk per linked good left right s

/-- Index zero is the head. No equality or liveness assumption on the
head itself is needed, only on cells 1 through 2*k. -/
theorem Valid.request_two (h : Valid A n) (hk : 0 < k) (z w : ℕ → ℕ)
    (sz : ∀ t, t < 2*k → z (t+1) = next (z t) d)
    (sw : ∀ t, t < 2*k → w (t+1) = next (w t) e)
    (agree : ∀ t, 0 < t → t ≤ 2*k → live A (z t) ∧ live B (w t) ∧
      atSite A (z t) d = atSite B (w t) e)
    (per : ∀ t, 0 < t → t ≤ k → atSite A (z (t+k)) d = atSite A (z t) d) (s : Bool) :
    request n (walk A (next (z 0) d) d) 0 s = request n (walk B (next (w 0) e) e) 0 s := by
  rw [← sz 0 (by omega),← sw 0 (by omega)]
  apply h.request_two_from hk (fun t => z (t+1)) (fun t => w (t+1))
    (fun t ht => sz _ ht) (fun t ht => sw _ ht) (fun t ht => agree (t+1) (by omega) ht)
  intro t ht
  rw [show t+k+1 = t+1+k by omega]
  exact per (t+1) (by omega) ht

theorem Valid.request_short (h : Valid A n) (hk : 0 < k) (z w : ℕ → ℕ)
    (sz : ∀ t, t < 3*k-1 → z (t+1) = next (z t) d)
    (sw : ∀ t, t < 3*k-1 → w (t+1) = next (w t) e)
    (agree : ∀ t, 0 < t → t < 3*k → live A (z t) ∧ live B (w t) ∧
      atSite A (z t) d = atSite B (w t) e)
    (per : ∀ t, 0 < t → t < 2*k → atSite A (z (t+k)) d = atSite A (z t) d) (s : Bool) :
    request n (walk A (next (z 0) d) d) 0 s = request n (walk B (next (w 0) e) e) 0 s :=
  h.request_two hk z w (fun t ht => sz _ (by omega)) (fun t ht => sw _ (by omega))
    (fun t lo hi => agree _ lo (by omega)) (fun t lo hi => per _ lo (by omega)) s

end Burnside253.Incoming
end

-- Burnside253/StrictOverlap
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Fine–Wilf at the actual phases of two selected streams. -/
namespace Burnside253.Geometry
open BurnsideOdd Burnside253.Paths Burnside253.Windows

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {x y : Line (Fin m × Bool)} {s u : ℕ}

theorem next_phase (hx : (nextRoots T hn).family.current x) (s : ℕ) :
    ∃ a, Selection.Root T k a ∧ a.length = x.p ∧
      ∀ i, pw a i = some (x.letter (s+i)) := by
  obtain ⟨b,hb,r,rfl⟩ := hx
  change Selection.Root T k b at hb
  refine ⟨b.rotate (r+s),hb.rotate hn le_rfl _,List.length_rotate _ _,?_⟩
  intro i
  rw [Sec72.pw_rotate,lineOf_pw,show i+(r+s) = r+(s+i) by omega]

theorem next_common_prefix (hx : (nextRoots T hn).family.current x)
    (hy : (nextRoots T hn).family.current y) (ne : x ≠ y) (h : Match x y s u) :
    ∃ a b c : Wd m, Selection.Root T k a ∧ Selection.Root T k b ∧ a ≠ b ∧
      a.length = x.p ∧ b.length = y.p ∧ c.length = u ∧
      c <+: (List.replicate c.length a).flatten ∧
      c <+: (List.replicate c.length b).flatten := by
  obtain ⟨a,ha,la,pa⟩ := next_phase hx s
  obtain ⟨b,hb,lb,pb⟩ := next_phase hy s
  let c := (List.range u).map (fun i => x.letter (s+i))
  have lc : c.length = u := by simp [c]
  have atc (i : ℕ) (hi : i < c.length) : c[i]? = some (x.letter (s+i)) := by
    rw [List.getElem?_eq_getElem hi]
    simp [c]
  refine ⟨a,b,c,ha,hb,?_,la,lb,lc,?_,?_⟩
  · rintro rfl
    apply ne
    apply eq_of_tail (s:=s)
    intro i hi
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact Option.some.inj ((pa d).symm.trans (pb d))
  · exact prefix_pow_of_letters ha.prim.length_pos (fun i hi => (atc i hi).trans (pa i).symm)
  · apply prefix_pow_of_letters hb.prim.length_pos
    intro i hi
    rw [atc i hi,pb,h _ (by omega) (by omega)]

theorem next_overlap (hx : (nextRoots T hn).family.current x)
    (hy : (nextRoots T hn).family.current y) (ne : x ≠ y) (h : Match x y s u) :
    u + Nat.gcd x.p y.p < x.p+y.p := by
  obtain ⟨a,b,c,ha,hb,diff,la,lb,lc,pa,pb⟩ := next_common_prefix hx hy ne h
  rw [← la,← lb,← lc]
  rcases le_total a.length b.length with le|le
  · have := (Selection.same_overlap ha hb diff le pa pb).2
    omega
  · have := (Selection.same_overlap hb ha diff.symm le pb pa).2
    rw [Nat.gcd_comm]
    omega

theorem next_overlap_letters (hx : (nextRoots T hn).family.current x)
    (hy : (nextRoots T hn).family.current y) (ne : x ≠ y) (h : Match x y s u)
    (le : x.p ≤ y.p) :
    u + min 2 (x.p-1) < 11*x.p := by
  obtain ⟨a,b,c,ha,hb,diff,la,lb,lc,pa,pb⟩ := next_common_prefix hx hy ne h
  rw [← la,← lc]
  exact Selection.same_overlap_letters ha hb diff (by omega) pa pb

end Burnside253.Geometry
end

-- Burnside253/BridgeAction
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A partial chart with actions checked only at pairs of admissible
endpoints. For commutation we need the four corners of one rectangle
per point. The inverse test uses only one two-step backtrack. -/
namespace Burnside253.Action
open BurnsideOdd First
variable {m n k : ℕ} {R : ℕ∞} {Q : Type}
local notation "Letter" => Fin m × Bool

structure PartialChart (m : ℕ) (Q : Type) where
  F : Wd m → Q
  L : (Fin m × Bool) → Q → Q
  R : (Fin m × Bool) → Q → Q
  ok : Wd m → Prop
  left : ∀ A, ok A → ∀ x, ok (x::A) → L x (F A) = F (x::A)
  right : ∀ A, ok A → ∀ x, ok (A++[x]) → R x (F A) = F (A++[x])
  letter_ok : ∀ x, ok [x]
  free : ∀ A B, FreeGroup.mk A = FreeGroup.mk B → F A = F B
  cover : ∀ q, ∃ A, F A = q ∧ Readable ok A ∧
    ∀ x, ok (x::A) ∧ ok (li x::x::A) ∧ ok (A++[x]) ∧ ∀ y, ok (x::A++[y])

namespace PartialChart
variable (C : PartialChart m Q)

theorem undo (x : Letter) (q : Q) : C.L (li x) (C.L x q) = q := by
  obtain ⟨A,rfl,h,adj⟩ := C.cover q
  rw [C.left A (h _ (List.prefix_refl A)) x (adj x).1,
      C.left (x::A) (adj x).1 _ (adj x).2.1]
  apply C.free
  change FreeGroup.mk (FreeGroup.invRev [x] ++ ([x] ++ A)) = _
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, inv_mul_cancel_left]

theorem commute (x y : Letter) (q : Q) : C.L x (C.R y q) = C.R y (C.L x q) := by
  obtain ⟨A,rfl,h,adj⟩ := C.cover q
  have ok := h A (List.prefix_refl A)
  rw [C.right _ ok _ (adj y).2.2.1, C.left A ok _ (adj x).1,
    C.left (A++[y]) (adj y).2.2.1 _ ((adj x).2.2.2 y),
    C.right _ (adj x).1 _ ((adj x).2.2.2 y)]
  rfl

def perm (x : Letter) : Equiv.Perm Q where
  toFun := C.L x
  invFun := C.L (li x)
  left_inv := C.undo x
  right_inv q := by simpa only [li_li] using C.undo (li x) q

noncomputable def act : FreeGroup (Fin m) →* Equiv.Perm Q :=
  FreeGroup.lift (fun i => C.perm (i,true))

theorem letter (x : Letter) (q : Q) :
    C.act (FreeGroup.mk [x]) q = C.L x q := by
  rw [act,FreeGroup.lift_mk,List.map_singleton,List.prod_singleton]
  obtain ⟨_,b⟩ := x
  cases b <;> rfl

theorem act_cons (x : Letter) (A : Wd m) (q : Q) :
    C.act (FreeGroup.mk (x::A)) q = C.L x (C.act (FreeGroup.mk A) q) := by
  rw [show x :: A = [x] ++ A from rfl, ← FreeGroup.mul_mk,map_mul,
    Equiv.Perm.mul_apply, C.letter]

theorem comm_word (A : Wd m) (y : Letter) (q : Q) :
    C.act (FreeGroup.mk A) (C.R y q) = C.R y (C.act (FreeGroup.mk A) q) := by
  induction A with
  | nil => rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl, map_one]; rfl
  | cons x A ih => rw [C.act_cons, C.act_cons, ih, C.commute]

noncomputable def eval (A : Wd m) := C.act (FreeGroup.mk A) (C.F [])

theorem eval_nil : C.eval [] = C.F [] := by
  unfold eval
  rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl,map_one]; rfl

theorem act_snoc (A : Wd m) (x : Letter) :
    C.eval (A ++ [x]) = C.R x (C.eval A) := by
  have e := C.right [] (by
    obtain ⟨V,_,h,_⟩ := C.cover (C.F [])
    exact h [] List.nil_prefix) x (C.letter_ok x)
  have l := C.left [] (by
    obtain ⟨V,_,h,_⟩ := C.cover (C.F [])
    exact h [] List.nil_prefix) x (C.letter_ok x)
  unfold eval
  rw [← FreeGroup.mul_mk,map_mul,Equiv.Perm.mul_apply,C.letter,l]
  exact (congrArg (C.act (FreeGroup.mk A)) e.symm).trans (C.comm_word A x _)

theorem read (A : Wd m) (h : Readable C.ok A) : C.eval A = C.F A := by
  induction A using List.reverseRecOn with
  | nil => exact C.eval_nil
  | append_singleton A x ih =>
    have pre := List.prefix_append A [x]
    rw [C.act_snoc, ih (fun _ hp => h _ (hp.trans pre)), C.right _ (h A pre) x (h _ (List.prefix_refl _))]

theorem test (W : Wd m) (he : C.eval W = C.F []) :
    C.act (FreeGroup.mk W) = 1 := by
  ext q
  obtain ⟨A,rfl,h,-⟩ := C.cover q
  change C.act (FreeGroup.mk W) (C.F A) = C.F A
  rw [← C.read A h]
  clear h
  induction A using List.reverseRecOn with
  | nil => rw [C.eval_nil]; exact he
  | append_singleton A x ih => rw [C.act_snoc, C.comm_word, ih]

def Split (W : Wd m) : Prop :=
  ∃ P S : Wd m, W = P ++ S ∧ Readable C.ok P ∧ Readable C.ok (FreeGroup.invRev S) ∧
     C.F P = C.F (FreeGroup.invRev S)

theorem kill {W : Wd m} (hw : C.Split W) : C.act (FreeGroup.mk W) = 1 := by
  obtain ⟨P,S,rfl,hP,hS,e⟩ := hw
  have eq : C.eval P = C.eval (FreeGroup.invRev S) :=
    (C.read P hP).trans (e.trans (C.read _ hS).symm)
  have r : C.eval (S ++ P) = C.F [] := by
    unfold eval at *
    rw [← FreeGroup.mul_mk,map_mul,Equiv.Perm.mul_apply,eq,← FreeGroup.inv_mk,map_inv]
    exact Equiv.apply_symm_apply (C.act (FreeGroup.mk S)) _
  have h := C.test _ r
  rw [← FreeGroup.mul_mk,map_mul] at h ⊢
  exact mul_eq_one_comm.mp h

variable (U : Tower m n 10 0 R)

def Checks (k : ℕ) : Prop := ∀ j, j ≤ k → ∀ W ∈ U.Rel j, C.Split W

theorem factors (h : C.Checks U k) : U.N k ≤ C.act.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨W,⟨j,hj,hw⟩,rfl⟩
  exact C.kill (h j hj W hw)

theorem agree (h : C.Checks U k) {A B : Wd m} (e : U.cls k A = U.cls k B) :
    C.eval A = C.eval B := by
  have he : (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ U.N k := QuotientGroup.eq.mp e
  have he' := MonoidHom.mem_ker.mp (C.factors U h he)
  rw [map_mul,map_inv,inv_mul_eq_one] at he'
  unfold eval
  rw [he']

variable (val : Q → Wd m)
def Sound (k : ℕ) : Prop := ∀ A, C.ok A → U.cls k (val (C.F A)) = U.cls k A

theorem correct (h : C.Sound U val k) (A : Wd m) :
    U.cls k (val (C.eval A)) = U.cls k A := by
  induction A with
  | nil =>
    rw [C.eval_nil]
    obtain ⟨V,_,r,_⟩ := C.cover (C.F [])
    exact h [] (r [] List.nil_prefix)
  | cons x A ih =>
    obtain ⟨B,hB,r,a⟩ := C.cover (C.eval A)
    have h0 := r B (List.prefix_refl _)
    have e : U.cls k B = U.cls k A := (h _ h0).symm.trans (by rw [hB]; exact ih)
    have e' : C.eval (x::A) = C.F (x::B) := by
      rw [show C.eval (x::A) = C.L x (C.eval A) from C.act_cons x A _, ← hB, C.left B h0 x (a x).1]
    rw [e',h _ (a x).1,show x :: B = [x]++B from rfl,show x :: A = [x]++A from rfl,
      U.cls_append, U.cls_append k [x] A, e]

end PartialChart
section Checks
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry
variable {m n k : ℕ} {Q : Type} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
variable (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
variable {a W P S A : Wd m}

include hn sel in
theorem partial_half_read {C : PartialChart m Q} (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (ha : Selection.Root T k a) (hin : P <:+: (List.replicate n a).flatten)
    (short : 2*P.length ≤ (n+1)*a.length) : Readable C.ok P := by
  intro V h
  exact ok _ (half_bound T D hn sel ha (h.isInfix.trans hin) (by have := h.length_le; omega))

/-- F is unchanged by insertion of the inverse relator at an anchor
of at least (n-41)/2 periods between two words in the core. -/
def PartialAnchored (C : PartialChart m Q) : Prop :=
  ∀ (G V Y Z b : Wd m), Selection.Root T k b →
    V <+: (List.replicate n b).flatten → (n-41)*b.length ≤ 2*V.length →
    Core T D (G++V++Y) → Core T D Z →
    T.can k (G ++ FreeGroup.invRev (List.replicate n b).flatten ++ V ++ Y) = Z →
    C.F (G++V++Y) = C.F Z

include hn sel in
theorem partial_selected_split {C : PartialChart m Q} (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (old : ∀ Z, C.F Z = C.F (T.can k Z)) (turn : PartialAnchored T D C)
    (ha : Selection.Root T k a) : C.Split (List.replicate n a).flatten := by
  let W := (List.replicate n a).flatten
  let P := W.take (W.length/2)
  let S := W.drop (W.length/2)
  have e : (List.replicate n a).flatten = P++S := (List.take_append_drop _ _).symm
  have lens : n*a.length ≤ 2*P.length + a.length ∧
      2*P.length ≤ (n+1)*a.length ∧ 2*(FreeGroup.invRev S).length ≤ (n+1)*(FreeGroup.invRev a).length := by
    have := ha.prim.length_pos
    simp only [P,S,W,List.length_take,List.length_drop,FreeGroup.invRev_length,
      length_flatten_replicate,Nat.add_mul,one_mul]
    omega
  have hp : P <:+: (List.replicate n a).flatten := ⟨[],S,e.symm⟩
  have hs : FreeGroup.invRev S <:+: (List.replicate n (FreeGroup.invRev a)).flatten := by
    rw [← S41.invRev_pow,e,FreeGroup.invRev_append]
    exact List.infix_append_left
  have hi := ha.inverse le_rfl
  refine ⟨P,S,e,partial_half_read T D hn sel ok ha hp lens.2.1, partial_half_read T D hn sel ok hi hs lens.2.2,?_⟩
  obtain ⟨B,V,X,G,Y,hP,hG,hB,hv⟩ := anchor T D hn sel ha e lens.1
  have hrot : V++X++S++B ∈ Selection.nextRel T k := by
    have w : W ∈ (setData T D).Rel (k+1) := by rw [setData_rel_succ,sel]; exact ⟨a,ha,rfl⟩
    have step := (selected_ih3 T D (by omega) sel).2.1 W w B.length
    have ew : W = B ++ (V++X++S) := by
      unfold W; rw [e,hP]; simp only [List.append_assoc]
    rw [ew,List.rotate_append_length_eq,setData_rel_succ,sel] at step
    exact step
  obtain ⟨b,hb,eb⟩ := hrot
  have eq : b.length = a.length := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
    have r := congrArg List.length eb
    have q := congrArg List.length e
    rw [hP] at q
    simp only [List.length_append,length_flatten_replicate] at r q
    omega
  have hV : V <+: (List.replicate n b).flatten :=
    ⟨X++S++B, by rw [← eb];simp only [List.append_assoc]⟩
  have hc := half_bound T D hn sel ha hp lens.2.1
  rw [old P,old (FreeGroup.invRev S),hG]
  rw [hG] at hc
  apply turn G V Y _ b hb hV (by rw [eq]; exact hv) hc (half_bound T D hn sel hi hs lens.2.2)
  apply (T.toTower.cls_eq_iff le_rfl).mp
  have tail : T.toTower.cls k V * T.toTower.cls k Y =
      T.toTower.cls k V * T.toTower.cls k X := by
    have h := T.toTower.cls_can le_rfl P
    rw [hG,hP] at h
    simp only [T.toTower.cls_append,hB,mul_assoc] at h
    exact mul_left_cancel h
  rw [← eb]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev,hB,mul_assoc,tail]
  group

end Checks
section Old
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry
variable {m n k i r q : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) {A a X Y : Wd m}

variable (hn : 188 ≤ n)
variable (D : RankData m) (sel : D.Rel = Selection.nextRel T k)
    (hs : Selection.UpTo T k) {Q : Type} {C : PartialChart m Q}

include hn sel hs in
theorem partial_prior_read (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (hi : i < k) (ha : (List.replicate n a).flatten ∈ T.Rel (i+1))
    (hin : X <:+: (List.replicate n a).flatten)
    (short : 2*X.length ≤ (n+1)*a.length) : Readable C.ok X := by
  intro V hv
  have ar : a ∈ Rt (setData T D).toTower (i+1) := by
    change (List.replicate n a).flatten ∈ (setData T D).Rel (i+1)
    rwa [setData_rel_of_le T D hi]
  have bd := old_half_bound (setData T D) hn (full_lists T hn D sel hs) hi ar
    (hv.isInfix.trans hin) (by have := hv.length_le;omega)
  rw [setData_can_of_le T D le_rfl, rt_eq T D] at bd
  exact ok V ⟨T.toTower.can_mem _ le_rfl _,bd.mono (by omega)⟩

include hn sel hs in
theorem partial_all_checks (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (old : ∀ Z, C.F Z = C.F (T.can k Z)) (turn : PartialAnchored T D C) :
    C.Checks (setData T D).toTower (k+1) := by
  intro j hj W hw
  rcases Nat.eq_or_lt_of_le hj with e|lt
  · subst j
    rw [setData_rel_succ,sel] at hw
    obtain ⟨a,ha,rfl⟩ := hw
    exact partial_selected_split T D (by omega) sel ok old turn ha
  rw [setData_rel_of_le T D (show j ≤ k by omega)] at hw
  cases j with
  | zero =>
    rw [T.ih3_zero] at hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    have emp : Readable C.ok [] := by
      intro V hv
      obtain rfl := List.eq_nil_of_prefix_nil hv
      obtain ⟨Z,_,r,_⟩ := C.cover (C.F [])
      exact r _ List.nil_prefix
    exact ⟨[],[],rfl,emp,emp,rfl⟩
  | succ i =>
    have hi : i < k := by omega
    obtain ⟨a,pa,_,e⟩ := T.ih3_pow (i+1) (rk_mono hi le_rfl) (by omega) W hw
    subst W
    let W := (List.replicate n a).flatten
    let P := W.take (W.length/2)
    let S := W.drop (W.length/2)
    have e : (List.replicate n a).flatten = P++S := (List.take_append_drop _ _).symm
    have leng : 2*P.length ≤ (n+1)*a.length ∧
        2*(FreeGroup.invRev S).length ≤ (n+1)*(FreeGroup.invRev a).length := by
      have := pa.length_pos
      simp only [P,S,W,List.length_take,List.length_drop,FreeGroup.invRev_length,
        length_flatten_replicate,Nat.add_mul,one_mul]
      omega
    have hInv := T.ih3_inv _ (rk_mono hi le_rfl) _ hw
    rw [S41.invRev_pow] at hInv
    have his : FreeGroup.invRev S <:+: (List.replicate n (FreeGroup.invRev a)).flatten := by
      rw [← S41.invRev_pow,e,FreeGroup.invRev_append]
      exact List.infix_append_left
    refine ⟨P,S,e,partial_prior_read T hn D sel hs ok hi hw ⟨[],S,e.symm⟩ leng.1,
      partial_prior_read T hn D sel hs ok hi hInv his leng.2,?_⟩
    have hcls : T.toTower.cls k (List.replicate n a).flatten = 1 := by
      apply (T.toTower.cls_eq_one_iff _ _).mpr
      exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨i+1,hi,hw⟩)
    rw [e,T.toTower.cls_append] at hcls
    rw [old P,old (FreeGroup.invRev S)]
    apply congrArg C.F
    apply (T.toTower.cls_eq_iff le_rfl).mp
    rw [T.toTower.cls_invRev]
    exact eq_inv_of_mul_eq_one_left hcls

end Old
end Burnside253.Action
end

-- Burnside253/PairScript
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # One output and three retained vertices

The edit trace records raw insertions. Equality of OLD vertices is all
that is needed at translates 0, 1 and 10 of a single marker. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n i t : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
variable {a b V H X D : Wd m}

/-- No old reductions are imposed between insertions. -/
inductive Trace (S : Set (Wd m)) : Wd m → Wd m → Prop where
  | text (U) : Trace S U U
  | insert {U} (h : U ∈ S) : Trace S [] (FreeGroup.invRev U)
  | append {L U V W} : Trace S L U → Trace S V W → Trace S (L++V) (U++W)

theorem Trace.atRoot (h3 : T.IH3At (i+1)) (hb : b ∈ Rt T (i+1)) (phase : ℕ) :
    Trace (T.Rel (i+1)) []
      (FreeGroup.invRev (List.replicate n (b.rotate phase)).flatten) :=
  Trace.insert (rt_rot T h3 b hb phase)

theorem Trace.power {S : Set (Wd m)} (path : Trace S a V) (j : ℕ) :
    Trace S (List.replicate j a).flatten (List.replicate j V).flatten := by
  induction j with
  | zero => exact .text []
  | succ j ih =>
    rw [List.replicate_succ,List.flatten_cons,List.replicate_succ,List.flatten_cons]
    exact .append path ih

theorem Trace.value (h : Trace (T.Rel (i+1)) a V) :
    T.cls (i+1) V = T.cls (i+1) a := by
  induction h with
  | text => rfl
  | @insert U hu =>
    have e : T.cls (i+1) U = 1 := (T.cls_eq_one_iff _ _).mpr
      (Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨i+1,le_rfl,hu⟩))
    rw [T.cls_invRev,T.cls_nil,e,inv_one]
  | append _ _ left right => rw [T.cls_append,T.cls_append,left,right]

theorem Trace.conjugate {r : ℕ} (h : Trace (T.Rel (i+1)) (a.rotate r) V) :
    Conj (relN T.Rel (i+1)) a V := by
  obtain ⟨g,hg⟩ := conj_quot (conj_rot (N := relN T.Rel (i+1)) a r)
  exact conj_of_quot g (h.value.trans hg)

theorem gate_root (h11 : T.H11) (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1)) (hb : b ∈ Rt T (i+1)) :
    Gate (T.Can i) (List.replicate 10 b).flatten := by
  obtain ⟨_,_,hp,red,fresh⟩ := T.root_facts h3 hb
  exact gate_of_fresh h11 hi hp red fresh

/-- H is a prefix of the formal path, V one edited turn around the
cycle, D the common displacement from its start to the retained block.
All three vertices are read on a single new output X. -/
def Vertex (T : Tower m n 10 0 R) (i : ℕ) (X b H V D : Wd m) (j : ℕ) : Prop :=
  ∃ P, Cut X (List.replicate 10 b).flatten P ∧
    T.cls i P = T.cls i H * T.cls i V ^ j * T.cls i D

/-- The marker b may also be the reverse of the originally selected
root, in an arbitrary phase. -/
def Marked (T : Tower m n 10 0 R) (i : ℕ) (a X : Wd m) : Prop :=
  ∃ r b H V D, b ∈ Rt T (i+1) ∧ Trace (T.Rel (i+1)) (a.rotate r) V ∧
    Vertex T i X b H V D 0 ∧ Vertex T i X b H V D 1 ∧ Vertex T i X b H V D 10

theorem Marked.witness (h7 : T.H7) (h11 : T.H11)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (can : X ∈ T.Can (i+1))
    (h : Marked T i a X) : Witness T (i+1) a := by
  obtain ⟨r,b,H,V,D,hb,path,⟨L,z,e₀⟩,⟨U,s,e₁⟩,⟨P,f,e₁₀⟩⟩ := h
  have gate := gate_root h11 (rk_pred hi) (T.ih3At (by omega) hi) hb
  let W := FreeGroup.invRev D ++ V ++ D
  have e : T.cls i W = (T.cls i D)⁻¹ * T.cls i V * T.cls i D := by
    unfold W
    rw [T.cls_append,T.cls_append,T.cls_invRev]
  have eq (j : ℕ) : T.cls i H * T.cls i V ^ j * T.cls i D = T.cls i L * T.cls i W ^ j := by
    have cp : ((T.cls i D)⁻¹ * T.cls i V * (T.cls i D)⁻¹⁻¹)^j =
        (T.cls i D)⁻¹ * T.cls i V^j * (T.cls i D)⁻¹⁻¹ := conj_pow
    rw [inv_inv] at cp
    rw [e,e₀,pow_zero,mul_one,cp]
    group
  have con : Conj (relN T.Rel (i+1)) V W := by
    refine conj_of_quot (FreeGroup.mk D)⁻¹ ?_
    rw [map_inv,inv_inv]
    change T.cls (i+1) W = (T.cls (i+1) D)⁻¹ * T.cls (i+1) V * T.cls (i+1) D
    unfold W
    rw [T.cls_append,T.cls_append,T.cls_invRev]
  exact Pair.witness h7 hi gate can z s f (e₁.trans (by simpa using eq 1))
    (e₁₀.trans (eq 10)) (conj_trans path.conjugate con)

end Burnside253.Pair
end

-- Burnside253/PairStable
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # A criterion using no marked output

Old IH 13 supplies a threshold for each formal insertion pattern.
Up to a finite choice of patterns and ends, only one sufficiently long
new output needs to have the prescribed OLD quotient class. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n i : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R} {a : Wd m}

structure Pattern (m : ℕ) where
  left : Wd m
  block : Wd m
  right : Wd m

def Pattern.word (p : Pattern m) (j : ℕ) :=
  p.left ++ (List.replicate j p.block).flatten ++ p.right

/-- This compares just one endpoint in the old quotient. -/
def Realized (T : Tower m n 10 0 R) (i : ℕ) (p : Pattern m) (j : ℕ) : Prop :=
  ∃ X ∈ T.Can (i+1), T.cls i X = T.cls i (p.word j)

theorem threshold (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (old : IH13At T i) (hi : ((i+1 : ℕ) : ℕ∞) ≤ R)
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (p : Pattern m) (hc : Conj (relN T.Rel (i+1)) a p.block) :
    ∃ s, ∀ j, s ≤ j → Realized T i p j → Witness T (i+1) a := by
  have hb : FreeGroup.mk p.block ^ n ∉ relN T.Rel i :=
    fun h => hne (conj_pow_mem hc (T.N_mono (Nat.le_succ i) h))
  obtain ⟨K,M,L,U,Y,le,pow,c⟩ := old _ hb
  have cy : Conj (relN T.Rel i) p.block Y := c
  have hy : FreeGroup.mk Y ^ n ∉ relN T.Rel i := fun h => hb (conj_pow_mem cy h)
  have out (j : ℕ) (hj : M ≤ j) :
      T.can i (List.replicate j p.block).flatten =
        (L ++ (List.replicate (M-K) Y).flatten) ++ (List.replicate (j-M) Y).flatten ++ U := by
    rw [pow j hj, show j-K=M-K+(j-M) by omega,flatten_replicate_add]
    simp only [List.append_assoc]
  obtain ⟨r,P,Q,h⟩ := context_shape T h7 h11 h12 (rk_pred hi) out hy p.left p.right
  refine ⟨r+10,?_⟩
  rintro j hj ⟨X,can,e⟩
  have co := T.can_mono_mem (Nat.le_succ i) hi can
  have id := (T.cls_eq_iff (rk_pred hi)).mp e
  rw [T.ih6 i (rk_pred hi) _ co,Pattern.word,h _ (by omega)] at id
  exact ⟨Y,X,conj_trans hc (conj_mono (T.N_mono (Nat.le_succ i)) cy),can,
    (S41.pow_prefix_pow Y (by omega : 10 ≤ j-r)).isInfix.trans ⟨P,Q,id.symm⟩⟩

theorem uniform (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (old : IH13At T i) (hi : ((i+1 : ℕ) : ℕ∞) ≤ R)
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (f : List (Pattern m)) :
    ∃ s, ∀ p ∈ f, Conj (relN T.Rel (i+1)) a p.block →
      ∀ j, s ≤ j → Realized T i p j → Witness T (i+1) a := by
  induction f with
  | nil => exact ⟨0, by simp⟩
  | cons p f ih =>
    obtain ⟨s,hs⟩ := ih
    by_cases hc : Conj (relN T.Rel (i+1)) a p.block
    · obtain ⟨r,hr⟩ := threshold h7 h11 h12 old hi hne p hc
      refine ⟨max r s,?_⟩
      intro q hq c j hj
      rcases List.mem_cons.mp hq with rfl|h
      · exact hr j (by omega)
      · exact hs q h c j (by omega)
    · refine ⟨s,?_⟩
      intro q hq c
      rcases List.mem_cons.mp hq with rfl|h
      · exact (hc c).elim
      · exact hs q h c

/-- Constant decision bits across different outputs are unnecessary.
The exponents that work can be arbitrarily sparse. -/
def Sparse (T : Tower m n 10 0 R) (i : ℕ) (a : Wd m) : Prop :=
  ∃ f : List (Pattern m), ∀ s, ∃ p ∈ f, ∃ r j,
    Trace (T.Rel (i+1)) (a.rotate r) p.block ∧ s ≤ j ∧ Realized T i p j

theorem Sparse.witness (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (old : IH13At T i) (hi : ((i+1 : ℕ) : ℕ∞) ≤ R)
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1)) (h : Sparse T i a) :
    Witness T (i+1) a := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨s,hs⟩ := uniform h7 h11 h12 old hi hne f
  obtain ⟨p,hp,r,j,path,le,ok⟩ := hf s
  exact hs p hp path.conjugate j le ok

end Burnside253.Pair
end

-- Burnside253/PairFrame
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # Locate the marked seam and reduce the size test to a cube
The two sides of the seam need not be disjoint in one period. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n i N K w : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
variable {a b X U V W : Wd m}

private theorem short_read (h3 : T.IH3At (i+1)) (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hb : b ∈ Rt T (i+1)) (hf : FracPower b X) (hx : FracPower a X) :
    X.length < a.length + b.length := by
  obtain ⟨N,sub⟩ := hx
  by_contra! bad
  obtain ⟨q,r,e⟩ := fw_power (rt_prim T h3 b hb) (ne_nil_of_pow_not_mem hne) hf sub bad
  apply hne
  rw [e]
  exact pow_mem_of_root le_rfl (rt_rot T h3 b hb q)

/-- Restricting the periodic-line estimate to the literal cube loses
nothing. The threshold 2 suffices. -/
theorem cube (h3 : T.IH3At (i+1)) (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hw : 2 ≤ w) (h : Bounded T (i+1) w (List.replicate 3 a).flatten) (N : ℕ) :
    Bounded T (i+1) w (List.replicate N a).flatten := by
  intro b X hb hf hx
  by_contra! bad
  have l := short_read h3 hne hb hf ⟨N,hx⟩
  have := Nat.mul_le_mul_right b.length hw
  obtain ⟨q,K,hq⟩ := S44b.frac_prefix_rot (show 0 < a.length by omega)
    (show FracPower a X from ⟨N,hx⟩)
  have hp : X <+: (List.replicate 2 (a.rotate q)).flatten :=
    S44b.prefix_pow_comparable hq (List.prefix_refl _)
      (by rw [length_flatten_replicate,List.length_rotate];omega)
  exact bad.not_ge (h b X hb hf (hp.isInfix.trans (rotation_infix a q 2)))

/-- Cut a doubled phase of a between an arbitrary prescribed pair U,V. -/
private theorem split (ha : 0 < a.length) (h : FracPower a (U++V))
    (lu : U.length ≤ a.length) (lv : V.length ≤ a.length) :
    ∃ j, V <+: a.rotate j ∧ U <:+ a.rotate j := by
  obtain ⟨q,N,hq⟩ := S44b.frac_prefix_rot ha h
  have pair : U++V <+: a.rotate q ++ a.rotate q := by
    rw [← S41.pow_two (a.rotate q)]
    apply S44b.prefix_pow_comparable hq (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate,List.length_append]
    omega
  obtain ⟨M,hm⟩ := List.prefix_of_prefix_length_le
    ((List.prefix_append _ _).trans pair) (List.prefix_append _ _) (by simpa using lu)
  refine ⟨q+U.length,?_⟩
  rw [← List.rotate_rotate, ← hm,List.rotate_append_length_eq]
  refine ⟨?_,List.suffix_append _ _⟩
  obtain ⟨Z,hz⟩ := pair
  rw [← hm] at hz
  simp only [List.append_assoc] at hz
  have e := List.append_cancel_left hz
  have hv : V <+: M++U++M := ⟨Z,by rw [e,List.append_assoc]⟩
  have hm' := congrArg List.length hm
  rw [List.length_append,List.length_rotate] at hm'
  exact List.prefix_of_prefix_length_le hv (List.prefix_append _ _)
    (by rw [List.length_append];omega)

/-- K full periods across each seam, with the cut fixed at the
twenty-first period. -/
def Frame (T : Tower m n 10 0 R) (i K : ℕ) (a : Wd m) : Prop :=
  ∃ b ∈ Rt T (i+1), (K-1)*b.length < a.length ∧
    (List.replicate (K-21) b).flatten <+: a ∧ (List.replicate 21 b).flatten <:+ a

theorem frame_of_large (h3 : T.IH3At (i+1))
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hk : 42 ≤ K) (large : ¬ ∀ N, Bounded T (i+1) K (List.replicate N a).flatten) :
    ∃ j, Frame T i K (a.rotate j) := by
  unfold Bounded at large
  push Not at large
  obtain ⟨N,b,X,hb,hf,occ,big⟩ := large
  have len := short_read h3 hne hb hf ⟨N,occ⟩
  have pos := List.length_pos_iff.mpr (ne_nil_of_pow_not_mem hne)
  have lt : (K-1)*b.length < a.length := by rw [Nat.sub_mul,one_mul];omega
  obtain ⟨q,p⟩ := S44.rot_pow_prefix (rt_prim T h3 b hb).length_pos hf big.le
  have h : FracPower a ((List.replicate 21 (b.rotate q)).flatten ++
      (List.replicate (K-21) (b.rotate q)).flatten) := by
    rw [← flatten_replicate_add,Nat.add_sub_of_le (by omega : 21 ≤ K)]
    exact ⟨N,p.isInfix.trans occ⟩
  obtain ⟨j,hj⟩ := split pos h
    (by rw [length_flatten_replicate,List.length_rotate]
        exact le_trans (Nat.mul_le_mul_right _ (by omega : 21 ≤ K-1)) lt.le)
    (by rw [length_flatten_replicate,List.length_rotate]
        exact le_trans (Nat.mul_le_mul_right _ (by omega : K-21 ≤ K-1)) lt.le)
  exact ⟨j,b.rotate q,rt_rot T h3 b hb q,by simpa using lt,hj⟩


/-- All old-language tests are on one tenth-power occurrence and a
single cube. No prior assumption about long normalized powers. -/
structure Sample (T : Tower m n 10 0 R) (i w K : ℕ) (a : Wd m) : Prop where
  prim : Primitive a
  live : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1)
  old : ∃ X ∈ T.Can i, (List.replicate 10 a).flatten <:+: X
  size : Bounded T (i+1) w (List.replicate 3 a).flatten
  mark : Frame T i K a

/-- The normalized family, with a fixed position of the long reading
in every repetition, follows from a finite sample. -/
theorem Sample.family (hn : 110 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hw : 32 ≤ w) (hk : 42 ≤ K) (s : Sample T i w K a) :
    ∃ L U, ∀ N, 10 ≤ N → T.can i (List.replicate (N+20) a).flatten =
      L ++ (List.replicate N a).flatten ++ U ∧
      Bounded T (i+1) w (L ++ (List.replicate N a).flatten ++ U) := by
  have h3 := T.ih3At (by omega : 1 ≤ i+1) hi
  have bd := cube h3 s.live (by omega : 2 ≤ w) s.size
  obtain ⟨L,U,h⟩ := controlled_ends T h7 h11 h12 hi s.prim s.live s.old hw bd
  obtain ⟨b,hb,_,pre,suf⟩ := s.mark
  let P := (List.replicate 21 b).flatten
  have hf : FracPower b P := ⟨21,List.infix_refl _⟩
  have pre' : P <+: a := (S41.pow_prefix_pow b (by omega : 21 ≤ K-21)).trans pre
  obtain ⟨A,hA,F,G,rfl⟩ := s.old
  have red : CycRed a := T.isReduced_append_self_of_pow (by decide : 2 ≤ 10)
    (rk_pred hi) (List.infix_append F _ G) hA
  have fresh : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j := by
    intro j hj h
    apply s.live
    rw [← Tower.mk_flatten_replicate]
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨j,by omega,h⟩)
  refine ⟨L,U,?_⟩
  intro N hN
  refine ⟨(h N hN).1,?_⟩
  rw [← (h N hN).1]
  have can := h11 i (rk_pred hi) _ _ _ _ _ s.prim red fresh hA hA (N+20) (by omega)
  have start := S41.pow_prefix_pow a (by omega : 1 ≤ N+20)
  rw [S41.pow_one] at start
  have stop : a <:+ (List.replicate (N+20) a).flatten :=
    ⟨(List.replicate (N+19) a).flatten,Sec72.flatten_replicate_succ _ _ |>.symm⟩
  exact normalize T hn (rk_pred hi) h7 h12 h3 h5 h9 can (List.infix_append F _ G)
    hb hf (length_flatten_replicate _ _) (pre'.trans start) (suf.trans stop)
    (by conv => rhs; rw [length_flatten_replicate]
        exact Nat.mul_le_mul (by omega : 2 ≤ N+20) pre'.length_le)
    (by omega) (bd _)

end Burnside253.Pair
end
