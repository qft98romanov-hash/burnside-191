module
public import CyclicBase
public import Stage02

@[expose] public section

-- Burnside253/Carry
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Carrying a left-hand run through a turn on the right, on the same
absolute phased line. The reverse direction reads long occurrences back
across the cut without assuming that a reverse turn has been constructed. -/
namespace Burnside253.Geometry
variable {α : Type} {S : Family α} {w v : List α} {x y z : Line α}
  {s e f a b l c d A B : Nat}

namespace LeftChange

/-- Transfer to the left of the new residual, with a literal common part. -/
theorem carry (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (h31 : s+31*x.p ≤ e) :
    ∃ f, Run v x s f ∧ s < c ∧ f < d ∧ s+10*x.p < min e f ∧
      e < f+21*x.p ∧ f < e+21*x.p ∧ min e l = min f l := by
  obtain ⟨f,g',stop,stay,keep,old,new,early⟩ :=
    one_end_aux (r:=10) (by decide) h g hx hs he (by omega)
  have := h.newCut
  exact ⟨f,g',by omega,stop,by omega,by omega,by omega,by omega⟩

/-- For an input of at least 32 periods the retained part is longer
than eleven periods, forcing strict order with the full new image. -/
theorem carry_order (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (h32 : s+32*x.p ≤ e) (gz : Run v z A B) (hA : A ≤ c) (hB : d ≤ B) :
    ∃ f, Run v x s f ∧ s < A ∧ f < B ∧ s+11*x.p < f ∧
      e < f+21*x.p ∧ f < e+21*x.p := by
  obtain ⟨f,g',stop,stay,keep,old,new,_⟩ := one_end h g hx hs he h32
  refine ⟨f,g',?_,by omega,by omega,by omega,by omega⟩
  apply Nat.lt_of_not_ge
  intro cover
  have r := h.residual
  have := no_cover hx h.newCurrent g' gz.toReads (by omega) (by omega)
    cover (by omega) (by intro; omega)
  omega

/-- The part removable on either side of a cut has fewer than
21 periods, assuming only the order of the runs. -/
private theorem left_loss {W : List α} {t : Line α} {i j k : Nat}
    (ht : S.current t) (gt : Run W t i j) (cut : l ≤ k)
    (left : i ≤ k) (side : Side S W l k)
    (g : Run W x s f) (hx : S.current x) (hs : s < i) (hf : f < j) :
    f < max s l + 21*x.p := by
  have hp := x.pos
  have ov := (g.ordered_overlap gt hx ht hs hf).1
  have := g.order
  by_cases early : f ≤ l
  · omega
  have bound := side.bound hx
    (g.restrict (a := max s l) (b := min f k) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  omega

/-- A new left run at the 31-period threshold must come from a run
at the same position. Both losses are measured from the same cut. -/
theorem pull_strict {r : Nat} (hr : 10 ≤ r) (h : LeftChange S w v y z a b l c d)
    (g : Run v x s f) (hx : S.current x) (hs : s < A) (hf : f < B)
    (hlen : s+r*x.p+21*x.p ≤ f) (gz : Run v z A B) (hA : A ≤ c)
    (hold : a+11*y.p ≤ b ∨ (∀ {i j}, Reads w x i j → i ≤ a → b ≤ j → i = a)) :
    ∃ e, Run w x s e ∧ s < a ∧ e < b ∧ s+r*x.p < min e l ∧
      min e l = min f l ∧ e < min e l + 21*x.p ∧ f < min f l + 21*x.p := by
  have loss := left_loss h.newCurrent gz h.newCut hA h.newSide g hx hs hf
  have hp := x.pos
  have low := Nat.mul_le_mul_right x.p hr
  have cut := h.oldCut
  have total := h.old.bound
  have orig := h.old.order
  have same : SamePrefix v w l := fun i hi => (h.same i hi).symm
  by_cases early : f < l
  · exact ⟨f,g.copy same early (by omega),by omega,by omega,by omega,rfl,by omega,by omega⟩
  have pre : Reads w x s l :=
    (g.restrict (by omega) (by omega) (by omega)).copy same (Nat.le_refl _) (by omega)
  obtain ⟨e,le,old⟩ := extend_right pre (by
    intro i hi
    rw [h.same i (by omega)]
    exact g.left i hi)
  have stop : e < b := by
    apply Nat.lt_of_not_ge
    intro bad
    rcases hold with hold|hold
    · have := no_cover h.oldCurrent hx h.old old.toReads (by omega) (by omega)
        (by omega) bad (by intro; omega)
      omega
    · have := hold old.toReads (by omega) bad;omega
  have cost := left_loss h.oldCurrent h.old h.oldCut (Nat.le_refl _) h.oldSide old hx (by omega) stop
  exact ⟨e,old,by omega,stop,by omega,by omega,by omega,by omega⟩

theorem pull_aux {r : Nat} (hr : 10 ≤ r) (h : LeftChange S w v y z a b l c d)
    (g : Run v x s f) (hx : S.current x) (hs : s < A) (hf : f < B)
    (hlen : s+r*x.p+21*x.p ≤ f) (gz : Run v z A B) (hA : A ≤ c)
    (hold : a+11*y.p ≤ b) :
    ∃ e, Run w x s e ∧ s < a ∧ e < b ∧ s+r*x.p < min e l ∧
      min e l = min f l ∧ e < min e l + 21*x.p ∧ f < min f l + 21*x.p := by
  exact h.pull_strict hr g hx hs hf hlen gz hA (.inl hold)

theorem pull31 (h : LeftChange S w v y z a b l c d)
    (g : Run v x s f) (hx : S.current x) (hs : s < A) (hf : f < B)
    (h31 : s+31*x.p ≤ f) (gz : Run v z A B) (hA : A ≤ c)
    (_hB : d ≤ B) (hold : a+11*y.p ≤ b) :
    ∃ e, Run w x s e ∧ s < a ∧ e < b ∧ s+10*x.p < e ∧
      e < f+21*x.p ∧ f < e+21*x.p := by
  obtain ⟨e,old,lo,hi,stay,same,cost,loss⟩ :=
    h.pull_aux (r := 10) (by decide) g hx hs hf (by omega) gz hA hold
  exact ⟨e,old,lo,hi,by omega,by omega,by omega⟩

/-- The inverse to carry for a full new mark. In particular, pulling a
new 52-mark yields an old run long enough to apply carry_order. -/
theorem pull_closed (h : LeftChange S w v y z a b l c d)
    (g : Run v x s f) (hx : S.current x) (hs : s < A) (hf : f < B)
    (h53 : s+52*x.p ≤ f) (gz : Run v z A B) (hA : A ≤ c)
    (_hB : d ≤ B) (hold : ∀ {i j}, Reads w x i j → i ≤ a → b ≤ j → i = a) :
    ∃ e, Run w x s e ∧ s < a ∧ e < b ∧ s+31*x.p < e ∧
      e < f+21*x.p ∧ f < e+21*x.p := by
  obtain ⟨e,old,lo,hi,stay,same,cost,loss⟩ :=
    h.pull_strict (r := 31) (by decide) g hx hs hf (by omega) gz hA (.inr hold)
  exact ⟨e,old,lo,hi,by omega,by omega,by omega⟩

theorem pull (h : LeftChange S w v y z a b l c d)
    (g : Run v x s f) (hx : S.current x) (hs : s < A) (hf : f < B)
    (h53 : s+52*x.p ≤ f) (gz : Run v z A B) (hA : A ≤ c)
    (_hB : d ≤ B) (hold : a+11*y.p ≤ b) :
    ∃ e, Run w x s e ∧ s < a ∧ e < b ∧ s+31*x.p < e ∧
      e < f+21*x.p ∧ f < e+21*x.p := by
  obtain ⟨e,old,lo,hi,stay,same,cost,loss⟩ :=
    h.pull_aux (r := 31) (by decide) g hx hs hf (by omega) gz hA hold
  exact ⟨e,old,lo,hi,by omega,by omega,by omega⟩

end LeftChange
end Burnside253.Geometry
end

-- Burnside253/Carry31
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! At the 31-period input threshold the surviving reading might have
only between 10 and 11 periods. A shift by 20 periods transports the
old left blocker into the common interval and still forces order. -/
namespace Burnside253.Geometry
variable {α : Type} {S : Family α} {w v : List α} {x y z : Line α}
  {s e f a b l c d A B : Nat}

private theorem shift20 (x : Line α) (j : Nat) :
    x.letter (j+20*x.p) = x.letter j := by
  suffices aux : ∀ k : Nat, x.letter (j+k*x.p) = x.letter j from aux 20
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,x.periodic,ih]

namespace LeftChange

/-- The threshold 31 suffices for left-to-right order as well.
If the new central line covered the transported run, it would have
period q strictly less than 10p. At a−1 and a−1+q we can compare x
using z after shifting left by 20p. This violates the old blocker. -/
theorem carry_order31 (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (h31 : s+31*x.p ≤ e) (gz : Run v z A B) (_hA : A ≤ c) (hB : d ≤ B) :
    ∃ f, Run v x s f ∧ s < A ∧ f < B ∧ s+10*x.p < f ∧
      e < f+21*x.p ∧ f < e+21*x.p := by
  obtain ⟨f,gn,_,stop,stay,loss,add,same⟩ := h.carry g hx hs he h31
  refine ⟨f,gn,?_,by omega,by omega,loss,add⟩
  apply Nat.lt_of_not_ge
  intro cover
  have hp := x.pos
  have hq := y.pos
  have period := h.lengthEq
  have ne : x ≠ z := by
    intro eq
    have atEnd := gz.at_pos f (by omega) (by omega)
    rw [← eq] at atEnd
    exact gn.right atEnd
  have mt : Match x z s (f-s) :=
    gn.common gz.toReads (Nat.le_refl _) cover (Nat.le_refl _) (by omega)
  have short := (Geometry.overlap hx h.newCurrent ne mt).1
  have pq := (special_period hx h.newCurrent ne
    (mt.inside (a := s) (by omega) (by omega))).2.1
  have ov := (g.ordered_overlap h.old hx h.oldCurrent hs he).1
  have cut := h.oldCut
  have part := (h.old_cost_aux (r:=10) g hx hs he (by omega)).1
  have side := h.oldSide.bound hx
    (g.restrict (a:=l) (b:=min e a) (by omega) (by omega) (by omega))
    (Nat.le_refl _) (by omega)
  let j := a-1-20*x.p
  have lo : s ≤ j := by unfold j;omega
  have pos : j+20*x.p+1 = a := by unfold j;omega
  have agree : x.letter (j+20*x.p) = x.letter (j+20*x.p+y.p) := by
    rw [shift20,show j+20*x.p+y.p = j+y.p+20*x.p by omega,shift20,
      mt j lo (by omega),mt (j+y.p) (by omega) (by omega),period,z.periodic]
  have sameOld := g.common (h.old.toReads) (l := a) (r := e)
    (by omega) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_lt he)
  apply h.old.left _ pos
  rw [g.at_pos _ (by omega) (by omega),agree,sameOld _ (by omega) (by omega),y.periodic]

/-- Split the loss at the cut into the short side and the overlap.
The preceding or following period may be much smaller. -/
private theorem loss_bounds {W : List α} {t : Line α} {i j k : Nat}
    (ht : S.current t) (gt : Run W t i j) (cut : l ≤ k)
    (left : i ≤ k) (side : Side S W l k)
    (g : Run W x s f) (hx : S.current x) (hs : s < i) (hf : f < j)
    (before : s < l) :
    f < l+21*x.p ∧ f < l+11*x.p+t.p ∧ (t.p = x.p → f < l+11*x.p) := by
  have hp := x.pos
  obtain ⟨ov,_,sum,eq⟩ := g.ordered_overlap gt hx ht hs hf
  by_cases early : f ≤ l
  · omega
  have bound := side.bound hx
    (g.restrict (a := l) (b := min f k) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  omega

/-- A long run not covered by an old run of length r has a one-sided
budget of less than r+21, improved to r+12 or r+11 on the small side.
For r = 52 this gives 74, 65, 64. With r = 74 the first bound is 95. -/
theorem fresh_short {r : Nat} (h : LeftChange S w v y z a b l c d)
    (g : Run v x s f) (hx : S.current x) (hs : s < A) (hf : f < B)
    (gz : Run v z A B) (hA : A ≤ c) (hold : a+11*y.p ≤ b)
    (hr : 20 ≤ r) (fresh : ∀ e, Run w x s e → s < a → e < b → e < s+r*x.p) :
    f < s+(r+21)*x.p ∧ (y.p ≤ x.p → f < s+(r+12)*x.p) ∧
      (y.p = x.p → f < s+(r+11)*x.p) := by
  have hp := x.pos
  have thresh := Nat.mul_le_mul_right x.p hr
  rw [Nat.add_mul,Nat.add_mul r 12,Nat.add_mul r 11]
  by_cases small : f < s+31*x.p
  · omega
  obtain ⟨e,old,lo,hi,stay,same,_,_⟩ :=
    h.pull_aux (r := 10) (by decide) g hx hs hf (by omega) gz hA hold
  have prev := fresh e old lo hi
  have eq := h.lengthEq
  have bounds := loss_bounds h.newCurrent gz h.newCut hA h.newSide g hx hs hf (by omega)
  omega

/-- Symmetric exclusion of a disappearing old long reading. -/
theorem lost_short {r : Nat} (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (gz : Run v z A B) (hA : A ≤ c) (hB : d ≤ B)
    (hr : 20 ≤ r) (lost : ∀ f, Run v x s f → s < A → f < B → f < s+r*x.p) :
    e < s+(r+21)*x.p ∧ (y.p ≤ x.p → e < s+(r+12)*x.p) ∧
      (y.p = x.p → e < s+(r+11)*x.p) := by
  have hp := x.pos
  have thresh := Nat.mul_le_mul_right x.p hr
  rw [Nat.add_mul,Nat.add_mul r 12,Nat.add_mul r 11]
  by_cases small : e < s+31*x.p
  · omega
  obtain ⟨f,gn,lo,hi,keep,_,_⟩ := h.carry_order31 g hx hs he (by omega) gz hA hB
  have new := lost f gn lo hi
  obtain ⟨f',gn',_,_,_,_,_,same⟩ := h.carry g hx hs he (by omega)
  have equal := (gn'.coincide gn (by omega) (by omega)).2
  have before := (h.old_cost_aux (r:=10) g hx hs he (by omega)).1
  have bounds := loss_bounds h.oldCurrent h.old h.oldCut (Nat.le_refl _) h.oldSide
    g hx hs he (by omega)
  omega

end LeftChange
end Burnside253.Geometry
end

-- Burnside253/Descending233
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The first integer boundary of the short-cell propagation argument.
These are costs of an abstract chain, not a realization in a free word. -/
namespace Burnside253.Descending
open Adaptive

/-- Integer savings of one letter at each of two edges and in the
original short cell. At n=233 this suffices for every period p≤6. -/
theorem Good.forced53 {A : Chain} {i : ℕ} {n : ℤ} {l s b : Bool}
    (h : Good A n) (hi : live A i)
    (hn : 234*(site A i true).p ≤ (site A i true).H n + 6)
    (short : (site A i true).F l s b < 53*(site A i true).p) :
    solve A n i = s ∧ ∀ d j z, ask n (ray A i d) j z = (z == s) := by
  apply h.forced hi
  intro a c
  have := (h.table i hi true).row a l s c
  have := (h.table i hi true).col l s c b
  omega

/-- When the errors at the two endpoints are separately integral
and strictly smaller than 10p, the lower sum saves two letters. -/
theorem force53_two_ends {t : Site} {n : ℤ} {l s b : Bool} (h : t.Good n)
    (hn : 234*t.p ≤ t.H n + 7)
    (ends : ∀ a c, t.H n - 20*t.p + 2 ≤ t.F a s c + t.F a (!s) c)
    (short : t.F l s b < 53*t.p)
    (j : ℕ) (z : Bool) (tail : List Site) :
    ask n (t::tail) j z = (z == s) := by
  have low (a c : Bool) : t.R n a s c < t.H n - 24*t.p := by
    have := h.row a l s c
    have := h.col l s c b
    have := ends a c
    unfold Site.R
    omega
  have ok (v c : Bool) : t.pass n v z c = (z == s) := by
    by_cases e : z = s
    · subst z
      rw [beq_self_eq_true]
      apply (Site.pass_iff _).mpr
      refine ⟨false,?_⟩
      have := low false c
      unfold Site.level; split <;> omega
    · have eq : z = !s := by cases z <;> cases s <;> simp_all
      have no : (z == s) = false := by simp [e]
      rw [no,eq]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨a,ha⟩ := (Site.pass_iff _).mp yes
      have := low a c
      have := Site.complement t n a s c
      unfold Site.level at ha; split at ha <;> omega
  rw [ask,ok,ok]; simp

namespace Example233
def edge : Entry := ⟨82,fun _ _ _ => 9553, fun _ _ => false,fun _ _ _ => false,false⟩

def cost0 (l b : Bool) : ℤ :=
  757 - (if l then 167 else 0) - (if b then 167 else 0)

def center : Entry :=
  ⟨8,fun l s b => if s then 1706-cost0 l b else cost0 l b,fun _ _ => false,fun _ _ _ => false,false⟩

def sample : Chain := [edge,center,edge]

private theorem edge_good (q : ℕ) : (Site.mk 82 q edge.F).Good 233 := by
  constructor
  · exact (by decide : 0 < 82)
  · intro l s b
    change (233:ℤ)*82-20*82 < 9553+9553 ∧ (9553:ℤ)+9553 < 233*82+20*82
    decide
  · exact fun _ _ _ _ => (by decide : (9553:ℤ) < 9553+21*82)
  · exact fun _ _ _ _ => (by decide : (9553:ℤ) < 9553+21*82)
  · intro _ l s b c; exact (by decide : (9553:ℤ) < 9553+12*82)

private theorem center_good : (site sample 2 true).Good 233 := by
  constructor
  · decide
  · intro l s b; cases l <;> cases s <;> cases b <;> decide
  · intro l l' s b; cases l <;> cases l' <;> cases s <;> cases b <;> decide
  · intro l s b c; cases l <;> cases s <;> cases b <;> cases c <;> decide
  · intro h; exact absurd h (by decide)

theorem good : Good sample 233 := by
  constructor
  · intro i hi d
    have hh : 1 ≤ i ∧ i ≤ 3 := hi
    have cases3 : i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases3 with rfl|rfl|rfl
    · cases d
      · exact edge_good _
      · exact edge_good _
    · cases d
      · have eq : site sample 2 false = site sample 2 true := by
          unfold site
          congr 1
          funext l s b
          cases l <;> cases s <;> cases b <;> decide
        rw [eq]; exact center_good
      · exact center_good
    · cases d <;> exact edge_good _
  · intro i hi d no
    have hh : 1 ≤ i ∧ i ≤ 3 := hi
    have cases3 : i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases3 with rfl|rfl|rfl
    · cases d <;> exact fun _ _ => rfl
    · cases d <;> exact absurd (by decide) no
    · cases d <;> exact fun _ _ => rfl

  · intro i hi
    have hh : 1 ≤ i ∧ i ≤ 3 := hi
    have cases3 : i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases3 with rfl|rfl|rfl <;> decide

theorem endpoints (l s b : Bool) :
    (site sample 2 true).H 233 - 20*(site sample 2 true).p + 2 =
    (site sample 2 true).F l s b + (site sample 2 true).F l (!s) b := by
  cases l <;> cases s <;> cases b <;> decide

theorem boundary :
    (site sample 2 true).F true false true = 423 ∧
    423 < 53*(site sample 2 true).p ∧
    (site sample 2 true).G 233 true false = 2056 ∧
    (site sample 2 true).level 233 false = 2056 ∧
    ask 233 (ray sample 2 true) 0 true = true := by
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  constructor
  · decide
  change ask 233 [site sample 2 true,site sample 3 true] 0 true = true
  rw [ask,BurnsideOdd.tm_zero]
  have p : (site sample 2 true).pass 233 false true false = true := by decide
  have q : (site sample 2 true).pass 233 false true true = false := by decide
  have t : (site sample 2 true).tick = 0 := by decide
  simp only [p,q,t, Bool.true_eq_false,↓reduceIte,Nat.add_zero]
  rw [ask,BurnsideOdd.tm_zero]; decide

end Example233
end Burnside253.Descending
end

-- Burnside253/Incoming
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! On a small incoming edge we use the mean of the two signed prices.
Doubling the period and adding the two rows implements this exactly over
integers. In the notation a=|R₀−R₁|/2 for the (already doubled) prices,
the two comparisons of min R amount to levels H+24p−a and H−a.
For a larger incoming period the test still uses min R and level H. -/
namespace Burnside253.Incoming
open BurnsideOdd Adaptive

structure Cell where
  t : Site
  a : ℕ

def phase (c : Cell) (j : ℕ) : Bool := if c.a ≤ c.t.p then tm j else true
def tick (c : Cell) : ℕ := if c.a ≤ c.t.p ∧ c.t.q ≤ c.t.p then 1 else 0

def mixed (u : Site) : Site :=
  ⟨u.p+u.p,u.q+u.q,fun _ s b => u.F false s b + u.F true s b⟩

def Cell.calc (c : Cell) : Site := if c.a ≤ c.t.p then mixed c.t else c.t

def Cheap (c : Cell) : Prop := c.a ≤ c.t.p →
  ∀ l l' s b, c.t.F l s b < c.t.F l' s b + 12*c.t.p

def request (n : ℤ) : List Cell → ℕ → Bool → Bool
  | [], _, _ => true
  | c :: cs, j, s =>
    if c.calc.pass n (phase c j) s false = c.calc.pass n (phase c j) s true then
      c.calc.pass n (phase c j) s false
    else request n cs (j + tick c) (c.calc.pass n (phase c j) s true)

variable {n : ℤ} {c : Cell} {cs : List Cell} {l s b : Bool}

theorem mixed_H (u : Site) (n : ℤ) : (mixed u).H n = u.H n + u.H n := by
  simp only [Site.H,mixed,Nat.cast_add,mul_add]

theorem mixed_R (u : Site) (n : ℤ) (l s b : Bool) :
    (mixed u).R n l s b = u.R n false s b + u.R n true s b := by
  simp only [Site.R,mixed_H]
  change u.H n+u.H n+(u.F false s b+u.F true s b)-
    (u.F false (!s) b+u.F true (!s) b) = _
  omega

theorem mixed_good {u : Site} (h : u.Good n) : (mixed u).Good n := by
  constructor
  · exact Nat.add_pos_left h.pos _
  · intro _ z r
    have := h.sum false z r
    have := h.sum true z r
    rw [mixed_H]
    simp only [mixed,Nat.cast_add]
    omega
  · intro _ _ _ _
    have := h.pos
    simp only [mixed,Nat.cast_add]
    omega
  · intro _ i x y
    have := h.col false i x y
    have := h.col true i x y
    simp only [mixed,Nat.cast_add]
    omega
  · intro sm _ i x y
    have sm' : u.q ≤ u.p := by simp only [mixed] at sm; omega
    have := h.small sm' false i x y
    have := h.small sm' true i x y
    simp only [mixed,Nat.cast_add]
    omega

theorem good_calc (ht : c.t.Good n) : c.calc.Good n := by
  unfold Cell.calc
  split
  · exact mixed_good ht
  · exact ht

theorem small_calc (h : c.t.q ≤ c.t.p) : c.calc.q ≤ c.calc.p := by
  unfold Cell.calc
  split
  · exact Nat.add_le_add h h
  · exact h

theorem pass_cons {j : ℕ} (yes : c.calc.pass n (phase c j) s b = true)
    (hb : request n cs (j+tick c) b = true) : request n (c::cs) j s = true := by
  rw [request]
  cases b <;> cases h0 : c.calc.pass n (phase c j) s false <;>
    cases h1 : c.calc.pass n (phase c j) s true <;> simp_all

theorem pass_two {j : ℕ} (both : ∀ z, c.calc.pass n (phase c j) s z = true) :
    request n (c::cs) j s = true := by
  simp only [request,both,↓reduceIte]

theorem pass_opposite {u : Site} {v : Bool} (fail : u.pass n v (!s) b = false)
    (v' : Bool) : u.pass n v' s b = true := by
  apply (Site.pass_iff _).mpr
  have no : u.level n v < u.R n false (!s) b := by
    apply lt_of_not_ge
    intro e
    exact Bool.noConfusion (((Site.pass_iff _).mpr ⟨false,e⟩).symm.trans fail)
  have := Site.complement u n false s b
  refine ⟨false,?_⟩
  unfold Site.level at *
  split_ifs at * <;> omega

/-- A unique initial answer survives all changes of the clock. -/
theorem sole (good : ∀ c ∈ cs, c.t.Good n)
    (bad : request n cs 0 (!s) = false) (j : ℕ) : request n cs j s = true := by
  induction cs generalizing s j with
  | nil => contradiction
  | cons c cs ih =>
    have g := good_calc (good c (by simp))
    have tail : ∀ x ∈ cs, x.t.Good n := fun x hx => good x (by simp [hx])
    rw [request] at bad
    by_cases h : c.a ≤ c.t.p ∧ c.t.q ≤ c.t.p
    · obtain ⟨b,fail⟩ : ∃ b, c.calc.pass n (phase c 0) (!s) b = false := by
        by_contra! no
        simp [Bool.eq_true_of_not_eq_false (no false),
          Bool.eq_true_of_not_eq_false (no true)] at bad
      have no : c.calc.level n (phase c 0) < c.calc.R n false (!s) b := by
        apply lt_of_not_ge
        intro e
        exact Bool.noConfusion (((Site.pass_iff _).mpr ⟨false,e⟩).symm.trans fail)
      apply pass_two
      intro z
      have := Site.step g (small_calc h.2) false s z b
      have := Site.complement c.calc n false s b
      apply (Site.pass_iff _).mpr
      refine ⟨false,?_⟩
      simp only [phase,h.1,tm_zero,Site.level,Bool.false_eq_true,↓reduceIte] at no ⊢
      split <;> omega
    · rw [show tick c = 0 by simp [tick,h],Nat.add_zero] at bad
      split at bad
      · next eq =>
        apply pass_two
        intro z
        exact pass_opposite (b:=z) (by cases z; exact bad; exact eq.symm.trans bad) _
      · next ne =>
        have inv : c.calc.pass n (phase c 0) (!s)
            (!(c.calc.pass n (phase c 0) (!s) true)) = false := by
          cases e : c.calc.pass n (phase c 0) (!s) true <;>
            simp [e] at ne ⊢ ; simp_all
        apply pass_cons (pass_opposite inv _)
        rw [show tick c = 0 by simp [tick,h],Nat.add_zero]
        apply ih tail
        rw [Bool.not_not]
        exact bad

theorem admitted (good : ∀ c ∈ cs, c.t.Good n) : ∃ b, request n cs 0 b = true := by
  cases e : request n cs 0 true
  · exact ⟨false,sole (s:=false) good e 0⟩
  · exact ⟨true,e⟩

theorem winner_large (big : c.t.p < c.a) (hcell : c.t.F l s b ≤ c.t.F l (!s) b)
    (hb : request n cs 0 b = true) : request n (c::cs) 0 s = true := by
  apply pass_cons (b:=b)
  · rw [Cell.calc,ite_eq_right big.not_ge]
    apply (Site.pass_iff _).mpr
    refine ⟨l,?_⟩
    unfold Site.R Site.level
    split <;> omega
  · simpa [tick,big.not_ge] using hb

theorem mixed_yes {z : Bool} (ht : c.t.Good n) (cheap : Cheap c) (sm : c.a ≤ c.t.p)
    (hcell : c.t.F l s b ≤ c.t.F l (!s) z)
    (low : z ≠ b → c.t.q ≤ c.t.p) :
    c.calc.pass n (phase c 0) s z = true := by
  rw [Cell.calc,ite_eq_left sm]
  apply (Site.pass_iff _).mpr
  refine ⟨false,?_⟩
  simp only [phase,sm,↓reduceIte,tm_zero,Site.level,Bool.false_eq_true,mixed_R,mixed_H]
  change _ ≤ _ + 24*((c.t.p+c.t.p:ℕ):ℤ)
  rw [Nat.cast_add]
  have h : c.t.F l s z < c.t.F l (!s) z + 12*c.t.p := by
    by_cases eq : z = b
    · subst z
      have := ht.pos
      omega
    · have := ht.small (low eq) l s z b
      omega
  have := cheap sm (!l) l s z
  have := cheap sm l (!l) (!s) z
  unfold Site.R
  cases l <;> simp only [Bool.not_false,Bool.not_true] at * <;> omega

theorem winner (ht : c.t.Good n) (cheap : Cheap c)
    (good : ∀ c ∈ cs, c.t.Good n) (hcell : c.t.F l s b ≤ c.t.F l (!s) b)
    (hb : request n cs 0 b = true)
    (other : c.t.q ≤ c.t.p → request n cs 0 (!b) = true → c.t.F l s b ≤ c.t.F l (!s) (!b)) :
    request n (c::cs) 0 s = true := by
  rcases le_or_gt c.a c.t.p with sm|big
  swap
  · exact winner_large big hcell hb
  have p := mixed_yes (l:=l) (z:=b) ht cheap sm hcell (fun no => (no rfl).elim)
  by_cases marked : c.t.q ≤ c.t.p
  · cases e : request n cs 0 (!b)
    · exact pass_cons p (sole good e _)
    · have p' := mixed_yes (l:=l) (z:=!b) ht cheap sm (other marked e) (fun _ => marked)
      apply pass_two
      intro z
      cases b <;> cases z <;> first | exact p | exact p'
  · exact pass_cons p (by simpa [tick,marked] using hb)

/-- A column is decided if either the ordinary comparison or the averaged
comparison has enough room. Only one cheap incoming row need be bounded
in the second disjunct of applications. -/
theorem force_column (ht : c.t.Good n) (j : ℕ) (x : Bool)
    (cheap : c.a ≤ c.t.p →
     c.t.F false s b + c.t.F true s b ≤ (n-44)*c.t.p)
    (other : c.t.p < c.a → ∀ l, 2*c.t.F l s b ≤ (n-20)*c.t.p) :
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
      rw [sub_mul] at u
      have v := (ht.sum l s b).1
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

theorem force_one (ht : c.t.Good n) (cheap : Cheap c) (hn : 204 ≤ n)
    (small : c.a ≤ c.t.p → ∃ l, c.t.F l s b ≤ 74*c.t.p)
    (large : c.t.p < c.a → ∀ l, 2*c.t.F l s b ≤ (n-20)*c.t.p)
    (j : ℕ) (x : Bool) : c.calc.pass n (phase c j) x b = (x == s) := by
  apply force_column ht j x _ large
  intro le
  have cst := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg c.t.p)
  obtain ⟨l,hl⟩ := small le
  have p := cheap le (!l) l s b
  rw [sub_mul]
  cases l <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega

theorem force53 (ht : c.t.Good n) (cheap : Cheap c) (hn : 210 ≤ n)
    (short : c.t.F l s b < 52*c.t.p) (j : ℕ) (x : Bool) (tail : List Cell) :
    request n (c::tail) j x = (x == s) := by
  have bound := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg c.t.p)
  have ok (z : Bool) : c.calc.pass n (phase c j) x z = (x == s) := by
    have := ht.col l s z b
    apply force_one ht cheap (by omega) (fun _ => ⟨l,by omega⟩) _ j x
    intro _ a
    have := ht.row a l s z
    rw [sub_mul]
    omega
  rw [request,ok,ok];simp

theorem calc_same {a : Cell} {z v : Bool} (p : c.t.p = a.t.p)
    (prev : c.a = a.a) (e : ∀ l s, c.t.F l s b = a.t.F l s z) :
    c.calc.pass n v s b = a.calc.pass n v s z := by
  apply Bool.eq_iff_iff.mpr
  rw [Site.pass_iff,Site.pass_iff]
  simp only [Cell.calc,prev,p]
  split <;>
    simp only [Site.level,Site.R,Site.H,mixed,p,e]

theorem calc_flat (h : Descending.flat c.t) (v s : Bool) :
    c.calc.pass n v s false = c.calc.pass n v s true :=
  calc_same rfl rfl h

theorem calc_to_row {v : Bool} (h : c.calc.pass n v s b = true) :
    ∃ l, c.t.R n l s b ≤ c.t.level n v := by
  obtain ⟨l,hl⟩ := (Site.pass_iff _).mp h
  unfold Cell.calc at hl
  split at hl
  · rw [mixed_R,Site.level,mixed_H] at hl
    simp only [show (mixed c.t).p=c.t.p+c.t.p from rfl,Nat.cast_add] at hl
    rcases le_total (c.t.R n false s b) (c.t.R n true s b) with p|p
    · refine ⟨false,?_⟩
      unfold Site.level
      split_ifs at * <;> omega
    · refine ⟨true,?_⟩
      unfold Site.level
      split_ifs at * <;> omega
  · exact ⟨l,hl⟩
theorem erase (ht : c.t.Good n) (cheap : Cheap c) (hn : 210 ≤ n)
    (short : c.t.F l s b < 52*c.t.p) (v : Cell) (q : ℕ) (pre tail tail' : List Cell)
    (j : ℕ) (x : Bool) :
    request n (pre ++ v :: c :: tail) j x =
    request n (pre ++ ⟨fixCol v.t s q,v.a⟩ :: tail') j x := by
  induction pre generalizing j x with
  | nil =>
    simp only [List.nil_append]
    rw [request,force53 ht cheap hn short,request]
    have e : phase ⟨fixCol v.t s q,v.a⟩ j = phase v j := rfl
    rw [e]
    have f (z : Bool) : (Cell.mk (fixCol v.t s q) v.a).calc.pass n (phase v j) x z =
        v.calc.pass n (phase v j) x s := calc_same rfl rfl (fun _ _ => rfl)
    rw [f,f,ite_eq_left rfl]
    cases s <;> cases v.calc.pass n (phase v j) x false <;>
      cases v.calc.pass n (phase v j) x true <;> decide
  | cons a pre ih =>
    simp only [List.cons_append,request]
    split
    · rfl
    · apply ih

open Descending in
def atSite (A : Chain) (i : ℕ) (d : Bool) : Cell :=
  ⟨paySite A i d,(entry A (next i (!d))).p⟩

open Descending in
theorem cheap_at {A : Chain} {i : ℕ} (h : Good A n) (hi : live A i) (d : Bool) :
    Cheap (atSite A i d) := by
  intro le l l' z u
  rw [show (atSite A i d).t = paySite A i d from rfl, pay_flip A i d l,pay_flip A i d l']
  exact (pay_good h hi (!d)).small le u z l l'

end Burnside253.Incoming
end

-- Burnside253/IncomingClock
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Incoming
open BurnsideOdd Adaptive
variable {k : ℕ} {T : ℕ → Cell} {J : ℕ → ℕ} {n : ℤ}

private theorem peak (f : ℕ → ℕ) (m : ℕ) : ∃ i, i ≤ m ∧ ∀ j, j ≤ m → f j ≤ f i := by
  induction m with
  | zero => exact ⟨0,le_rfl,fun j h => by rw [show j = 0 by omega]⟩
  | succ m ih =>
    obtain ⟨i,hi,h⟩ := ih
    by_cases big : f i ≤ f (m+1)
    · refine ⟨m+1,le_rfl,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl|lt
      · exact le_rfl
      · exact (h j (by omega)).trans big
    · refine ⟨i,by omega,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl|lt
      · exact le_of_not_ge big
      · exact h j (by omega)

def Linked (T : ℕ → Cell) (k : ℕ) := ∀ i, i < k →
    (T i).t.q = (T (i+1)).t.p ∧ (T (i+1)).a = (T i).t.p

theorem advances (hk : 0 < k) (same : T k = T 0) (linked : Linked T k)
    (hj : ∀ i, i < k → J (i+1) = J i + tick (T i)) : J 0 < J k := by
  obtain ⟨i,hi,large⟩ := peak (fun i => (T i).t.p) (k-1)
  have left : (T i).a ≤ (T i).t.p := by
    cases i with
    | zero =>
      have e := (linked (k-1) (by omega)).2
      rw [show k-1+1=k by omega,same] at e
      rw [e]; exact large _ le_rfl
    | succ j =>
      rw [(linked j (by omega)).2]
      exact large j (by omega)
  have right : (T i).t.q ≤ (T i).t.p := by
    rw [(linked i (by omega)).1]
    by_cases e : i+1=k
    · rw [e,same]; exact large _ (by omega)
    · exact large _ (by omega)
  have one := hj i (by omega)
  rw [show tick (T i) = 1 by simp [tick,left,right]] at one
  have mono (a b : ℕ) (le : a ≤ b) (end' : b ≤ k) : J a ≤ J b := by
    induction b with
    | zero => rw [show a=0 by omega]
    | succ b ih =>
      by_cases eq : a=b+1
      · rw [eq]
      · have := ih (by omega) (by omega)
        rw [hj b (by omega)]
        omega
  have := mono 0 i (by omega) (by omega)
  have := mono (i+1) k (by omega) le_rfl
  omega

private theorem first {a m : ℕ}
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

theorem no_three (hk : 0 < k)
    (same : ∀ i, i < 2*k → T (i+k) = T i)
    (linked : Linked T k)
    (hj : ∀ i, i < 3*k → J (i+1) = J i + tick (T i))
    (good : ∀ i, i < 2*k → (T i).t.Good n)
    (cont : ∀ i, i < 3*k → ∃ s, (T i).calc.Continues n (phase (T i) (J i)) s) : False := by
  have he := same 0 (by omega)
  rw [Nat.zero_add] at he
  have lt := advances hk he linked (J := J) (fun i hi => hj i (by omega))
  let d := J k - J 0
  have hd : 0 < d := by unfold d; omega
  have shift : ∀ i, i ≤ 2*k → J (i+k) = J i + d := by
    intro i
    induction i with
    | zero => rw [Nat.zero_add]; unfold d; omega
    | succ i ih =>
      intro h
      rw [show i+1+k = i+k+1 by omega, hj (i+k) (by omega), hj i (by omega),
        same i h, ih (by omega)]
      omega
  have hi := shift k (by omega)
  rw [show k+k = 2*k by omega] at hi
  apply tm_overlapFree d (J 0)
  refine ⟨hd,?_⟩
  intro j hj'
  obtain ⟨i,hip,eq,ha,hq⟩ := first (m := 2*k) (J := J) (T := T) (a := J 0+j)
    (fun i hi => hj i (by omega)) (by omega) (by unfold d at *; omega)
  obtain ⟨s,hc⟩ := cont i (by omega)
  obtain ⟨s',hc'⟩ := cont (i+k) (by omega)
  rw [same i hip, shift i (by omega)] at hc'
  simp only [phase,ha,↓reduceIte] at hc hc'
  rw [← eq]
  exact Site.unique (good_calc (good i hip)) (small_calc hq) hc hc'

def seg (T : ℕ → Cell) : ℕ → ℕ → List Cell
  | _, 0 => []
  | i, m+1 => T i :: seg T (i+1) m

def idx (T : ℕ → Cell) (j : ℕ) : ℕ → ℕ
  | 0 => j
  | i+1 => idx T j i + tick (T i)

variable {n : ℤ} {T : ℕ → Cell} {j a m k : ℕ} {left right : List Cell} {s : Bool}

theorem continues_of_ne
    (h : request n (seg T a m ++ left) (idx T j a) s ≠
         request n (seg T a m ++ right) (idx T j a) s) :
    ∀ i, a ≤ i → i < a+m → ∃ b, (T i).calc.Continues n (phase (T i) (idx T j i)) b := by
  induction m generalizing a s with
  | zero => intros; omega
  | succ m ih =>
    intro i lo hi
    have hc : (T a).calc.Continues n (phase (T a) (idx T j a)) s := by
      intro he
      apply h
      simp only [seg, List.cons_append, request, he, ↓reduceIte]
    by_cases e : i = a
    · subst i; exact ⟨s,hc⟩
    · unfold Site.Continues at hc
      simp only [seg, List.cons_append, request, hc, ↓reduceIte] at h
      exact ih (a := a+1) h i (by omega) (by omega)

theorem independent (hk : 0 < k)
    (same : ∀ i, i < 2*k → T (i+k) = T i)
    (linked : Linked T k)
    (good : ∀ i, i < 2*k → (T i).t.Good n)
    (left right : List Cell) (j : ℕ) (s : Bool) :
    request n (seg T 0 (3*k) ++ left) j s = request n (seg T 0 (3*k) ++ right) j s := by
  by_contra h
  exact no_three (J := idx T j) hk same linked (fun _ _ => rfl) good
    (fun i hi => continues_of_ne (a := 0) (j := j) h i (Nat.zero_le i) (by omega))

end Burnside253.Incoming
end

-- Burnside253/IncomingChoice
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The simultaneous choice with a test depending on the incoming
period. Shares the chain, cost, tie and minimum definitions. -/
namespace Burnside253.Incoming
open Adaptive Descending

def routeCells (A : Chain) (d : Bool) : ℕ → ℕ → List Cell
  | _, 0 => []
  | i, k+1 => if live A i then atSite A i d :: routeCells A d (next i d) k else []

def walk (A : Chain) (i : ℕ) (d : Bool) := routeCells A d i (room A i d)

structure Valid (A : Chain) (n : ℤ) : Prop extends Descending.Good A n

def allow (A : Chain) (n : ℤ) (x : State) (i : ℕ) (d b : Bool) : Bool :=
  if silent A i d then !b
  else if (entry A i).p < (entry A (next i d)).p then b == x (next i d)
  else request n (walk A (next i d) d) 0 b

def basis (A : Chain) (i : ℕ) (L R : SetB) : Bool :=
  pick (site A i true) L R ((entry A i).tie L R)

/-- One simultaneous update, reading the state only at larger periods. -/
def step (A : Chain) (n : ℤ) (x : State) (i : ℕ) : Bool :=
  if live A i then
    let L := allow A n x i false
    let R := allow A n x i true
    pick (paySite A i true) L R (basis A i L R)
  else false

variable {A : Chain} {n : ℤ} {i j k : ℕ} {d s l b : Bool} {x y : State}

theorem walk_eq (hi : live A i) (d : Bool) :
    walk A i d = atSite A i d :: walk A (next i d) d := by
  have len : room A i d = room A (next i d) d + 1 := by
    unfold live at hi
    cases d <;> simp [room,next] <;> omega
  unfold walk
  rw [len,routeCells]; simp only [hi,↓reduceIte]

theorem Valid.walk_good (h : Valid A n) (i : ℕ) (d : Bool) :
    ∀ t ∈ walk A i d, t.t.Good n := by
  suffices aux : ∀ k i, ∀ t ∈ routeCells A d i k, t.t.Good n from aux _ _
  intro k
  induction k with
  | zero => simp [routeCells]
  | succ k ih =>
    intro a t ht
    rw [routeCells] at ht
    split at ht
    · next ha =>
      rcases List.mem_cons.mp ht with rfl|ht'
      · exact pay_good h.toGood ha _
      · exact ih _ _ ht'
    · contradiction

theorem Valid.nonempty (h : Valid A n) (x : State) (i : ℕ) (d : Bool) :
    ∃ b, allow A n x i d b = true := by
  unfold allow
  by_cases hs : silent A i d
  · exact ⟨false,by simp [hs]⟩
  by_cases he : (entry A i).p < (entry A (next i d)).p
  · exact ⟨x (next i d),by simp [hs,he]⟩
  obtain ⟨z,hz⟩ := admitted (h.walk_good (next i d) d)
  exact ⟨z,by simp [hs,he,hz]⟩

theorem step_congr (n : ℤ)
    (eq : ∀ j, live A j → (entry A i).p < (entry A j).p → x j = y j) :
    step A n x i = step A n y i := by
  have same (d : Bool) : allow A n x i d = allow A n y i d := by
    funext b
    unfold allow
    split
    · rfl
    · next h =>
      split
      · next lt =>
        have hv : live A (next i d) := by
          by_contra no; exact h (Or.inl no)
        rw [eq _ hv lt]
      · rfl
  unfold step
  rw [same,same]

def round (A : Chain) (n : ℤ) : ℕ → State
  | 0 => fun _ => false
  | k+1 => step A n (round A n k)

/-- Executable descending sweep. After k rounds all p > maxPeriod-k
are final. The +1 handles arbitrary input with period zero. -/
def solve (A : Chain) (n : ℤ) : State := round A n (largest A+1)

theorem stable (A : Chain) (n : ℤ) (k i : ℕ)
    (enough : largest A < (entry A i).p+k) :
    step A n (round A n k) i = round A n k i := by
  induction k generalizing i with
  | zero => have := le_largest A i; omega
  | succ k ih =>
    rw [round]
    apply step_congr
    intro j _ higher
    apply ih
    omega

theorem solve_eq (A : Chain) (n : ℤ) (i : ℕ) :
    solve A n i = step A n (solve A n) i :=
  (stable A n (largest A+1) i (by omega)).symm

theorem unique (eq : ∀ i, x i = step A n x i) : x = solve A n := by
  funext i
  by_cases hi : live A i
  · refine descending (A:=A) (P:=fun j => x j = solve A n j) ?_ i hi
    intro j _ ih
    exact (eq j).trans ((step_congr n ih).trans (solve_eq A n j).symm)
  · rw [eq i,solve_eq A n i]
    simp [step,hi]

theorem outside (h : ¬live A i) (n : ℤ) : solve A n i = false := by
  rw [solve_eq]
  simp [step,h]

/-- The witness in the admissible rectangle, with the winner as its
middle coordinate. We use the same order of arguments in either walk. -/
def Best (A : Chain) (n : ℤ) (i : ℕ) (l b : Bool) : Prop :=
  Minimum (paySite A i true)
    (fun z => allow A n (solve A n) i false z = true)
    (fun z => allow A n (solve A n) i true z = true)
    l (solve A n i) b

theorem Valid.best (h : Valid A n) (hi : live A i) : ∃ l b, Best A n i l b := by
  let x := solve A n
  let L := allow A n x i false
  let R := allow A n x i true
  have choose : solve A n i = pick (paySite A i true) L R (basis A i L R) := by
    rw [solve_eq A n i]
    unfold step
    simp only [hi,↓reduceIte]
    rfl
  obtain ⟨l,b,hb⟩ := pick_minimum (paySite A i true) (L:=L) (R:=R)
    (h.nonempty _ _ _) (h.nonempty _ _ _) (basis A i L R)
  exact ⟨l,b,show Minimum (paySite A i true) (fun z => L z = true) (fun z => R z = true)
    l (solve A n i) b by rw [choose]; exact hb⟩


def Accepted (A : Chain) (n : ℤ) (i : ℕ) : Prop :=
  ∀ d, request n (walk A i d) 0 (solve A n i) = true

private theorem Valid.first (h : Valid A n) (hi : live A i)
    (ih : ∀ j, live A j → (entry A i).p < (entry A j).p → Accepted A n j)
    (d : Bool) (l b : Bool)
    (ok : allow A n (solve A n) i d b = true)
    (cell : (paySite A i d).F l (solve A n i) b ≤ (paySite A i d).F l (!(solve A n i)) b)
    (other : allow A n (solve A n) i d (!b) = true →
      (paySite A i d).F l (solve A n i) b ≤ (paySite A i d).F l (!(solve A n i)) (!b)) :
    request n (walk A i d) 0 (solve A n i) = true := by
  rw [walk_eq hi d]
  by_cases hs : silent A i d
  · obtain ⟨z,hz⟩ := admitted (h.walk_good (next i d) d)
    rw [pay_quiet h.toGood hi hs _ _ b z,pay_quiet h.toGood hi hs _ _ b z] at cell
    apply winner (c:=atSite A i d) (pay_good h.toGood hi d) (cheap_at h.toGood hi d)
      (h.walk_good _ _) cell hz
    intro _ _
    change _ ≤ (paySite A i d).F _ _ (!z)
    rw [pay_quiet h.toGood hi hs _ _ (!z) z]
    exact cell
  · apply winner (c:=atSite A i d) (pay_good h.toGood hi d) (cheap_at h.toGood hi d)
      (h.walk_good _ _) cell
    · have live' : live A (next i d) := by
        by_contra no; exact hs (Or.inl no)
      by_cases lt : (entry A i).p < (entry A (next i d)).p
      · have eq : b = solve A n (next i d) := by simpa [allow,hs,lt] using ok
        rw [eq]
        exact ih _ live' lt d
      · simpa [allow,hs,lt] using ok
    · intro le pass
      change (entry A (next i d)).p ≤ (entry A i).p at le
      apply other
      simp [allow,hs,le.not_gt,pass]

/-- Every chosen bit passes from either direction at the initial index.
Only previously frozen *larger* neighbours enter the induction hypothesis. -/
theorem Valid.accepted (h : Valid A n) (hi : live A i) : Accepted A n i := by
  refine descending (A:=A) (P:=Accepted A n) ?_ i hi
  intro j hj ih
  obtain ⟨a,b,w⟩ := h.best hj
  unfold Best at w
  have cell := w.low a w.left b w.right (!(solve A n j))
  intro d
  cases d
  · apply h.first hj ih false b a w.left
    · rw [pay_flip A j false,pay_flip A j false]
      exact cell
    intro p
    rw [pay_flip A j false,pay_flip A j false]
    exact w.low _ p b w.right _
  · exact h.first hj ih true a b w.right cell (fun p => w.low a w.left _ p _)

/-- For measuring a length the two bits of a silent neighbour are
interchangeable, even though the construction uses the dummy zero. -/
def Usable (A : Chain) (n : ℤ) (i : ℕ) (d b : Bool) : Prop :=
  silent A i d ∨ allow A n (solve A n) i d b = true

theorem Valid.actual (h : Valid A n) (i : ℕ) (d : Bool) :
    Usable A n i d (solve A n (next i d)) := by
  by_cases hs : silent A i d
  · exact .inl hs
  · have hv : live A (next i d) := by
      by_contra no; exact hs (Or.inl no)
    right
    have accept := h.accepted hv d
    simp [allow,hs,accept]

theorem Valid.pay_replace (h : Valid A n) (hi : live A i) (hd : Usable A n i d b) :
    ∃ b', allow A n (solve A n) i d b' = true ∧
      ∀ a s, (paySite A i d).F a s b' = (paySite A i d).F a s b := by
  rcases hd with quiet|yes
  · exact ⟨false,by simp [allow,quiet],fun a s => pay_quiet h.toGood hi quiet a s _ _⟩
  · exact ⟨b,yes,fun _ _ => rfl⟩

theorem Valid.pay_cheap (h : Valid A n) (hi : live A i) {a c : Bool}
    (ha : Usable A n i d a) (hc : Usable A n i d c) (l s : Bool) :
    (paySite A i d).F l s a < (paySite A i d).F l s c + 12*(paySite A i d).p := by
  have ht := pay_good h.toGood hi d
  have pos := ht.pos
  by_cases hs : silent A i d
  · rw [pay_quiet h.toGood hi hs l s a c]; omega
  · by_cases ht' : (entry A i).p < (entry A (next i d)).p
    · have eq : a = c := by
        simp only [Usable,hs,false_or,allow,↓reduceIte,ht',beq_iff_eq] at ha hc
        exact ha.trans hc.symm
      rw [eq]; omega
    · exact ht.small (le_of_not_gt ht') l s a c

/-- The estimate is uniform on the entire admissible rectangle. In
particular the sharp bound remains valid after replacing both queried
bits by their eventual winners. -/
theorem Valid.pay_rectangle (h : Valid A n) (hi : live A i) {a c : Bool}
    (ha : Usable A n i false a) (hc : Usable A n i true c) (w : Best A n i l b) :
    let t := paySite A i true
    let z := solve A n i
    t.F a z c < t.F l z b + 24*t.p ∧
    (∀ s, t.F l z b ≤ t.F a s c) ∧
    2*t.F a z c < t.H n + 44*t.p ∧
    t.H n - 44*t.p < 2*t.F a (!z) c := by
  dsimp only
  unfold Best at w
  obtain ⟨a',la,ea⟩ := h.pay_replace hi ha
  obtain ⟨c',rc,ec⟩ := h.pay_replace hi hc
  have lb (s) : (paySite A i true).F l (solve A n i) b ≤ (paySite A i true).F a s c := by
    have w' := w.low a' la c' rc s
    have e : (paySite A i true).F a' s c' = (paySite A i true).F a s c' := by
      rw [pay_flip A i true a',pay_flip A i true a]
      exact ea c' s
    exact w'.trans_eq (e.trans (ec a s))
  have lcost : (paySite A i true).F a (solve A n i) c <
      (paySite A i true).F l (solve A n i) c + 12*(paySite A i true).p :=
    by
      rw [pay_flip A i true a,pay_flip A i true l]
      exact h.pay_cheap hi ha (Or.inr w.left) c _
  have rcost := h.pay_cheap hi hc (Or.inr w.right) l (solve A n i)
  have sum := (pay_good h.toGood hi true).sum a (solve A n i) c
  have := lb (!(solve A n i))
  exact ⟨by omega,lb,by omega,by omega⟩

theorem Valid.replace (h : Valid A n) (hi : live A i) (hd : Usable A n i d b) :
    ∃ b', allow A n (solve A n) i d b' = true ∧
      ∀ a s, (site A i d).F a s b' = (site A i d).F a s b := by
  rcases hd with quiet|yes
  · exact ⟨false,by simp [allow,quiet],fun a s => h.toGood.quiet hi quiet a s _ _⟩
  · exact ⟨b,yes,fun _ _ => rfl⟩

theorem Valid.cheap (h : Valid A n) (hi : live A i) {a c : Bool}
    (ha : Usable A n i d a) (hc : Usable A n i d c) (l s : Bool) :
    (site A i d).F l s a < (site A i d).F l s c + 12*(site A i d).p := by
  have ht := h.table i hi d
  have pos := ht.pos
  by_cases hs : silent A i d
  · rw [h.toGood.quiet hi hs l s a c]; omega
  · by_cases ht' : (entry A i).p < (entry A (next i d)).p
    · have eq : a = c := by
        simp only [Usable,hs,false_or,allow,↓reduceIte,ht',beq_iff_eq] at ha hc
        exact ha.trans hc.symm
      rw [eq]; omega
    · exact ht.small (le_of_not_gt ht') l s a c

/-- The estimate is uniform on the entire admissible rectangle. In
particular the sharp bound remains valid after replacing both queried
bits by their eventual winners. -/
theorem Valid.rectangle (h : Valid A n) (hi : live A i) {a c : Bool}
    (ha : Usable A n i false a) (hc : Usable A n i true c) (w : Best A n i l b) :
    let t := site A i true
    let z := solve A n i
    t.F a z c < t.F l z b + 24*t.p ∧
    (∀ s, t.F l z b ≤ t.F a s c ∨ t.F l z b < 86*t.p ∧ 85*t.p < t.F a s c) ∧
    2*t.F a z c < t.H n + 44*t.p ∧
    t.H n - 44*t.p < 2*t.F a (!z) c := by
  dsimp only
  have paid := h.pay_rectangle hi ha hc w
  dsimp only at paid
  have lcost : (site A i true).F a (solve A n i) c <
      (site A i true).F l (solve A n i) c + 12*(site A i true).p :=
    h.cheap hi ha (Or.inr w.left) c _
  have rcost := h.cheap hi hc (Or.inr w.right) l (solve A n i)
  have sum := (h.table i hi true).sum a (solve A n i) c
  have ps : (paySite A i true).p = (site A i true).p := rfl
  simp only [Site.H,ps] at paid sum ⊢
  refine ⟨by omega,?_,?_,?_⟩
  · intro s
    have l := pay_band A i true l (solve A n i) b
    have r := pay_band A i true a s c
    have := paid.2.1 s
    dsimp only at l r
    omega
  · have v := pay_band A i true a (solve A n i) c
    dsimp only at v
    omega
  · have v := pay_band A i true a (!(solve A n i)) c
    simp only [Bool.not_not] at v
    omega

theorem Valid.output (h : Valid A n) (hi : live A i) :
    let t := site A i true
    let z := solve A n i
    let a := solve A n (i-1)
    let c := solve A n (i+1)
    2*t.F a z c < t.H n + 44*t.p ∧ t.H n - 44*t.p < 2*t.F a (!z) c := by
  obtain ⟨_,_,w⟩ := h.best hi
  exact (h.rectangle hi (h.actual _ false) (h.actual _ true) w).2.2



theorem Valid.forced53 (h : Valid A n) (hi : live A i) (hn : 210 ≤ n)
    (short : (site A i true).F l s b < 52*(site A i true).p) :
    solve A n i = s ∧ ∀ d j z, request n (walk A i d) j z = (z == s) := by
  have short' : (paySite A i true).F l s b < 52*(paySite A i true).p := by
    rw [pay_unchanged h.toGood hi (by omega)]
    exact short
  have short'' : (paySite A i false).F b s l < 52*(paySite A i false).p := by
    rw [pay_unchanged h.toGood hi (by omega)]
    exact short
  have all (d j z) : request n (walk A i d) j z = (z == s) := by
    rw [walk_eq hi d]
    cases d
    · exact force53 (l:=b) (b:=l) (pay_good h.toGood hi false) (cheap_at h.toGood hi false) hn short'' j z _
    · exact force53 (l:=l) (b:=b) (pay_good h.toGood hi true) (cheap_at h.toGood hi true) hn short' j z _
  have yes := h.accepted hi true
  rw [all] at yes
  exact ⟨beq_iff_eq.mp yes,all⟩

end Burnside253.Incoming
end

-- Burnside253/IncomingSmall
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Incoming
open Descending Adaptive
variable {A : Chain} {n : ℤ} {i : ℕ} {s : Bool} {c : Cell}

/-- A continuing request forces every cell to have a long reading,
including the cells with the opposite value of the requested bit. -/
theorem long_cell (ht : c.t.Good n) (cheap : Cheap c) {j : ℕ}
    (hc : c.calc.Continues n (phase c j) s) (a i b : Bool) :
    c.t.H n - (if c.a ≤ c.t.p then 98 else 104)*(c.t.p:ℤ) < 2*c.t.F a i b := by
  obtain ⟨⟨b',l',h'⟩,b'',h''⟩ := Site.sides hc
  have bad := h'' a
  split
  · next le =>
    have shrink : c.calc = mixed c.t := ite_eq_left le
    rw [shrink,Site.level,mixed_R,mixed_H] at h' bad
    simp only [show (mixed c.t).p=c.t.p+c.t.p from rfl,Nat.cast_add,Site.R] at h' bad
    have := ht.pos
    by_cases hs : i = s
    · subst i
      have := (ht.sum false s b'').1
      have := (ht.sum true s b'').1
      have := cheap le (!a) a s b''
      have := ht.col a s b'' b
      cases a <;> simp only [Bool.not_true,Bool.not_false] at * <;>
        split at bad <;> omega
    · have eq : i = !s := by cases i <;> cases s <;> simp_all
      subst i
      have := (ht.sum false s b').1
      have := (ht.sum true s b').1
      have := cheap le (!a) a (!s) b'
      have := ht.col a (!s) b' b
      cases a <;> simp only [Bool.not_true,Bool.not_false] at * <;>
        split at h' <;> omega
  · next large =>
    simp only [phase,large,Cell.calc,Site.level,Site.R,↓reduceIte] at h' bad
    by_cases hs : i = s
    · subst i
      have := (ht.sum a s b'').1
      have := ht.col a s b'' b
      omega
    · have eq : i = !s := by cases i <;> cases s <;> simp_all
      subst i
      have := (ht.sum l' s b').1
      have := ht.col l' (!s) b' b
      have := ht.row l' a (!s) b
      omega

theorem above61 (ht : c.t.Good n) (cheap : Cheap c) (hn : 233 ≤ n) {j : ℕ}
    (hc : c.calc.Continues n (phase c j) s) (a i b : Bool) :
    (if c.a ≤ c.t.p then 123 else 129)*(c.t.p:ℤ) < 2*c.t.F a i b := by
  have bound : 233*(c.t.p:ℤ) ≤ c.t.H n :=
    mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg _)
  have e := long_cell ht cheap hc a i b
  by_cases le : c.a ≤ c.t.p <;> simp only [le,↓reduceIte] at e ⊢ <;> omega

/-- The actual column propagates acceptance from the end of the ray.
An initial test at a smaller site need not succeed in both columns. -/
theorem Valid.profile (h : Valid A n) (x : State)
    (small : ∀ i, live A i →
      let t := site A i true
      2*t.F (x (i-1)) (x i) (x (i+1)) ≤ t.H n - 44*t.p)
    (d : Bool) (j : ℕ) : request n (walk A j d) 0 (x j) = true := by
  suffices aux : ∀ k j, room A j d < k → request n (walk A j d) 0 (x j) = true from
    aux _ _ (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro j len
    by_cases hj : live A j
    · have shorter : room A (next j d) d < k := by
        unfold live at hj
        cases d <;> simp [room,next] at len ⊢ <;> omega
      have bound := small j hj
      have bound' : 2*(paySite A j true).F (x (j-1)) (x j) (x (j+1)) ≤
          (paySite A j true).H n - 44*(paySite A j true).p := by
        have paid := pay_band A j true (x (j-1)) (x j) (x (j+1))
        have sum := (h.table j hj true).sum (x (j-1)) (x j) (x (j+1))
        have per : (paySite A j true).p = (site A j true).p := rfl
        simp only [Site.H,per] at sum bound paid ⊢
        omega
      clear bound
      have bound := bound'
      have sum := ((pay_good h.toGood hj true).sum (x (j-1)) (x j) (x (j+1))).1
      have least : (paySite A j true).F (x (j-1)) (x j) (x (j+1)) ≤
          (paySite A j true).F (x (j-1)) (!(x j)) (x (j+1)) := by
        omega
      rw [walk_eq hj]
      have ok := ih _ shorter
      have more (d : Bool) (l : Bool)
          (h : 2*(paySite A j d).F l (x j) (x (next j d)) ≤
            (paySite A j d).H n - 44*(paySite A j d).p)
          (ht : (paySite A j d).Good n) (le : (paySite A j d).q ≤ (paySite A j d).p) :
          (paySite A j d).F l (x j) (x (next j d)) ≤ (paySite A j d).F l (!(x j)) (!(x (next j d))) := by
        have := (ht.sum l (x j) (!(x (next j d)))).1
        have := ht.small le l (x j) (!(x (next j d))) (x (next j d))
        omega
      cases d
      · have lb : 2*(paySite A j false).F (x (j+1)) (x j) (x (j-1)) ≤
            (paySite A j false).H n - 44*(paySite A j false).p := by
          rw [pay_flip A j false]
          exact bound
        rw [pay_flip A j true (x (j-1)), pay_flip A j true (x (j-1))] at least
        exact winner (c:=atSite A j false) (l:=x (j+1)) (b:=x (j-1))
          (pay_good h.toGood hj false) (cheap_at h.toGood hj _) (h.walk_good _ _) least ok
          (fun le _ => more false _ lb (pay_good h.toGood hj false) le)
      · exact winner (c:=atSite A j true) (l:=x (j-1)) (b:=x (j+1))
          (pay_good h.toGood hj true) (cheap_at h.toGood hj _) (h.walk_good _ _) least ok
          (fun le _ => more true _ bound (pay_good h.toGood hj true) le)
    · have emp : walk A j d = [] := by
        unfold walk
        cases room A j d <;> simp [routeCells,hj]
      rw [emp]; rfl

theorem Valid.agree (h : Valid A n) (x : State)
    (small : ∀ i, live A i →
      let t := site A i true
      2*t.F (x (i-1)) (x i) (x (i+1)) ≤ t.H n - 44*t.p) :
    ∀ i, live A i → solve A n i = x i := by
  have yes (j : ℕ) (_ : live A j) (d : Bool) := h.profile x small d j
  apply descending (A:=A) (P:=fun i => solve A n i = x i)
  intro j hj ih
  have usable (d : Bool) : Usable A n j d (x (next j d)) := by
    by_cases hs : silent A j d
    · exact Or.inl hs
    · right
      have hv : live A (next j d) := by
        by_contra no; exact hs (Or.inl no)
      by_cases bigger : (entry A j).p < (entry A (next j d)).p
      · simp [allow,hs,bigger,ih _ hv bigger]
      · simpa [allow,hs,bigger] using yes _ hv d
  obtain ⟨l,b,w⟩ := h.best hj
  have lower := (h.rectangle hj (usable false) (usable true) w).2.2.2
  have bound := small j hj
  by_contra ne
  have eq : (!solve A n j) = x j := by
    cases e : solve A n j <;> cases e' : x j <;> simp [e,e'] at ne ⊢
  rw [eq] at lower
  exact not_lt_of_ge bound lower

theorem Valid.zero (h : Valid A n)
    (small : ∀ i, live A i →
      let t := site A i true
      2*t.F false false false ≤ t.H n - 44*t.p) :
    ∀ i, solve A n i = false := by
  intro j
  by_cases hj : live A j
  · exact h.agree (fun _ => false) small j hj
  · exact outside hj n


end Burnside253.Incoming
end

-- Burnside253/Sweep
section
-- SPDX-License-Identifier: GPL-3.0-only


/-!
# A finite sweep through the tables

All width offsets and turn thresholds are doubled. A path uses actual
single-bit updates at live indices, so even the values of the state
outside the chain are preserved. No fresh occurrences are modeled by
the tables. Their bound is needed separately in the passage to words.
-/

namespace Burnside253.Sweep
open Descending Adaptive Relation

variable {A : Chain} {n q r c : ℤ} {x y : State} {i k : ℕ} {P : State → Prop}

def len (A : Chain) (x : State) (i : ℕ) : ℤ :=
  (site A i true).F (x (i-1)) (x i) (x (i+1))

def bound (A : Chain) (n q : ℤ) (x : State) (i : ℕ) : Prop :=
  2 * len A x i ≤ (n + q) * (site A i true).p

def Width (A : Chain) (n q : ℤ) (x : State) : Prop :=
  ∀ i, live A i → bound A n q x i

def Guard (A : Chain) (n r : ℤ) (x : State) : Prop :=
  Width A n 83 x ∧ ∀ i, live A i → i = A.length → bound A n r x i

def Flip (A : Chain) (c : ℤ) (x y : State) : Prop :=
  ∃ i, live A i ∧ c * (site A i true).p < 2 * len A x i ∧
    y = Function.update x i (!(x i))

def Edge (A : Chain) (c : ℤ) (P : State → Prop) (x y : State) : Prop :=
  P x ∧ P y ∧ Flip A c x y

theorem Flip.outside (h : Flip A c x y) (j : ℕ) (hj : ¬live A j) : x j = y j := by
  obtain ⟨i,hi,_,rfl⟩ := h
  rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

theorem path_outside (h : ReflTransGen (Flip A c) x y) (j : ℕ) (hj : ¬live A j) :
    x j = y j := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (e.outside j hj)

theorem edge_outside (h : EqvGen (Edge A c P) x y) (j : ℕ) (hj : ¬live A j) :
    x j = y j := by
  induction h with
  | rel _ _ h => exact h.2.2.outside j hj
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem bound.mono (hb : bound A n q x i) (h : q ≤ r) : bound A n r x i :=
  hb.trans (mul_le_mul_of_nonneg_right (add_le_add_right h n) (Int.natCast_nonneg _))

theorem Width.mono (hx : Width A n q x) (h : q ≤ r) : Width A n r x :=
  fun i hi => (hx i hi).mono h

/-- The first k positions still have their original values. -/
def mix (x y : State) (k : ℕ) : State := fun j => if j ≤ k then x j else y j

theorem mix_last (out : ∀ i, ¬live A i → x i = y i) :
    mix x y A.length = x := by
  funext j
  unfold mix
  split
  · rfl
  · exact (out j (by unfold live; omega)).symm

theorem mix_zero (out : ∀ i, ¬live A i → x i = y i) : mix x y 0 = y := by
  funext j
  unfold mix
  split
  · exact out j (by unfold live; omega)
  · rfl

theorem mix_update (hi : 0 < i) :
    mix x y (i-1) = Function.update (mix x y i) i (y i) := by
  funext j
  by_cases eq : j = i
  · subst j; rw [Function.update_self]; simp [mix,show ¬i ≤ i-1 by omega]
  · rw [Function.update_of_ne eq]
    simp only [mix,show j ≤ i-1 ↔ j ≤ i by omega]

theorem mix_here :
    len A (mix x y i) i = (site A i true).F (x (i-1)) (x i) (y (i+1)) := by
  simp [len,mix,show i - 1 ≤ i by omega,show ¬i+1 ≤ i by omega]

theorem mix_after (hi : 0 < i) :
    len A (mix x y (i-1)) i = (site A i true).F (x (i-1)) (y i) (y (i+1)) := by
  simp [len,mix,show ¬i ≤ i-1 by omega,show ¬i+1 ≤ i-1 by omega]

theorem walk (out : ∀ i, ¬live A i → x i = y i)
    (safe : ∀ k, k ≤ A.length → P (mix x y k))
    (turn : ∀ i, live A i → x i ≠ y i → c * (site A i true).p < 2 * len A (mix x y i) i) :
    ReflTransGen (Edge A c P) x y := by
  suffices h : ∀ k, k ≤ A.length → ReflTransGen (Edge A c P) (mix x y k) (mix x y 0) by
    simpa only [mix_last out,mix_zero out] using h _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => .refl
  | succ k ih =>
    intro hk
    have he : mix x y k = Function.update (mix x y (k+1)) (k+1) (y (k+1)) :=
      mix_update (Nat.succ_pos k)
    have hv : mix x y (k+1) (k+1) = x (k+1) := by simp [mix]
    by_cases eq : x (k+1) = y (k+1)
    · have same : mix x y k = mix x y (k+1) := by
        rw [he,← eq,← hv,Function.update_eq_self]
      exact same ▸ ih (by omega)
    · have ne : y (k+1) = !(x (k+1)) := by
        cases a : x (k+1) <;> cases b : y (k+1) <;> simp_all
      have hl : live A (k+1) := ⟨Nat.succ_pos k,hk⟩
      apply ReflTransGen.head _ (ih (by omega))
      refine ⟨safe _ hk,safe _ (by omega),_,hl,turn _ hl eq,?_⟩
      rw [hv,← ne]; exact he

theorem to_eqv (h : ReflTransGen (Edge A c P) x y) : EqvGen (Edge A c P) x y := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact .trans _ _ _ ih (.rel _ _ e)


/-- Scan from the right. At a site the right neighbour b is fixed and
the left neighbour is still free to change. -/
def worst (t : Site) (s b : Bool) : ℤ := max (t.F false s b) (t.F true s b)

def choose (t : Site) (b : Bool) : Bool :=
  if worst t false b ≤ worst t true b then false else true

variable {t : Site}

theorem chosen_le (t : Site) (s b : Bool) :
    worst t (choose t b) b ≤ worst t s b := by
  unfold choose
  split <;> cases s <;> omega

theorem worst_le (g : t.Good n) (l s b : Bool) :
    worst t s b < t.F l s b + 21*t.p :=
  max_lt (g.row _ _ _ _) (g.row _ _ _ _)

theorem le_worst (t : Site) (l s b : Bool) : t.F l s b ≤ worst t s b := by
  cases l
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem chosen_bound (g : t.Good n) (l b : Bool) :
    2 * t.F l (choose t b) b < (n+41) * (t.p : ℤ) := by
  have w := chosen_le t (!(choose t b)) b
  have e := le_worst t l (choose t b) b
  have a := worst_le g l (!(choose t b)) b
  have z := (g.sum l (choose t b) b).2
  unfold Site.H at z
  rw [add_mul]
  omega

theorem chosen_turn (g : t.Good n) (l s b : Bool) (ne : s ≠ choose t b) :
    (n-41) * (t.p : ℤ) < 2 * t.F l s b := by
  have hn : (!s) = choose t b := by
    cases s <;> cases h : choose t b <;> simp_all
  have w := chosen_le t s b
  have e := le_worst t l (choose t b) b
  have a := worst_le g l s b
  have z := (g.sum l s b).1
  rw [hn] at z
  unfold Site.H at z
  rw [sub_mul]
  omega

/-- The right exterior bit is read only at the first step. -/
def plan (A : Chain) (x : State) : ℕ → Bool
  | 0 => x (A.length+1)
  | k+1 => choose (site A (A.length-k) true) (plan A x k)

def target (A : Chain) (x : State) : State := fun i =>
  if live A i then plan A x (A.length+1-i) else x i

theorem target_out (A : Chain) (x : State) (i : ℕ) (hi : ¬live A i) :
    x i = target A x i := by simp [target,hi]

theorem target_eq (x : State) (hi : live A i) :
    target A x i = choose (site A i true) (target A x (i+1)) := by
  obtain ⟨pos,le⟩ := hi
  have succ : target A x (i+1) = plan A x (A.length-i) := by
    by_cases eq : i = A.length
    · subst i
      rw [← target_out A x _ (by unfold live; omega),Nat.sub_self,plan]
    · simp [target,show live A (i+1) from ⟨by omega,by omega⟩]
  rw [succ,target,ite_eq_left (show live A i from ⟨pos,le⟩),
    show A.length+1-i = A.length-i+1 by omega,plan,show A.length-(A.length-i) = i by omega]

theorem target_core (g : Good A n) (x : State) : Width A n 41 (target A x) := by
  intro i hi
  unfold bound len
  rw [target_eq x hi]
  exact (chosen_bound (g.table _ hi true) _ _).le

theorem target_step (g : Good A n) (x : State) (i : ℕ) (hi : live A i)
    (ne : x i ≠ target A x i) :
    (n-41) * (site A i true).p < 2 * len A (mix x (target A x) i) i := by
  rw [target_eq x hi] at ne
  rw [mix_here]
  exact chosen_turn (g.table _ hi true) _ _ _ ne

theorem target_walk (g : Good A n) (hc : c ≤ n-41) (x : State)
    (safe : ∀ k, k ≤ A.length → P (mix x (target A x) k)) :
    ReflTransGen (Edge A c P) x (target A x) := by
  apply walk (target_out A x) safe
  intro i hi ne
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg _))
    (target_step g x i hi ne)

theorem core (g : Good A n) (hn : 231 ≤ n) (x : State) :
    ∃ y, Width A n 41 y ∧ ReflTransGen (Flip A 190) x y := by
  refine ⟨target A x,target_core g x,?_⟩
  have h := target_walk (P := fun _ => True) (c:=190) g (by omega) x (fun _ _ => trivial)
  exact ReflTransGen.mono (r := Edge A 190 (fun _ => True)) (p := Flip A 190)
    (fun _ _ e => e.2.2) _ _ h


/-- A mixed state agrees with the first state on the left and the
second on the right. At most one neighbour is changed on either side. -/
theorem mixed_left (h : i ≤ k) :
    len A (mix x y k) i = (site A i true).F (x (i-1)) (x i) (mix x y k (i+1)) := by
  simp only [len,mix,h,show i-1 ≤ k by omega,↓reduceIte]

theorem mixed_right (h : k < i) :
    len A (mix x y k) i = (site A i true).F (mix x y k (i-1)) (y i) (y (i+1)) := by
  simp only [len,mix,show ¬i ≤ k by omega,show ¬i+1 ≤ k by omega,↓reduceIte]

theorem mix_left_bound (g : Good A n) (hi : live A i) (h : i ≤ k)
    (hx : bound A n 41 x i) : bound A n 83 (mix x y k) i := by
  unfold bound at hx ⊢
  unfold len at hx
  rw [mixed_left h,add_mul]
  rw [add_mul] at hx
  have := (g.table _ hi true).col (x (i-1)) (x i) (mix x y k (i+1)) (x (i+1))
  omega

theorem mix_right_bound (g : Good A n) (hi : live A i) (h : k < i)
    (hy : bound A n 41 y i) : bound A n 83 (mix x y k) i := by
  unfold bound at hy ⊢
  unfold len at hy
  rw [mixed_right h,add_mul]
  rw [add_mul] at hy
  have := (g.table _ hi true).row (mix x y k (i-1)) (y (i-1)) (y i) (y (i+1))
  omega

theorem mix_bound (g : Good A n) (hx : Width A n 41 x) (hy : Width A n 41 y) (k : ℕ) :
    Width A n 83 (mix x y k) := by
  intro i hi
  rcases le_or_gt i k with h | h
  · exact mix_left_bound g hi h (hx _ hi)
  · exact mix_right_bound g hi h (hy _ hi)

/-- After processing i, its bound is independent of the remaining
choices on the left. -/
theorem mix_target_bound (g : Good A n) (hi : live A i) (h : k < i) (x : State) :
    bound A n 41 (mix x (target A x) k) i := by
  unfold bound
  rw [mixed_right h,target_eq x hi]
  exact (chosen_bound (g.table _ hi true) _ _).le

theorem target_guard (g : Good A n) (low : 41 ≤ r) (up : r ≤ 83)
    (hx : ∀ i, live A i → bound A n (if i = A.length then r else 41) x i)
    (k : ℕ) (hk : k ≤ A.length) : Guard A n r (mix x (target A x) k) := by
  have last (i : ℕ) (hi : live A i) (e : i = A.length) :
      bound A n r (mix x (target A x) k) i := by
    rcases lt_or_eq_of_le hk with h | h
    · exact (mix_target_bound g hi (by omega) x).mono low
    · rw [h,mix_last (target_out A x)]
      simpa only [e,↓reduceIte] using hx i hi
  refine ⟨?_,last⟩
  intro i hi
  by_cases e : i = A.length
  · exact (last i hi e).mono up
  · rcases le_or_gt i k with h | h
    · exact mix_left_bound g hi h (by simpa only [e,↓reduceIte] using hx i hi)
    · exact (mix_target_bound g hi h x).mono (by decide)

/-- The last position is processed first, so an initial excess of up to
ten periods at that position remains harmless throughout the sweep. -/
theorem extend (g : Good A n) (hn : 231 ≤ n)
    (hx : ∀ i, live A i → bound A n (if i = A.length then 61 else 41) x i) :
    ∃ y, Width A n 41 y ∧ EqvGen (Edge A 190 (Guard A n 61)) x y :=
  ⟨target A x,target_core g x,to_eqv (target_walk g (by omega) x
    (target_guard g (by decide) (by decide) hx))⟩


/-- A single orientation test suffices for the right endpoint. The
exceptional mixed value occurs at the cut just before the last site. -/
def LastOK (A : Chain) (n : ℤ) (x y : State) : Prop :=
  ∀ i, live A i → i = A.length → bound A n 41 (mix x y (i-1)) i

theorem mixed_pair (g : Good A n) (hi : live A i)
    (hx : bound A n 41 x i) (out : x (i+1) = y (i+1)) :
    bound A n 41 (mix x y (i-1)) i ∨ bound A n 41 (mix y x (i-1)) i := by
  unfold bound at hx ⊢
  unfold len at hx
  rw [mix_after hi.1,mix_after hi.1,← out]
  by_cases e : x i = y i
  · left; rwa [← e]
  · have ne : y i = !(x i) := by cases a : x i <;> cases b : y i <;> simp_all
    rw [ne,add_mul]
    have h := (g.table i hi true).sum (x (i-1)) (x i) (x (i+1))
    have z := (g.table i hi true).row (y (i-1)) (x (i-1)) (x i) (x (i+1))
    unfold Site.H at h
    omega

theorem orient (g : Good A n) (hx : Width A n 41 x)
    (out : ∀ i, ¬live A i → x i = y i) : LastOK A n x y ∨ LastOK A n y x := by
  by_cases h : live A A.length
  · rcases mixed_pair g h (hx _ h) (out (A.length+1) (by unfold live; omega)) with he|he
    · exact .inl (by rintro _ _ rfl; exact he)
    · exact .inr (by rintro _ _ rfl; exact he)
  · exact .inl (by rintro _ hi rfl; contradiction)

theorem mixed_guard (g : Good A n) (hx : Width A n 41 x) (hy : Width A n 41 y)
    (out : ∀ i, ¬live A i → x i = y i) (last : LastOK A n x y)
    (k : ℕ) (hk : k ≤ A.length) : Guard A n 41 (mix x y k) := by
  refine ⟨mix_bound g hx hy k,?_⟩
  intro i hi e
  rcases lt_or_eq_of_le hk with h | h
  · by_cases hc : k = i-1
    · rw [hc]; exact last i hi e
    · unfold bound
      rw [mixed_right (show k < i by omega)]
      have he : mix x y k (i-1) = y (i-1) := by simp [mix,show ¬i-1 ≤ k by omega]
      rw [he]; exact hy i hi
  · rw [h,mix_last out]; exact hx i hi

/-- On each actual flip, the width of the new state controls the size
of the old bit by the complementary-length inequality. -/
theorem old_large (g : Good A n) (hi : live A i) (ne : x i ≠ y i)
    (h : bound A n q (mix x y (i-1)) i) :
    (n-40-q)*(site A i true).p < 2 * len A (mix x y i) i := by
  have e : y i = !(x i) := by cases a : x i <;> cases b : y i <;> simp_all
  unfold bound at h
  rw [mix_after hi.1,e,add_mul] at h
  rw [mix_here,sub_mul,sub_mul]
  have hsum := ((g.table _ hi true).sum (x (i-1)) (x i) (y (i+1))).1
  unfold Site.H at hsum
  omega

theorem oriented_walk (g : Good A n) (hc : c ≤ n-123)
    (hx : Width A n 41 x) (hy : Width A n 41 y)
    (out : ∀ i, ¬live A i → x i = y i) (last : LastOK A n x y) :
    ReflTransGen (Edge A c (Guard A n 41)) x y := by
  apply walk out (mixed_guard g hx hy out last)
  intro i hi ne
  have h := old_large g hi ne (mix_bound g hx hy (i-1) i hi)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega : c ≤ n-40-83)
    (Int.natCast_nonneg _)) h

/-- Either change the suffix first or reverse such a walk from y to x.
The rightmost site stays in the core even when its neighbour changes. -/
theorem connect (g : Good A n) (hn : 145 ≤ n)
    (hx : Width A n 41 x) (hy : Width A n 41 y)
    (out : ∀ i, ¬live A i → x i = y i) :
    EqvGen (Edge A 22 (Guard A n 41)) x y := by
  rcases orient g hx out with h|h
  · exact to_eqv (oriented_walk g (by omega) hx hy out h)
  · exact .symm _ _ (to_eqv (oriented_walk g (by omega) hy hx
      (fun i he => (out i he).symm) h))


/-- Tables do not read the labels outside the actual chain. -/
theorem len_congr (g : Good A n) (hi : live A i) (eq : ∀ j, live A j → x j = y j) :
    len A x i = len A y i := by
  have left (z b : Bool) :
      (site A i true).F (x (i-1)) z b = (site A i true).F (y (i-1)) z b := by
    by_cases h : live A (i-1)
    · rw [eq _ h]
    · have same : (site A i true).F false z b = (site A i true).F true z b :=
        g.endpoint i hi false h b z
      cases x (i-1) <;> cases y (i-1) <;> first | rfl | exact same | exact same.symm
  unfold len
  rw [eq i hi,left]
  by_cases h : live A (i+1)
  · rw [eq _ h]
  · have same := g.endpoint i hi true h (y (i-1)) (y i)
    cases x (i+1) <;> cases y (i+1) <;> first | rfl | exact same | exact same.symm

theorem connect_live (g : Good A n) (hn : 145 ≤ n)
    (hx : Width A n 41 x) (hy : Width A n 41 y) :
    ∃ z, (∀ i, live A i → z i = y i) ∧ EqvGen (Edge A 22 (Guard A n 41)) x z := by
  let z := fun i => if live A i then y i else x i
  have eq : ∀ i, live A i → z i = y i := fun _ hi => by simp [z,hi]
  have hz : Width A n 41 z := by
    intro i hi
    unfold bound
    rw [len_congr g hi eq]
    exact hy i hi
  exact ⟨z,eq,connect g hn hx hz (fun _ hi => by simp [z,hi])⟩

/-- The target is independent of every initial bit on the chain. -/
theorem target_eq_of_out (out : ∀ i, ¬live A i → x i = y i) :
    target A x = target A y := by
  have hp (k : ℕ) : plan A x k = plan A y k := by
    induction k with
    | zero => exact out (A.length+1) (by unfold live; omega)
    | succ k ih => rw [plan,plan,ih]
  funext i
  unfold target
  split
  · exact hp _
  · exact out i (by assumption)

/-- Unlike direct interpolation, a sweep from each endpoint to the
common target always rotates a bit whose current length exceeds
H−20.5. This bound is directional. -/
theorem common_target (g : Good A n) (hc : c ≤ n-41)
    (hx : Width A n 41 x) (hy : Width A n 41 y)
    (out : ∀ i, ¬live A i → x i = y i) :
    ∃ z, Width A n 41 z ∧ ReflTransGen (Edge A c (Guard A n 41)) x z ∧
      ReflTransGen (Edge A c (Guard A n 41)) y z := by
  have go (u : State) (hu : Width A n 41 u) :
      ReflTransGen (Edge A c (Guard A n 41)) u (target A u) := by
    apply target_walk g hc
    exact target_guard g le_rfl (by decide) (by simpa [Width] using hu)
  refine ⟨target A x,target_core g x,go x hx,?_⟩
  rw [target_eq_of_out out]
  exact go y hy

theorem via_target (g : Good A n) (hc : c ≤ n-41)
    (hx : Width A n 41 x) (hy : Width A n 41 y)
    (out : ∀ i, ¬live A i → x i = y i) :
    EqvGen (Edge A c (Guard A n 41)) x y := by
  obtain ⟨z,_,px,py⟩ := common_target g hc hx hy out
  exact .trans _ z _ (to_eqv px) (.symm _ _ (to_eqv py))

end Burnside253.Sweep
end

-- Burnside253/SweepKeep
section
-- SPDX-License-Identifier: GPL-3.0-only


/-!
# A sweep with a higher source threshold

Keep the current bit whenever its worst possible length already lies
strictly below μ. If we do switch, the old length exceeds μ−21 =
H−0.5. This refinement does not require the two sweeps from different
starting states to end at the same bit vector.
-/
namespace Burnside253.Sweep
open Descending Adaptive Relation
variable {A : Chain} {t : Site} {n c r : ℤ} {x : State} {i k : ℕ} {P : State → Prop}

def keep (t : Site) (n : ℤ) (s b : Bool) : Bool :=
  if 2 * worst t s b < (n+41) * (t.p : ℤ) then s else choose t b

theorem keep_bound (g : t.Good n) (l s b : Bool) :
    2 * t.F l (keep t n s b) b < (n+41) * (t.p : ℤ) := by
  unfold keep
  split
  · have := le_worst t l s b
    omega
  · exact chosen_bound g l b

theorem keep_turn (g : t.Good n) (l s b : Bool) (ne : s ≠ keep t n s b) :
    (n-1)*(t.p : ℤ) < 2 * t.F l s b := by
  have low : (n+41)*(t.p : ℤ) ≤ 2 * worst t s b := by
    by_contra! bad
    exact ne (by simp [keep,bad])
  have := worst_le g l s b
  rw [add_mul] at low
  rw [sub_mul,one_mul]
  omega

def keepPlan (A : Chain) (n : ℤ) (x : State) : ℕ → Bool
  | 0 => x (A.length+1)
  | k+1 => keep (site A (A.length-k) true) n (x (A.length-k)) (keepPlan A n x k)

def keepTarget (A : Chain) (n : ℤ) (x : State) : State := fun i =>
  if live A i then keepPlan A n x (A.length+1-i) else x i

theorem keep_out (A : Chain) (n : ℤ) (x : State) (i : ℕ) (hi : ¬live A i) :
    x i = keepTarget A n x i := by simp [keepTarget,hi]

theorem keep_eq (n : ℤ) (x : State) (hi : live A i) :
    keepTarget A n x i = keep (site A i true) n (x i) (keepTarget A n x (i+1)) := by
  obtain ⟨pos,le⟩ := hi
  have succ : keepTarget A n x (i+1) = keepPlan A n x (A.length-i) := by
    by_cases eq : i = A.length
    · subst i
      rw [← keep_out A n x _ (by unfold live; omega),Nat.sub_self,keepPlan]
    · simp [keepTarget,show live A (i+1) from ⟨by omega,by omega⟩]
  rw [succ,keepTarget,ite_eq_left (show live A i from ⟨pos,le⟩),
    show A.length+1-i = A.length-i+1 by omega,keepPlan,show A.length-(A.length-i) = i by omega]

theorem keep_target_core (g : Good A n) (x : State) : Width A n 41 (keepTarget A n x) := by
  intro i hi
  unfold bound len
  rw [keep_eq n x hi]
  exact (keep_bound (g.table _ hi true) _ _ _).le

theorem keep_walk (g : Good A n) (hc : c ≤ n-1) (x : State)
    (safe : ∀ k, k ≤ A.length → P (mix x (keepTarget A n x) k)) :
    ReflTransGen (Edge A c P) x (keepTarget A n x) := by
  apply walk (keep_out A n x) safe
  intro i hi ne
  rw [keep_eq n x hi] at ne
  rw [mix_here]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg _))
    (keep_turn (g.table _ hi true) _ _ _ ne)

/-- At n = 191 each nontrivial step still exceeds 95 periods. -/
theorem core_keep (g : Good A n) (hn : 191 ≤ n) (x : State) :
    ∃ y, Width A n 41 y ∧ ReflTransGen (Flip A 190) x y := by
  refine ⟨keepTarget A n x,keep_target_core g x,?_⟩
  have h := keep_walk (P := fun _ => True) (c:=190) g (by omega) x (fun _ _ => trivial)
  exact ReflTransGen.mono (r := Edge A 190 (fun _ => True)) (p := Flip A 190)
    (fun _ _ e => e.2.2) _ _ h

theorem keep_guard (g : Good A n) (low : 41 ≤ r) (up : r ≤ 83)
    (hx : ∀ i, live A i → bound A n (if i = A.length then r else 41) x i)
    (k : ℕ) (hk : k ≤ A.length) : Guard A n r (mix x (keepTarget A n x) k) := by
  have done (i : ℕ) (hi : live A i) (h : k < i) :
      bound A n 41 (mix x (keepTarget A n x) k) i := by
    unfold bound
    rw [mixed_right h,keep_eq n x hi]
    exact (keep_bound (g.table _ hi true) _ _ _).le
  have last (i : ℕ) (hi : live A i) (e : i = A.length) :
      bound A n r (mix x (keepTarget A n x) k) i := by
    rcases lt_or_eq_of_le hk with h | h
    · exact (done i hi (by omega)).mono low
    · rw [h,mix_last (keep_out A n x)]
      simpa only [e,↓reduceIte] using hx i hi
  refine ⟨?_,last⟩
  intro i hi
  by_cases e : i = A.length
  · exact (last i hi e).mono up
  · rcases le_or_gt i k with h | h
    · exact mix_left_bound g hi h (by simpa only [e,↓reduceIte] using hx i hi)
    · exact (done i hi h).mono (by decide)

theorem extend_keep (g : Good A n) (hn : 191 ≤ n)
    (hx : ∀ i, live A i → bound A n (if i = A.length then 61 else 41) x i) :
    ∃ y, Width A n 41 y ∧ EqvGen (Edge A 190 (Guard A n 61)) x y :=
  ⟨keepTarget A n x,keep_target_core g x,to_eqv (keep_walk g (by omega) x
    (keep_guard g (by decide) (by decide) hx))⟩

/-- A sweep starting at a selected word (offset 44) needs at most offset
85. More generally the unprocessed prefix can gain 21 periods. -/
theorem keep_width (g : Good A n) (lo : 41 ≤ r) (hx : Width A n r x)
    (k : ℕ) : Width A n (r+42) (mix x (keepTarget A n x) k) := by
  intro i hi
  rcases le_or_gt i k with h | h
  · have old := hx _ hi
    unfold bound at old ⊢
    unfold len at old
    rw [mixed_left h,← add_assoc,add_mul]
    have := (g.table _ hi true).col (x (i-1)) (x i)
      (mix x (keepTarget A n x) k (i+1)) (x (i+1))
    omega
  · exact (mix_right_bound g hi h (keep_target_core g x _ hi)).mono (by omega)

theorem core_keep_width (g : Good A n) (hn : 191 ≤ n) (lo : 41 ≤ r) (hx : Width A n r x) :
    ∃ y, Width A n 41 y ∧ ReflTransGen (Edge A 190 (Width A n (r+42))) x y :=
  ⟨keepTarget A n x,keep_target_core g x,
    keep_walk g (by omega) x (fun k _ => keep_width g lo hx k)⟩

end Burnside253.Sweep
end

-- Burnside253/SweepEnd
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A left-to-right minimax sweep. The final site has no free
neighbour, hence its minimax value is a genuine minimum.
This is the table part of the right representative lemma. -/

namespace Burnside253.Sweep
open Descending Adaptive Relation

variable {A : Chain} {n : ℤ} {x : State} {i k : ℕ}

def leftPlan (A : Chain) (x : State) : ℕ → Bool
  | 0 => x 0
  | k+1 => choose (site A (k+1) false) (leftPlan A x k)

def leftTarget (A : Chain) (x : State) : State := fun i =>
  if live A i then leftPlan A x i else x i

theorem left_out (A : Chain) (x : State) (i : ℕ) (hi : ¬live A i) :
    x i = leftTarget A x i := by simp [leftTarget,hi]

theorem left_eq (x : State) (hi : live A i) :
    leftTarget A x i = choose (site A i false) (leftTarget A x (i-1)) := by
  have prev : leftTarget A x (i-1) = leftPlan A x (i-1) := by
    by_cases zero : i-1 = 0
    · rw [zero,← left_out A x _ (by unfold live; omega),leftPlan]
    · have h : live A (i-1) := by unfold live at *; omega
      simp [leftTarget,h]
  rw [prev,leftTarget,ite_eq_left hi]
  cases i with
  | zero => exact (Nat.lt_irrefl _ hi.1).elim
  | succ j => rfl

theorem left_core (g : Good A n) (x : State) : Width A n 41 (leftTarget A x) := by
  intro i hi
  unfold bound len
  rw [left_eq x hi]
  exact (chosen_bound (g.table i hi false) (leftTarget A x (i+1)) _).le

theorem left_min (g : Good A n) (hi : live A i) (e : i = A.length) (x : State) (s : Bool) :
    len A (leftTarget A x) i ≤
      (site A i true).F (leftTarget A x (i-1)) s (leftTarget A x (i+1)) := by
  have endpoint := g.endpoint i hi true (by simp [next,live,e])
  have eq (z : Bool) :
      worst (site A i false) z (leftTarget A x (i-1)) =
        (site A i true).F (leftTarget A x (i-1)) z (leftTarget A x (i+1)) := by
    change max ((site A i true).F (leftTarget A x (i-1)) z false)
      ((site A i true).F (leftTarget A x (i-1)) z true) = _
    cases leftTarget A x (i+1) <;> rw [endpoint _ z,max_self]
  unfold len
  rw [← eq,← eq,left_eq x hi]
  exact chosen_le _ _ _

theorem left_last (g : Good A n) (x : State) (hi : live A i) (e : i = A.length) :
    2 * len A (leftTarget A x) i < (n+20)*(site A i true).p := by
  have cheap := left_min g hi e x (!(leftTarget A x i))
  have sum := ((g.table _ hi true).sum (leftTarget A x (i-1))
    (leftTarget A x i) (leftTarget A x (i+1))).2
  unfold Site.H at sum
  unfold len at cheap ⊢
  rw [add_mul]
  omega

/-- The interpolation between the two core states need not follow the
minimax scan itself. Choosing the orientation keeps the last site in
the core on the *entire* connecting path. -/
theorem right_rep (g : Good A n) (hn : 229 ≤ n) (hx : Width A n 41 x) :
    ∃ y, Width A n 41 y ∧ (∀ i, live A i → i = A.length → bound A n 20 y i) ∧
      EqvGen (Edge A 22 (Guard A n 41)) x y := by
  exact ⟨leftTarget A x,left_core g x,fun _ hi e => (left_last g x hi e).le,
    connect g (by omega) hx (left_core g x) (left_out A x)⟩

/-- If the final site was too long, either possible value after the
preceding choices still has more than 52 periods. In particular the
chosen representative does not lose its final mark. -/
theorem last_survives (g : Good A n) (hn : 229 ≤ n) (hx : Width A n 41 x)
    (hi : live A i) (e : i = A.length) (big : ¬bound A n 20 x i) (s : Bool) :
    52 * (site A i true).p <
      (site A i true).F (leftTarget A x (i-1)) s (leftTarget A x (i+1)) := by
  have init := hx i hi
  unfold bound len at init big
  rw [add_mul] at init big
  rw [← left_out A x (i+1) (by simp [live,e])]
  have gl := g.table i hi true
  have base : 229 * ((site A i true).p:ℤ) ≤ (site A i true).H n :=
    mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg _)
  have le := gl.row (leftTarget A x (i-1)) (x (i-1)) (x i) (x (i+1))
  have ge := gl.row (x (i-1)) (leftTarget A x (i-1)) (x i) (x (i+1))
  have sum := (gl.sum (leftTarget A x (i-1)) (x i) (x (i+1))).1
  unfold Site.H at sum base
  by_cases same : s = x i
  · rw [same]; omega
  · have neq : s = !(x i) := by cases s <;> cases a : x i <;> simp_all
    rw [neq]; omega

/-- If the final mark has at least 52 periods at the start, it has at
least that many at the end. If already short enough, no change is made. -/
theorem right_rep_marked (g : Good A n) (hn : 229 ≤ n) (hx : Width A n 41 x)
    (marked : ∀ i, live A i → i = A.length → 52 * (site A i true).p ≤ len A x i) :
    ∃ y, Width A n 41 y ∧ (∀ i, live A i → i = A.length →
      52 * (site A i true).p ≤ len A y i ∧ bound A n 20 y i) ∧
      EqvGen (Edge A 22 (Guard A n 41)) x y := by
  by_cases small : ∀ i, live A i → i = A.length → bound A n 20 x i
  · exact ⟨x,hx,fun i hi e => ⟨marked i hi e,small i hi e⟩,.refl _⟩
  refine ⟨leftTarget A x,left_core g x,?_,connect g (by omega) hx (left_core g x) (left_out A x)⟩
  intro i hi e
  have big : ¬bound A n 20 x i := by
    intro h
    apply small
    intro j _ hj
    rwa [show j = i by omega]
  exact ⟨(last_survives g hn hx hi e big (leftTarget A x i)).le,
    (left_last g x hi e).le⟩

/-- After a left extension the first position alone may exceed the
core width. A distinct rightmost position starts at offset at most 20. -/
def LeftInput (A : Chain) (n : ℤ) (x : State) : Prop :=
  (∀ i, live A i → bound A n (if i = 1 then 61 else 41) x i) ∧
  (∀ i, live A i → i = A.length → 2 ≤ A.length → bound A n 20 x i)

theorem left_guard (g : Good A n) (hx : LeftInput A n x) (k : ℕ) :
    Guard A n 62 (mix (leftTarget A x) x k) := by
  have done (i : ℕ) (hi : live A i) (h : i ≤ k) :
      bound A n 41 (mix (leftTarget A x) x k) i := by
    unfold bound
    rw [mixed_left h,left_eq x hi]
    exact (chosen_bound (g.table i hi false) (mix (leftTarget A x) x k (i+1)) _).le
  have first (i : ℕ) (hi : live A i) (e : i = 1) (h : k < i) :
      bound A n 61 (mix (leftTarget A x) x k) i := by
    rw [show k = 0 by omega,mix_zero (A:=A) (fun j hj => (left_out A x j hj).symm)]
    simpa only [e,↓reduceIte] using hx.1 i hi
  constructor
  · intro i hi
    rcases le_or_gt i k with h|h
    · exact (done i hi h).mono (by decide)
    by_cases e : i = 1
    · exact (first i hi e h).mono (by decide)
    · exact mix_right_bound g hi h (by simpa only [e,↓reduceIte] using hx.1 i hi)
  · intro i hi e
    rcases le_or_gt i k with h|h
    · exact (done i hi h).mono (by decide)
    by_cases one : i = 1
    · exact (first i hi one h).mono (by decide)
    have last := hx.2 i hi e (by omega)
    unfold bound at last ⊢
    unfold len at last
    rw [mixed_right h,add_mul]
    rw [add_mul] at last
    have := (g.table i hi true).row (mix (leftTarget A x) x k (i-1)) (x (i-1)) (x i) (x (i+1))
    omega

/-- Direct left-to-right traversal. The source test is made before
the corresponding site is installed, so the threshold H−20.5 is
available even though the rightmost image is allowed to move. -/
theorem left_walk (g : Good A n) {c : ℤ} (hc : c ≤ n-41) (hx : LeftInput A n x) :
    ReflTransGen (Edge A c (Guard A n 62)) x (leftTarget A x) := by
  have out := fun i hi => (left_out A x i hi).symm
  let z := mix (leftTarget A x) x
  suffices aux : ∀ k, k ≤ A.length → ReflTransGen (Edge A c (Guard A n 62)) x (z k) by
    simpa only [z,mix_last out] using aux _ le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    rw [show z 0 = x from mix_zero out]
  | succ j ih =>
    intro hj
    have hl : live A (j+1) := ⟨Nat.succ_pos _,hj⟩
    have now : z j (j+1) = x (j+1) := by simp [z,mix]
    have after : z (j+1) (j+1) = leftTarget A x (j+1) := by simp [z,mix]
    have update : z (j+1) = Function.update (z j) (j+1) (leftTarget A x (j+1)) := by
      funext i
      by_cases e : i = j+1
      · subst i; rw [Function.update_self,after]
      · rw [Function.update_of_ne e]
        simp only [z,mix,show i ≤ j+1 ↔ i ≤ j by omega]
    by_cases eq : x (j+1) = leftTarget A x (j+1)
    · rw [update,← eq,← now,Function.update_eq_self]
      exact ih (by omega)
    have ne : leftTarget A x (j+1) = !(x (j+1)) := by
      cases a : x (j+1) <;> cases b : leftTarget A x (j+1) <;> simp [a,b] at eq ⊢
    apply ReflTransGen.tail (ih (by omega))
    refine ⟨left_guard g hx j,left_guard g hx (j+1),_,hl,?_,?_⟩
    · have need : x (j+1) ≠ choose (site A (j+1) false) (leftTarget A x j) := by
        rw [left_eq x hl] at eq
        exact eq
      have big := chosen_turn (g.table _ hl false) (x (j+1+1)) _ _ need
      rw [show z j = mix (leftTarget A x) x (j+1-1) from rfl,mix_after hl.1]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg _)) big
    · rw [now,← ne]; exact update

theorem extend_left (g : Good A n) (hn : 229 ≤ n) (hx : LeftInput A n x) :
    ∃ y, Width A n 41 y ∧ EqvGen (Edge A 22 (Guard A n 62)) x y :=
  ⟨leftTarget A x,left_core g x,to_eqv (left_walk g (by omega) hx)⟩

end Burnside253.Sweep
end

-- Burnside253/PaymentMirror
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Descending.Mirror
open Adaptive Incoming
variable {A B : Chain} {f : ℕ → ℕ} {x : State} {m d s : Bool} {i : ℕ} {n : ℤ}

theorem prop_words (h : Mirror A B f x m) (hi : live B i) (d l s b : Bool) :
    (proposed B i d).F l s b = (proposed A (f i) (swap m d)).F
      (swap (x (next i (!d))) l) (swap (x i) s) (swap (x (next i d)) b) := by
  have ep : (site B i d).p = (site A (f i) (swap m d)).p := h.periods _
  simp only [proposed,h.boost _ hi,h.words _ hi,h.tags _ hi,swap_not,ep]

theorem eligible_iff (h : Mirror A B f x m) (hi : live B i) :
    eligible B i ↔ eligible A (f i) := by
  have ep (d) : (proposed B i d).p = (proposed A (f i) (swap m d)).p := h.periods _
  have eq (d) : (proposed B i d).q = (proposed A (f i) (swap m d)).q := by
    change (entry B (next i d)).p = (entry A (next (f i) (swap m d))).p
    rw [h.periods,h.order _ hi]
  constructor
  · intro valid d l s a b
    let w := swap m d
    have ok := valid w (swap (x (next i (!w))) l) (swap (x i) s)
      (swap (x (next i w)) a) (swap (x (next i w)) b)
    simp only [h.prop_words hi,h.words _ hi,swap_swap,swap_not,ep,eq] at ok
    simpa only [w,swap_swap] using ok
  · intro valid d l s a b
    simp only [h.prop_words hi,h.words _ hi,swap_not,ep,eq]
    exact valid _ _ _ _ _

theorem pay_words (h : Mirror A B f x m) (hi : live B i) (d l s b : Bool) :
    (paySite B i d).F l s b = (paySite A (f i) (swap m d)).F
      (swap (x (next i (!d))) l) (swap (x i) s) (swap (x (next i d)) b) := by
  by_cases ok : eligible B i
  · rw [pay_as ok,pay_as ((h.eligible_iff hi).mp ok),h.prop_words hi]
  rw [pay_plain ok,pay_plain (mt (h.eligible_iff hi).mpr ok),h.words _ hi]

theorem pay_costs (h : Mirror A B f x m) (hi : live B i) (g : Good B n) (d l z b : Bool) :
    (paySite B i d).F l z b = (paySite A (f i) (swap m d)).F
      (swap (mask B x i (!d)) l) (swap (x i) z) (swap (mask B x i d) b) := by
  have adjust (d b : Bool) (l : Bool) :
      (paySite B i d).F l z b =
        (paySite B i d).F l z (swap (x (next i d)) (swap (mask B x i d) b)) := by
    by_cases hs : silent B i d
    · exact pay_quiet g hi hs _ _ _ _
    · simp [mask,hs]
  rw [adjust d b l,pay_flip B i d,adjust (!d) l,← pay_flip B i d,
    h.pay_words hi,swap_swap,swap_swap]

theorem pay_pass (h : Mirror A B f x m) (hi : live B i) (d : Bool) (n : ℤ) (v s b : Bool) :
    (paySite B i d).pass n v s b =
    (paySite A (f i) (swap m d)).pass n v (swap (x i) s) (swap (x (next i d)) b) := by
  have ep : (paySite B i d).p = (paySite A (f i) (swap m d)).p := h.periods i
  apply Bool.eq_iff_iff.mpr
  rw [Site.pass_iff,Site.pass_iff]
  simp only [Site.R,Site.H,Site.level,ep,h.pay_words hi,swap_not]
  constructor
  · rintro ⟨a,le⟩
    exact ⟨_,le⟩
  · rintro ⟨a,le⟩
    exact ⟨swap (x (next i (!d))) a,by simpa only [swap_swap]⟩

end Burnside253.Descending.Mirror
end
