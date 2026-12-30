module
public import Stage05
public import Stage06
public import Stage07
public import Stage09

@[expose] public section

-- Burnside253/Room
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The 11-period alignment test. All lengths here are numbers of
letters. The two one-letter savings come from the strict 10-period
bounds on the old triangles. -/
namespace Burnside253.Room
open Adaptive
variable {t : Site} {n : ℤ}

def Fits (t : Site) (n : ℤ) : Prop :=
  ∀ l r, t.F l false r + 31*t.p ≤ n*t.p + 2

/-- The initial upper bound and two changes of strictly less than
21 periods each suffice universally from 230 on. -/
theorem enough (g : t.Good n) (cap : 2*t.F false false false ≤ (n+84)*t.p)
    (gap : 230*t.p ≤ n*t.p + 9) : Fits t n := by
  intro l r
  have a := g.row l false false r
  have b := g.col false false r false
  rw [add_mul] at cap
  omega

theorem all (g : t.Good n) (cap : 2*t.F false false false ≤ (n+84)*t.p)
    (hn : 230 ≤ n) : Fits t n := by
  apply enough g cap
  have := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg t.p)
  omega

theorem nine (g : t.Good 229) (cap : 2*t.F false false false ≤ (229+84:ℤ)*t.p)
    (hp : t.p ≤ 9) : Fits t 229 :=
  enough g cap (by omega)

theorem small_neighbor (g : t.Good 229) (cap : 2*t.F false false false ≤ (229+84:ℤ)*t.p)
    (hp : t.q ≤ t.p) : Fits t 229 := by
  intro l r
  have a := g.row l false false r
  have b := g.small hp false false r false
  omega

/-- Exact additive integer countertable with p=10. Each contribution
to the local sum deficit is 99 letters. Both neighbours can have
period greater than 10. No claim of word realization. -/
def counter : Site :=
  ⟨10,11,fun l s b =>
    let x : ℤ := 1565 + (if l then 209 else 0) + (if b then 209 else 0)
    if s then 2092-x else x⟩

theorem regular : counter.Good 229 := by
  constructor
  · decide
  · intro l s b; cases l <;> cases s <;> cases b <;> decide
  · intro l l' s b; cases l <;> cases l' <;> cases s <;> cases b <;> decide
  · intro l s b b'; cases l <;> cases s <;> cases b <;> cases b' <;> decide
  · intro h; exact (by decide : ¬counter.q ≤ counter.p) h |>.elim

theorem obstruction :
    2*counter.F false false false = (229+84:ℤ)*counter.p ∧
    counter.F true false true = 1983 ∧ counter.F true true true = 109 ∧
    counter.F true true true < 11*counter.p ∧ ¬Fits counter 229 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro h
  exact (by decide : ¬ counter.F true false true + 31*counter.p ≤ (229:ℤ)*counter.p + 2)
    (h true true)

end Burnside253.Room
end

-- Burnside253/Room227
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! The two-neighbour upper estimate at 227. A necessary condition
for failure is proved for actual edits, before constructing a cube.
The numerical example is only a table, not a word realization. -/
namespace Burnside253.Room227
open BurnsideOdd BurnsideOdd.Ind Geometry Paths Windows Adaptive
variable {m n k p q l r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {D : RankData m} {U V W : ℤ}

def cap (p q : ℕ) : ℕ :=
  if 10*p ≤ q then 10*p-1 else p+q-Nat.gcd p q-1

theorem allowance :
    OverlapCap (nextRoots T hn).family p q (cap p q) := by
  unfold cap
  split
  · exact OverlapCap.large (by assumption)
  · intro x y s u hx hy eq eq' ne hxy
    subst p q
    have := next_overlap hx hy ne hxy
    omega

def gain (p q : ℕ) : ℤ := if q = 0 then 0 else 10*(p:ℤ)+cap p q-1

theorem cost (hp : 0 < p) (e : Edit (nextRoots T hn).family p q U V) :
    V ≤ U+gain p q ∧ U ≤ V+gain p q := by
  by_cases h : q = 0
  · rcases e with e|⟨_,_,_,y,_,_,_,_,_,_,_,_,_,_,ea,_⟩
    · simp [gain,h,e]
    · have := y.pos;omega
  have v := e.exact_cost hp allowance
  rw [gain,ite_eq_right h]
  omega

theorem gain_le (hp : 0 < p) :
    gain p q ≤ 21*(p:ℤ)-3 ∧
    (10*p ≤ q → gain p q ≤ 20*(p:ℤ)-2) ∧
    (q < 10*p → gain p q ≤ 11*(p:ℤ)+q-(Nat.gcd p q:ℤ)-2) := by
  have pos := Nat.gcd_pos_of_pos_left q hp
  have le := Nat.gcd_le_left q hp
  unfold gain cap
  split_ifs <;> omega

def Critical (p l r : ℕ) : Prop :=
  11 ≤ p ∧ 9*p+10 ≤ l ∧ l < 10*p ∧ 9*p+10 ≤ r ∧ r < 10*p ∧
  19*p+6+Nat.gcd p l+Nat.gcd p r < l+r

theorem necessary (hp : 0 < p) (initial : U ≤ 155*(p:ℤ))
    (left : V ≤ U+gain p l) (right : W ≤ V+gain p r)
    (bad : 227*(p:ℤ)+2 < W+31*(p:ℤ)) :
    Critical p l r ∧ 154*(p:ℤ)+8 < U := by
  obtain ⟨a,b,c⟩ := gain_le (q:=l) hp
  obtain ⟨d,e,f⟩ := gain_le (q:=r) hp
  have ll : l < 10*p := by by_contra! h; have := b h;omega
  have rr : r < 10*p := by by_contra! h; have := e h;omega
  have gl := Nat.gcd_pos_of_pos_left l hp
  have gr := Nat.gcd_pos_of_pos_left r hp
  have := c ll
  have := f rr
  unfold Critical
  omega

theorem corner (h : Critical 11 l r) : l = 109 ∧ r = 109 := by
  unfold Critical at h; omega

theorem edits (hp : 0 < p) (initial : U ≤ 155*(p:ℤ))
    (left : Edit (nextRoots T hn).family p l U V)
    (right : Edit (nextRoots T hn).family p r V W)
    (bad : 227*(p:ℤ)+2 < W+31*(p:ℤ)) :
    Critical p l r ∧ 154*(p:ℤ)+8 < U :=
  necessary hp initial (cost hp left).1 (cost hp right).1 bad

theorem two_neighbors (sel : D.Rel = Selection.nextRel T k)
    (hp : 0 < p) (initial : U ≤ 155*(p:ℤ))
    (left : Neighbors T D hn p l U V) (right : Neighbors T D hn p r V W)
    (safe : ¬Critical p l r) : W+31*(p:ℤ) ≤ 227*(p:ℤ)+2 :=
  le_of_not_gt fun bad => safe (edits hp initial (left.edit sel) (right.edit sel) bad).1

theorem exact_corner (initial : U ≤ 155*11)
    (left : V ≤ U+gain 11 l) (right : W ≤ V+gain 11 r)
    (bad : 227*11+2 < W+31*11) :
    l = 109 ∧ r = 109 ∧ U = 1705 ∧ V = 1932 ∧ W = 2159 := by
  obtain ⟨rfl,rfl⟩ := corner (necessary (by decide : 0 < 11) initial left right bad).1
  have : gain 11 109 = 227 := by decide
  omega

def exampleSite : Site :=
  ⟨11,109,fun l s r =>
    let x : ℤ := 1705 + (if l then 227 else 0) + (if r then 227 else 0)
    if s then 2279-x else x⟩

theorem good : exampleSite.Good 227 := by
  constructor
  · decide
  · intro l s r;cases l <;> cases s <;> cases r <;> decide
  · intro l l' s b;cases l <;> cases l' <;> cases s <;> cases b <;> decide
  · intro l s b b';cases l <;> cases s <;> cases b <;> cases b' <;> decide
  · intro h; exact (by decide : ¬exampleSite.q ≤ exampleSite.p) h |>.elim

theorem arithmetic_obstruction :
    2*exampleSite.F false false false = (227+83:ℤ)*exampleSite.p ∧
    exampleSite.F true false false = exampleSite.F false false false + gain 11 109 ∧
    exampleSite.F true false true = exampleSite.F true false false + gain 11 109 ∧
    exampleSite.F true true true = 120 ∧ ¬Room.Fits exampleSite 227 := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro h
  exact (by decide : ¬exampleSite.F true false true + 31*exampleSite.p ≤
    (227:ℤ)*exampleSite.p+2) (h true true)
end Burnside253.Room227
end

-- Burnside253/CornerSheet
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Geometric sheets at 227. The input has offset 83, which also
preserves the strict 31-period bound for the rightmost reading. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (Chain State live site next flat)
open Sweep (Width len bound Flip Guard)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Chain} {w : State → Wd m} {s : State → ℕ → ℕ} {i : ℕ} {x : State}

/-- The hypotheses concern positions of images, the two cuts at a
single turn, and coverage of long readings. In each state x, s x i
is the start in letters of the image of mark i. -/
structure Sheet227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (A : Chain) (w : State → Wd m) (s : State → ℕ → ℕ) (hn : 227 ≤ n) : Prop where
  selected : D.Rel = Selection.nextRel T k
  initial : Strip T D 83 (w zero)
  large : ∀ i, live A i → 45 * (site A i true).p ≤ len A zero i
  same : ∀ x y, (∀ i, live A i → x i = y i) → w x = w y
  pair : ∀ x i, live A i →
    let y := Function.update x i false
    let z := Function.update x i true
    ∃ L U R a S X G Y : Wd m, Ready T D L U R a S ∧ Corresponds T D L R S X G Y ∧
      (site A i true).p = a.length ∧ w y = L++U++R ∧ w z = X++G++Y ∧
      s y i = L.length ∧ s z i = X.length ∧
      len A y i = (U.length:ℤ) ∧ len A z i = (G.length:ℤ)
  neighbor : ∀ i, live A i → ∀ d l b r r',
    let t := site A i d
    Neighbors T D (by omega) t.p t.q (t.F l b r) (t.F l b r')
  boost : ∀ i, live A i → (Descending.entry A i).bonus = true → (n:ℤ) ≤ 191
  ends : ∀ i, live A i → ∀ d, ¬live A (next i d) → flat (site A i d)
  order : ∀ x i, live A i → s x i ≤ s x A.length
  cover : ∀ x u, u ∈ Marks.all (nextRoots T (by omega)).family (w x) →
    95*u.line.p < u.width → ∃ i, live A i ∧ s x i = u.start ∧
      (site A i true).p = u.line.p ∧ len A x i = (u.width:ℤ)

namespace Sheet227
variable {hn : 227 ≤ n}

open Sheet (length_update)

theorem good (h : Sheet227 T D A w s hn) : Descending.Good A n := by
  refine Descending.of_edits (S:=(nextRoots T (by omega)).family) ?_ ?_ ?_ h.ends h.boost
  · intro j hj
    obtain ⟨_,_,_,_,_,_,_,_,r,_,p,_⟩ := h.pair zero j hj
    change 0 < (site A j true).p
    rw [p]; exact r.root.prim.length_pos
  · intro j hj l b r
    let x : State := fun i => if i = j-1 then l else r
    obtain ⟨L,U,R,a,S,X,G,Y,t,g,p,_,_,_,_,u,v⟩ := h.pair x j hj
    have e : x (j-1) = l := by simp [x]
    have f : x (j+1) = r := by simp [x,show j+1 ≠ j-1 by omega]
    rw [length_update hj,e,f] at u v
    obtain ⟨lo,up,_⟩ := t.cost h.selected g
    have lower : (n:ℤ)*a.length+2 ≤ (U.length:ℤ)+G.length+20*a.length := by exact_mod_cast lo
    have upper : (U.length:ℤ)+G.length+2 ≤ (n:ℤ)*a.length+20*a.length := by exact_mod_cast up
    cases b <;> simp only [Adaptive.Site.H,Bool.not_false,Bool.not_true,u,v,p] <;> omega
  · intro j hj d l b r r'
    exact (h.neighbor j hj d l b r r').edit h.selected

theorem valid (h : Sheet227 T D A w s hn) : Incoming.Valid A n := ⟨h.good⟩

theorem locate (h : Sheet227 T D A w s hn) (x : State) (hi : live A i) :
    ∃ L U R a : Wd m, w x = L++U++R ∧ s x i = L.length ∧
      (site A i true).p = a.length ∧ len A x i = (U.length:ℤ) ∧ Selection.Root T k a ∧
      ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R ∧ FracPower a U ∧ w x ∈ T.Can k := by
  obtain ⟨L,U,R,a,S,X,G,Y,t,g,p,b,c,d,e,u,v⟩ := h.pair x i hi
  cases eq : x i
  · rw [← eq,Function.update_eq_self] at b d u
    exact ⟨L,U,R,a,b,d,p,u,t.root,t.maximal,⟨n,(show U <+: _ from ⟨S,t.eq⟩).isInfix⟩,
      by rw [b]; exact t.can⟩
  · rw [← eq,Function.update_eq_self] at c e v
    refine ⟨X,G,Y,FreeGroup.invRev a,c,e,by rwa [FreeGroup.invRev_length],v,
      t.root.inverse le_rfl,g.1,(t.cost h.selected g).2.2.2,?_⟩
    rw [c,← g.result]
    exact T.toTower.can_mem _ le_rfl _

theorem reads (h : Sheet227 T D A w s hn) : ChartWords.Reads D n A w := by
  intro x i hi
  obtain ⟨L,U,R,a,b,_,p,u,ra,_,fr,_⟩ := h.locate x hi
  exact ⟨a,by rw [← rt_eq T D];exact (at_root h.selected (by omega)).mpr ra,
    U,⟨L,R,b.symm⟩,fr,p,u.le⟩

theorem can (h : Sheet227 T D A w s hn) (x : State) : w x ∈ T.Can k := by
  by_cases hi : ∃ i, live A i
  · obtain ⟨i,hj⟩ := hi
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hc⟩ := h.locate x hj
    exact hc
  · rw [h.same x zero (fun i a => (hi ⟨i,a⟩).elim)]
    exact h.initial.1

theorem turn_at (h : Sheet227 T D A w s hn) (hx : Width A n n x) (hi : live A i) :
    ∃ L U R a S : Wd m, w x = L++U++R ∧ s x i = L.length ∧
      (site A i true).p = a.length ∧ len A x i = (U.length:ℤ) ∧ Selection.Root T k a ∧
      ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R ∧ U++S = (List.replicate n a).flatten ∧
      T.can k (L++FreeGroup.invRev S++R) = w (Function.update x i (!(x i))) := by
  obtain ⟨L,U,R,a,S,X,G,Y,t,g,p,b,c,d,e,u,v⟩ := h.pair x i hi
  cases eq : x i
  · rw [← eq,Function.update_eq_self] at b d u
    exact ⟨L,U,R,a,S,b,d,p,u,t.root,t.maximal,t.eq,g.result.trans c.symm⟩
  · rw [← eq,Function.update_eq_self] at c e v
    have bd := hx _ hi
    unfold bound at bd
    rw [v,p,add_mul] at bd
    have sm : (G.length:ℤ) ≤ (n:ℤ)*a.length := by omega
    obtain ⟨a',W,ra,per,eq',ret⟩ := t.reverse_at h.selected g (by exact_mod_cast sm)
    exact ⟨X,G,Y,a',W,c,e,p.trans per.symm,v,ra,g.1,eq',ret.trans b.symm⟩

theorem covered (h : Sheet227 T D A w s hn) {a U : Wd m} (x : State)
    (ha : a ∈ roots D n) (sub : U <:+: w x) (fr : FracPower a U)
    (long : 95*a.length < U.length) :
    ∃ i, live A i ∧ (site A i true).p = a.length ∧ (U.length:ℤ) ≤ len A x i := by
  obtain ⟨L,R,eq⟩ := sub
  rw [← nextRoots_eq T D (by omega) h.selected] at ha
  obtain ⟨u,hu,p,_,_,le⟩ := Marks.cover ha fr eq.symm (by omega)
  obtain ⟨i,hi,_,per,len⟩ := h.cover x u hu (by omega)
  exact ⟨_,hi,per.trans p,by omega⟩

theorem fit (h : Sheet227 T D A w s hn) (x : State) (q : ℕ) (_ : 41 ≤ q)
    (hx : Width A n q x) : Strip T D q (w x) := by
  refine ⟨h.can x,?_⟩
  intro a ha U sub fr
  by_cases long : 95*a.length < U.length
  · obtain ⟨j,hj,p,le⟩ := h.covered x ha sub fr long
    have b := hx j hj
    unfold bound at b
    rw [p] at b
    have t : 2*(U.length:ℤ) ≤ ((n:ℤ)+q)*a.length := by omega
    exact_mod_cast t
  · have := Nat.mul_le_mul_right a.length (show 190 ≤ n+q by omega)
    omega

/-- Only one neighbour of the final image can move. Thus both sides
stay longer than 31 periods at n ≥ 227. -/
theorem last_large (h : Sheet227 T D A w s hn) (x : State)
    (hi : live A A.length) :
    24 * (site A A.length true).p < len A x A.length := by
  let i := A.length
  let t := site A i true
  have g : t.Good n := h.good.table i hi true
  have small : 2*t.F false false false ≤ (n:ℤ)*t.p+83*t.p := by
    have b := h.reads.width (q:=83) h.initial i hi
    unfold bound at b
    rw [add_mul] at b; exact b
  have big : 45 * t.p ≤ t.F false false false := h.large i hi
  have same : ∀ l b, t.F l b (x (i+1)) = t.F l b false := by
    intro l b
    cases x (i+1)
    · rfl
    · exact (h.ends i hi true (by simp [Descending.next,Descending.live,i]) l b).symm
  change 24 * t.p < t.F (x (i-1)) (x i) (x (i+1))
  rw [same]
  have b := g.row false (x (i-1)) false false
  have a := g.row (x (i-1)) false false false
  have c := (g.sum (x (i-1)) false false).1
  change (n:ℤ)*t.p - 20*t.p < t.F (x (i-1)) false false + t.F (x (i-1)) true false at c
  have e := mul_le_mul_of_nonneg_right (show (227:ℤ) ≤ n by exact_mod_cast hn)
    (Int.natCast_nonneg t.p)
  cases x i <;> omega

theorem last (h : Sheet227 T D A w s hn) (x : State) (b : Guard A n 62 x) :
    Last (nextRoots T (by omega)).family n (w x) := by
  intro y l r cy ry lg
  let z : Marks.Mark _ := ⟨y,l,r⟩
  have hit : z ∈ Marks.all (nextRoots T (by omega)).family (w x) :=
    Marks.mem_iff.mpr ⟨cy,ry,y.rich45_of_long (by change l+52*y.p ≤ r; omega)⟩
  obtain ⟨i,hi,st,_,_⟩ := h.cover x z hit (by change 95*y.p < r-l;omega)
  have fin : live A A.length := ⟨hi.1.trans_le hi.2,le_rfl⟩
  obtain ⟨L,U,R,a,eq,atL,per,lu,root,occ,fr,_⟩ := h.locate x fin
  obtain ⟨t,ht,pt,run⟩ := run_of_maxOcc (nextRoots_ctx T D (by omega) h.selected)
    occ ((at_root h.selected (by omega)).mpr root) fr
  rw [← eq] at run
  have big := h.last_large x fin
  have sm := b.2 _ fin rfl
  unfold bound at sm
  rw [lu,per] at big sm
  have ord := h.order x i hi
  change s x i = l at st
  refine ⟨t,_,_,ht,run,by omega,by omega,?_⟩
  rw [Nat.add_sub_cancel_left,pt]
  have e : 2*(U.length:ℤ) ≤ ((n:ℤ)+62)*a.length := by
    rw [add_mul] at sm ⊢;omega
  exact_mod_cast e

theorem source (h : Sheet227 T D A w s hn) {y : State}
    (hx : Width A n 86 x) (f : Flip A 190 x y) : ChartWords.LongTurn T D (w x) (w y) := by
  obtain ⟨i,hi,big,rfl⟩ := f
  obtain ⟨L,U,R,a,S,eq,_,per,u,root,occ,pow,out⟩ := h.turn_at (hx.mono (by omega)) hi
  rw [u,per] at big
  exact ⟨L,U,R,a,S,eq,root,occ,pow,by omega,out⟩

theorem models (h : Sheet227 T D A w s hn) :
    Models (roots D n) n (w zero) (w (Incoming.solve A n)) := by
  refine ⟨A,h.valid,?_,fun _ ha _ sub fr lg => h.covered _ ha sub fr lg,?_⟩
  · intro j hj
    obtain ⟨L,U,R,a,b,_,p,u,ra,_,fr,_⟩ := h.locate zero hj
    exact ⟨a,by rw [← rt_eq T D];exact (at_root h.selected (by omega)).mpr ra,
      U,⟨L,R,b.symm⟩,fr,p,u⟩
  · intro eq; exact h.same _ _ (fun j _ => eq j)

end Sheet227
end Burnside253.Paths
end

-- Burnside253/CornerOrbit
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The chain of a 227-sheet gives the word trajectory of the selector
and guarded travel between any two core inputs with the same output. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State live site)
open Sweep (Width len bound Flip Guard)
open ChartWords (flip_mono guard_mono)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B : Chain} {w v : State → Wd m} {s t : State → ℕ → ℕ}
    {x : State} {hn : 227 ≤ n}

namespace Sheet227

theorem turn (h : Sheet227 T D A w s hn) (x y : State) (hx : Width A n n x) (e : Flip A 22 x y) :
    FullTurn T D (n-22) (w x) (w y) := by
  obtain ⟨i,hi,big,rfl⟩ := e
  obtain ⟨L,U,R,a,S,eq,_,per,u,root,occ,pow,out⟩ := h.turn_at hx hi
  refine ⟨L,U,R,a,S,eq,root,occ,pow,?_,out⟩
  rw [u,per] at big
  rw [show n-(n-22)=22 by omega]
  omega

theorem link (h : Sheet227 T D A w s hn) (sel : D.Rel = Selection.nextRel T k)
    {c r : ℤ} (hc : 22 ≤ c) (hr : r ≤ 61)
    (e : Sweep.Edge A c (Guard A n r) x y) : Link T D (w x) (w y) :=
  link_of_last (by omega) sel
    ⟨h.fit x 83 (by decide) e.1.1,h.fit y 83 (by decide) e.2.1.1,
      h.turn x y (e.1.1.mono (by omega)) (flip_mono hc e.2.2)⟩
    (h.last x ⟨e.1.1,fun i hi k => (e.1.2 i hi k).mono (by omega)⟩)
    (h.last y ⟨e.2.1.1,fun i hi k => (e.2.1.2 i hi k).mono (by omega)⟩)

theorem travel (h : Sheet227 T D A w s hn) (sel : D.Rel = Selection.nextRel T k)
    {c r : ℤ} (hc : 22 ≤ c) (hr : r ≤ 61)
    (e : Relation.EqvGen (Sweep.Edge A c (Guard A n r)) x y) : Travel T D (w x) (w y) := by
  induction e with
  | rel _ _ e => exact .rel _ _ (h.link sel hc hr e)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem connect (h : Sheet227 T D A w s hn) (sel : D.Rel = Selection.nextRel T k)
    (hx : Width A n 41 x) (hy : Width A n 41 y) : Travel T D (w x) (w y) := by
  obtain ⟨z,hz,p⟩ := Sweep.connect_live h.good (by omega) hx hy
  rw [← h.same z y hz]
  exact h.travel sel (by decide) (by decide) p

theorem extend (h : Sheet227 T D A w s hn) (sel : D.Rel = Selection.nextRel T k)
    (hx : ∀ i, live A i → bound A n (if i = A.length then 61 else 41) x i) :
    ∃ y, Core T D (w y) ∧ Travel T D (w x) (w y) := by
  obtain ⟨y,hy,path⟩ := Sweep.extend_keep h.good (by omega) hx
  exact ⟨y,h.fit y 41 le_rfl hy,h.travel sel (by decide) (by decide) path⟩

theorem safe (h : Sheet227 T D A w s hn) (sel : D.Rel = Selection.nextRel T k)
    (hx : ∀ i, live A i → bound A n (if i = A.length then 61 else 41) x i)
    (eq : T.can k Z = w x) : Safe T D Z := by
  obtain ⟨y,hy,path⟩ := h.extend sel hx
  unfold Safe
  rw [eq]
  refine ⟨h.fit _ 61 (by decide) ?_,_,hy,path⟩
  intro i hi
  exact (hx i hi).mono (by split <;> decide)

theorem read_path (h : Sheet227 T D A w s hn) {x y : State} {q : ℕ} (hq : 126 ≤ q)
    (p : Relation.ReflTransGen (Sweep.Edge A 48 (Width A n 126)) x y) :
    Connected T D q (w x) (w y) := by
  induction p with
  | refl => exact .refl _
  | tail _ e ih =>
    exact .trans _ _ _ ih (.rel _ _
      ⟨h.fit _ q (by omega) (e.1.mono (by omega)),
        h.fit _ q (by omega) (e.2.1.mono (by omega)),
        h.turn _ _ (e.1.mono (by omega)) (flip_mono (by decide) e.2.2)⟩)

theorem closure (h : Sheet227 T D A w s hn) {Y : Wd m} (hx : Strip T D 86 (w x))
    (turn : ChartWords.LongTurn T D (w x) Y) : ∃ y, w y = Y := by
  obtain ⟨L,U,R,a,S,eq,root,occ,pow,big,out⟩ := turn
  obtain ⟨z,⟨hit,l,r,p⟩,_⟩ := Marks.of_maxOcc (nextRoots_ctx T D (by omega) h.selected)
    eq occ ((at_root h.selected (by omega)).mpr root)
    ⟨n,(show U <+: _ from ⟨S,pow⟩).isInfix⟩ (by omega)
  have wd : z.width = U.length := by unfold Marks.Mark.width;omega
  obtain ⟨i,hi,st,_,le⟩ := h.cover x z hit (by omega)
  obtain ⟨L',U',R',a',S',eq',st',_,le',rt',_,pow',out'⟩ :=
    h.turn_at ((h.reads.width hx).mono (by omega)) hi
  have same := eq.symm.trans eq'
  rw [List.append_assoc,List.append_assoc] at same
  obtain ⟨rfl,tail⟩ := List.append_inj same (by omega)
  obtain ⟨rfl,rfl⟩ := List.append_inj tail (by omega)
  have ra := coincident root rt' ⟨S,pow⟩ ⟨S',pow'⟩ (by omega)
  subst a'
  have rs := List.append_cancel_left (pow.trans pow'.symm)
  subst S'
  exact ⟨_,out'.symm.trans out⟩


theorem trajectory (h : Sheet227 T D A w s hn) :
    Connected T D (n-40) (w zero) (w (Incoming.solve A n)) :=
  h.read_path (by omega) (Sweep.selector_path h.good
    ((h.reads.width h.initial).mono (by decide)) h.large)

theorem lift (h : Sheet227 T D A w s hn) (g : Sheet227 T D B v t hn) :
    ChartWords.Lift n B v w := by
  intro a b c eq hb e
  exact h.closure (eq.symm ▸ g.fit b 86 (by decide) hb) (eq.symm ▸ g.source hb e)

theorem common (h : Sheet227 T D A w s hn) (g : Sheet227 T D B v t hn)
    (hx : Core T D (w zero)) (hy : Core T D (v zero))
    (eq : w (Incoming.solve A n) = v (Incoming.solve B n)) :
    Travel T D (w zero) (v zero) := by
  obtain ⟨z,hz,path⟩ := Sweep.core_keep_width h.good (by omega)
    (by decide) (Sweep.output_width h.good)
  obtain ⟨y,ey⟩ := (g.lift h).walk eq.symm path
  have core : Core T D (w z) := h.fit _ 41 le_rfl hz
  have p := h.connect h.selected (h.reads.core hx) hz
  have q := g.connect g.selected (g.reads.core hy) (g.reads.core (x:=y) (by rwa [ey]))
  rw [ey] at q
  exact .trans _ _ _ p (.symm _ _ q)

end Sheet227

/-- A witnessed word family for a single input and its chosen value. -/
def Orbit227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 227 ≤ n)
    (X Y : Wd m) : Prop :=
  ∃ A w s, Sheet227 T D A w s hn ∧ X = w zero ∧ Y = w (Incoming.solve A n)

theorem Orbit227.common {X Y Z : Wd m} (a : Orbit227 T D hn X Z) (b : Orbit227 T D hn Y Z)
    (hx : Core T D X) (hy : Core T D Y) : Travel T D X Y := by
  obtain ⟨_,_,_,h,rfl,rfl⟩ := a
  obtain ⟨_,_,_,g,rfl,eq⟩ := b
  exact h.common g hx hy eq

end Burnside253.Paths
end

-- Burnside253/PairMarks
section
-- SPDX-License-Identifier: GPL-3.0-only
-- Translations follow Burnside253.WindowWords, with arbitrary length
-- and the actual membership in the complete list of input marks.



namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Geometry Windows Marks
variable {α : Type} {v q N K : ℕ} {w : List α} {D : Roots α}

/-- One arithmetic progression of actual input marks. The phased line
at each start is identical for all copies, even beyond the blockers. -/
def Band (D : Roots α) (w : List α) (q v K N : ℕ) : Prop :=
  ∃ (a t p : ℕ) (phase : ℕ → α), q < a ∧ a ≤ q+v ∧ 0 < p ∧ K*p ≤ t ∧ t < v+p ∧
    ∀ j, j+3 ≤ N → ∃ u ∈ Marks.all D.family w,
      u.start = a+j*v ∧ u.stop = a+j*v+t ∧ u.line.p = p ∧
      ∀ z, u.line.letter (u.start+z) = phase z

theorem band_of_inner {V : Line α} {u : Mark α}
    (hw : Reads w V q (q+N*V.p)) (hit : u ∈ Marks.all D.family w)
    (hl : q < u.start) (hr : u.stop < q+N*V.p)
    (hk : K*u.line.p ≤ u.width) (le : u.line.p ≤ V.p) :
    Band D w q V.p K N := by
  have good := mem_iff.mp hit
  have run := good.run
  have eq : u.stop = u.start+u.width := (Nat.add_sub_of_le run.order).symm
  have bound : u.width < V.p+u.line.p := by
    have ne : V ≠ u.line := by
      rintro rfl
      exact run.left (u.start-1) (by omega) (hw.at_pos _ (by omega) (by omega))
    have common : Match V u.line u.start u.width := by
      intro j hj hj'
      exact Option.some.inj ((hw.at_pos j (by omega) (by omega)).symm.trans
        (run.at_pos j hj (by omega)))
    exact Nat.lt_of_not_ge fun bad => ne (eq_of_sum common bad)
  let a := q+1+(u.start-q-1)%V.p
  let k := (u.start-q-1)/V.p
  have l : q < a := by unfold a;omega
  have r : a ≤ q+V.p := by
    have := Nat.mod_lt (u.start-q-1) V.pos
    unfold a;omega
  have rep : u.start = a+k*V.p := by
    have := Nat.mod_add_div' (u.start-q-1) V.p
    unfold a k;omega
  refine ⟨a,u.width,u.line.p,fun z => u.line.letter (u.start+z),l,r,u.line.pos,hk,bound,?_⟩
  intro j hj
  let s := a+j*V.p
  have small : s+u.width < q+N*V.p := by
    have h := Nat.mul_le_mul_right V.p hj
    rw [Nat.add_mul] at h
    unfold s; omega
  have start : q < s := by unfold s;omega
  obtain ⟨y,cy,py,align⟩ := D.translate good.current (u.start-1) (s-1)
  have copy (z : ℕ) (hz : z ≤ u.width+1) :
      w[s-1+z]? = w[u.start-1+z]? := by
    rw [hw.at_pos _ (by omega) (by omega),hw.at_pos _ (by omega) (by omega)]
    rw [show s-1+z = a-1+z+j*V.p by unfold s;omega,
        show u.start-1+z = a-1+z+k*V.p by omega,
        periodic_add_mul V.periodic,periodic_add_mul V.periodic]
  have run' : Run w y s (s+u.width) := by
    refine ⟨⟨by omega,by have := hw.bound;omega,?_⟩,?_,?_⟩
    · intro i hi he
      let z := i-(s-1)
      have ez : s-1+z = i := by unfold z;omega
      have e := copy z (by omega)
      rw [ez] at e
      rw [e,run.at_pos _ (by omega) (by omega),← ez,align]
    · intro i hi
      have e := copy 0 (by omega)
      have f := align 0
      simp only [Nat.add_zero] at e f
      rw [show i=s-1 by omega,e,f]
      exact run.left _ (by omega)
    · have e := copy (u.width+1) (by omega)
      have f := align (u.width+1)
      rw [show s-1+(u.width+1)=s+u.width by omega,
        show u.start-1+(u.width+1)=u.stop by omega] at e f
      rw [e,f]
      exact run.right
  refine ⟨⟨y,s,s+u.width⟩,mem_iff.mpr ⟨cy,run',?_⟩,rfl,rfl,py,?_⟩
  · have move (z : ℕ) : y.letter (s+z) = u.line.letter (u.start+z) := by
      have h := align (z+1)
      rw [show s-1+(z+1)=s+z by omega,show u.start-1+(z+1)=u.start+z by omega] at h
      exact h
    exact (Line.rich45_transfer (a:=s+u.width) (b:=u.stop) py move (by omega)).mpr good.rich45
  · intro z
    have h := align (z+1)
    rw [show s-1+(z+1)=s+z by omega,show u.start-1+(z+1)=u.start+z by omega] at h
    exact h


variable {m n i k : ℕ} {a b L U : Wd m}

private theorem cross_seam (hN : 4 ≤ N) (hK : 21 ≤ K)
    (pre : (List.replicate (K-21) b).flatten <+: a)
    (suf : (List.replicate 21 b).flatten <:+ a) (L U : Wd m) :
    ∃ P Q, L ++ (List.replicate N a).flatten ++ U =
      P ++ (List.replicate K b).flatten ++ Q ∧
      P.length+21*b.length = L.length+3*a.length := by
  obtain ⟨F,ef⟩ := suf
  obtain ⟨G,eg⟩ := pre
  let P := L ++ (List.replicate 2 a).flatten ++ F
  refine ⟨P,G ++ (List.replicate (N-4) a).flatten ++ U,?_,?_⟩
  · have left : (List.replicate N a).flatten =
        (List.replicate 2 a).flatten ++ (F ++ (List.replicate 21 b).flatten) ++
          ((List.replicate (K-21) b).flatten ++ G) ++ (List.replicate (N-4) a).flatten := by
      rw [ef,eg,← Sec72.flatten_replicate_succ,← Sec72.flatten_replicate_succ,
        ← flatten_replicate_add,show 2+1+1+(N-4)=N by omega]
    have right : (List.replicate K b).flatten =
        (List.replicate 21 b).flatten ++ (List.replicate (K-21) b).flatten := by
      rw [← flatten_replicate_add,Nat.add_sub_of_le hK]
    rw [left,right]
    simp only [P,List.append_assoc]
  · have len := congrArg List.length ef
    rw [List.length_append,length_flatten_replicate] at len
    unfold P
    rw [List.length_append,List.length_append,length_flatten_replicate]
    omega

/-- Already the 13-turn normalized input carries the three required
marker copies, at translates 0, 1 and 10. This concerns the INPUT only. -/
theorem frame_band {R : ℕ∞} {T : Tower m n 10 0 R} {E : Roots (Fin m × Bool)}
    (eq : E.set = Rt T (i+1)) (hn : 13 ≤ N) (hk : 52 ≤ K)
    (cap : k ≤ 3*(K-1)) (hp : Primitive a)
    (h : Frame T i K a)
    (size : Bounded T (i+1) k (L ++ (List.replicate N a).flatten ++ U)) :
    Band E (L ++ (List.replicate N a).flatten ++ U) L.length a.length K N := by
  obtain ⟨b,hb,lt,pre,suf⟩ := h
  obtain ⟨P,Q,e,len⟩ := cross_seam (by omega : 4 ≤ N) (by omega : 21 ≤ K) pre suf L U
  have root : b ∈ E.set := eq.symm ▸ hb
  have frac : FracPower b (List.replicate K b).flatten := ⟨K,List.infix_refl _⟩
  obtain ⟨u,hit,per,left,right,width⟩ := Marks.cover root frac e (by
    rw [length_flatten_replicate]
    exact Nat.mul_le_mul_right _ hk)
  rw [length_flatten_replicate] at right width
  have wide : u.width ≤ k*b.length := by
    obtain ⟨l,x,r,c,ee,_,_,xx,hc,cc,hf,_,_⟩ :=
      Marks.literal (C := T.ctxS (i+1) 10) eq hit
    rw [← xx,← per,← cc]
    exact size _ _ hc hf ⟨l,r,ee.symm⟩
  have wide' : u.width < 3*a.length := by
    have t := Nat.mul_le_mul_right b.length cap
    rw [Nat.mul_assoc] at t
    omega
  have bl : b.length < a.length :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < K-1)) lt
  have big := Nat.mul_le_mul_right b.length hk
  have room := Nat.mul_le_mul_right a.length hn
  have txt : FracPower a (List.replicate N a).flatten := ⟨N,List.infix_refl _⟩
  obtain ⟨r,hw⟩ := (frac_iff hp L _ U).mp txt
  rw [length_flatten_replicate] at hw
  have stop : u.start+u.width = u.stop := Nat.add_sub_of_le (mem_iff.mp hit).run.order
  exact band_of_inner (V := lineOf a hp r) hw hit (by omega)
    (by change u.stop < L.length+N*a.length;omega) (by rw [per];exact width)
    (by rw [per];exact bl.le)


/-- On an unchanged central power the three old vertex equations are
literal. This resolves the all-zero case independently of all tables. -/
theorem unchanged {R : ℕ∞} {T : Tower m n 10 0 R}
    (h : Frame T i K a) (hk : 31 ≤ K) (hn : 11 ≤ N) (L U : Wd m) :
    Marked T i a (L ++ (List.replicate N a).flatten ++ U) := by
  obtain ⟨b,hb,_,pre,_⟩ := h
  have sub := (S41.pow_prefix_pow b (by omega : 10 ≤ K-21)).trans pre
  have cut (j : ℕ) (hj : j ≤ 10) :
      Vertex T i (L ++ (List.replicate N a).flatten ++ U) b L a [] j := by
    have post := S41.pow_prefix_pow a (by omega : 1 ≤ N-j)
    rw [S41.pow_one] at post
    obtain ⟨Q,eq⟩ := sub.trans post
    refine ⟨L ++ (List.replicate j a).flatten,⟨Q++U,?_⟩,?_⟩
    · have e : (List.replicate N a).flatten =
          (List.replicate j a).flatten ++ (List.replicate 10 b).flatten ++ Q := by
        rw [List.append_assoc,eq,← flatten_replicate_add,Nat.add_sub_of_le (by omega : j ≤ N)]
      rw [e]
      simp only [List.append_assoc]
    · rw [T.cls_append,T.cls_pow,T.cls_nil,mul_one]
  exact ⟨0,b,L,a,[],hb,by rw [List.rotate_zero];exact .text _,cut 0 (by decide),
    cut 1 (by decide),cut 10 le_rfl⟩

end Burnside253.Pair
end

-- Burnside253/VertexBound
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Bounds and internal marks on a framed periodic block.
A single occurrence of a selected tenth power inside one period
rules out every long crossing, including a crossing of larger period.
No assumption on the two outside words is used. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open Geometry Windows Marks LocalGeometry Paths

variable {m n i K q s e : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
    {E : Roots (Fin m × Bool)} {a b L U V : Wd m} {x : Line (Fin m × Bool)}
    {u : Mark (Fin m × Bool)}

/-- Fine–Wilf with the actual new normal subgroup, before any choice
of the new canonical language. -/
theorem selected_read {Z : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
    (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel Z i)
    (live : FreeGroup.mk a ^ n ∉ relN (setData Z D).Rel (i+1))
    (root : Selection.Root Z i b) (fa : FracPower a V) (fb : FracPower b V) :
    V.length < a.length+b.length := by
  obtain ⟨_,sub⟩ := fa
  by_contra! long
  obtain ⟨j,r,eq⟩ := fw_power root.prim (ne_nil_of_pow_not_mem live) fb sub long
  apply live
  rw [eq]
  apply pow_mem_of_root (l:=i+1) le_rfl
  rw [setData_rel_succ,sel,Selection.root_iff hn]
  exact root.rotate hn le_rfl j

/-- A run with 45 clean periods cannot lie inside a primitive
periodic block of period at most 45 times its own period. -/
theorem rich_bound {α : Type} {x y : Line α} {s t : ℕ}
    (rich45 : x.rich45 s t) (hit : Match x y s (t-s)) (fine : t < s+y.p+x.p) :
    45*x.p < y.p := by
  obtain ⟨a,lo,hi,clean⟩ := rich45
  have pos := x.pos
  by_contra! bad
  by_cases eq : y.p = 45*x.p
  · have per := y.shift_bound (r:=a) x.pos (by
      intro j l r
      by_cases sm : j+x.p < a+y.p
      · rw [←hit _ (by omega) (by omega),←hit _ (by omega) (by omega),x.periodic]
      let z := j+x.p-y.p
      have add : z+y.p = j+x.p := Nat.sub_add_cancel (by omega)
      rw [←add,y.periodic,←hit _ (by unfold z;omega) (by unfold z;omega),
        ←hit _ (by omega) (by omega)]
      rw [show j=z+44*x.p by omega,periodic_add_mul x.periodic])
    omega
  let d := 45*x.p-y.p
  apply clean d (by unfold d;omega) (by unfold d;omega)
  intro j lt
  have p : a+x.p+j-d+44*x.p=a+j+y.p := by unfold d;omega
  rw [← periodic_add_mul x.periodic (a+x.p+j-d) 44,p,
    hit _ (by omega) (by unfold d at lt;omega),y.periodic,
    hit _ (by omega) (by unfold d at lt;omega)]

theorem rich_block (pa : Primitive a)
    (ok : Marks.Good E.family (L ++ (List.replicate q a).flatten ++ U) u)
    (l : L.length ≤ u.start) (r : u.stop ≤ L.length+q*a.length)
    (fine : u.stop < u.start+a.length+u.line.p) : 45*u.line.p < a.length := by
  have txt : FracPower a (List.replicate q a).flatten := ⟨q,List.infix_refl _⟩
  obtain ⟨j,block⟩ := (frac_iff pa L _ U).mp txt
  rw [length_flatten_replicate] at block
  exact rich_bound ok.rich45 (ok.run.common block le_rfl l le_rfl r) fine

namespace Frame

/-- Exact clipping at both endpoints.  The first bound is Fine–Wilf.
For the second, the first ten copies of the selected root in the
frame give a forbidden pattern recurring along the entire block. -/
theorem clip (h : Frame T i K a) (eq : E.set = Rt T (i+1))
    (hq : 1 ≤ q) (hk : 31 ≤ K) (pa : Primitive a)
    (cur : E.family.current x)
    (read : Reads (L ++ (List.replicate q a).flatten ++ U) x s e) :
    let d := min e (L.length+q*a.length) - max s L.length
    d < a.length+x.p ∧ d+1 < 2*a.length := by
  obtain ⟨b,hb,small,pre,_⟩ := h
  have root : b ∈ E.set := eq.symm ▸ hb
  have pos := (E.primitive b root).length_pos
  have short : 10*b.length < a.length :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 10 ≤ K-1)) small
  have txt : FracPower a (List.replicate q a).flatten := ⟨q,List.infix_refl _⟩
  obtain ⟨r,block⟩ := (frac_iff pa L _ U).mp txt
  rw [length_flatten_replicate] at block
  have first := S41.pow_prefix_pow a hq
  rw [S41.pow_one] at first
  obtain ⟨H,word⟩ := ((S41.pow_prefix_pow b (by omega : 10 ≤ K-21)).trans pre).trans first
  obtain ⟨z,tag⟩ := (frac_iff (E.primitive b root) L _ (H++U)).mp
    (show FracPower b (List.replicate 10 b).flatten from ⟨10,List.infix_refl _⟩)
  rw [length_flatten_replicate,← List.append_assoc _ H U,List.append_assoc L,word] at tag
  let w := lineOf b (E.primitive b root) z
  let v := lineOf a pa r
  have cw : E.family.current w := ⟨b,root,z,rfl⟩
  have pw : w.p = b.length := rfl
  have pv : v.p = a.length := rfl
  have head : Match w v L.length (10*w.p) := by
    have len := Nat.mul_le_mul_right a.length hq
    rw [one_mul] at len
    have start := tag.common block le_rfl le_rfl le_rfl (by omega)
    rw [Nat.add_sub_cancel_left] at start
    exact start
  have ne : v ≠ x := by
    intro bad
    apply E.family.exclude cw cur (by rw [← bad,pv,pw];omega) L.length L.length
    intro j hj
    rw [← bad]
    exact head _ (by omega) (by omega)
  let d := min e (L.length+q*a.length) - max s L.length
  have hit : Match v x (max s L.length) d :=
    block.common read (le_max_right ..) (le_max_left ..) (min_le_right ..) (min_le_left ..)
  have fine : d < v.p+x.p := Nat.lt_of_not_ge fun bad => ne (eq_of_sum hit bad)
  have hard := special_overlap cw cur ne head hit
  change d < a.length+x.p ∧ d+1 < 2*a.length
  omega


/-- A mark starting at least two periods before the end stays inside.
Its own period is actually less than 1/52 of the block period. -/
theorem bound (h : Frame T i K a) (eq : E.set = Rt T (i+1))
    (hk : 31 ≤ K) (pa : Primitive a)
    (hit : u ∈ Marks.all E.family (L ++ (List.replicate q a).flatten ++ U))
    (left : L.length ≤ u.start) (right : u.start+2*a.length ≤ L.length+q*a.length) :
    u.stop < L.length+q*a.length ∧ u.width < a.length+u.line.p ∧
    u.width+1 < 2*a.length ∧ 45*u.line.p < a.length := by
  have hq : 1 ≤ q := by
    have pos := pa.length_pos
    by_contra! bad
    rw [show q = 0 by omega,zero_mul] at right
    omega
  have ok := mem_iff.mp hit
  obtain ⟨fine,hard⟩ := h.clip eq hq hk pa ok.current ok.run.toReads
  have long := ok.long
  have := rich_block pa ok (by omega) (by omega) (by omega)
  unfold Mark.width
  omega

/-- Symmetric estimate at the left endpoint; the same directed
reading can be used without reversing the word. -/
theorem bound_stop (h : Frame T i K a) (eq : E.set = Rt T (i+1))
    (hk : 31 ≤ K) (pa : Primitive a)
    (hit : u ∈ Marks.all E.family (L ++ (List.replicate q a).flatten ++ U))
    (left : L.length+2*a.length ≤ u.stop) (right : u.stop ≤ L.length+q*a.length) :
    L.length < u.start ∧ u.width < a.length+u.line.p ∧
    u.width+1 < 2*a.length ∧ 45*u.line.p < a.length := by
  have hq : 1 ≤ q := by
    have pos := pa.length_pos
    by_contra! bad
    rw [show q = 0 by omega,zero_mul] at right
    omega
  have ok := mem_iff.mp hit
  obtain ⟨fine,hard⟩ := h.clip eq hq hk pa ok.current ok.run.toReads
  have long := ok.long
  have := rich_block pa ok (by omega) (by omega) (by omega)
  unfold Mark.width
  omega

/-- The second seam already suffices for an interior mark. Its two
blockers are internal even in a cube. -/
theorem inner (h : Frame T i K a) (eq : E.set = Rt T (i+1))
    (hq : 3 ≤ q) (hk : 52 ≤ K) (pa : Primitive a) :
    ∃ u ∈ Marks.all E.family (L ++ (List.replicate q a).flatten ++ U),
      L.length < u.start ∧ u.stop < L.length+q*a.length ∧
      K*u.line.p ≤ u.width ∧ u.width < a.length+u.line.p ∧
      u.start+21*u.line.p ≤ L.length+2*a.length ∧
      L.length+2*a.length+(K-21)*u.line.p ≤ u.stop := by
  obtain ⟨b,hb,lt,⟨G,eg⟩,⟨F,ef⟩⟩ := h
  have root : b ∈ E.set := eq.symm ▸ hb
  have pos := (E.primitive b root).length_pos
  let P := L ++ a ++ F
  let Q := G ++ (List.replicate (q-3) a).flatten ++ U
  have atP : P.length + 21*b.length = L.length+2*a.length := by
    have len := congrArg List.length ef
    rw [List.length_append,length_flatten_replicate] at len
    unfold P
    rw [List.length_append,List.length_append]
    omega
  have word : L ++ (List.replicate q a).flatten ++ U = P ++ (List.replicate K b).flatten ++ Q := by
    have rep : (List.replicate q a).flatten =
        a ++ (F ++ (List.replicate 21 b).flatten) ++
        ((List.replicate (K-21) b).flatten ++ G) ++ (List.replicate (q-3) a).flatten := by
      rw [ef,eg,← S41.pow_two,← Sec72.flatten_replicate_succ,← flatten_replicate_add,
        show 2+1+(q-3) = q by omega]
    have mid : (List.replicate K b).flatten =
        (List.replicate 21 b).flatten ++ (List.replicate (K-21) b).flatten := by
      rw [← flatten_replicate_add,Nat.add_sub_of_le (by omega : 21 ≤ K)]
    rw [rep,mid]
    simp only [P,Q,List.append_assoc]
  obtain ⟨u,hit,per,lo,hi,len⟩ := Marks.cover root
    (show FracPower b (List.replicate K b).flatten from ⟨K,List.infix_refl _⟩)
    word (by rw [length_flatten_replicate];exact Nat.mul_le_mul_right _ hk)
  rw [length_flatten_replicate] at hi len
  have frame : Frame T i K a := ⟨b,hb,lt,⟨G,eg⟩,⟨F,ef⟩⟩
  have ok := mem_iff.mp hit
  have fine := (frame.clip eq (by omega : 1 ≤ q) (by omega) pa ok.current ok.run.toReads).1
  rw [per] at fine
  have room := Nat.mul_le_mul_right a.length hq
  have large := Nat.mul_le_mul_right b.length hk
  have fit := Nat.mul_le_mul_right b.length (show 1 ≤ K-1 by omega)
  rw [one_mul] at fit
  have start : L.length < u.start := by
    by_contra! bad
    rw [max_eq_right bad] at fine
    have bound : L.length + 2*a.length ≤ min u.stop (L.length+q*a.length) :=
      le_min (by omega) (by omega)
    omega
  rw [max_eq_left start.le] at fine
  have stop : u.stop < L.length+q*a.length := by
    by_contra! bad
    rw [min_eq_right bad] at fine
    omega
  rw [min_eq_left stop.le] at fine
  refine ⟨u,hit,?_⟩
  rw [per,Nat.sub_mul]
  unfold Mark.width at len ⊢
  omega

/-- Uniform copies follow without a cutoff on readings, global
canonicality, or a condition on the order of the period class. -/
theorem band (h : Frame T i K a) (eq : E.set = Rt T (i+1))
    (hq : 3 ≤ q) (hk : 52 ≤ K) (pa : Primitive a) :
    Band E (L ++ (List.replicate q a).flatten ++ U) L.length a.length K q := by
  obtain ⟨u,hit,lo,hi,len,small,_⟩ := h.inner (L:=L) (U:=U) eq hq hk pa
  obtain ⟨r,block⟩ := (frac_iff pa L _ U).mp
    (show FracPower a (List.replicate q a).flatten from ⟨q,List.infix_refl _⟩)
  rw [length_flatten_replicate] at block
  have big := Nat.mul_le_mul_right u.line.p hk
  exact band_of_inner (V:=lineOf a pa r) block hit lo hi len
    (by change u.line.p ≤ a.length;omega)

end Frame
section Live
variable {Z : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}

/-- Without a frame, the resolution test alone bounds the reading
by eleven periods of the live word, even if the root itself is huge. -/
theorem selected_read_eleven (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel Z i)
    (live : FreeGroup.mk a ^ n ∉ relN (setData Z D).Rel (i+1)) (pa : Primitive a)
    (root : Selection.Root Z i b) (fa : FracPower a V) (fb : FracPower b V) :
    V.length < 11*a.length := by
  have fine := selected_read hn sel live root fa fb
  by_contra! long
  obtain ⟨r,sub⟩ := S44.rot_pow_prefix pa.length_pos fa (by omega : 10*a.length ≤ V.length)
  obtain ⟨t,pre⟩ := S41.fracPower_cycle (Sec72.fracPower_infix fb sub.isInfix)
    (by rw [length_flatten_replicate,List.length_rotate];omega)
  obtain ⟨j,_,hj,old⟩ := root.resolved _ (L515.primitive_rotate pa r) ⟨t,pre.isInfix⟩
  obtain ⟨l,back⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate r) from ⟨r,rfl⟩)
  have rel := Z.ih3_shift j (rk_mono hj le_rfl) _ old l
  rw [L515.pow_rotate (by simpa using pa.length_pos : 0 < (a.rotate r).length),back] at rel
  apply live
  rw [← Tower.mk_flatten_replicate]
  apply Subgroup.subset_normalClosure
  refine Set.mem_image_of_mem _ ⟨j,by omega,?_⟩
  rwa [setData_rel_of_le Z D hj]

/-- Clipping a reading against the repeated word, with no frame. -/
theorem selected_clip (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel Z i)
    (live : FreeGroup.mk a ^ n ∉ relN (setData Z D).Rel (i+1)) (pa : Primitive a)
    (cur : (nextRoots Z hn).family.current x)
    (read : Reads (L ++ (List.replicate q a).flatten ++ U) x s e) :
    let d := min e (L.length+q*a.length) - max s L.length
    d < a.length+x.p ∧ d < 11*a.length := by
  obtain ⟨b,root,r,rfl⟩ := cur
  change Selection.Root Z i b at root
  let W := L ++ (List.replicate q a).flatten ++ U
  let l := max s L.length
  let t := min e (L.length+q*a.length)
  let d := t-l
  change d < a.length+b.length ∧ d < 11*a.length
  have pos := pa.length_pos
  by_cases ord : l ≤ t
  · let M := (W.drop l).take d
    let P := W.take l
    let Q := (W.drop l).drop d
    have lt : t ≤ W.length := le_trans (min_le_left ..) read.bound
    have m : M.length = d := by
      unfold M
      rw [List.length_take,List.length_drop,min_eq_left (by unfold d;omega)]
    have p : P.length = l := by unfold P;rw [List.length_take,min_eq_left (by omega)]
    have text : P++M++Q = W := by
      unfold P M Q
      rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
    have fb : FracPower b M := by
      refine (frac_iff root.prim P M Q).mpr ⟨r,?_⟩
      rw [text,p,m,show l+d=t from Nat.add_sub_of_le ord]
      exact read.restrict (le_max_left ..) ord (min_le_left ..)
    have fa : FracPower a M := by
      obtain ⟨z,block⟩ := (frac_iff pa L _ U).mp
        (show FracPower a (List.replicate q a).flatten from ⟨q,List.infix_refl _⟩)
      rw [length_flatten_replicate] at block
      refine (frac_iff pa P M Q).mpr ⟨z,?_⟩
      rw [text,p,m,show l+d=t from Nat.add_sub_of_le ord]
      exact block.restrict (le_max_right ..) ord (min_le_right ..)
    rw [← m]
    exact ⟨selected_read hn sel live root fa fb,selected_read_eleven hn sel live pa root fa fb⟩
  · unfold d
    omega

/-- Either two periods of space with a known period bound, or eleven
periods of space without one, suffice to keep the whole mark inside. -/
theorem selected_bound (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel Z i)
    (live : FreeGroup.mk a ^ n ∉ relN (setData Z D).Rel (i+1)) (pa : Primitive a)
    (hit : u ∈ Marks.all (nextRoots Z hn).family (L ++ (List.replicate q a).flatten ++ U))
    (left : L.length ≤ u.start)
    (room : (u.line.p ≤ a.length ∧ u.start+2*a.length ≤ L.length+q*a.length) ∨
      u.start+11*a.length ≤ L.length+q*a.length) :
    u.stop < L.length+q*a.length ∧ u.width < a.length+u.line.p ∧
      u.width < 2*a.length ∧ 45*u.line.p < a.length := by
  have ok := mem_iff.mp hit
  obtain ⟨fine,bound⟩ := selected_clip hn sel live pa ok.current ok.run.toReads
  have long := ok.long
  have := rich_block pa ok (by omega) (by omega) (by omega)
  unfold Mark.width
  omega

end Live
end Burnside253.Pair
end

-- Burnside253/PairRoute
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # Integrate the single-output test with the local construction -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind Inside
variable {m n i w K d : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}

/-- Only one sample at a time. The first alternative requires one
new word with three recorded vertices. The second takes no vertices. -/
def Test (T : Tower m n 10 0 R) (i w K : ℕ) : Prop :=
  ∀ a, Sample T i w K a →
    (∃ X ∈ T.Can (i+1), Marked T i a X) ∨ Sparse T i a

/-- The output of an independent sample argument can be supplied directly. -/
def Samples (T : Tower m n 10 0 R) (i w K : ℕ) : Prop :=
  ∀ a, Sample T i w K a → Witness T (i+1) a

theorem Test.samples (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (old : IH13At T i)
    (test : Test T i w K) : Samples T i w K := by
  intro a s
  rcases test a s with ⟨A,hA,h⟩|h
  · exact h.witness h7 h11 hi hA
  · exact h.witness h7 h11 h12 old hi s.live

theorem Samples.occurs_at (hn : 188 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hk : 52 ≤ K)
    (fix : ∀ X, X ∈ T.Can i → Bounded T (i+1) K X → X ∈ T.Can (i+1))
    (test : Samples T i w K) : Occurs T i w := by
  intro a L U hp hne f
  have h3 := T.ih3At (by omega : 1 ≤ i+1) hi
  have sub (N : ℕ) (hN : 10 ≤ N) :
      ∃ X ∈ T.Can i, (List.replicate N a).flatten <:+: X ∧ Bounded T (i+1) w X :=
    ⟨_,T.can_mem i (rk_pred hi) _,⟨L,U,(f N hN).1.symm⟩,by rw [(f N hN).1];exact (f N hN).2⟩
  by_cases small : ∀ N, Bounded T (i+1) K (List.replicate N a).flatten
  · obtain ⟨X,hX,occ,_⟩ := sub 10 le_rfl
    obtain ⟨j,P,Q,h⟩ := seam T (by omega) h7 h11 h12 hi h5 h9 hk
      hp hne ⟨X,hX,occ⟩ small
    obtain ⟨e,b⟩ := h 10 le_rfl
    refine ⟨a.rotate j,_,conj_rot a j,?_,P,Q,rfl⟩
    exact fix _ (by rw [← e];exact T.can_mem _ (rk_pred hi) _) b
  obtain ⟨j,hj⟩ := frame_of_large h3 hne (by omega) small
  have live : FreeGroup.mk (a.rotate j) ^ n ∉ relN T.Rel (i+1) :=
    fun e => hne (conj_pow_mem (conj_rot a j) e)
  obtain ⟨X,hX,occ,size⟩ := sub 11 (by decide)
  have ten := (rotation_infix a j 10).trans occ
  have bd := bounded_infix size ((S41.pow_prefix_pow (a.rotate j)
    (by decide : 3 ≤ 10)).isInfix.trans ten)
  have ans := test _ ⟨L515.primitive_rotate hp j,live,⟨X,hX,ten⟩,bd,hj⟩
  obtain ⟨Y,Z,c,can,pow⟩ := ans
  exact ⟨Y,Z,conj_trans (conj_rot _ _) c,can,pow⟩

theorem Test.occurs_at (hn : 208 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (old : IH13At T i) (hk : 52 ≤ K)
    (fix : ∀ X, X ∈ T.Can i → Bounded T (i+1) K X → X ∈ T.Can (i+1))
    (test : Test T i w K) : Occurs T i w :=
  Samples.occurs_at (by omega) h7 h11 h12 hi h5 h9 hk fix (test.samples h7 h11 h12 hi old)

theorem Test.occurs (hn : 208 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (old : IH13At T i) (test : Test T i w ((n-104)/2)) : Occurs T i w := by
  refine test.occurs_at hn h7 h11 h12 hi h5 h9 old (by omega) ?_
  intro X can b
  apply T.ih4 i hi X can
  intro c u hc hu occ
  have := b c u hc hu occ
  have l := Nat.mul_le_mul_right c.length (show 2*((n-104)/2)+104 ≤ n by omega)
  rw [Nat.add_mul,Nat.mul_assoc] at l
  omega

variable {V : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m} {f : Wd m → D.Can}

theorem through (hn : 208 ≤ n) (p : Step.Parameters n w d) (H : Step.Through12 V D)
    (h : Test (setData V D).toTower i w ((n-104)/2)) : Inside.Input V D w := by
  let U := Step.partialTower (by omega) V D H
  have h5 : RootOverlap U.toTower i :=
    RootOverlap.ofSelection U.toTower (by omega) (Step.new_rel V D H)
  have test : Test U.toTower i w ((n-104)/2) := by
    intro a s
    exact h a ⟨s.prim,s.live,s.old,s.size,s.mark⟩
  have occ := Test.occurs (T := U.toTower) hn U.h7 U.h11 U.h12 le_rfl h5
    ((setData V D).ih9 i le_rfl) ((setData V D).ih13 i le_rfl) test
  -- The compatibility lemma for Rows uses a valid descent parameter.
  exact ⟨H,(iff_period p V D H).mpr ((occurrence_iff_period p V D H).mp occ)⟩

end Burnside253.Pair


namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.Ind
variable {m n i w d : ℕ} {V : TowerFull m n 10 0 (i : ℕ∞)}
    {D : RankData m} {f : Wd m → D.Can}

theorem of_setup (hn : 208 ≤ n) (p : Step.Parameters n w d) (hs : Selection.UpTo V i)
    (h : Paths.Setup V D f) (test : Test (setData V D).toTower i w ((n-104)/2)) :
    Inside.Input V (Paths.install h.toData (le_trans (by decide) p.lower)) w := by
  apply through hn p (h.through hn hs)
  intro a s
  exact test a ⟨s.prim,s.live,s.old,s.size,s.mark⟩

def Local (n w : ℕ) : Prop :=
  ∀ (j : ℕ) (V : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)), Selection.UpTo V (j+1) →
    ∃ (D : RankData 2) (f : Wd 2 → D.Can), Paths.Setup V D f ∧
      Test (setData V D).toTower (j+1) w ((n-104)/2)

theorem from_local (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : Local n ((n+83)/2)) : Infinite (Burnside 2 n) := by
  apply Inside.odd_family (by omega) ho
  intro j V hs
  obtain ⟨D,f,H,test⟩ := h j V hs
  have p : Step.Parameters n ((n+83)/2) ((n-83)/2) := by constructor <;> omega
  exact ⟨_,of_setup hn p hs H test⟩

theorem at253 (h : Local 253 168) : Infinite (Burnside 2 253) :=
  from_local (by decide) (by decide) h

theorem at235 (h : Local 235 159) : Infinite (Burnside 2 235) :=
  from_local (by decide) (by decide) h

theorem at233 (h : Local 233 158) : Infinite (Burnside 2 233) :=
  from_local (by decide) (by decide) h

theorem at231 (h : Local 231 157) : Infinite (Burnside 2 231) :=
  from_local (by decide) (by decide) h

end Burnside253.Pair
end

-- Burnside253/PairWindow
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! # Geometric single-output test at the actual table threshold -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open LocalGeometry Paths
variable {m n i w : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)}
    {D : RankData m} {f : Wd m → D.Can}

/-- The exponent may be chosen separately for each input period. Only
one value of f is tested. An unchanged output is automatic. -/
def Window (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m)
    (f : Wd m → D.Can) (w : ℕ) (hn : 1 ≤ n) : Prop :=
  let V := (setData T D).toTower
  let K := (n-44)/2
  ∀ a, Sample V i w K a → ∃ N, 13 ≤ N ∧ ∀ L U,
    let A := L ++ (List.replicate N a).flatten ++ U
    T.can i (List.replicate (N+20) a).flatten = A →
    Strip T D 83 A → Bounded V (i+1) w A →
    Band (nextRoots T hn) A L.length a.length K N →
    (f A).val ≠ A → Marked V i a (f A).val

theorem Window.complete (hn : 208 ≤ n) (hw : 32 ≤ w) (hi : 2*w ≤ n+83)
    (hs : Selection.UpTo T i) (h : Setup T D f) (tables : Tables T D f)
    (test : Window T D f w (by omega)) : WordStep T D f w := by
  let E := install h.toData (le_trans (by decide) hn)
  have through : Step.Through12 T E := h.through hn hs
  let V := Step.partialTower (le_trans (by decide) hn) T E through
  have h5 : RootOverlap V.toTower i :=
    RootOverlap.ofSelection V.toTower (by omega) (Step.new_rel T E through)
  let K := (n-44)/2
  have fix : ∀ X, X ∈ V.Can i → Bounded V.toTower (i+1) K X → X ∈ V.Can (i+1) := by
    intro X hx hb
    rw [show V.Can (i+1) = D.Can from setData_Can_succ T E]
    rw [show V.Can i = T.Can i from setData_Can_of_le T E le_rfl] at hx
    have fit : Fits (roots D n) (n-44) X := by
      intro a ha u hu fu
      rw [← rt_eq T D] at ha
      have b := hb a u ha fu hu
      have t := Nat.mul_le_mul_right a.length (show 2*K ≤ n-44 by unfold K;omega)
      rw [Nat.mul_assoc] at t
      omega
    have eq := (tables X ⟨hx,fit.mono (by omega)⟩).small (by omega) fit
    exact eq ▸ (f X).property
  have high : 52 ≤ K := by unfold K;omega
  have ok : Test V.toTower i w K := by
    intro a s
    obtain ⟨N,hN,q⟩ := test a ⟨s.prim,s.live,s.old,s.size,s.mark⟩
    obtain ⟨L,U,powers⟩ := s.family (by omega) V.h7 V.h11 V.h12 le_rfl h5
      ((setData T E).ih9 i le_rfl) hw (by omega)
    obtain ⟨eq,bd⟩ := powers N (by omega)
    let A := L ++ (List.replicate N a).flatten ++ U
    have eq' : T.can i (List.replicate (N+20) a).flatten = A :=
      (congrFun (setData_can_of_le T E le_rfl) _).symm.trans eq
    have old : A ∈ T.Can i := by rw [← eq'];exact T.toTower.can_mem i le_rfl _
    have strip : Strip T D 83 A := bounded_strip hi old bd
    have roots_eq : (nextRoots T (by omega)).set = Rt V.toTower (i+1) :=
      (nextRoots_eq T D (by omega) h.selected).trans (rt_eq T D).symm
    have band := frame_band roots_eq hN high (by unfold K;omega) s.prim s.mark bd
    refine .inl ⟨(f A).val,?_,?_⟩
    · rw [show V.Can (i+1) = D.Can from setData_Can_succ T E]
      exact (f A).property
    by_cases same : (f A).val = A
    · rw [same]
      exact unchanged s.mark (by omega) (by omega) L U
    exact q L U eq' strip bd band same
  have all := Test.occurs_at hn V.h7 V.h11 V.h12 le_rfl h5
    ((setData T E).ih9 i le_rfl) ((setData T E).ih13 i le_rfl) (by omega) fix ok
  have eo : V.can i = (setData T D).can i :=
    (setData_can_of_le T E le_rfl).trans (setData_can_of_le T D le_rfl).symm
  unfold Inside.Occurs at all
  rw [eo] at all
  exact ⟨h,all⟩

def Checks (n w : ℕ) (hn : 1 ≤ n) : Prop :=
  ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)), Selection.UpTo T (j+1) →
    ∃ (D : RankData 2) (f : Wd 2 → D.Can), Laws T D f ∧ Tables T D f ∧ Repairs T D ∧
      Window T D f w hn

theorem from_checks (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : Checks n ((n+83)/2) (by omega)) : Infinite (Burnside 2 n) := by
  apply from_words hn ho
  intro j T hs
  obtain ⟨D,f,laws,tables,repairs,check⟩ := h j T hs
  exact ⟨D,f,check.complete hn (by omega) (by omega) hs
    ⟨tables.data (by omega) laws,repairs⟩ tables⟩

theorem window235 (h : Checks 235 159 (by decide)) : Infinite (Burnside 2 235) :=
  from_checks (by decide) (by decide) h

theorem window233 (h : Checks 233 158 (by decide)) : Infinite (Burnside 2 233) :=
  from_checks (by decide) (by decide) h

theorem window231 (h : Checks 231 157 (by decide)) : Infinite (Burnside 2 231) :=
  from_checks (by decide) (by decide) h

end Burnside253.Pair
end

-- Burnside253/PairSingle
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # One endpoint in the old quotient

The loop and the two contexts may be supplied by unrelated old words.
No retained vertex on the new output needs to be located. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n i : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
variable {a B X Y Q : Wd m} {C : Set (Wd m)}

theorem Loop.initial (h : Loop C B Y) : B <+: Y++B := by
  obtain ⟨H,A,W,_,e⟩ := h
  simp only [List.append_assoc] at e
  have eq := List.append_cancel_left e
  have pre : B <+: Y++B++W := ⟨A,by rw [eq,List.append_assoc]⟩
  exact List.prefix_of_prefix_length_le pre (List.prefix_append _ _) (by simp)

theorem Loop.initial_pow (h : Loop C B Y) (j : ℕ) (Q : Wd m) :
    B <+: (List.replicate j Y).flatten ++ B ++ Q := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨Z,eq⟩ := ih
    apply h.initial.trans
    refine ⟨Z,?_⟩
    rw [List.replicate_succ,List.flatten_cons,List.append_assoc Y B,eq]
    simp only [List.append_assoc]

/-- Three independent old contexts, one trace of a single turn, and
one old class equality for the new output. No claimed position in X. -/
def Single (T : Tower m n 10 0 R) (i : ℕ) (a X : Wd m) : Prop :=
  ∃ b r L U P Q Y V D, b ∈ Rt T (i+1) ∧ Trace (T.Rel (i+1)) (a.rotate r) V ∧
    Loop (T.Can i) (List.replicate 10 b).flatten Y ∧
    L ++ (List.replicate 10 b).flatten ++ U ∈ T.Can i ∧
    P ++ (List.replicate 10 b).flatten ++ Q ∈ T.Can i ∧
    T.cls i Y = (T.cls i D)⁻¹ * T.cls i V * T.cls i D ∧
    T.cls i X = T.cls i L * T.cls i Y ^ 10 * T.cls i (List.replicate 10 b).flatten *
      T.cls i Q

theorem Single.marked (h11 : T.H11) (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1)) (can : X ∈ T.Can i) (h : Single T i a X) :
    Marked T i a X := by
  obtain ⟨b,r,L,U,P,Q,Y,V,D,hb,path,loop,left,right,eq,e⟩ := h
  let B := (List.replicate 10 b).flatten
  have gate := gate_root h11 hi h3 hb
  have id : X = L ++ (List.replicate 10 Y).flatten ++ B ++ Q := by
    have val : T.cls i X = T.cls i (L ++ (List.replicate 10 Y).flatten ++ B ++ Q) := by
      rw [e,T.cls_append,T.cls_append,T.cls_append,T.cls_pow i 10 Y]
    have both := (T.cls_eq_iff hi).mp val
    rw [T.ih6 i hi _ can,T.ih6 i hi _ (gate.iterate loop left right 10)] at both
    exact both
  have vertex (j : ℕ) (hj : j ≤ 10) :
      Vertex T i X b (L++FreeGroup.invRev D) V D j := by
    refine ⟨L ++ (List.replicate j Y).flatten,?_,?_⟩
    · obtain ⟨Z,hz⟩ := loop.initial_pow (10-j) Q
      refine ⟨Z,?_⟩
      rw [id,List.append_assoc (L++_) _ Z,hz]
      have t : (List.replicate 10 Y).flatten =
          (List.replicate j Y).flatten ++ (List.replicate (10-j) Y).flatten := by
        rw [← flatten_replicate_add,Nat.add_sub_of_le hj]
      rw [t]
      simp only [B,List.append_assoc]
    · have cp : ((T.cls i D)⁻¹ * T.cls i V * (T.cls i D)⁻¹⁻¹)^j =
          (T.cls i D)⁻¹ * T.cls i V^j * (T.cls i D)⁻¹⁻¹ := conj_pow
      rw [inv_inv] at cp
      rw [T.cls_append,T.cls_pow,T.cls_append,T.cls_invRev,eq,cp]
      simp only [mul_assoc]
  exact ⟨r,b,_,V,D,hb,path,vertex 0 (by decide),vertex 1 (by decide),vertex 10 le_rfl⟩

theorem Single.witness (h7 : T.H7) (h11 : T.H11)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (can : X ∈ T.Can (i+1)) (h : Single T i a X) :
    Witness T (i+1) a :=
  (h.marked h11 (rk_pred hi) (T.ih3At (by omega) hi)
    (T.can_mono_mem (Nat.le_succ i) hi can)).witness h7 h11 hi can

end Burnside253.Pair
end

-- Burnside253/PairUnique
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # Identifying old contexts and joins by their classes
The prefix, suffix and middle clauses of sb:unique. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
variable {m n i d : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
variable {A B b L U P Q M W Y Z : Wd m} {C : Set (Wd m)}

theorem Gate.extend (h : Gate C B) (Y Z : Wd m) : Gate C (Y++B++Z) := by
  intro L U P Q hl hp
  have left : L++Y++B++(Z++U) ∈ C := by simpa only [List.append_assoc] using hl
  have right : P++Y++B++(Z++Q) ∈ C := by simpa only [List.append_assoc] using hp
  simpa only [List.append_assoc] using h _ _ _ _ left right

theorem gate_power (h11 : T.H11) (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1)) (hb : b ∈ Rt T (i+1)) (hd : 10 ≤ d) :
    Gate (T.Can i) (List.replicate d b).flatten := by
  obtain ⟨Z,eq⟩ := S41.pow_prefix_pow b hd
  rw [← eq]
  simpa only [List.nil_append] using (gate_root h11 hi h3 hb).extend [] Z

private theorem same (hi : (i : ℕ∞) ≤ R) (x : M ∈ T.Can i) (y : W ∈ T.Can i)
    (e : T.cls i M = T.cls i W) : M = W := by
  have h := (T.cls_eq_iff hi).mp e
  rwa [T.ih6 i hi M x,T.ih6 i hi W y] at h

theorem Gate.left_eq (g : Gate (T.Can i) B) (hi : (i : ℕ∞) ≤ R)
    (x : L++B++U ∈ T.Can i) (y : P++B++Q ∈ T.Can i)
    (e : T.cls i L = T.cls i P) : L = P := by
  have eq := same hi (g _ _ _ _ x y) y (by simp only [T.cls_append,e])
  exact List.append_cancel_right (List.append_cancel_right eq)

theorem Gate.right_eq (g : Gate (T.Can i) B) (hi : (i : ℕ∞) ≤ R)
    (x : L++B++U ∈ T.Can i) (y : P++B++Q ∈ T.Can i)
    (e : T.cls i U = T.cls i Q) : U = Q := by
  exact List.append_cancel_left (same hi x (g _ _ _ _ x y) (by simp only [T.cls_append,e]))

theorem Gate.middle_eq (f : Gate (T.Can i) A) (g : Gate (T.Can i) B)
    (hi : (i : ℕ∞) ≤ R)
    (x : L++A++M++B++U ∈ T.Can i) (y : P++A++W++B++Q ∈ T.Can i)
    (e : T.cls i M = T.cls i W) : M = W := by
  have x' : L++A++(M++B++U) ∈ T.Can i := by simpa only [List.append_assoc] using x
  have y' : P++A++(W++B++Q) ∈ T.Can i := by simpa only [List.append_assoc] using y
  have xy : L++A++W++B++Q ∈ T.Can i := by
    simpa only [List.append_assoc] using f _ _ _ _ x' y'
  exact List.append_cancel_left (g.left_eq hi x xy (by simp only [T.cls_append,e]))

/-- A compatibility lemma for the Window hypothesis. It uses only
the old output membership and the selected list of roots. -/
theorem Single.forChoice {V : TowerFull m n 10 0 (i : ℕ∞)}
    {D : RankData m} {f : Wd m → D.Can} {a : Wd m}
    (hn : 1 ≤ n) (h : Paths.Data V D f)
    (one : Single (setData V D).toTower i a (f M).val) :
    Marked (setData V D).toTower i a (f M).val := by
  apply one.marked (setData V D).ih11 le_rfl (LocalGeometry.selected_ih3 V D hn h.selected)
  rw [show (setData V D).toTower.Can i = V.Can i from setData_Can_of_le V D le_rfl]
  exact (h.output _).1

theorem window253 (h : Checks 253 168 (by decide)) : Infinite (Burnside 2 253) :=
  from_checks (by decide) (by decide) h

theorem window251 (h : Checks 251 167 (by decide)) : Infinite (Burnside 2 251) :=
  from_checks (by decide) (by decide) h

theorem window249 (h : Checks 249 166 (by decide)) : Infinite (Burnside 2 249) :=
  from_checks (by decide) (by decide) h

end Burnside253.Pair
end

-- Burnside253/TrackOutside
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A second turn multiplies the class on the left or on the right,
even if one of the readings is too short for the two-place input lemma. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
variable {s : Finset ℕ} {X Y : Config m}

theorem Front.take11 {U V : Wd m} {I J : Span} {q d : ℕ}
    (h : Front q d U V I J) (_room : 4*q+d ≤ I.width) :
    U.take (I.start+10*q) = V.take (J.start+10*q) := h.full

theorem Valid.leftRoom (h : Valid T hn N p s A) (hi : On N i)
    (no : j ∉ s) (_lt : i < j) : 4*p i + cost i j (p i) ≤ (A.s i).width := by
  unfold cost
  split
  · next eq => have := h.beside hi no (.inl eq); omega
  · have := (h.bar i hi).1;omega

theorem Valid.rightRoom (h : Valid T hn N p s A) (hj : On N j)
    (no : i ∉ s) (_lt : i < j) : 4*p j + cost i j (p j) ≤ (A.s j).width := by
  unfold cost
  split
  · next eq => have := h.beside hj no (.inr eq); omega
  · have := (h.bar j hj).1;omega

theorem multiplier {U V W Z : Wd m} {I I' J J' : Span} {q : ℕ}
    (l : Square.Side T D q U V I I') (l' : Square.Side T D q W Z J J')
    (st : I.start = J.start) (pre : U.take (I.start+10*q) = W.take (J.start+10*q)) :
    T.toTower.cls k Z = T.toTower.cls k V * (T.toTower.cls k U)⁻¹ * T.toTower.cls k W := by
  obtain ⟨L,a,R,b,S,_,_,_,h,g,pa,rfl,rfl,l,_,_,_⟩ := l
  obtain ⟨L',a',R',b',S',_,_,_,h',g',pa',rfl,rfl,l',_,_,_⟩ := l'
  have ub := h.large
  have ub' := h'.large
  rw [l,l',List.append_assoc,List.append_assoc,List.take_length_add_append,
    List.take_length_add_append,List.take_append_of_le_length (by omega),
    List.take_append_of_le_length (by omega)] at pre
  obtain ⟨rfl,same⟩ := List.append_inj pre (by omega)
  have per := Square.same_period_prefix h.pos h.eq h'.eq pa.symm pa'.symm (by omega) same
  have eq := h.eq.trans ((congrArg (fun z => (List.replicate n z).flatten) per).trans h'.eq.symm)
  rw [← g.result,← g'.result,Diamond.leftClass T L a R S,Diamond.leftClass T L a' R' S',eq]
  group

theorem Step.outside (ha : Valid T hn N p s A)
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
  have fp := f.take11 (ha.leftRoom hi nj lt)
  have bp := b.take11 (ha.rightRoom hj ni lt)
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

theorem Ordered.by_start (hx : Ordered F N p X) (hy : Ordered F N p Y) (eq : X.w = Y.w)
    (hr : On N r) (st : (X.s r).start = (Y.s r).start) : X.s r = Y.s r := by
  have h := hx.bar r hr
  rw [eq] at h
  exact (h.inject (hy.bar r hr) st).1

theorem Ordered.by_end (hx : Ordered F N p X) (hy : Ordered F N p Y) (eq : X.w = Y.w)
    (hr : On N r) (st : X.w.length-(X.s r).stop = Y.w.length-(Y.s r).stop) : X.s r = Y.s r := by
  have h := hx.bar r hr
  rw [eq] at h st
  exact h.ends (hy.bar r hr) st

theorem Ordered.ext (hx : Ordered F N p X) (hy : Ordered F N p Y) (eq : X.w = Y.w)
    (on : ∀ r, On N r → X.s r = Y.s r) : X = Y := by
  have es : X.s = Y.s := by
    funext t
    by_cases ht : On N t
    · exact on t ht
    · rw [hx.off t ht,hy.off t ht]
  cases X;cases Y;simp_all

theorem Step.unique (l : Step T D hn N p i A B) (g : Step T D hn N p i A C)
    (sel : D.Rel = Selection.nextRel T k)
    (hb : Ordered (nextRoots T hn) N p B) (hc : Ordered (nextRoots T hn) N p C) :
    B = C := by
  have f := multiplier l.side g.side rfl rfl
  rw [mul_assoc,inv_mul_cancel,mul_one] at f
  have w := (T.toTower.cls_eq_iff le_rfl).mp f.symm
  rw [T.ih6 k le_rfl _ l.side.can,T.ih6 k le_rfl _ g.side.can] at w
  apply hb.ext hc w
  intro t ht
  rcases lt_trichotomy t i with lt|rfl|gt
  · exact hb.by_start hc w ht ((l.left t ht lt).same.symm.trans (g.left t ht lt).same)
  · exact hb.by_start hc w ht (l.side.fixed_start10 g.side sel rfl rfl)
  · exact hb.by_end hc w ht ((Front.same (l.right t ht gt)).symm.trans (Front.same (g.right t ht gt)))

theorem Step.join (ha : Valid T hn N p s A)
    (hx : Ordered (nextRoots T hn) N p X) (hy : Ordered (nextRoots T hn) N p Y)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (hj : On N j)
    (ni : i ∉ s) (nj : j ∉ s) (lt : i < j)
    (middle : ∀ t, On N t → i < t → t < j →
      T.toTower.cls k X.w = T.toTower.cls k B.w * (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k C.w →
      T.toTower.cls k Y.w = T.toTower.cls k X.w → X.s t = Y.s t) : X = Y := by
  obtain ⟨eq,mul,fl,fr⟩ := Step.outside ha l r r' l' sel hi hj ni nj lt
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

end Burnside253.Paths.Track
end

-- Burnside253/TrackReach
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Reachability by a set of distinct one-time turns. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
variable {s t : Finset ℕ} {O X Y : Config m}

structure Rules (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) : Prop where
  selected : D.Rel = Selection.nextRel T k
  advance : ∀ {s A i}, Valid T hn N p s A → On N i → i ∉ s →
    ∃ B, Valid T hn N p (insert i s) B ∧ Step T D hn N p i A B
  commute : ∀ {s A B C X Y i j}, Valid T hn N p s A →
    Valid T hn N p (insert i s) B → Valid T hn N p (insert j s) C →
    Valid T hn N p (insert j (insert i s)) X → Valid T hn N p (insert i (insert j s)) Y →
    Step T D hn N p i A B → Step T D hn N p j A C →
    Step T D hn N p j B X → Step T D hn N p i C Y →
    On N i → On N j → i ∉ s → j ∉ s → i ≠ j → X = Y
  cross : ∀ {s A B C X i j t}, Valid T hn N p s A →
    Valid T hn N p (insert i s) B → Valid T hn N p (insert j s) C →
    Valid T hn N p (insert j (insert i s)) X →
    Step T D hn N p i A B → Step T D hn N p j A C →
    Step T D hn N p j B X → Step T D hn N p i C X →
    On N i → On N j → i ∉ s → j ∉ s → On N t → i < t → t < j →
    (X.s t).width + (A.s t).width = (B.s t).width + (C.s t).width

inductive Reach (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) (O : Config m) : Finset ℕ → Config m → Prop
  | base (h : Valid T hn N p ∅ O) : Reach T D hn N p O ∅ O
  | turn {s : Finset ℕ} {A B : Config m} {i : ℕ} (past : Reach T D hn N p O s A) (hi : On N i) (fresh : i ∉ s)
      (valid : Valid T hn N p (insert i s) B) (move : Step T D hn N p i A B) :
      Reach T D hn N p O (insert i s) B

theorem Reach.valid (h : Reach T D hn N p O s A) : Valid T hn N p s A := by
  cases h with
  | base g => exact g
  | turn _ _ _ g _ => exact g

theorem Reach.on (h : Reach T D hn N p O s A) : ∀ i ∈ s, On N i := by
  induction h with
  | base g => simp
  | turn _ hi _ _ _ ih =>
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|x
    · exact hi
    · exact ih _ x

/-- Any one of the performed turns can be moved to the end. -/
theorem Reach.pop (h : Reach T D hn N p O s A) (rules : Rules T D hn N p)
    (mem : i ∈ s) :
    ∃ B, Reach T D hn N p O (s.erase i) B ∧ Step T D hn N p i B A := by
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

theorem Reach.unique (h : Reach T D hn N p O s A) (rules : Rules T D hn N p)
    (g : Reach T D hn N p O s B) : A = B := by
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

theorem Rules.reach (h : Rules T D hn N p) (base : Valid T hn N p ∅ O)
    (ok : ∀ i ∈ s, On N i) : ∃ A, Reach T D hn N p O s A := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.base base⟩
  | @insert a s fresh ih =>
    have ha := ok _ (Finset.mem_insert_self _ _)
    obtain ⟨A,past⟩ := ih (fun i hi => ok i (Finset.mem_insert_of_mem hi))
    obtain ⟨B,vb,e⟩ := h.advance past.valid ha fresh
    exact ⟨_,.turn past ha fresh vb e⟩

end Burnside253.Paths.Track
end

-- Burnside253/TrackCube
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Realizations for every Boolean state. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
open Descending (State)
variable {O : Config m} {x y : State}

def active (N : ℕ) (x : State) := (Finset.range (N+1)).filter (fun i => 0 < i ∧ x i)

@[simp] theorem mem_active : i ∈ active N x ↔ On N i ∧ x i = true := by
  simp only [active,Finset.mem_filter,Finset.mem_range,On]
  grind

theorem active_zero : active N zero = ∅ := by
  ext; simp [zero]

theorem active_plus (hi : On N i) (_hx : x i = false) :
    active N (Function.update x i true) = insert i (active N x) := by
  ext j
  by_cases e : j = i
  · subst j; simp [hi]
  · simp [e]

theorem active_minus (x : State) (N i : ℕ) :
    active N (Function.update x i false) = (active N x).erase i := by
  ext j
  by_cases e : j = i
  · subst j;simp
  · simp [e]

structure Cube (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) (O : Config m) where
  rules : Rules T D hn N p
  v : State → Config m
  reach : ∀ x, Reach T D hn N p O (active N x) (v x)

namespace Cube
variable (g : Cube T D hn N p O)

noncomputable def make (R : Rules T D hn N p) (h : Valid T hn N p ∅ O) :
    Cube T D hn N p O :=
  let ex := fun (x : State) => R.reach (s:=active N x) h (fun _ e => (mem_active.mp e).1)
  ⟨R,fun x => (ex x).choose,fun x => (ex x).choose_spec⟩

theorem valid (x : State) : Valid T hn N p (active N x) (g.v x) := (g.reach x).valid

theorem start : g.v zero = O := by
  have h := g.reach zero
  rw [active_zero] at h
  have init {s : Finset ℕ} {A} (h : Reach T D hn N p O s A) : Valid T hn N p ∅ O := by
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

def patch (i : ℕ) (l b r : Bool) : State :=
  fun j => if j = i then b else if j = i-1 then l else if j = i+1 then r else false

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

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/VertexAlgebra
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Periodicity of a block of edited readings. The correction M at a cut
is the class of the full output times the inverse class of the output
with edits to the left of the cut switched off. -/
namespace Burnside253.Paths.Track
section Algebra
variable {G : Type*} [Group G] {i j r : ℕ}

def jump (u b : G) (x : Bool) : G :=
  if x then u * b⁻¹ * u⁻¹ else 1

theorem jump_translate (u b : G) (x : Bool) (a : G) :
    jump (a*u) b x * a = a * jump u b x := by
  cases x <;> simp [jump]
  group

theorem constant_displacement (M : ℕ → G) (z : G) (r : ℕ)
    (lo : i ≤ j)
    (transport : ∀ l, i ≤ l → l < j →
      ((M (l+r))⁻¹ * M (l+r+1)) * z = z * ((M l)⁻¹ * M (l+1))) :
    M (j+r) * z * (M j)⁻¹ = M (i+r) * z * (M i)⁻¹ := by
  induction j, lo using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [← ih (fun l il lj => transport l il (by omega))]
    have tr := transport j h (by omega)
    rw [show j+1+r = j+r+1 by omega]
    calc
      _ = M (j+r) * (((M (j+r))⁻¹ * M (j+r+1)) * z) * (M (j+1))⁻¹ := by group
      _ = _ := by rw [tr]; group

theorem ten_displacements (M P : ℕ → G) (z : G) (i r : ℕ)
    (transport : ∀ l, i ≤ l → l < i+9*r →
      ((M (l+r))⁻¹ * M (l+r+1)) * z = z * ((M l)⁻¹ * M (l+1)))
    (pre : ∀ j, j ≤ 9 → P (i+j*r+r) = z * P (i+j*r))
    (j : ℕ) (hj : j ≤ 10) :
    M (i+j*r) * P (i+j*r) = (M (i+r) * z * (M i)⁻¹)^j * (M i * P i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have eq := constant_displacement (i:=i) (j:=i+j*r) M z r (by omega)
      (fun l il lj => transport l il (lt_of_lt_of_le lj
        (Nat.add_le_add_left (Nat.mul_le_mul_right r (by omega : j ≤ 9)) _)))
    rw [Nat.succ_mul,← Nat.add_assoc,pre j (by omega),pow_succ',mul_assoc,
      ← ih (by omega)]
    conv => rhs; lhs; rw [← eq]
    group
end Algebra
end Burnside253.Paths.Track
end

-- Burnside253/VertexSeed
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A single full period in the marked span before any of the earlier
positions is turned. Its old vertex is anchored at the *original*
prefix. In both orientations we leave room for a loss of 21 periods
on the left. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (State)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {x : State}

namespace Track
variable {A B O : Config m} {s : Finset ℕ}

def Config.pre (A : Config m) (i : ℕ) := A.w.take (A.s i).start

def Config.phase (A : Config m) (p : ℕ → ℕ) (i : ℕ) :=
  (A.w.drop (A.s i).start).take (p i)

def signedRoot (b : Wd m) (s : Bool) : Wd m := if s then invRev b else b

def offset (b : Wd m) (s : Bool) : Wd m :=
  (List.replicate (if s then 31 else 21) (signedRoot b s)).flatten

theorem Reach.past11 (h : Reach T D hn N p O s A) (hi : On N i)
    (past : ∀ j ∈ s, i < j) :
    (O.s i).start = (A.s i).start ∧
    O.w.take ((O.s i).start+10*p i) = A.w.take ((A.s i).start+10*p i) := by
  induction h with
  | base _ => exact ⟨rfl,rfl⟩
  | @turn s A B j prev hj fresh _ move ih =>
    have lt := past j (Finset.mem_insert_self j s)
    have keep := move.left i hi lt
    obtain ⟨st,pref⟩ := ih (fun j h => past _ (Finset.mem_insert_of_mem h))
    exact ⟨st.trans keep.same,pref.trans (keep.take11 (prev.valid.leftRoom hi fresh lt))⟩

theorem Cube.past11 (g : Cube T D hn N p O) (hi : On N i)
    (past : ∀ j ∈ active N x, i < j) :
    (O.s i).start = ((g.v x).s i).start ∧
    O.w.take ((O.s i).start+10*p i) = (g.v x).w.take (((g.v x).s i).start+10*p i) :=
  (g.reach x).past11 hi past

theorem Cube.past_phase (g : Cube T D hn N p O) (hi : On N i)
    (past : ∀ j ∈ active N x, i < j) :
    O.pre i = (g.v x).pre i ∧ O.phase p i = (g.v x).phase p i := by
  obtain ⟨st,pref⟩ := g.past11 hi past
  rw [← st] at pref
  unfold Config.pre Config.phase
  rw [← st]
  have shorter (r : ℕ) (hr : r ≤ (O.s i).start + 10*p i) :
      O.w.take r = (g.v x).w.take r := by
    have e := congrArg (List.take r) pref
    simp only [List.take_take,Nat.min_eq_left hr] at e
    exact e
  refine ⟨shorter _ (by omega),?_⟩
  rw [List.take_drop,List.take_drop,shorter _ (by omega)]

theorem Config.at_ready {L U R a S : Wd m}
    (ready : Ready T D L U R a S) (eq : A.w = L++U++R)
    (st : (A.s i).start = L.length) (per : p i = a.length) :
    A.pre i = L ∧ A.phase p i = a := by
  have first := S41.pow_prefix_pow a (show 1 ≤ n from ready.pos)
  rw [S41.pow_one] at first
  have big := ready.large
  have sub : a <+: U :=
    List.prefix_of_prefix_length_le first ⟨S,ready.eq⟩ (by omega)
  unfold Config.pre Config.phase
  rw [eq,st,per,List.append_assoc,List.take_left,List.drop_left,
    List.take_append_of_le_length (by omega)]
  exact ⟨rfl,(List.prefix_iff_eq_take.mp sub).symm⟩

theorem Step.phase (h : Step T D hn N p i A B) :
    Selection.Root T k (A.phase p i) ∧ (A.phase p i).length = p i := by
  obtain ⟨L,U,R,a,S,_,_,_,ready,_,per,eq,_,st,_⟩ := h.side
  rw [(Config.at_ready ready eq st per).2]
  exact ⟨ready.root,per.symm⟩

theorem Cube.phase_root (g : Cube T D hn N p O) (hi : On N i) :
    Selection.Root T k (O.phase p i) := by
  rw [← g.start]
  exact (g.next (x:=zero) hi rfl).phase.1

theorem Cube.phase_length (g : Cube T D hn N p O) (hi : On N i) :
    (O.phase p i).length = p i := by
  rw [← g.start]
  exact (g.next (x:=zero) hi rfl).phase.2

theorem Cube.signed_root (g : Cube T D hn N p O) (hi : On N i) (s : Bool) :
    Selection.Root T k (signedRoot (O.phase p i) s) := by
  cases s
  · exact g.phase_root hi
  · exact (g.phase_root hi).inverse le_rfl

end Track

variable {L U R a S X G Y : Wd m}

def eleven (a : Wd m) := (List.replicate 11 a).flatten



/-- Unturned orientation. Even when the right neighbour has already
turned, 22 periods remain and the cut at 21 has room for the block. -/
theorem Ready.seed21 (h : Ready T D L U R a S) (lower : 22*a.length ≤ U.length) :
    ∃ Q, Pair.Cut (L++U++R) (a) Q ∧
      L.length+21*a.length ≤ Q.length ∧ Q.length+a.length ≤ L.length+U.length ∧
      T.toTower.cls k Q = T.toTower.cls k L * T.toTower.cls k (Track.offset a false) := by
  let b := (List.replicate 21 a).flatten
  have lb : b.length = 21*a.length := length_flatten_replicate _ _
  have len := congrArg List.length h.eq
  rw [List.length_append,length_flatten_replicate] at len
  have large : 21+1 ≤ n := by
    by_contra! small
    have := Nat.mul_le_mul_right a.length (show n ≤ 21 by omega)
    have := h.root.prim.length_pos
    omega
  have both : b++a <+: (List.replicate n a).flatten := by
    rw [show b++a = (List.replicate (21+1) a).flatten by rw [flatten_replicate_add,S41.pow_one]]
    exact S41.pow_prefix_pow _ large
  have strip : b++a <+: U :=
    List.prefix_of_prefix_length_le both ⟨S,h.eq⟩ (by rw [List.length_append,lb];omega)
  obtain ⟨V,hV⟩ := strip
  refine ⟨L++b,⟨V++R,?_⟩,by rw [List.length_append,lb],
    by rw [List.length_append,lb];omega,T.toTower.cls_append _ _ _⟩
  rw [← hV]
  simp only [List.append_assoc]

/-- In the complementary orientation, 31 refers to the *uncut*
complement. Moving past the first cut loses fewer than ten periods.
The second cut still leaves one whole period. -/
theorem Ready.seed31 (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y)
    (upper : U.length+41*a.length+a.length ≤ n*a.length) :
    ∃ Q, Pair.Cut (X++G++Y) ((invRev a)) Q ∧
      X.length+21*a.length ≤ Q.length ∧ Q.length+a.length ≤ X.length+G.length ∧
      T.toTower.cls k Q = T.toTower.cls k L * T.toTower.cls k (Track.offset a true) := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',F,H,cut,hp,hq,rfl⟩ := g
  obtain ⟨hd,he,_,_,_,_⟩ := h.margins sel cut hp hq hm
  have size := congrArg List.length h.eq
  have invsize := congrArg List.length cut.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size invsize
  have len : 31*a.length+a.length ≤ d₂.length+V.length := by omega
  have long : 31+1 ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ h.root.prim.length_pos
    rw [Nat.add_mul];omega
  have base : (d₂++V) <+: (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,cut.hv]
    exact ⟨e₁++invRev U,by simp only [List.append_assoc]⟩
  let b := (List.replicate 31 (invRev a)).flatten
  let t := (invRev a)
  have lb : b.length = 31*a.length := by
    unfold b;rw [length_flatten_replicate,FreeGroup.invRev_length]
  have lt : t.length = a.length := FreeGroup.invRev_length
  have both : b++t <+: (List.replicate n (invRev a)).flatten := by
    rw [show b++t = (List.replicate (31+1) (invRev a)).flatten by rw [flatten_replicate_add,S41.pow_one]]
    exact S41.pow_prefix_pow _ long
  have pre : b++t <+: d₂++V :=
    List.prefix_of_prefix_length_le both base (by simp only [List.length_append,lb];omega)
  have init : d₂ <+: b := List.prefix_of_prefix_length_le
    (List.prefix_append _ V) ((List.prefix_append _ t).trans pre) (by omega)
  obtain ⟨C,hC⟩ := init
  obtain ⟨E,hE⟩ := pre
  have hv : C++t++E = V := by
    have aux : d₂++(C++t++E) = d₂++V := calc
      _ = (d₂++C)++t++E := by simp only [List.append_assoc]
      _ = _ := by rw [hC,hE]
    exact List.append_cancel_left aux
  have lengths := congrArg List.length hv
  have lens := congrArg List.length hp
  have shift := congrArg List.length hC
  simp only [List.length_append,lb,lt] at lengths lens shift
  refine ⟨L'++d₃++C,⟨E++H++Y,?_⟩,?_,?_,?_⟩
  · change _ = _ ++ t ++ _
    rw [← hv,← List.append_assoc X,← List.append_assoc X,← hp]
    simp only [List.append_assoc]
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · have eq : T.can k (L'++d₃++C) = T.can k (L++b) := by
      rw [cut.hL,← hC,← setData_can_of_le T D le_rfl]
      apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
      have tr := (setData T D).toTower.triAt_cls (i:=k) cut.triD
      simp only [(setData T D).toTower.cls_append,← tr,mul_assoc]
    exact ((T.toTower.cls_eq_iff le_rfl).mpr eq).trans (T.toTower.cls_append _ _ _)


namespace Track
variable {O A : Config m} {s : Finset ℕ}

theorem Valid.before_seed (h : Valid T hn N p s A) (hi : On N i)
    (past : ∀ j ∈ s, i < j) :
    22*p i ≤ (A.s i).width ∧ (A.s i).width+41*p i+p i ≤ n*p i := by
  have ni : i ∉ s := fun h => Nat.lt_irrefl _ (past _ h)
  have ne : i-1 ∉ s := by intro mem;have := past _ mem;omega
  have low := h.reserve.low i hi
  simp only [ite_eq_right (show i ∉ s from fun z => (lt_irrefl i) (past _ z))] at low
  simp only [debt,ite_eq_right ne,Nat.zero_add] at low
  constructor
  · split at low <;> omega
  have high := h.high i hi ni
  simp only [debt,ite_eq_right ne,Nat.zero_add] at high
  split at high <;> omega

/-- The vertex in either orientation is measured from the unedited
prefix of the original word. Only the turns strictly to the left are
excluded. All turns to the right may have been performed already. -/
theorem Cube.seed (g : Cube T D hn N p O) (hi : On N i)
    (past : ∀ j ∈ active N x, i ≤ j) :
    ∃ Q, Pair.Cut (g.v x).w (signedRoot (O.phase p i) (x i)) Q ∧
      ((g.v x).s i).start + 21*p i ≤ Q.length ∧ Q.length+p i ≤ ((g.v x).s i).stop ∧
      T.toTower.cls k Q = T.toTower.cls k (O.pre i) *
        T.toTower.cls k (offset (O.phase p i) (x i)) := by
  have before : ∀ j ∈ active N (Function.update x i false), i < j := by
    rw [active_minus]
    intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (past _ mem) (Ne.symm ne)
  obtain ⟨P,B⟩ := g.past_phase hi before
  obtain ⟨low,high⟩ := (g.valid _).before_seed hi before
  obtain ⟨L,U,R,a,S,X,G,Y,r,w,per,old,out,st,st',wd,wd'⟩ := (g.pair hi x).side
  obtain ⟨e,f⟩ := Config.at_ready r old st per
  rw [P,B,e,f]
  rw [wd,per] at low high
  cases branch : x i
  · rw [← branch,Function.update_eq_self] at old st wd
    rw [old,Square.Span.stop,st,wd,per]
    exact r.seed21 low
  · rw [← branch,Function.update_eq_self] at out st' wd'
    rw [out,Square.Span.stop,st',wd',per]
    exact r.seed31 g.rules.selected w high

end Track
end Burnside253.Paths
end
