module
public import Stage09
public import Stage11
public import Stage12
public import Stage13
public import Stage14
public import Stage15
public import Stage16
public import Stage17

@[expose] public section

-- Burnside253/AxisSolve
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! With all labels present, the rule computed independently in a
second chart is the transport of the first rule on every tie. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Priority
open Descending (Chain State live entry swap)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p p' : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {R S : Chain}
    {code : Wd m → ℕ}
namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D hn N p' Y)

theorem coord_actual (hi : On N i) (x : State) :
    g.coord x i = g.leftAt i (x i) (x (i-1)) := by
  rcases lt_or_eq_of_le (show 1 ≤ i from hi.1) with pos|e
  · exact g.actual_left hi pos x
  subst i
  let y := patch 1 (x 0) (x 1) false
  have eq : (g.v x).pre 1 = (g.v y).pre 1 := by
    rw [g.pre_first hi x]
    have same : g.v (patch 1 false (x 1) false) = g.v y := by
      apply g.agree
      intro j h
      have ne : j ≠ 0 := by have := h.1;omega
      simp [patch,y,ne]
    rw [same]
  have val := congrArg (T.toTower.cls k) eq
  rw [g.pre_walk hi,g.pre_walk hi,g.corr_first,g.corr_first] at val
  exact walk_injective T (g.phase_root hi) (mul_left_cancel val)

/-- The shift is an equality in integers, including its winding number. -/
theorem coord_rebase (base : g.v x = Y) (hi : On N i) (y : State)
    (pre : ∀ j, j < i → y j = false) :
    f.coord y i = axis (x i) (g.coord x i) (g.coord (renameBits x y) i) := by
  have corr : g.corr (renameBits x y) i = g.corr x i := by
    apply g.corr_before hi
    intro j _ lt
    rw [renameBits,pre j lt]
    cases x j <;> rfl
  have e := f.pre_walk hi y
  rw [g.rebase f base,g.pre_walk hi,corr,f.corr_initial hi (fun j _ => pre j),
    one_mul,g.rebase_phase f base hi] at e
  have v := g.pre_walk hi x
  rw [base] at v
  rw [v,mul_assoc (g.corr x i * T.toTower.cls k (O.pre i))] at e
  have t := mul_left_cancel e
  unfold axis
  cases b : x i
  · simp only [b,signedRoot,Bool.false_eq_true,↓reduceIte,← walk_add] at t
    have a := walk_injective T (g.phase_root hi) t
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  · simp only [b,signedRoot,↓reduceIte,walk_inv,← walk_add] at t
    have a := walk_injective T (g.phase_root hi) t
    simp only [↓reduceIte]
    omega


theorem change (hf : Records f S) (base : g.v x = Y) (hi : live S i) :
    g.changeAt f i (x i) (Descending.Mirror.mask S x i false) (g.coord x i) := by
  apply g.change_of_two f hf base hi
  intro b
  have on := hf.isOn.mp hi
  have pos := on.1
  have h := g.coord_rebase f base on (patch i false b false)
    (fun j lt => by simp [patch,ne_of_lt lt])
  rw [g.coord_actual on (renameBits x (patch i false b false))] at h
  simpa only [renameBits,patch,ite_true,show i-1 ≠ i by omega,↓reduceIte,leftAt] using h

end Cube
namespace Records
variable {g : Cube T D hn N p O} {f : Cube T D hn N p' Y}

theorem independent_priority (h : Records g R) (h' : Records f S) (base : g.v x = Y)
    (good : Incoming.Valid R n) (inj : Function.Injective code) (odd : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k)
    (tg : ∀ i, live R i → (entry R i).tie = g.priority code i)
    (tf : ∀ i, live S i → (entry S i).tie = f.priority code i) :
    f.v (Incoming.solve S n) = g.v (Incoming.solve R n) :=
  h.solve_priority h' base good inj odd hs hk tg tf
    (fun _ hi _ _ _ => g.change f h' base hi)

end Records
end Burnside253.Paths.Track
end

-- Burnside253/Paired
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Two indexed chains may have different lengths. A partial matching
tracks precisely the switches available on both sides of a comparison. -/
namespace Burnside253.Incoming
open Descending
variable {A B : Chain} {R : ℕ → ℕ → Prop} {i j t u : ℕ} {d : Bool}

def Together (R : ℕ → ℕ → Prop) (a b : State) : Prop :=
  (∀ i j, R i j → a i = b j) ∧
  (∀ i, a i = true → ∃ j, R i j) ∧ (∀ j, b j = true → ∃ i, R i j)

def linearly (A : Chain) : Prop :=
  ∀ i, live A i → ∀ s, (entry A i).F true s true + (entry A i).F false s false =
                       (entry A i).F true s false + (entry A i).F false s true

def readAt (A : Chain) (a : State) (i : ℕ) :=
  (entry A i).F (a (i-1)) (a i) (a (i+1))

structure Paired (A B : Chain) (R : ℕ → ℕ → Prop) : Prop where
  places : ∀ i j, R i j → live A i ∧ live B j
  unique : ∀ i j t u, R i j → R t u → (i = t ↔ j = u)
  period : ∀ i j, R i j → (entry A i).p = (entry B j).p
  lin : linearly A
  lin' : linearly B
  same : ∀ a b, Together R a b → ∀ i j, R i j → readAt A a i = readAt B b j

def switch (i : ℕ) (s : Bool) : State := fun j => if j = i then s else false

def duo (i t : ℕ) (s r : Bool) : State :=
  fun j => if j = i then s else switch t r j

namespace Paired
variable (h : Paired A B R)
include h

theorem flip : Paired B A (fun i j => R j i) := by
  refine ⟨fun _ _ e => (h.places _ _ e).symm,
    fun _ _ _ _ e f => (h.unique _ _ _ _ e f).symm,
    fun _ _ e => (h.period _ _ e).symm,h.lin',h.lin,?_⟩
  intro a b t i j e
  exact (h.same b a ⟨fun _ _ f => (t.1 _ _ f).symm,t.2.2,t.2.1⟩ j i e).symm

theorem pair_duo (e : R i j) (f : R t u) (s r : Bool) :
    Together R (duo i t s r) (duo j u s r) := by
  refine ⟨?_,?_,?_⟩
  · intro a b ab
    simp only [duo,switch,h.unique _ _ _ _ ab e,h.unique _ _ _ _ ab f]
  · intro a h₁
    by_cases p : a=i
    · exact ⟨_,p.symm ▸ e⟩
    by_cases q : a=t
    · exact ⟨_,q.symm ▸ f⟩
    simp [duo,switch,p,q] at h₁
  · intro a h₁
    by_cases p : a=j
    · exact ⟨_,p.symm ▸ e⟩
    by_cases q : a=u
    · exact ⟨_,q.symm ▸ f⟩
    simp [duo,switch,p,q] at h₁

end Paired

private theorem read_duo (hi : live A i) (d s r : Bool) :
    readAt A (duo i (next i d) s r) i = (site A i d).F false s r := by
  have p := hi.1
  cases d <;> simp [readAt,site,next,duo,switch,show i-1 ≠ i by omega,
    show i-1 ≠ i+1 by omega,show i+1 ≠ i-1 by omega]

private theorem read_far (hi : live A i) (ne : t ≠ i-1) (ne' : t ≠ i+1) (s r : Bool) :
    readAt A (duo i t s r) i = (entry A i).F false s false := by
  have p := hi.1
  simp [readAt,duo,switch,ne.symm,ne'.symm,show i-1 ≠ i by omega]

theorem linear_flat (h : linearly A) (hi : live A i)
    (eq : ∀ s, (site A i d).F false s false = (site A i d).F false s true) :
    flat (site A i d) := by
  intro l s
  cases l
  · exact eq s
  have a := h _ hi s
  have b := eq s
  cases d <;> simp only [site,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> omega

namespace Paired
variable (h : Paired A B R)
include h

theorem width (e : R i j) (f : R (next i d) (next j d)) (s r : Bool) :
    (site A i d).F false s r = (site B j d).F false s r := by
  obtain ⟨a,b⟩ := h.places _ _ e
  rw [← read_duo a,← read_duo b]
  exact h.same _ _ (h.pair_duo e f _ _) _ _ e

theorem flat_of_gap (e : R i j) (f : R (next i d) u) (l : u ≠ j-1) (r : u ≠ j+1) :
    flat (site A i d) := by
  obtain ⟨a,b⟩ := h.places _ _ e
  apply linear_flat h.lin a
  intro s
  have val (z) := h.same _ _ (h.pair_duo e f s z) _ _ e
  simp only [read_duo a,read_far b l r] at val
  exact (val false).trans (val true).symm

theorem flat_iff (e : R i j) (f : R (next i d) (next j d)) :
    flat (site A i d) ↔ flat (site B j d) := by
  obtain ⟨a,b⟩ := h.places _ _ e
  constructor
  · intro v
    apply linear_flat h.lin' b
    intro s
    rw [← h.width e f,← h.width e f,v]
  · intro v
    apply linear_flat h.lin a
    intro s
    rw [h.width e f,h.width e f,v]

theorem quiet (e : R i j) (f : R (next i d) (next j d)) :
    silent A i d ↔ silent B j d := by
  obtain ⟨a,b⟩ := h.places _ _ f
  have l := (h.places _ _ e).1.1
  have r := (h.places _ _ e).2.1
  have flip : R (next (next i d) (!d)) (next (next j d) (!d)) := by
    cases d <;> simp [next,Nat.sub_add_cancel l,Nat.sub_add_cancel r,e]
  simp only [silent,a,b,not_true_eq_false,false_or,h.flat_iff e f,h.flat_iff f flip]

end Paired
end Burnside253.Incoming
end

-- Burnside253/PairedEdges
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Missing sites can be suppressed. Neighbours brought together by
such a suppression cannot interact if they are separated on the other side. -/
namespace Burnside253.Incoming
open Descending
variable {A B : Chain} {n : ℤ} {R : ℕ → ℕ → Prop} {i j t u : ℕ} {d : Bool}

def OrderedPairs (R : ℕ → ℕ → Prop) : Prop :=
  ∀ i j t u, R i j → R t u → (i < t ↔ j < u)

def Pinned (A : Chain) (n : ℤ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ i, live A i → (∀ j, ¬R i j) →
    solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b

theorem pin_of_small (h : Valid A n) (hn : 210 ≤ n)
    (small : ∀ i, live A i → (∀ j, ¬R i j) →
      ∃ a, a i = false ∧ readAt A a i < 52*(entry A i).p) :
    Pinned A n R := by
  intro i hi miss
  obtain ⟨a,s,r⟩ := small i hi miss
  rw [readAt,s] at r
  obtain ⟨p,q⟩ := h.forced53 hi hn (s:=false) (l:=a (i-1)) (b:=a (i+1)) r
  exact ⟨p,fun d k b => by rw [q];cases b <;> rfl⟩

namespace Paired
variable (h : Paired A B R)
include h

theorem at_zero (e : R i j) (s : Bool) :
    (entry A i).F false s false = (entry B j).F false s false := by
  have a := (h.places _ _ e).1.1
  have b := (h.places _ _ e).2.1
  simpa [readAt,duo,switch,show i-1 ≠ i by omega,show j-1 ≠ j by omega] using
    h.same _ _ (h.pair_duo e e s false) _ _ e

theorem table (e : R i j) (l s r : Bool)
    (hl : ¬R (i-1) (j-1) → l = false) (hr : ¬R (i+1) (j+1) → r = false) :
    (entry A i).F l s r = (entry B j).F l s r := by
  have a := h.at_zero e s
  have left : (entry A i).F l s false = (entry B j).F l s false := by
    by_cases u : R (i-1) (j-1)
    · exact h.width (d:=false) e u s l
    rw [hl u,a]
  have right : (entry A i).F false s r = (entry B j).F false s r := by
    by_cases u : R (i+1) (j+1)
    · exact h.width (d:=true) e u s r
    rw [hr u,a]
  have x := h.lin _ (h.places _ _ e).1 s
  have y := h.lin' _ (h.places _ _ e).2 s
  cases l <;> cases r <;> omega

theorem silent_gap (ord : OrderedPairs R) (e : R i j) (f : R (next i d) u)
    (gap : ¬R (next i d) (next j d)) : silent A i d := by
  have p := (h.places _ _ e).1.1
  have q := (h.places _ _ e).2.1
  have off : u ≠ next j d := fun eq => gap (eq ▸ f)
  have a := ord _ _ _ _ e f
  have b := ord _ _ _ _ f e
  have sep : u+1 < j ∨ j+1 < u := by
    cases d <;> simp [next] at a b off <;> omega
  have rev : R (next (next i d) (!d)) j := by
    cases d <;> simp [next,Nat.sub_add_cancel p,e]
  exact .inr ⟨h.flat_of_gap e f (by omega) (by omega),
    h.flat_of_gap f rev (by omega) (by omega)⟩

theorem fixed_side (ord : OrderedPairs R) (pin : Pinned A n R) (e : R i j)
    (gap : ¬R (next i d) (next j d)) :
    silent A i d ∨ (live A (next i d) ∧ solve A n (next i d) = false ∧
      ∀ k b, request n (walk A (next i d) d) k b = !b) := by
  by_cases on : live A (next i d)
  · by_cases there : ∃ u, R (next i d) u
    · obtain ⟨u,f⟩ := there
      exact .inl (h.silent_gap ord e f gap)
    have s := pin _ on (fun j v => there ⟨j,v⟩)
    exact .inr ⟨on,s.1,s.2 d⟩
  exact .inl (.inl on)

end Paired
end Burnside253.Incoming
end

-- Burnside253/PairedReading
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Widths in original and rebased bit conventions. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

namespace Records
variable (h : Records g A)
include h

theorem read_at (hi : On N i) (a : State) : readAt A a i = (g.w a i : ℤ) :=
  h.length_at (h.isOn.mpr hi) a

theorem renamed (x : State) : live (Incoming.relabel A x) i ↔ On N i := by
  rw [live,Incoming.relabel_length,h.length];rfl

theorem read_shift (hi : On N i) (x a : State) :
    readAt (Incoming.relabel A x) a i = (g.w (renameBits x a) i : ℤ) := by
  rw [← h.read_at hi,readAt,relabel_entry ((h.renamed x).mpr hi)]
  rfl

theorem linear : linearly A := by
  intro i hi s
  simp only [h.reading _ hi]
  exact_mod_cast g.additive (h.isOn.mp hi) s

theorem linear_shift (x : State) : linearly (Incoming.relabel A x) := by
  intro i hi s
  have a := h.linear i (h.isOn.mpr ((h.renamed x).mp hi)) (swap (x i) s)
  rw [relabel_entry hi]
  cases l : x (i-1) <;> cases r : x (i+1) <;>
    simp only [relabelEntry,l,r,swap,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at a ⊢ <;> omega

theorem flat_change (hi : On N i) (x : State) (b l : Bool) :
    g.leftAt i b (swap (Descending.Mirror.mask A x i false) l) =
      g.leftAt i b (swap (x (i-1)) l) := by
  unfold Descending.Mirror.mask
  split
  · next silent =>
    have li := h.isOn.mpr hi
    have flat := silent.elim (h.ends li false) (fun a => a.1)
    have e : (entry A i).F false b false = (entry A i).F true b false := flat false b
    rw [h.reading _ li,h.reading _ li] at e
    have u := g.leftAt_diff hi b false true
    have eq : g.leftAt i b false = g.leftAt i b true := by split at u <;> omega
    cases l <;> cases x (i-1) <;> simp [swap,eq]
  · rfl


theorem delta (hi : On N i) (b l r : Bool) :
    g.leftAt i b l - g.leftAt i b false =
      if b then (entry A i).F l b r - (entry A i).F false b r
      else (entry A i).F false b r - (entry A i).F l b r := by
  have li := h.isOn.mpr hi
  have add := h.linear i li b
  rw [g.leftAt_diff hi,← h.reading _ li,← h.reading _ li]
  cases l <;> cases r <;> split <;> omega

theorem shifted_delta (hi : On N i) (x : State) (b l : Bool) :
    let v := fun t => g.leftAt i (swap (x i) b) (swap (Descending.Mirror.mask A x i false) t)
    let F := (entry (Incoming.relabel A x) i).F
    Cube.axis (x i) 0 (v l - v false) =
      if b then F l b false - F false b false else F false b false - F l b false := by
  dsimp only
  rw [h.flat_change hi,h.flat_change hi,relabel_entry ((h.renamed x).mpr hi)]
  have t := h.delta hi (swap (x i) b) (swap (x (i-1)) l) (swap (x (i+1)) false)
  have u := h.delta hi (swap (x i) b) (swap (x (i-1)) false) (swap (x (i+1)) false)
  cases bit : x i <;> cases b <;>
    simp only [Cube.axis,bit,swap,relabelEntry,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte] at * <;> omega

end Records
end Burnside253.Paths.Track
end

-- Burnside253/PinRecords
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Suppression of every newly appearing site in the second chain. -/
namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Descending (Chain)
variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {O Y : Config m} {p q : ℕ → ℕ}
    (g : Cube T D hn N p O) (f : Cube T D hn M q Y)

theorem pin_records {S : Chain}
    (ix : Index (nextRoots T hn) N p O)
    (iy : Index (nextRoots T hn) M q Y) (hi : On N i)
    (word : (g.v (patch i false true false)).w = Y.w)
    (hf : Records f S) (valid : Incoming.Valid S n) (lb : 211 ≤ n) :
    Incoming.Pinned S n (fun j a => On N a ∧ On M j ∧
      ((g.v (patch i false true false)).s a).start = (Y.s j).start) := by
  apply Incoming.pin_of_small valid (by omega)
  intro j live miss
  have hj := hf.isOn.mp live
  obtain ⟨z,off,small⟩ := g.pin f ix iy hi word hj (fun a ha st => miss a ⟨ha,hj,st⟩)
  refine ⟨z,off,?_⟩
  rw [Incoming.readAt,hf.reading _ live,← f.reduce hj,hf.period _ live]
  exact_mod_cast small

end Burnside253.Paths.Track.Cube
end

-- Burnside253/PairedAxis
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Partial changes of coordinates between independently indexed words. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}
open Incoming (Together Paired duo switch Pinned Joint)
open Priority
variable {code : Wd m → ℕ}

structure Contact (g : Cube T D hn N p O) (_f : Cube T D hn M q Y) (x : State) : Prop where
  word : (g.v x).w = Y.w

namespace Contact
variable (c : Contact g f x)
include c

theorem order : Incoming.OrderedPairs (MatchSites N M (g.v x) Y) :=
  fun _ _ _ _ e t => e.lt t (g.valid x).toOrdered f.pin_start

theorem before (e : MatchSites N M (g.v x) Y i j) :
    (g.v x).pre i = Y.pre j ∧ (g.v x).phase p i = Y.phase q j := by
  simp only [Config.pre,Config.phase,c.word,e.2.2,e.period (g.valid x).toOrdered f.pin_start c.word,
    and_self]

theorem after {a b : State} (ab : Together (MatchSites N M (g.v x) Y) a b) :
    (g.v (renameBits x a)).w = (f.v b).w ∧
    ∀ i j, MatchSites N M (g.v x) Y i j →
      (g.v (renameBits x a)).pre i = (f.v b).pre j ∧ g.w (renameBits x a) i = f.w b j := by
  obtain ⟨w,t⟩ := g.relate_zero f c.word (a:=a) (b:=b)
    ⟨ab.1,fun i _ => ab.2.1 i,fun j _ => ab.2.2 j⟩
  refine ⟨w,fun i j e => ⟨?_,(t i j e).width (g.valid _).toOrdered (f.valid _).toOrdered w⟩⟩
  rw [Config.pre,Config.pre,w,(t i j e).2.2]

theorem paired (h : Records g A) (hf : Records f B) :
    Paired (relabel A x) B (MatchSites N M (g.v x) Y) := by
  refine ⟨fun _ _ e => ⟨(h.renamed x).mpr e.1,hf.isOn.mpr e.2.1⟩,
    fun _ _ _ _ e t => e.eq_iff t (g.valid _).toOrdered f.pin_start,?_,
    h.linear_shift x,hf.linear,?_⟩
  · intro i j e
    rw [relabel_entry ((h.renamed x).mpr e.1)]
    dsimp only [relabelEntry]
    rw [h.period _ (h.isOn.mpr e.1),hf.period _ (hf.isOn.mpr e.2.1),
      e.period (g.valid _).toOrdered f.pin_start c.word]
  · intro a b ab i j e
    rw [h.read_shift e.1,hf.read_at e.2.1,((c.after ab).2 _ _ e).2]

theorem anchor (h : Records g A) (hf : Records f B)
    (e : MatchSites N M (g.v x) Y i j) (b : Bool) :
    f.leftAt j b false =
      Cube.axis (x i) (g.coord x i) (g.leftAt i (swap (x i) b) (swap (x (i-1)) false)) := by
  let a := duo i i b false
  let v := duo j j b false
  have hi := e.1
  have hj := e.2.1
  have hx := hi.1
  have hy := hj.1
  have corr : g.corr (renameBits x a) i = g.corr x i := by
    apply g.corr_before hi
    intro t _ lt
    rw [renameBits,show a t = false by simp [a,duo,switch,ne_of_lt lt]]
    cases x t <;> rfl
  have uv : Together (MatchSites N M (g.v x) Y) a v :=
    (c.paired h hf).pair_duo e e b false
  have u := f.pre_walk hj v
  rw [← ((c.after uv).2 i j e).1,g.pre_walk hi,corr,
    f.corr_initial hj (by intro t _ lt;simp [v,duo,switch,ne_of_lt lt]),
    one_mul,← (c.before e).2,g.vertex_phase hi] at u
  rw [← (c.before e).1,g.pre_walk hi x,mul_assoc (g.corr x i * T.toTower.cls k (O.pre i))] at u
  have t := mul_left_cancel u
  have ax : f.coord v j = Cube.axis (x i) (g.coord x i) (g.coord (renameBits x a) i) := by
    unfold Cube.axis
    cases bit : x i
    · simp only [bit,signedRoot,Bool.false_eq_true,↓reduceIte,← walk_add] at t
      have eq := walk_injective T (g.phase_root hi) t
      simp only [Bool.false_eq_true,↓reduceIte]
      omega
    · simp only [bit,signedRoot,↓reduceIte,walk_inv,← walk_add] at t
      have eq := walk_injective T (g.phase_root hi) t
      simp only [↓reduceIte]
      omega
  rw [f.coord_actual hj,g.coord_actual hi (renameBits x a)] at ax
  simpa only [a,v,renameBits,duo,switch,show i-1 ≠ i by omega,show j-1 ≠ j by omega,
    ↓reduceIte] using ax

end Contact
end Burnside253.Paths.Track
end

-- Burnside253/TagLink
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Transport the clean cuts using the phase at the vertex. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open Descending (State Chain entry)
open Cube (patch)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D E : RankData m}
    {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n}

theorem Marked.of_phase {F : Roots (Fin m × Bool)} {A B : Wd m} {I J : Span} {d : ℕ}
    (h : Marked F A d I 85) (now : Bar F B d J)
    (phase : (A.drop I.start).take d = (B.drop J.start).take d)
    (size : I.width = J.width) : Marked F B d J 85 := by
  obtain ⟨x,cx,px,rx,a,lo,hi,clean⟩ := h
  obtain ⟨_,y,cy,py,ry⟩ := now
  have pos : 0 < d := px ▸ x.pos
  unfold Span.stop at hi
  have eq (t : ℕ) : x.letter (I.start+t) = y.letter (J.start+t) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases lt : t < d
      · have e := congrArg (fun w => w[t]?) phase
        rw [List.getElem?_take_of_lt lt,List.getElem?_take_of_lt lt,List.getElem?_drop,List.getElem?_drop,
          rx.at_pos _ (by omega) (by unfold Span.stop;omega),ry.at_pos _ (by omega) (by unfold Span.stop;omega)] at e
        exact Option.some.inj e
      rw [show I.start+t = I.start+(t-d)+x.p by omega,
        show J.start+t = J.start+(t-d)+y.p by omega,x.periodic,y.periodic]
      exact ih _ (by omega)
  refine ⟨y,cy,py,ry,J.start+(a-I.start),by omega,by unfold Span.stop;omega,?_⟩
  apply (Line.clean_transfer (x:=x) (y:=y) (s:=a) (t:=J.start+(a-I.start)) (px.trans py.symm) ?_).mp clean
  intro t
  rw [Nat.add_assoc,←eq,show I.start+(a-I.start+t)=a+t by omega]


theorem Cube.mark_equal (g : Cube T D hn N p O) (f : Cube T E hn M q Y)
    (hi : On N i) (hj : On M j) (ph : O.phase p i = Y.phase q j)
    (same : ∀ b, g.leftAt i b = f.leftAt j b)
    (wd : ∀ l b r, g.w (patch i l b r) i = f.w (patch j l b r) j) (l b r : Bool) :
    g.mark (patch i l b r) i 85 ↔ f.mark (patch j l b r) j 85 := by
  have pi := hi.1
  have pj := hj.1
  have per : p i = q j := by rw [←g.phase_length hi,←f.phase_length hj,ph]
  have phase : (g.v (patch i l b r)).phase p i = (f.v (patch j l b r)).phase q j := by
    rw [g.vertex_phase hi,f.vertex_phase hj,g.coord_actual hi,f.coord_actual hj,ph,same]
    simp [patch,show i-1 ≠ i by omega,show j-1 ≠ j by omega]
  have bg := (g.valid (patch i l b r)).bar _ hi
  have bf := (f.valid (patch j l b r)).bar _ hj
  unfold Config.phase at phase
  unfold Cube.mark
  rw [per] at bg phase ⊢
  exact ⟨fun h => h.of_phase bf phase (wd l b r),fun h => h.of_phase bg phase.symm (wd l b r).symm⟩

theorem Records.tags_equal {g : Cube T D hn N p O} {f : Cube T E hn M q Y} {A B : Chain}
    (h : Records g A) (hf : Records f B)
    (hi : On N i) (hj : On M j) (ph : O.phase p i = Y.phase q j)
    (same : ∀ b, g.leftAt i b = f.leftAt j b)
    (wd : ∀ l b r, g.w (patch i l b r) i = f.w (patch j l b r) j) :
    (entry A i).tag = (entry B j).tag := by
  funext l b r
  apply Bool.eq_iff_iff.mpr
  rw [h.tags _ (h.isOn.mpr hi),hf.tags _ (hf.isOn.mpr hj)]
  exact g.mark_equal f hi hj ph same wd l b r

end Burnside253.Paths.Track
end

-- Burnside253/GlueVertex
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Local tables and priorities on corresponding triples of marked
sites, with a separate two-site argument for the beginning of a word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Descending (State)
open Cube (patch)
open Square (Span Bar)
variable {m n k N N' i i' j d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ} {x y : State}
  {O O' A B : Config m}
local notation "cv" => T.toTower.cls k
local notation "G" => FreeGroup (Fin m) ⧸ T.toTower.N k

private theorem shorter {W V : Wd m} {a b : ℕ}
    (same : W.take a = V.take a) (le : b ≤ a) : W.take b = V.take b := by
  simpa only [List.take_take,Nat.min_eq_left le] using congrArg (List.take b) same

/-- Equal old classes of two cuts with a shared period imply
literal equality through the end of the gate. -/
theorem Linked.prefix (h : Linked T A B i i' d 1)
    (u : A.w ∈ T.Can k) (v : B.w ∈ T.Can k)
    (ba : Bar (nextRoots T hn) A.w d (A.s i)) (bb : Bar (nextRoots T hn) B.w d (B.s i')) :
    ∃ a, (A.s i).start ≤ a ∧ a+d ≤ (A.s i).stop ∧
      (B.s i').start ≤ a ∧ a+d ≤ (B.s i').stop ∧
      A.w.take (a+d) = B.w.take (a+d) := by
  obtain ⟨C,P,Q,rt,len,pu,pv,e,lo,hi,lo',hi'⟩ := h
  rw [one_mul] at e
  obtain rfl := Bridge.one_prefix u v ba bb rt len pu pv lo hi lo' hi' e.symm
  obtain ⟨X,ex⟩ := pu
  obtain ⟨Y,ey⟩ := pv
  refine ⟨_,lo,hi,lo',hi',?_⟩
  rw [ex,ey,← len,← List.length_append,List.take_left,List.take_left]

/-- There is no preceding site at the beginning of the word.
The first gate determines a common point in the two bars, and the
second determines a literal prefix containing both entire bars. -/
theorem Bridge.first_pair (u : Ordered (nextRoots T hn) N p A) (v : Ordered (nextRoots T hn) N' p' B)
    (can : A.w ∈ T.Can k) (can' : B.w ∈ T.Can k)
    (li : On N 1) (ri : On N 2) (li' : On N' 1) (ri' : On N' 2)
    (l : p 1 = p' 1) (r : p 2 = p' 2)
    (fc : Linked T A B 1 1 (p 1) 1) (nc : Linked T A B 2 2 (p 2) 1) :
    A.s 1 = B.s 1 ∧ A.pre 1 = B.pre 1 := by
  obtain ⟨C,P,P',ga,len,pu,pv,e,la,ra,lb,rb⟩ := fc
  obtain ⟨D,Q,Q',gb,len',qu,qv,h,lq,rq,lq',rq'⟩ := nc
  have u1 := u.bar _ li
  have v1 := v.bar _ li'
  have v2 := v.bar _ ri'
  rw [← l] at v1
  rw [← r] at v2
  have same : P=P' := Bridge.one_prefix can can' u1 v1 ga len pu pv la ra lb rb
    (by rw [e,one_mul])
  subst P'
  have tail := (Bridge.one_align can can' ga gb pu pv qu qv e h u1 v1 (u.bar _ ri) v2
    (u.lt _ _ li ri (by decide)) (v.lt _ _ li' ri' (by decide))
    la (by omega) lb (by omega) lq (by omega) lq' (by omega) (by omega) (by omega)).1
  have cp := Bridge.anchor pu pv (show p 1 ≤ C.length by omega)
  have eq : A.w.take P.length=B.w.take P.length := by
    obtain ⟨X,ex⟩ := pu
    obtain ⟨Y,ey⟩ := pv
    rw [ex,ey,List.append_assoc,List.append_assoc,List.take_left,List.take_left]
  have seen (i : ℕ) (lt : i<P.length) : A.w[i]?=B.w[i]? := by
    rw [←List.getElem?_take_of_lt (l:=A.w) lt,eq,List.getElem?_take_of_lt lt]
  have ustart := cp.start_le u1 v1 la (by omega) lb (by omega) (by
    intro i j eq _ _ lt; rw [show j=i by omega];exact seen _ lt) (by omega)
  have vstart := cp.symm.start_le v1 u1 lb (by omega) la (by omega) (by
    intro i j eq _ _ lt; rw [show j=i by omega];exact (seen _ lt).symm) (by omega)
  have same : A.s 1 = B.s 1 := by
    unfold Span.stop at ra rb tail
    exact Span.eq (by omega) (by omega)
  refine ⟨same,?_⟩
  rw [Config.pre,Config.pre,← same]
  exact shorter eq la

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

theorem first_pair (l : On N 1) (r : On N 2) (l' : On N' 1) (r' : On N' 2)
    (hl : O.phase p 1 = O'.phase p' 1) (hr : O.phase p 2 = O'.phase p' 2)
    (el : cv (O'.pre 1) = cv (O.pre 1)) (er : cv (O'.pre 2) = cv (O.pre 2))
    (bl : x 1 = y 1) (br : x 2 = y 2) :
    (g.v x).s 1 = (f.v y).s 1 ∧ g.coord x 1 = f.coord y 1 := by
  have cl : cv (O'.pre 1) = 1 * cv (O.pre 1) := by rw [one_mul,el]
  have cr : cv (O'.pre 2) = 1 * cv (O.pre 2) := by rw [one_mul,er]
  have left := g.link f l l' hl bl cl
  have right := g.link f r r' hr br cr
  have step := g.link_step f l l' hl bl cl
  rw [step] at right
  simp only [corr_first,mul_one,inv_one] at left right
  have lp : p 1 = p' 1 := by rw [← g.phase_length l,← f.phase_length l',hl]
  have rp : p 2 = p' 2 := by rw [← g.phase_length r,← f.phase_length r',hr]
  obtain ⟨same,pre⟩ := Bridge.first_pair (g.valid x).toOrdered (f.valid y).toOrdered
    (g.valid x).can (f.valid y).can l r l' r' lp rp left right
  have eq := congrArg cv pre
  rw [g.pre_walk l,f.pre_walk l',g.corr_first,f.corr_first,← hl,el] at eq
  exact ⟨same,Priority.walk_injective T (g.phase_root l) (mul_left_cancel eq)⟩


/-- Translation of three initial prefix classes and phases transports
the full table and the priority, with no bound on the input strips. -/
theorem three_data {z : G}
    (data : ∀ t : ℕ, t ≤ 2 → On N (i+t) ∧ On N' (i'+t) ∧
      O.phase p (i+t) = O'.phase p' (i'+t) ∧
      cv (O'.pre (i'+t)) = z*cv (O.pre (i+t))) (code : Wd m → ℕ) :
    (∀ l b r, g.w (patch (i+1) l b r) (i+1) = f.w (patch (i'+1) l b r) (i'+1)) ∧
    g.priority code (i+1) = f.priority code (i'+1) ∧
    ∀ l b r, g.mark (patch (i+1) l b r) (i+1) 85 ↔ f.mark (patch (i'+1) l b r) (i'+1) 85 := by
  refine ⟨g.three_table f data,?_⟩
  obtain ⟨l,l',hl,el⟩ := data 0 (by decide)
  obtain ⟨r,r',hr,er⟩ := data 1 (by decide)
  have same (b : Bool) : g.leftAt (i+1) b = f.leftAt (i'+1) b := by
    funext t
    apply g.consecutive f l r l' r' hl hr _ _ el er
    · simp [patch]
    · simp [patch]
  have per : p (i+1) = p' (i'+1) := by
    rw [← g.phase_length r,← f.phase_length r',hr]
  refine ⟨?_,g.mark_equal f r r' hr same (g.three_table f data)⟩
  funext L R
  unfold priority center
  rw [per,hr,same false,same true]

/-- A common sequence of old prefix classes and phases suffices.
At the first site the multiplier of these classes must be the identity. -/
theorem prefix_vertices (hi : On N i)
    (data : ∀ j, 0 < j → j ≤ i+1 → On N j ∧ On N' j ∧
      O.phase p j = O'.phase p' j ∧ cv (O'.pre j) = cv (O.pre j)) (code : Wd m → ℕ) :
    (∀ l b r, g.w (patch i l b r) i = f.w (patch i l b r) i) ∧
    g.priority code i = f.priority code i ∧
    ∀ l b r, g.mark (patch i l b r) i 85 ↔ f.mark (patch i l b r) i 85 := by
  have pos := hi.1
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  by_cases eq : i = 0
  · subst i
    obtain ⟨l,l',hl,el⟩ := data 1 (by decide) (by decide)
    obtain ⟨r,r',hr,er⟩ := data 2 (by decide) (by decide)
    have both (x : State) := g.first_pair f (x:=x) (y:=x) l r l' r' hl hr el er rfl rfl
    have same (b : Bool) : g.leftAt 1 b = f.leftAt 1 b :=
      funext fun u => (both (patch 1 u b false)).2
    have per : p 1 = p' 1 := by rw [← g.phase_length l,← f.phase_length l',hl]
    have wd : ∀ a b c, g.w (patch 1 a b c) 1 = f.w (patch 1 a b c) 1 :=
      fun a b c => congrArg Span.width (both (patch 1 a b c)).1
    refine ⟨wd,?_,g.mark_equal f l l' hl same wd⟩
    funext L R
    change g.priority code 1 L R = f.priority code 1 L R
    unfold priority center
    rw [per,hl,same false,same true]
  apply g.three_data f (z:=1) _ code
  intro t ht
  rw [one_mul]
  exact data _ (by omega) (by omega)

theorem prefix_data (hi : On N i) (hnx : On N (i+1)) (hnx' : On N' (i+1))
    (same : O.w.take (O.s (i+1)).stop = O'.w.take (O.s (i+1)).stop)
    (marks : ∀ j, 0 < j → j ≤ i+1 → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l b r, g.w (patch i l b r) i = f.w (patch i l b r) i) ∧
    g.priority code i = f.priority code i ∧
    ∀ l b r, g.mark (patch i l b r) i 85 ↔ f.mark (patch i l b r) i 85 := by
  apply g.prefix_vertices f hi _ code
  intro j pos le
  obtain ⟨span,per⟩ := marks j pos le
  have on : On N j := ⟨pos,le.trans hnx.2⟩
  have on' : On N' j := ⟨pos,le.trans hnx'.2⟩
  have ord := (g.valid zero).toOrdered
  rw [g.start] at ord
  have stop : (O.s j).stop ≤ (O.s (i+1)).stop := by
    rcases lt_or_eq_of_le le with lt|rfl
    · exact ((ord.bar _ on).order (ord.bar _ hnx) (ord.lt _ _ on hnx lt)).le
    · exact le_rfl
  have long := (ord.bar j on).1
  unfold Span.stop at stop
  refine ⟨on,on',?_,?_⟩
  · rw [Config.phase,Config.phase,← span,← per,List.take_drop,List.take_drop,
      shorter same (by omega : (O.s j).start+p j ≤ (O.s (i+1)).start+(O.s (i+1)).width)]
  · rw [Config.pre,Config.pre,← span,
      shorter same (by omega : (O.s j).start ≤ (O.s (i+1)).start+(O.s (i+1)).width)]


/-- Positions of the two copies are measured from the beginning of
the common text. Only the first period of each site needs to fit in it. -/
theorem block_data {L L' U U' W : Wd m}
    (e : O.w = L++W++U) (e' : O'.w = L'++W++U')
    (data : ∀ t : ℕ, t ≤ 2 → On N (i+t) ∧ On N' (i'+t) ∧
      p (i+t) = p' (i'+t) ∧ ∃ s, (O.s (i+t)).start = L.length+s ∧
        (O'.s (i'+t)).start = L'.length+s ∧ s+p (i+t) ≤ W.length)
    (code : Wd m → ℕ) :
    (∀ l b r, g.w (patch (i+1) l b r) (i+1) = f.w (patch (i'+1) l b r) (i'+1)) ∧
    g.priority code (i+1) = f.priority code (i'+1) ∧
    ∀ l b r, g.mark (patch (i+1) l b r) (i+1) 85 ↔ f.mark (patch (i'+1) l b r) (i'+1) 85 := by
  apply g.three_data f (z:=cv L'*(cv L)⁻¹) _ code
  intro t ht
  obtain ⟨h,h',per,s,left,right,room⟩ := data t ht
  refine ⟨h,h',?_,?_⟩
  · rw [Config.phase,Config.phase,e,e',left,right,← per,List.append_assoc,
      List.append_assoc,List.drop_length_add_append,List.drop_length_add_append,
      List.take_drop,List.take_drop,List.take_append_of_le_length room,
      List.take_append_of_le_length room]
  · have le : s ≤ W.length := by omega
    rw [Config.pre,Config.pre,e,e',left,right,List.append_assoc,List.append_assoc,
      List.take_length_add_append,List.take_length_add_append,
      List.take_append_of_le_length le,List.take_append_of_le_length le,
      Tower.cls_append,Tower.cls_append]
    group

end Cube

namespace Records
open Descending (Chain entry live)
variable {g : Cube T D hn N p O} {f : Cube T D' hn N' p' O'}
    {R S : Chain} {code : Wd m → ℕ}

theorem entry_of_data (h : Records g R) (hf : Records f S)
    (hi : On N i) (hi' : On N' i') (per : p i = p' i')
    (data : (∀ l b r, g.w (patch i l b r) i = f.w (patch i' l b r) i') ∧
      g.priority code i = f.priority code i' ∧
      ∀ l b r, g.mark (patch i l b r) i 85 ↔ f.mark (patch i' l b r) i' 85)
    (tg : ∀ j, live R j → (entry R j).tie = g.priority code j)
    (tf : ∀ j, live S j → (entry S j).tie = f.priority code j) :
    entry R i = entry S i' := by
  have a := h.isOn.mpr hi
  have b := hf.isOn.mpr hi'
  have e₁ := (h.period _ a).trans (per.trans (hf.period _ b).symm)
  have e₂ : (entry R i).F = (entry S i').F := by
    funext l s r
    rw [h.reading _ a,hf.reading _ b,data.1]
  have e₃ := (tg _ a).trans (data.2.1.trans (tf _ b).symm)
  have e₄ : (entry R i).tag = (entry S i').tag := by
    funext l s r
    apply Bool.eq_iff_iff.mpr
    rw [h.tags _ a,hf.tags _ b]
    exact data.2.2 l s r
  have e₅ := (h.boost _ a).trans (hf.boost _ b).symm
  cases left : entry R i
  cases right : entry S i'
  simp only [left,right] at e₁ e₂ e₃ e₄ e₅
  congr

theorem prefix_entry (h : Records g R) (hf : Records f S)
    (hi : On N i) (hnx : On N (i+1)) (hnx' : On N' (i+1))
    (same : O.w.take (O.s (i+1)).stop = O'.w.take (O.s (i+1)).stop)
    (marks : ∀ j, 0 < j → j ≤ i+1 → O.s j = O'.s j ∧ p j = p' j)
    (tg : ∀ j, live R j → (entry R j).tie = g.priority code j)
    (tf : ∀ j, live S j → (entry S j).tie = f.priority code j) :
    entry R i = entry S i :=
  h.entry_of_data hf hi ⟨hi.1,(Nat.le_succ i).trans hnx'.2⟩
    (marks i hi.1 (Nat.le_succ i)).2 (g.prefix_data f hi hnx hnx' same marks code) tg tf


/-- Three consecutive sites translated by one copy of a repeated
word determine identical entries, including the tie on all sets.
The two spans need not have equal widths as a hypothesis. -/
theorem three_entry {L a U : Wd m} {j r q : ℕ} (h : Records g R)
    (e : O.w = L++(List.replicate q a).flatten++U)
    (geom : ∀ u : ℕ, u ≤ 2 → On N (j+u) ∧ On N (j+u+r) ∧
      L.length < (O.s (j+u)).start ∧ (O.s (j+u+r)).stop < L.length+q*a.length ∧
      (O.s (j+u+r)).start = (O.s (j+u)).start+a.length ∧ p (j+u) = p (j+u+r))
    (tg : ∀ j, live R j → (entry R j).tie = g.priority code j) :
    entry R (j+1) = entry R (j+1+r) := by
  obtain ⟨a₁,a₂,_,_,_,per⟩ := geom 1 (by decide)
  apply h.entry_of_data h a₁ a₂ per _ tg tg
  have result := g.three_data g (i:=j) (i':=j+r)
    (z:=cv (L++a++FreeGroup.invRev L))
  rw [show j+r+1 = j+1+r by omega] at result
  apply result _ code
  intro u hu
  obtain ⟨live₁,live₂,first,last,shift,pair⟩ := geom u hu
  rw [show j+r+u = j+u+r by omega]
  refine ⟨live₁,live₂,?_⟩
  have ord := g.valid zero
  rw [g.start] at ord
  have big := (ord.bar _ live₂).1
  unfold Span.stop at last
  let z := (O.s (j+u)).start - L.length
  exact O.vertex_period T (j:=j+u) (r:=r) (z:=z) e
    (by unfold z;omega) (by unfold z;omega) pair (by unfold z;omega)

end Records
end Burnside253.Paths.Track
end

-- Burnside253/VertexPeriodic
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Periodic records with both geometric tags and priority comparisons. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72c LocalGeometry
open FreeGroup (invRev)
open Descending (Chain entry)
open Cube (patch)
variable {m n k N i j j' r q K u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {L a U : Wd m}
    {A : Chain} {S : Set (Wd m)} {g : Cube T D hn N p O}

/-- Entry equality is equivalent to these five comparisons and equality
of the tie functions whenever the sites correspond in the periodic list. -/
theorem LongList.five_iff (h : LongList N O p i r L a q K u)
    (rec : Records g A) (e : O.w = L++(List.replicate q a).flatten++U)
    (lo : i < j) (hi : j ≤ i+u*r) :
    entry A j = entry A (j+r) ↔
      FiveAt g j (j+r) ∧ (entry A j).tie = (entry A (j+r)).tie := by
  have top : (u+1)*r = u*r+r := Nat.succ_mul u r
  have left := h.valid lo.le (by omega)
  have right := h.valid (j:=j+r) (by omega) (by omega)
  constructor
  · intro same
    have all (l b d : Bool) : g.w (patch j l b d) j = g.w (patch (j+r) l b d) (j+r) := by
      have eq : (entry A j).F l b d = (entry A (j+r)).F l b d := by rw [same]
      rw [rec.reading _ (rec.isOn.mpr left),rec.reading _ (rec.isOn.mpr right)] at eq
      exact_mod_cast eq
    exact ⟨⟨all _ _ _,fun _ => all _ _ _,fun _ => all _ _ _⟩,by rw [same]⟩
  · rintro ⟨five,tie⟩
    have width := five.full left right (h.widths j lo.le hi)
    have tags := rec.tags_equal rec left right (h.data (T:=T) e lo.le hi).1
      (h.left_coords g e lo hi) width
    exact h.same_entry rec lo.le hi (fun l b d _ => width l b d) tags tie

end Burnside253.Paths.Track
end

-- Burnside253/PairedCover
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! On simultaneous switches the correspondence is exact in both
directions. Hence even after arbitrarily many such switches every
unmatched reading still lies in a gap of the other cube. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Descending (State Chain live entry)
open Incoming (readAt)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x y a b : State} {B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

namespace MatchBits
variable {A C A' C' : Config m} {F : Roots (Fin m × Bool)}

theorem of_right (ord : Ordered F M q C)
    (bits : ∀ j, On M j → b j = true → ∃ i, MatchSites N M A C i j) :
    ∃ a, MatchBits N M A C a b := by
  classical
  let a : State := fun i => decide (∃ j, MatchSites N M A C i j ∧ b j = true)
  have criterion (i) : a i = true ↔ ∃ j, MatchSites N M A C i j ∧ b j = true :=
    decide_eq_true_iff
  refine ⟨a,?_,?_,bits⟩
  · intro i j hit
    apply Bool.eq_iff_iff.mpr
    rw [criterion]
    constructor
    · rintro ⟨t,h,e⟩
      rw [hit.right_unique h ord,e]
    exact fun e => ⟨_,hit,e⟩
  · intro i _ e
    obtain ⟨j,h,_⟩ := (criterion i).mp e
    exact ⟨j,h⟩

theorem lift (bits : MatchBits N M A C a b)
    (oa : Ordered F N p A') (oc : Ordered F M q C')
    (incl : ∀ i j, MatchSites N M A C i j → MatchSites N M A' C' i j) :
    MatchBits N M A' C' a b := by
  refine ⟨?_,fun i v e => (bits.2.1 i v e).imp (fun j => incl i j),
    fun j v e => (bits.2.2 j v e).imp (fun i => incl i j)⟩
  intro i j pair
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro act
    obtain ⟨t,h⟩ := bits.2.1 _ pair.1 act
    rw [pair.right_unique (incl _ _ h) oc,← bits.1 _ _ h,act]
  · intro act
    obtain ⟨t,h⟩ := bits.2.2 _ pair.2.1 act
    rw [pair.left_unique (incl _ _ h) oa,bits.1 _ _ h,act]

end MatchBits

theorem rename_twice (x a : State) : renameBits (renameBits x a) a = x := by
  funext i
  simp only [renameBits]
  cases x i <;> cases a i <;> rfl

/-- No new matching pair can appear, since any such pair would
survive the return through the same set of switches. -/
theorem Cube.relate_iff (g : Cube T D hn N p O) (f : Cube T D hn M q Y)
    (w : (g.v x).w = (f.v y).w) (bits : MatchBits N M (g.v x) (f.v y) a b) :
    (g.v (renameBits x a)).w = (f.v (renameBits y b)).w ∧
      ∀ i j, MatchSites N M (g.v x) (f.v y) i j ↔
        MatchSites N M (g.v (renameBits x a)) (f.v (renameBits y b)) i j := by
  obtain ⟨eq,fw⟩ := g.relate f w bits
  have ret := (g.relate f eq (bits.lift (g.valid _).toOrdered (f.valid _).toOrdered fw)).2
  rw [rename_twice,rename_twice] at ret
  exact ⟨eq,fun i j => ⟨fw i j,ret i j⟩⟩

namespace Contact
variable (c : Contact g f x)
include c

theorem after_iff (bits : MatchBits N M (g.v x) Y a b) :
    (g.v (renameBits x a)).w = (f.v b).w ∧
      ∀ i j, MatchSites N M (g.v x) Y i j ↔
        MatchSites N M (g.v (renameBits x a)) (f.v b) i j := by
  have eq : renameBits zero b = b := rfl
  simpa only [eq,f.start] using g.relate_iff f (x:=x) (y:=zero) (a:=a) (b:=b)
    (by rw [f.start]; exact c.word) (by rw [f.start]; exact bits)

/-- In the first cube the interval at j lies between two sites.
Only the active endpoints of this gap can raise the 52-period bound. -/
theorem unmatched_gap (ix : Index (nextRoots T hn) N p O) (hj : On M j)
    (miss : ∀ i, ¬ MatchSites N M (g.v x) Y i j)
    (bits : MatchBits N M (g.v x) Y a b) :
    ∃ t, Gap N (g.v (renameBits x a)) t ((f.v b).s j) ∧
      f.w b j ≤ (52+21*adjacent N (active N (renameBits x a)) t)*q j := by
  obtain ⟨w,sites⟩ := c.after_iff bits
  obtain ⟨t,gap⟩ := (g.valid (renameBits x a)).toOrdered.gap (M:=(f.v b).s j)
    (fun i hi e => miss i ((sites i j).mpr ⟨hi,hj,e⟩))
  have bar := (f.valid b).bar j hj
  rw [← w] at bar
  exact ⟨t,gap,((g.reach _).coverage g.rules.selected ix.coverage).limit bar gap⟩

theorem unmatched_bound (ix : Index (nextRoots T hn) N p O) (hj : On M j)
    (miss : ∀ i, ¬ MatchSites N M (g.v x) Y i j)
    (bits : ∀ j, On M j → b j = true → ∃ i, MatchSites N M (g.v x) Y i j) :
    f.w b j ≤ 95*q j := by
  obtain ⟨a,ab⟩ := MatchBits.of_right f.pin_start bits
  obtain ⟨t,_,bound⟩ := c.unmatched_gap ix hj miss ab
  have h : adjacent N (active N (renameBits x a)) t ≤ 2 := adjacent_le
  exact bound.trans (Nat.mul_le_mul_right _ (by omega))

theorem unmatched_read (ix : Index (nextRoots T hn) N p O) (hf : Records f B) (hj : On M j)
    (miss : ∀ i, ¬ MatchSites N M (g.v x) Y i j)
    (bits : ∀ j, On M j → b j = true → ∃ i, MatchSites N M (g.v x) Y i j) :
    readAt B b j ≤ 95*(entry B j).p := by
  rw [hf.read_at hj,hf.period _ (hf.isOn.mpr hj)]
  exact_mod_cast c.unmatched_bound ix hj miss bits

theorem unmatched_columns (ix : Index (nextRoots T hn) N p O) (hf : Records f B)
    (hj : On M j) (miss : ∀ i, ¬ MatchSites N M (g.v x) Y i j) (l r : Bool)
    (hl : l = true → ∃ i, MatchSites N M (g.v x) Y i (j-1))
    (hr : r = true → ∃ i, MatchSites N M (g.v x) Y i (j+1)) :
    (entry B j).F l false r ≤ 95*(entry B j).p := by
  rw [hf.reading _ (hf.isOn.mpr hj),hf.period _ (hf.isOn.mpr hj)]
  have bits : ∀ t, On M t → Cube.patch j l false r t = true →
      ∃ i, MatchSites N M (g.v x) Y i t := by
    intro t _ act
    unfold Cube.patch at act
    split at act
    · contradiction
    split at act
    · next e => rw [e]; exact hl act
    split at act
    · next e => rw [e]; exact hr act
    contradiction
  exact_mod_cast c.unmatched_bound ix hj miss bits

end Contact
end Burnside253.Paths.Track
end

-- Burnside253/PairedGap
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A comparison which does not require visibility of the turned
sites. The extra bound is needed only at adjacent unmatched sites. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}
open Incoming (Together Paired duo switch Pinned Joint)
open Priority
variable {code : Wd m → ℕ}

def Missing (N M : ℕ) (U Y : Config m) (j : ℕ) : Prop :=
  On M j ∧ ∀ i, ¬MatchSites N M U Y i j

end Burnside253.Paths.Track
end

-- Burnside253/PaidSync
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Incoming
open Descending
open Paths.Track.Cube (patch)
variable {A B : Chain} {R : ℕ → ℕ → Prop} {i j : ℕ}

theorem Paired.pair_patch (h : Paired A B R) (e : R i j) (l s r : Bool)
    (hl : ¬R (i-1) (j-1) → l = false) (hr : ¬R (i+1) (j+1) → r = false) :
    Together R (patch i l s r) (patch j l s r) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro a b ab
    have eq := h.unique _ _ _ _ ab e
    by_cases left : R (i-1) (j-1) <;> by_cases right : R (i+1) (j+1)
    · simp only [patch,eq,h.unique _ _ _ _ ab left,h.unique _ _ _ _ ab right]
    · simp only [patch,eq,h.unique _ _ _ _ ab left,hr right,ite_self]
    · have pos := (h.places _ _ e).1.1
      have pos' := (h.places _ _ e).2.1
      have ne : a=i-1 → a≠i+1 := by omega
      have ne' : b=j-1 → b≠j+1 := by omega
      have ext := h.unique _ _ _ _ ab right
      simp only [patch,hl left]
      split_ifs <;> first | rfl | omega
    · simp only [patch,eq,hl left,hr right,ite_self]
  · intro a ha
    simp only [patch] at ha
    split_ifs at ha with h₁ h₂ h₃
    · exact ⟨j,h₁.symm ▸ e⟩
    · exact ⟨j-1,h₂.symm ▸ of_not_not (fun h => by rw [hl h] at ha;cases ha)⟩
    · exact ⟨j+1,h₃.symm ▸ of_not_not (fun h => by rw [hr h] at ha;cases ha)⟩
  · intro a ha
    simp only [patch] at ha
    split_ifs at ha with h₁ h₂ h₃
    · exact ⟨i,h₁.symm ▸ e⟩
    · exact ⟨i-1,h₂.symm ▸ of_not_not (fun h => by rw [hl h] at ha;cases ha)⟩
    · exact ⟨i+1,h₃.symm ▸ of_not_not (fun h => by rw [hr h] at ha;cases ha)⟩

end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap orientedTag)
open Incoming (readAt linearly relabel relabel_entry relabelEntry Joint paySite pay_as proposed)
open Cube (patch)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

theorem Contact.tag (c : Contact g f x) (h : Records g A) (hf : Records f B)
    (e : MatchSites N M (g.v x) Y i j) (l s r : Bool)
    (hl : ¬Joint (MatchSites N M (g.v x) Y) i j false → l = false)
    (hr : ¬Joint (MatchSites N M (g.v x) Y) i j true → r = false) :
    (entry (relabel A x) i).tag l s r = (entry B j).tag l s r := by
  have pa := c.paired h hf
  have ab := pa.pair_patch e l s r hl hr
  obtain ⟨w,t⟩ := g.relate_zero f c.word (a:=patch i l s r) (b:=patch j l s r)
    ⟨ab.1,fun i _ => ab.2.1 i,fun j _ => ab.2.2 j⟩
  obtain ⟨eq,per⟩ := (t _ _ e).span_period (g.valid _).toOrdered (f.valid _).toOrdered w
  have pos := e.1.1
  apply Bool.eq_iff_iff.mpr
  rw [relabel_entry ((pa.places _ _ e).1),hf.tags _ ((pa.places _ _ e).2)]
  have sym := h.tag_at e.1 (renameBits x (patch i l s r))
  have left : renameBits x (patch i l s r) (i-1) = swap (x (i-1)) l := by
    simp [renameBits,patch,show i-1 ≠ i by omega]
  have center : renameBits x (patch i l s r) i = swap (x i) s := by simp [renameBits,patch]
  have right : renameBits x (patch i l s r) (i+1) = swap (x (i+1)) r := by
    simp [renameBits,patch,show i+1 ≠ i-1 by omega]
  rw [left,center,right] at sym
  refine sym.trans ?_
  unfold Cube.mark
  rw [w,eq,per]

theorem Contact.paid (c : Contact g f x) (h : Records g A) (hf : Records f B)
    (e : MatchSites N M (g.v x) Y i j) (l s r : Bool)
    (hl : ¬Joint (MatchSites N M (g.v x) Y) i j false → l = false)
    (hr : ¬Joint (MatchSites N M (g.v x) Y) i j true → r = false) :
    (paySite (relabel A x) i true).F l s r = (paySite B j true).F l s r := by
  have pa := c.paired h hf
  have same : (entry (relabel A x) i).bonus = (entry B j).bonus := by
    rw [(Incoming.relabel_mirror A x).boost _ (pa.places _ _ e).1]
    exact (h.boost _ (h.isOn.mpr e.1)).trans (hf.boost _ (pa.places _ _ e).2).symm
  have ok := ((Incoming.relabel_mirror A x).eligible_iff (pa.places _ _ e).1).mpr
    (h.eligible h.force_valid (h.isOn.mpr e.1))
  rw [pay_as ok,pay_as (hf.eligible hf.force_valid (pa.places _ _ e).2)]
  simp only [proposed,site,orientedTag,↓reduceIte,same,pa.period _ _ e,
    pa.table e l s r hl hr,pa.table e l (!s) r hl hr,c.tag h hf e l s r hl hr,c.tag h hf e l (!s) r hl hr]

end Burnside253.Paths.Track
end

-- Burnside253/PairedPriority
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Only the left endpoint columns allowed at a fixed boundary can
enter the priority rule. On these columns the shift is affine. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}
open Incoming (Together Paired duo switch Pinned Joint)
open Priority
variable {code : Wd m → ℕ}

theorem Cube.selectEnd_eq {L : SetB} (s : Bool) {u v : Bool → ℤ}
    (h : ∀ b, L b = true → u b = v b) :
    Cube.selectEnd s L u = Cube.selectEnd s L v := by
  cases l : L false <;> cases r : L true <;> simp [Cube.selectEnd,l,r] <;>
    first | rw [h false l,h true r] | exact h false l | exact h true r

namespace Contact
variable (c : Contact g f x)
include c

theorem allowed (h : Records g A) (hf : Records f B)
    (e : MatchSites N M (g.v x) Y i j) (b l : Bool)
    (hl : ¬MatchSites N M (g.v x) Y (i-1) (j-1) → l = false) :
    f.leftAt j b l = Cube.axis (x i) (g.coord x i)
      (g.leftAt i (swap (x i) b) (swap (Descending.Mirror.mask A x i false) l)) := by
  have t := h.shifted_delta e.1 x b l
  dsimp only at t
  have pa := c.paired h hf
  rw [pa.table e l b false hl (fun _ => rfl),pa.at_zero e b,← hf.delta e.2.1 b l false] at t
  have base := c.anchor h hf e b
  rw [← h.flat_change e.1] at base
  unfold Cube.axis at t base ⊢
  cases bit : x i <;>
    simp only [bit,Bool.false_eq_true,↓reduceIte] at t base ⊢ <;> omega

theorem center (h : Records g A) (hf : Records f B)
    (e : MatchSites N M (g.v x) Y i j)
    {L : SetB} (ok : ∃ l, L l = true)
    (hl : ¬Joint (MatchSites N M (g.v x) Y) i j false → L true = false) :
    f.center j L = Cube.axis (x i) (2*g.coord x i)
      (g.center i (fun l => L (swap (Descending.Mirror.mask A x i false) l))) := by
  have sel (s : Bool) :
      Cube.selectEnd s L (f.leftAt j s) =
        Cube.axis (x i) (g.coord x i) (Cube.selectEnd (swap (x i) s)
          (fun l => L (swap (Descending.Mirror.mask A x i false) l))
          (g.leftAt i (swap (x i) s))) := by
    rw [← Cube.selectEnd_axis ok]
    apply Cube.selectEnd_eq
    intro l yes
    apply c.allowed h hf e
    intro gap
    cases l
    · rfl
    · rw [hl gap] at yes;contradiction
  unfold Cube.center
  rw [sel false,sel true]
  cases bit : x i <;> simp only [Cube.axis,swap,Bool.false_eq_true,↓reduceIte,
    Bool.not_false,Bool.not_true] <;> omega

theorem tie (h : Records g A) (hf : Records f B)
    (inj : Function.Injective code) (odd : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i)
    (e : MatchSites N M (g.v x) Y i j)
    (L U : SetB) (ok : ∃ l, L l = true)
    (hl : ¬Joint (MatchSites N M (g.v x) Y) i j false → L true = false) :
    (entry (relabel A x) i).tie L U = (entry B j).tie L U := by
  rw [relabel_entry ((h.renamed x).mpr e.1)]
  dsimp only [relabelEntry]
  rw [tg _ (h.isOn.mpr e.1),tf _ (hf.isOn.mpr e.2.1)]
  have rt := g.phase_root e.1
  unfold Cube.priority
  rw [← (c.before e).2,g.vertex_phase e.1,← e.period (g.valid x).toOrdered f.pin_start c.word,
    c.center h hf e ok hl]
  symm
  cases bit : x i
  · exact Priority.winner_shift code _ _ _ _
  · exact Priority.winner_flip code inj rt.prim rt.red (rt.length_ge_two hs hk) odd
      (by rw [g.phase_length e.1]) _ _

end Contact
end Burnside253.Paths.Track
end

-- Burnside253/Paired94
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A regular cube also satisfies the refined corner estimates.
The same ordered trajectories therefore have a strict 94-period bound. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}
open Incoming (Together Paired duo switch Pinned Joint)
open Priority
variable {code : Wd m → ℕ}

theorem Valid.empty227 (v : Valid T hn N p ∅ O) : Valid227 T hn N p ∅ O := by
  exact ⟨v.toOrdered,v.can,v.reserve,Future.toEdge v.future⟩

theorem Reach.refined {s : Finset ℕ} (u : Reach T D hn N p O s Y)
    (sel : D.Rel = Selection.nextRel T k) : Reach227 T D hn N p O s Y := by
  induction u with
  | base v => exact .base v.empty227
  | turn past hi fresh v step ih =>
    obtain ⟨Z,vz,e⟩ := (rules227 sel).advance ih.valid hi fresh
    obtain rfl := step.unique e sel v.toOrdered vz.toOrdered
    exact .turn ih hi fresh vz step

end Burnside253.Paths.Track
end

-- Burnside253/PairedTurn
section
-- SPDX-License-Identifier: GPL-3.0-only
end

-- Burnside253/Gap231Index
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Order of *all* sites of two cubes in their common text is
preserved under simultaneous switches of corresponding pairs. In
particular, the gap containing an unmatched bar does not change. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State swap)
open Square (Bar Span)
variable {m n k i j u v N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B A' B' O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x y a b : State}
    {F : Roots (Fin m × Bool)}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

private theorem order_reflect (va : Ordered F N p A) (vb : Ordered F M q B)
    (word : A.w = B.w) (hi : On N i) (hj : On M j) :
    B.w.length - (B.s j).stop < A.w.length - (A.s i).stop ↔
      (A.s i).start < (B.s j).start := by
  have bar := va.bar i hi
  rw [word] at bar ⊢
  exact GapShield.reflect_lt bar (vb.bar _ hj)

private theorem change_offsets (g : Cube T D hn N p O) (x : State)
    (hi : On N i) (bit : a i = true) :
    let V := g.v (renameBits x (Function.update a i false))
    let W := g.v (renameBits x a)
    (∀ t, On N t → t < i → (V.s t).start = (W.s t).start) ∧
    (∀ t, On N t → i < t → V.w.length - (V.s t).stop = W.w.length - (W.s t).stop) := by
  dsimp only
  have e := g.pair hi (renameBits x a)
  have m : renameBits x (Function.update a i false) =
      Function.update (renameBits x a) i (x i) := by
    funext j
    by_cases h : j = i
    · subst j; simp [renameBits]; cases x i <;> rfl
    simp [renameBits,h]
  rw [m]
  cases z : x i
  · have k : renameBits x a i = true := by simp [renameBits,z,bit]
    rw [← k,Function.update_eq_self] at e
    exact ⟨fun t ht lt => (e.left t ht lt).same,
      fun t ht gt => Front.same (e.right t ht gt)⟩
  · have k : renameBits x a i = false := by simp [renameBits,z,bit,swap]
    rw [← k,Function.update_eq_self] at e
    exact ⟨fun t ht lt => (e.left t ht lt).same.symm,
      fun t ht gt => (Front.same (e.right t ht gt)).symm⟩


private theorem across_pair
    (va : Ordered F N p A) (vb : Ordered F M q B)
    (va' : Ordered F N p A') (vb' : Ordered F M q B')
    (word : A.w = B.w) (word' : A'.w = B'.w)
    (pair : MatchSites N M A B u v) (pair' : MatchSites N M A' B' u v)
    (la : ∀ t, On N t → t < u → (A.s t).start = (A'.s t).start)
    (ra : ∀ t, On N t → u < t → A.w.length - (A.s t).stop = A'.w.length - (A'.s t).stop)
    (lb : ∀ t, On M t → t < v → (B.s t).start = (B'.s t).start)
    (rb : ∀ t, On M t → v < t → B.w.length - (B.s t).stop = B'.w.length - (B'.s t).stop)
    (hi : On N i) (hj : On M j) :
    (A.s i).start < (B.s j).start ↔ (A'.s i).start < (B'.s j).start := by
  rcases lt_trichotomy i u with lt|rfl|gt
  · by_cases le : j < v
    · rw [la _ hi lt,lb _ hj le]
    have l := va.lt _ _ hi pair.1 lt
    have l' := va'.lt _ _ hi pair'.1 lt
    rw [pair.2.2] at l
    rw [pair'.2.2] at l'
    rcases eq_or_lt_of_le (le_of_not_gt le) with rfl|le'
    · exact iff_of_true l l'
    exact iff_of_true (l.trans (vb.lt _ _ pair.2.1 hj le'))
      (l'.trans (vb'.lt _ _ pair'.2.1 hj le'))
  · rw [pair.2.2,pair'.2.2]
    rcases lt_trichotomy j v with lt|rfl|gt
    · exact iff_of_false (vb.lt _ _ hj pair.2.1 lt).not_gt (vb'.lt _ _ hj pair'.2.1 lt).not_gt
    · simp
    exact iff_of_true (vb.lt _ _ pair.2.1 hj gt) (vb'.lt _ _ pair'.2.1 hj gt)
  · by_cases le : v < j
    · rw [← order_reflect va vb word hi hj,← order_reflect va' vb' word' hi hj,
        rb _ hj le,ra _ hi gt]
    have r := va.lt _ _ pair.1 hi gt
    have r' := va'.lt _ _ pair'.1 hi gt
    rw [pair.2.2] at r
    rw [pair'.2.2] at r'
    rcases eq_or_lt_of_le (le_of_not_gt le) with rfl|le'
    · exact iff_of_false r.not_gt r'.not_gt
    exact iff_of_false ((vb.lt _ _ hj pair.2.1 le').trans r).not_gt
      ((vb'.lt _ _ hj pair'.2.1 le').trans r').not_gt

theorem Contact.start_iff {a b : State} (c : Contact g f x) (bits : MatchBits N M (g.v x) Y a b)
    (hi : On N i) (hj : On M j) :
    ((g.v x).s i).start < (Y.s j).start ↔
      ((g.v (renameBits x a)).s i).start < ((f.v b).s j).start := by
  by_cases h : ∃ u, u ∈ active N a
  · obtain ⟨u,mu⟩ := h
    obtain ⟨hu,au⟩ := mem_active.mp mu
    obtain ⟨v,uv⟩ := bits.2.1 u hu au
    have bv := (bits.1 u v uv).symm.trans au
    have before := bits.clear uv (g.valid x).toOrdered f.pin_start
    have ret := start_iff c before hi hj
    obtain ⟨w,fw⟩ := c.after_iff before
    obtain ⟨w',fw'⟩ := c.after_iff bits
    obtain ⟨la,ra⟩ := change_offsets g x hu au
    obtain ⟨lb,rb⟩ := change_offsets f zero uv.2.1 bv
    exact ret.trans (across_pair (g.valid _).toOrdered (f.valid _).toOrdered
      (g.valid _).toOrdered (f.valid _).toOrdered w w' ((fw _ _).mp uv) ((fw' _ _).mp uv)
      la ra lb rb hi hj)
  · have na : ∀ i, On N i → a i = false := by
      intro t ht
      cases e : a t
      · rfl
      exact (h ⟨t,mem_active.mpr ⟨ht,e⟩⟩).elim
    have nb : ∀ j, On M j → b j = false := by
      intro t ht
      cases e : b t
      · rfl
      obtain ⟨i,r⟩ := bits.2.2 _ ht e
      exact (h ⟨i,mem_active.mpr ⟨r.1,(bits.1 _ _ r).trans e⟩⟩).elim
    have ga : g.v (renameBits x a) = g.v x := by
      apply g.agree
      intro t ht
      rw [renameBits,na t ht]
      cases x t <;> rfl
    have fb : f.v b = Y := (f.agree (y:=zero) nb).trans f.start
    rw [ga,fb]
termination_by (active N a).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mu

theorem Contact.reverse_start_iff (c : Contact g f x) (bits : MatchBits N M (g.v x) Y a b)
    (hi : On N i) (hj : On M j) :
    (Y.s j).start < ((g.v x).s i).start ↔
      ((f.v b).s j).start < ((g.v (renameBits x a)).s i).start := by
  have lt := c.start_iff bits hi hj
  have eq := (c.after_iff bits).2 i j
  simp only [MatchSites,hi,hj,true_and] at eq
  omega

theorem Contact.gap_iff (c : Contact g f x) (bits : MatchBits N M (g.v x) Y a b)
    (hj : On M j) (u : ℕ) :
    Gap N (g.v x) u (Y.s j) ↔ Gap N (g.v (renameBits x a)) u ((f.v b).s j) := by
  constructor
  · intro h
    exact ⟨h.le,fun i hi le => (c.start_iff bits hi hj).mp (h.left i hi le),
      fun i hi lt => (c.reverse_start_iff bits hi hj).mp (h.right i hi lt)⟩
  intro h
  exact ⟨h.le,fun i hi le => (c.start_iff bits hi hj).mpr (h.left i hi le),
    fun i hi lt => (c.reverse_start_iff bits hi hj).mpr (h.right i hi lt)⟩

end Burnside253.Paths.Track
end

-- Burnside253/GapFlat
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! An intervening run of 31 periods freezes an incoming column even
when the run itself is absent from the index of the current cube. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Descending (State Chain live entry site next)
open Incoming (Pinned)
open Square (Span Bar)
variable {m n k N M i j t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x a b : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {code : Wd m → ℕ}

def Cube.ShieldAt (f : Cube T D hn M q Y) (b : State) (j t : ℕ) : Prop :=
  ∃ r I, Bar (nextRoots T hn) (f.v b).w r I ∧ Marked (nextRoots T hn) (f.v b).w r I 30 ∧
    ((((f.v b).s j).start < I.start ∧ I.start < ((f.v b).s t).start) ∨
      (((f.v b).s t).start < I.start ∧ I.start < ((f.v b).s j).start))

def GapShield (g : Cube T D hn N p O) (f : Cube T D hn M q Y)
    (x : State) (r : ℤ) : Prop :=
  ∀ j t, Missing N M (g.v x) Y j → Missing N M (g.v x) Y t → (t+1=j ∨ j+1=t) →
    ∀ b : State, (∀ i, Missing N M (g.v x) Y i → b i = false) →
    (f.w b j : ℤ) ≤ r*q j ∨ f.ShieldAt b j t

theorem Cube.ShieldAt.symm (h : f.ShieldAt b j t) : f.ShieldAt b t j := by
  obtain ⟨r,I,bar,large,between⟩ := h
  exact ⟨r,I,bar,large,between.symm⟩

theorem Contact.shield_of_between (c : Contact g f x)
    (bits : MatchBits N M (g.v x) Y a b) (hi : On N i)
    (large : g.mark (renameBits x a) i 30)
    (lt : ((f.v b).s j).start < ((g.v (renameBits x a)).s i).start)
    (gt : ((g.v (renameBits x a)).s i).start < ((f.v b).s t).start) :
    f.ShieldAt b j t := by
  have bar := (g.valid (renameBits x a)).bar i hi
  unfold Cube.mark at large
  rw [(c.after_iff bits).1] at bar large
  exact ⟨_,_,bar,large,.inl ⟨lt,gt⟩⟩

/-- A turn on either side of the intervening bar has zero cost at
the other site. There is no lower bound on its width apart from the
one already carried by the cube. -/
theorem Cube.flat_of_shield (f : Cube T D hn M q Y)
    (hj : On M j) (ht : On M t) (bit : b t = false)
    (shield : f.ShieldAt b j t) :
    f.w (Function.update b t true) j = f.w b j := by
  obtain ⟨r,I,bar,large,between⟩ := shield
  have turn := f.next ht bit
  have old := (f.valid b).bar j hj
  have nw := (f.valid (Function.update b t true)).bar j hj
  have ord {u v} (hu : On M u) (hv : On M v)
      (lt : ((f.v b).s u).start < ((f.v b).s v).start) : u < v := by
    rcases lt_trichotomy u v with a|rfl|a
    · exact a
    · exact (lt_irrefl _ lt).elim
    · exact (lt.not_ge ((f.valid b).lt v u hv hu a).le).elim
  unfold w
  rcases between with ⟨l,h⟩|⟨l,h⟩
  · obtain ⟨K,other,front,_⟩ := Corner.passLeft turn.side f.rules.selected old
      (l.trans h) (d:=0) (.inr ⟨rfl,r,I,bar,l,h,.inr large⟩)
    have eq := (nw.inject other
      ((turn.left j hj (ord hj ht (l.trans h))).same.symm.trans front.same)).1
    rw [eq]
    have := front.loss
    have := front.gain
    omega
  · obtain ⟨K,other,back,_⟩ := Corner.passRight turn.side f.rules.selected old
      (l.trans h) (d:=0) (.inr ⟨rfl,r,I,bar,l,h,.inr large⟩)
    have eq := nw.ends other
      ((Front.same (turn.right j hj (ord ht hj (l.trans h)))).symm.trans (Front.same back))
    rw [eq]
    have u := Front.loss back
    have v := Front.gain back
    simp only [Span.width_reflect] at u v
    omega


/-- The state with the two specified neighbours and a false centre.
The first bit is the incoming one. -/
def rowBits (j : ℕ) (d l r : Bool) : State := fun t =>
  if t = next j (!d) then l else if t = next j d then r else false

private theorem row_off {E : ℕ → Prop} {l d r : Bool}
    (hl : E (next j (!d)) → l = false) (hr : E (next j d) → r = false) :
    ∀ i, E i → rowBits j d l r i = false := by
  intro i e
  unfold rowBits
  split
  · next eq => exact hl (eq ▸ e)
  split
  · next eq => exact hr (eq ▸ e)
  · rfl

theorem Records.read_row (hf : Records f B) (hj : On M j) (d l r : Bool) :
    (site B j d).F l false r = (f.w (rowBits j d l r) j : ℤ) := by
  have pos := hj.1
  rw [← hf.read_at hj]
  cases d <;> simp [site,Incoming.readAt,rowBits,next,show j ≠ j-1 by omega,
    show j+1 ≠ j-1 by omega,show j-1 ≠ j+1 by omega]

end Burnside253.Paths.Track
end

-- Burnside253/ExtraQuiet
section
-- SPDX-License-Identifier: GPL-3.0-only
end

-- Burnside253/LyndonForce
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry Pinned)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}


theorem Records.spread (h : Records g A) (hi : live A i) (lb : 191 ≤ n) {b l₀ r₀ : Bool}
    (small : (entry A i).F l₀ b r₀ ≤ 45*(entry A i).p) (l r : Bool) :
    (Incoming.paySite A i true).F l b r < (Incoming.paySite A i true).F l (!b) r :=
  h.paid_low h.force_valid hi lb (h.no_tag hi small l r)

theorem Records.force_unmarked (h : Records g A) (on : On N i)
    (lb : 191 ≤ n) (miss : ¬g.mark x i 45) :
    Incoming.solve A n i = x i ∧ ∀ d j z, Incoming.request n (Incoming.walk A i d) j z = (z == x i) := by
  have li := h.isOn.mpr on
  apply h.force_valid.forced92 li (by omega) (l:=x (i-1)) (b:=x (i+1)) _
    (fun a r => h.paid_low h.force_valid li lb (h.untagged on miss a r))
  have low : g.w x i < 46*p i := by
    by_contra! big
    exact miss (Marked.of_long ((g.valid x).bar _ on) big)
  rw [h.reading _ li,h.period _ li,←g.reduce on x]
  exact_mod_cast low.le

end Burnside253.Paths.Track
end

-- Burnside253/ExtraForce
section
-- SPDX-License-Identifier: GPL-3.0-only





namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry Pinned)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}


def Recognizes (F : Windows.Roots (Fin m × Bool)) (M : ℕ) (Y : Config m) : Prop :=
  ∀ {d I}, Marked F Y.w d I 50 → ∃ j, On M j ∧ (Y.s j).start = I.start

theorem Index.recognizes {F : Windows.Roots (Fin m × Bool)} (ix : Index F M q Y) :
    Recognizes F M Y := by
  intro d I full
  have rich45 : Square.Rich F Y.w d I := by
    obtain ⟨x,c,rfl,r,a,l,h,q⟩ := full
    exact ⟨x,c,rfl,r,a,l,by omega,q⟩
  obtain ⟨u,hu,per,e⟩ := rich45.hit
  have h : Anchors.Full F Y.w u := by rw [Anchors.Full,per];rw [e] at full;exact full
  obtain ⟨j,on,hj,_⟩ := ix.locate hu (.inl h)
  exact ⟨j,on,by rw [e]; exact hj⟩

theorem Cube.index_mark (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (i : ℕ) (hi : On N i) : g.mark zero i 45 := by
  obtain ⟨a,mem,e,per⟩ := ix.label hi
  have good := Marks.mem_iff.mp mem
  have stop : (Square.span a).stop = a.stop := Nat.add_sub_of_le good.run.order
  unfold mark
  rw [g.start,e,per]
  exact ⟨a.line,good.current,rfl,by rw [stop];exact good.run,by rw [stop];exact good.rich45⟩

theorem Recognizes.absent {F : Windows.Roots (Fin m × Bool)} (h : Recognizes F M Y) :
    Marked.Absent F M ∅ Y := by
  intro j r J gap mark
  simp only [adjacent,sideCount,Finset.notMem_empty,and_false,↓reduceIte] at mark
  obtain ⟨i,on,e⟩ := h mark
  rcases le_or_gt i j with le|gt
  · exact (gap.left _ on le).ne e
  · exact (gap.right _ on gt).ne e.symm

theorem Cube.absent (g : Cube T D hn N p O)
    (marks : Recognizes (nextRoots T hn) N O) (x : State) :
    Marked.Absent (nextRoots T hn) N (active N x) (g.v x) :=
  Marked.reach ((g.reach x).refined g.rules.selected) g.rules.selected marks.absent

theorem Contact.limited92 (c : Contact g f x) (ix : Index (nextRoots T hn) N p O)
    (mix : PairMix T) (j : ℕ) (hj : Missing N M (g.v x) Y j) (b : State)
    (off : ∀ t, Missing N M (g.v x) Y t → b t = false) :
    (f.w b j : ℤ) ≤ 86*q j := by
  have support (t) (ht : On M t) (on : b t = true) : ∃ i, MatchSites N M (g.v x) Y i t := by
    by_contra! bad
    rw [off t ⟨ht,bad⟩] at on
    contradiction
  obtain ⟨a,ab⟩ := MatchBits.of_right f.pin_start support
  obtain ⟨t,gap,_⟩ := c.unmatched_gap ix hj.1 hj.2 ab
  have bar := (f.valid b).bar j hj.1
  rw [←(c.after_iff ab).1] at bar
  suffices f.w b j < 86*q j by exact_mod_cast this.le
  by_contra! big
  apply g.no89 ix mix (renameBits x a) (r:=q j) gap
  exact Marked.of_long bar big

theorem Contact.limited_tag (c : Contact g f x) (ix : Index (nextRoots T hn) N p O)
    (mix : PairMix T) (j : ℕ) (hj : Missing N M (g.v x) Y j) (b : State)
    (off : ∀ t, Missing N M (g.v x) Y t → b t = false) :
    ¬f.mark b j 85 := by
  have support (t) (ht : On M t) (on : b t = true) : ∃ i, MatchSites N M (g.v x) Y i t := by
    by_contra! bad
    rw [off t ⟨ht,bad⟩] at on
    contradiction
  obtain ⟨a,ab⟩ := MatchBits.of_right f.pin_start support
  obtain ⟨t,gap,_⟩ := c.unmatched_gap ix hj.1 hj.2 ab
  intro mark
  unfold Cube.mark at mark
  rw [←(c.after_iff ab).1] at mark
  exact g.no89 ix mix (renameBits x a) gap mark

theorem Contact.pin_left208 (c : Contact g f x) (h : Records g A) (ga : Incoming.Valid A n)
    (iy : Index (nextRoots T hn) M q Y) (mix : PairMix T) (lb : 191 ≤ n) :
    Pinned (relabel A x) n (MatchSites N M (g.v x) Y) := by
  intro i hi miss
  have on := (h.renamed x).mp hi
  by_cases missing : g.mark x i 45
  · have avoid : ∀ j, On M j → (Y.s j).start ≠ ((g.v x).s i).start :=
      fun j hj eq => miss j ⟨on,hj,eq.symm⟩
    have small (l r : Bool) : (entry (relabel A x) i).F l false r ≤ 72*(entry (relabel A x) i).p := by
      have pos := on.1
      let y := Cube.patch i l false r
      have same : renameBits x y i = x i := by
        simp only [renameBits,y,Cube.patch,ite_true]
        cases x i <;> rfl
      have lt := g.dropped_row mix on f iy c.word avoid missing _ same
      have read : Incoming.readAt (relabel A x) y i = (entry (relabel A x) i).F l false r := by
        simp only [Incoming.readAt,y,Cube.patch,ite_true,ite_false,
          show i-1 ≠ i by omega,show i+1 ≠ i by omega,show i+1 ≠ i-1 by omega]
      rw [← read,h.read_shift on,relabel_entry hi]
      dsimp only [relabelEntry]
      rw [h.period i (h.isOn.mpr on)]
      exact_mod_cast lt.le
    obtain ⟨e,r⟩ := (ga.relabel x).forced72 hi (by omega) (s:=false) small
    exact ⟨e,fun d k b => by rw [r];cases b <;> rfl⟩
  have lt : g.w x i < 46*p i := by
    by_contra! big
    exact missing (Marked.of_long ((g.valid x).bar _ on) big)
  have small : readAt (relabel A x) zero i ≤ 46*(entry (relabel A x) i).p := by
    have nz : renameBits x zero = x := by
      funext j
      simp only [renameBits,zero]
      cases x j <;> rfl
    rw [h.read_shift on,nz,relabel_entry hi]
    dsimp only [relabelEntry]
    rw [h.period i (h.isOn.mpr on)]
    exact_mod_cast lt.le
  have bound : ∀ a r, (Incoming.paySite (relabel A x) i true).F a false r <
      (Incoming.paySite (relabel A x) i true).F a (!false) r := by
    intro a r
    have e : swap (x i) false = x i := by cases x i <;> rfl
    rw [(Incoming.relabel_mirror A x).pay_words hi,
      (Incoming.relabel_mirror A x).pay_words hi,Descending.swap_not,e]
    exact h.paid_low ga (h.isOn.mpr on) lb (h.untagged on missing _ _)
  obtain ⟨e,r⟩ := (ga.relabel x).forced92 hi (by omega)
    (l:=false) (s:=false) (b:=false) small bound
  exact ⟨e,fun d k b => by rw [r];cases b <;> rfl⟩

end Burnside253.Paths.Track
end

-- Burnside253/ExtraRow
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! For a missing site, prescribe the incoming bit which leaves the old
source unchanged. A larger reading would need both boundaries turned.
The nearest boundary is therefore either behind the incoming mark, where
that mark protects the reading, or strictly between the two sites, where
it prevents any interaction. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain next silent entry site)
open Square (Bar Span)
variable {m n k i j t N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {Y O : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x a b : State} {B : Chain}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

theorem Cube.off_wide (f : Cube T D hn M q Y)
    (ht : On M t) (l : b (t-1) = false) (r : b (t+1) = false) :
    45*q t ≤ ((f.v b).s t).width := by
  have low := (f.valid b).low t ht
  simpa [debt,l,r] using low

namespace Cube
open GapShield
variable (v : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    {r s : ℕ} {I J : Span}
include v ix

private theorem one_low
    (bar : Bar (nextRoots T hn) (v.v x).w r I)
    (gap : Gap N (v.v x) j I) (count : adjacent N (active N x) j ≤ 1) :
    I.width ≤ 71*r := by
  by_contra! high
  apply v.absent ix.recognizes x (r:=r) gap
  apply Marked.of_long bar
  exact (Nat.mul_le_mul_right r (by omega : 50 + 20 * adjacent N (active N x) j + 1 ≤ 71)).trans high.le

theorem one_left
    (h : Bar (nextRoots T hn) (v.v x).w r I) (u : Bar (nextRoots T hn) (v.v x).w s J)
    (hi : Gap N (v.v x) j I) (hj : Gap N (v.v x) j J)
    (lt : I.start < J.start) (big : Marked (nextRoots T hn) (v.v x).w s J 30) :
    I.width ≤ 71*r := by
  by_cases act : On N (j+1) ∧ j+1 ∈ active N x
  · have edge := v.pair act.1 x
    have bit := (mem_active.mp act.2).2
    rw [← bit,Function.update_eq_self] at edge
    obtain ⟨old,early⟩ := protected_marked v.rules.selected edge.side u h lt
      (hj.right _ act.1 (Nat.lt_succ_self j)) big
    have gap := old_gap_left (v.valid _).toOrdered edge act.1 hi (Nat.lt_succ_self j) rfl early
    have bound := v.one_low ix old gap (by simp [adjacent,sideCount,active_minus];split <;> omega)
    exact bound
  exact v.one_low ix h hi (by unfold adjacent sideCount;split_ifs <;> omega)

theorem one_right
    (h : Bar (nextRoots T hn) (v.v x).w r I) (u : Bar (nextRoots T hn) (v.v x).w s J)
    (hi : Gap N (v.v x) j I) (hj : Gap N (v.v x) j J)
    (lt : I.start < J.start) (big : Marked (nextRoots T hn) (v.v x).w r I 30) :
    J.width ≤ 71*s := by
  by_cases act : On N j ∧ j ∈ active N x
  · have edge := v.pair act.1 x
    have bit := (mem_active.mp act.2).2
    rw [← bit,Function.update_eq_self] at edge
    have left := (reflect_lt h u).mpr lt
    have right := (reflect_lt ((v.valid x).bar j act.1) h).mpr (hi.left _ act.1 le_rfl)
    obtain ⟨prev,later⟩ := protected_marked v.rules.selected (edge.side.mirror v.rules.selected)
      (h.mirror v.rules.selected) (u.mirror v.rules.selected) left right (big.mirror (by decide) (h.mirror v.rules.selected))
    let W := (v.v (Function.update x j false)).w
    let L := J.reflect (v.v x).w.length
    let K := L.reflect W.length
    have old : Bar (nextRoots T hn) W s K := by
      have rev := prev.mirror v.rules.selected
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
      exact rev
    have rev : K.reflect W.length = L := by
      have bound := prev.bound
      rw [FreeGroup.invRev_length] at bound
      exact Span.refl_twice bound
    have gap := old_gap_right (v.valid _).toOrdered (v.valid _).toOrdered edge act.1 hj
      le_rfl old u (congrArg Span.start rev) (by rw [rev]; exact later)
    have bound := v.one_low ix old gap (by simp [adjacent,sideCount,active_minus];split <;> omega)
    exact bound
  exact v.one_low ix u hj (by unfold adjacent sideCount;split_ifs <;> omega)
end Cube

namespace Contact
variable (c : Contact g f x)
include c

theorem room_at (bits : MatchBits N M (g.v x) Y a b) (ht : On M t)
    (off : ∀ i, MatchSites N M (g.v x) Y i t → x i = b t) (on : b t = true) :
    f.w b t + 31*q t ≤ n*q t + 2 := by
  obtain ⟨u,site⟩ := bits.2.2 t ht on
  obtain ⟨word,matchs⟩ := c.after_iff bits
  obtain ⟨eq,per⟩ := ((matchs u t).mp site).span_period
    (g.valid _).toOrdered (f.valid _).toOrdered word
  have fresh : u ∉ active N (renameBits x a) := by
    simp [renameBits,Descending.swap,bits.1 u t site,off u site,on]
  have bound := (g.valid _).reserve.turn_room (g.valid _).toOrdered site.1 fresh
  rw [eq,per] at bound
  unfold Cube.w
  omega

theorem no_hidden (mix : PairMix T) (ix : Index (nextRoots T hn) N p O) (hf : Records f B) (bits : MatchBits N M (g.v x) Y a b)
    (ht : On M t) (hj : On M (t+1))
    (long : f.mark b t 30) (long' : f.mark b (t+1) 30)
    (large : b t = true → f.w b t + 31*q t ≤ n*q t + 2)
    (large' : b (t+1) = true → f.w b (t+1) + 31*q (t+1) ≤ n*q (t+1) + 2)
    (off : ∀ i, MatchSites N M (g.v x) Y i t → x i = b t)
    (off' : ∀ i, MatchSites N M (g.v x) Y i (t+1) → x i = b (t+1))
    (hi : On N i)
    (l : ((f.v b).s t).start < ((g.v (renameBits x a)).s i).start)
    (r : ((g.v (renameBits x a)).s i).start < ((f.v b).s (t+1)).start) :
    silent B t true ∧ silent B (t+1) false := by
  apply hf.quiet_hidden mix ht hj large large'
  obtain ⟨w,eq⟩ := c.after_iff bits
  have left := (f.valid b).bar _ ht
  have right := (f.valid b).bar _ hj
  unfold Cube.mark at long long'
  rw [←w] at left right long long' ⊢
  apply g.wide_hidden (g.index_mark ix) left right long long' _ _ ⟨_,hi,l,r⟩
  · intro u hu e
    have h := (eq u t).mpr ⟨hu,ht,e⟩
    rw [renameBits,bits.1 _ _ h,off _ h]
    cases b t <;> rfl
  · intro u hu e
    have h := (eq u (t+1)).mpr ⟨hu,hj,e⟩
    rw [renameBits,bits.1 _ _ h,off' _ h]
    cases b (t+1) <;> rfl

private theorem read_bound (mix : PairMix T) (ix : Index (nextRoots T hn) N p O) (hf : Records f B)
    (hj : Missing N M (g.v x) Y j) (bits : MatchBits N M (g.v x) Y a b)
    (ht : On M t) (long : f.mark b t 30) (near : (t+1 = j ∧ ¬silent B j false) ∨ (j+1 = t ∧ ¬silent B j true))
    (large : b t = true → f.w b t + 31*q t ≤ n*q t + 2)
    (off : ∀ i, MatchSites N M (g.v x) Y i t → x i = b t) :
    f.w b j ≤ 71*q j := by
  by_contra! big
  obtain ⟨u,gap,cap⟩ := c.unmatched_gap ix hj.1 hj.2 bits
  have both : ¬ adjacent N (active N (renameBits x a)) u ≤ 1 := by
    intro small
    have bar := (f.valid b).bar _ hj.1
    rw [←(c.after_iff bits).1] at bar
    exact big.not_ge (g.one_low ix bar gap small)
  have activeL : On N u ∧ u ∈ active N (renameBits x a) := by
    unfold adjacent sideCount at both
    split_ifs at both <;> first | assumption | omega
  have activeR : On N (u+1) ∧ u+1 ∈ active N (renameBits x a) := by
    unfold adjacent sideCount at both
    split_ifs at both <;> first | assumption | omega
  have bj := (f.valid b).bar j hj.1
  have bt := (f.valid b).bar t ht
  rw [←(c.after_iff bits).1] at bj bt
  have bj0 : b j = false := by
    by_contra! no
    obtain ⟨i,h⟩ := bits.2.2 j hj.1 (Bool.eq_true_of_not_eq_false no)
    exact hj.2 _ h
  have lt : f.mark b j 30 := Marked.of_long ((f.valid b).bar j hj.1) (by unfold Cube.w at big;omega)
  have longG := long
  unfold Cube.mark at longG
  rw [←(c.after_iff bits).1] at longG
  have no_eq (v) (hv : On N v ∧ v ∈ active N (renameBits x a)) :
      ((g.v (renameBits x a)).s v).start ≠ ((f.v b).s t).start := by
    intro e
    have h := ((c.after_iff bits).2 v t).mpr ⟨hv.1,ht,e⟩
    have on := (mem_active.mp hv.2).2
    rw [renameBits,bits.1 _ _ h,off _ h] at on
    cases e' : b t <;> rw [e'] at on <;> contradiction
  have before := gap.left u activeL.1 le_rfl
  have after := gap.right (u+1) activeR.1 (by omega)
  rcases near with ⟨rfl,inc⟩ | ⟨rfl,inc⟩
  · have tj := (f.valid b).lt _ _ ht hj.1 (by omega)
    rcases lt_or_gt_of_ne (no_eq u activeL) with left|right
    · have gapt : Gap N (g.v (renameBits x a)) u ((f.v b).s t) := by
        refine ⟨gap.le,?_,fun i hi gt => tj.trans (gap.right i hi gt)⟩
        intro i hi le
        rcases le.eq_or_lt with rfl|a
        · exact left
        exact ((g.valid _).lt _ _ hi activeL.1 a).trans left
      exact big.not_ge (g.one_right ix bt bj gapt gap tj longG)
    exact inc (c.no_hidden mix ix hf bits ht hj.1 long lt large (by simp [bj0]) off
      (fun i h => (hj.2 i h).elim) activeL.1 right before).2
  · have jt := (f.valid b).lt _ _ hj.1 ht (by omega)
    rcases lt_or_gt_of_ne (no_eq (u+1) activeR) with left|right
    · exact inc (c.no_hidden mix ix hf bits hj.1 ht lt long (by simp [bj0]) large
        (fun i h => (hj.2 i h).elim) off activeR.1 after left).1
    have gapt : Gap N (g.v (renameBits x a)) u ((f.v b).s (j+1)) := by
      refine ⟨gap.le,fun i hi le => (gap.left i hi le).trans jt,?_⟩
      intro i hi gt
      rcases (show u+1 ≤ i by omega).eq_or_lt with e|a
      · rw [←e]
        exact right
      exact right.trans ((g.valid _).lt _ _ activeR.1 hi a)
    exact big.not_ge (g.one_left ix bj bt gap gapt jt longG)

theorem short_row (mix : PairMix T) (ix : Index (nextRoots T hn) N p O) (hf : Records f B)
    (hj : Missing N M (g.v x) Y j) {d : Bool} (inc : ¬silent B j (!d)) :
    (∃ l, (site B j d).F l false false ≤ 67*(entry B j).p) ∨
      ∀ l, (site B j d).F l false false ≤ 71*(entry B j).p := by
  let t := next j (!d)
  have ht : On M t := hf.isOn.mp (of_not_not fun h => inc (.inl h))
  have choice : ∃ l : Bool, (∀ i, MatchSites N M (g.v x) Y i t → x i = l) ∧
      (Missing N M (g.v x) Y t → l = false) := by
    by_cases hit : ∃ i, MatchSites N M (g.v x) Y i t
    · obtain ⟨i,h⟩ := hit
      refine ⟨x i,?_,fun no => (no.2 i h).elim⟩
      intro u hu
      rw [hu.left_unique h (g.valid x).toOrdered]
    · exact ⟨false,fun i h => (hit ⟨i,h⟩).elim,fun _ => rfl⟩
  obtain ⟨l,fix,off⟩ := choice
  let r := false
  let b := rowBits j d l r
  have support (i) (hi : On M i) (on : b i = true) :
      ∃ u, MatchSites N M (g.v x) Y u i := by
    by_contra! miss
    have h : Missing N M (g.v x) Y i := ⟨hi,miss⟩
    unfold b rowBits at on
    split at on
    · next eq => rw [off (by change Missing N M (g.v x) Y (next j (!d));exact eq ▸ h)] at on; contradiction
    split at on
    · exact Bool.noConfusion on
    contradiction
  obtain ⟨a,ab⟩ := MatchBits.of_right f.pin_start support
  have pos := hj.1.1
  have prev := ht.1
  have near : (t+1 = j ∧ ¬silent B j false) ∨ (j+1 = t ∧ ¬silent B j true) := by
    cases d
    · exact .inr ⟨rfl,inc⟩
    · exact .inl ⟨Nat.sub_add_cancel pos,inc⟩
  have atT : ∀ i, MatchSites N M (g.v x) Y i t → x i = b t := by
    simpa [b,rowBits,t] using fix
  have large := c.room_at ab ht atT
  have outer (v) (adj : v+1=t ∨ t+1=v) : b v = false := by
    unfold b rowBits
    have different : v ≠ next j (!d) := by change v ≠ t; omega
    have different' : v ≠ next j d := by
      have dist : next j d + 2 = t ∨ t + 2 = next j d := by
        unfold t
        cases d <;> simp [next] <;> omega
      omega
    rw [ite_eq_right different,ite_eq_right different']
  have wide := f.off_wide (b:=b) ht
    (outer (t-1) (.inl (Nat.sub_add_cancel prev))) (outer (t+1) (.inr rfl))
  have long : f.mark b t 30 := Marked.of_long ((f.valid b).bar _ ht) (by omega)

  have cap := c.read_bound mix ix hf hj ab ht long near large atT
  by_cases big : 67*q j < f.w b j
  swap
  · left
    refine ⟨l,?_⟩
    rw [hf.read_row hj.1,hf.period j (hf.isOn.mpr hj.1)]
    exact_mod_cast le_of_not_gt big
  right
  have mark : f.mark b j 65 := Marked.of_long ((f.valid b).bar j hj.1)
    (by unfold Cube.w at big;omega)
  have short : f.mark b j 30 := Marked.weaken (d:=35) mark
  obtain ⟨u,gap,_⟩ := c.unmatched_gap ix hj.1 hj.2 ab
  have bt := (f.valid b).bar _ ht
  unfold Cube.mark at mark
  rw [←(c.after_iff ab).1] at bt mark
  have bj0 : b j = false := by
    by_contra! no
    obtain ⟨i,h⟩ := ab.2.2 j hj.1 (Bool.eq_true_of_not_eq_false no)
    exact hj.2 _ h
  have no_eq (v) (hv : On N v ∧ v ∈ active N (renameBits x a)) :
      ((g.v (renameBits x a)).s v).start ≠ ((f.v b).s t).start := by
    intro e
    have h := ((c.after_iff ab).2 v t).mpr ⟨hv.1,ht,e⟩
    have on := (mem_active.mp hv.2).2
    rw [renameBits,ab.1 _ _ h,atT _ h] at on
    cases e' : b t <;> rw [e'] at on <;> contradiction
  have left : t < j → Cut49.BlocksLeft (nextRoots T hn) (f.v b).w (q j) ((f.v b).s j) := by
    intro lt
    rw [←(c.after_iff ab).1]
    apply Cut49.left_block g ix mix _ gap mark
    intro i hit before
    have act : On N i ∧ i ∈ active N (renameBits x a) := ⟨(mem_active.mp hit).1,hit⟩
    rcases lt_or_gt_of_ne (no_eq i act) with low|high
    · exact ⟨_,_,bt,low,(f.valid b).lt _ _ ht hj.1 lt,wide⟩
    obtain ⟨eq,use⟩ := near.resolve_right (by intro h;omega)
    have hj' : On M (t+1) := by rw [eq];exact hj.1
    have mark' : f.mark b (t+1) 30 := by rwa [eq]
    have off' : ∀ i, MatchSites N M (g.v x) Y i (t+1) → x i = b (t+1) := by
      rw [eq];exact fun i h => (hj.2 i h).elim
    have tail : ((g.v (renameBits x a)).s i).start < ((f.v b).s (t+1)).start := by
      rw [eq];exact gap.left _ act.1 before
    rw [←eq] at use
    exact (use (c.no_hidden mix ix hf ab ht hj' long mark' large (by simp [eq,bj0]) atT
      off' act.1 high tail).2).elim
  have right : j < t → Cut49.BlocksRight (nextRoots T hn) (f.v b).w (q j) ((f.v b).s j) := by
    intro lt
    rw [←(c.after_iff ab).1]
    apply Cut49.right_block g ix mix _ gap mark
    intro i hit after
    have act : On N i ∧ i ∈ active N (renameBits x a) := ⟨(mem_active.mp hit).1,hit⟩
    rcases lt_or_gt_of_ne (no_eq i act) with low|high
    · obtain ⟨eq,use⟩ := near.resolve_left (by intro h;omega)
      rw [←eq] at ht long large atT low
      exact (use (c.no_hidden mix ix hf ab hj.1 ht short long (by simp [bj0]) large
        (fun i h => (hj.2 i h).elim) atT act.1 (gap.right _ act.1 after) low).1).elim
    exact ⟨_,_,bt,(f.valid b).lt _ _ hj.1 ht lt,high,wide⟩
  intro e
  rw [hf.read_row hj.1,hf.period j (hf.isOn.mpr hj.1)]
  have bound := f.blocked_bound mix hj.1 left right (by omega) e
  have update : Function.update b t e = rowBits j d e false := by
    funext u
    by_cases h : u=t
    · rw [h,Function.update_self]
      simp [rowBits,t]
    rw [Function.update_of_ne h]
    simp [b,rowBits,show u ≠ next j (!d) from h,r]
  rw [update] at bound
  exact_mod_cast bound.trans cap
#print axioms short_row
end Contact
end Burnside253.Paths.Track
end

-- Burnside253/ExtraDouble
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! If both incident edges matter, reset their vertices to the old sources.
Each active endpoint of the gap then has a protecting intervening bar. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain live next silent entry site)
open Square (Bar Span)
open GapShield
variable {m n k i j t N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {Y O : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x a b : State} {B : Chain}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

namespace Contact
variable (c : Contact g f x)
include c

private theorem short_between (mix : PairMix T) (ix : Index (nextRoots T hn) N p O) (hf : Records f B)
    (hj : Missing N M (g.v x) Y (j+1)) (bits : MatchBits N M (g.v x) Y a b)
    (ht : On M j) (hu : On M (j+2))
    (l : ¬silent B (j+1) false) (r : ¬silent B (j+1) true)
    (large : b j = true → f.w b j + 31*q j ≤ n*q j + 2)
    (large' : b (j+2) = true → f.w b (j+2) + 31*q (j+2) ≤ n*q (j+2) + 2)
    (off : ∀ i, MatchSites N M (g.v x) Y i j → x i = b j)
    (off' : ∀ i, MatchSites N M (g.v x) Y i (j+2) → x i = b (j+2))
    (lo : 45*q j ≤ ((f.v b).s j).width)
    (up : 45*q (j+2) ≤ ((f.v b).s (j+2)).width)
    (mark : f.mark b (j+1) 45) :
    ∀ y, y (j+1) = false → f.w y (j+1) < 72*q (j+1) := by
  have big : 45*q (j+1) ≤ f.w b (j+1) := Marked.width mark
  obtain ⟨u,gap,_⟩ := c.unmatched_gap ix hj.1 hj.2 bits
  have bj := (f.valid b).bar _ hj.1
  have bt := (f.valid b).bar _ ht
  have bu := (f.valid b).bar _ hu
  rw [←(c.after_iff bits).1] at bj bt bu
  have bj0 : b (j+1) = false := by
    by_contra! no
    obtain ⟨i,h⟩ := bits.2.2 _ hj.1 (Bool.eq_true_of_not_eq_false no)
    exact hj.2 _ h
  have long : f.mark b j 30 := Marked.of_long ((f.valid b).bar _ ht) (by omega)
  have long' : f.mark b (j+2) 30 := Marked.of_long ((f.valid b).bar _ hu) (by omega)
  have lt : f.mark b (j+1) 30 := Marked.of_long ((f.valid b).bar _ hj.1)
    (by unfold Cube.w at big;omega)
  have no_eq (v t) (hv : On N v ∧ v ∈ active N (renameBits x a)) (ht : On M t)
      (off : ∀ i, MatchSites N M (g.v x) Y i t → x i = b t) :
      ((g.v (renameBits x a)).s v).start ≠ ((f.v b).s t).start := by
    intro e
    have h := ((c.after_iff bits).2 v t).mpr ⟨hv.1,ht,e⟩
    have on := (mem_active.mp hv.2).2
    rw [renameBits,bits.1 _ _ h,off _ h] at on
    cases e' : b t <;> rw [e'] at on <;> contradiction
  unfold Cube.mark at mark
  rw [←(c.after_iff bits).1] at mark
  have buffer : Cut49.Buffered (nextRoots T hn) (active N (renameBits x a)) u
      (g.v (renameBits x a)) ((f.v b).s (j+1)) := by
    constructor
    · intro i hit before
      have act : On N i ∧ i ∈ active N (renameBits x a) := ⟨(mem_active.mp hit).1,hit⟩
      rcases lt_or_gt_of_ne (no_eq i j act ht off) with left|right
      · exact ⟨_,_,bt,left,(f.valid b).lt _ _ ht hj.1 (by omega),lo⟩
      exact (l (c.no_hidden mix ix hf bits ht hj.1 long lt large (by simp [bj0]) off
        (fun i h => (hj.2 i h).elim) act.1 right (gap.left _ act.1 before)).2).elim
    · intro i hit after
      have act : On N i ∧ i ∈ active N (renameBits x a) := ⟨(mem_active.mp hit).1,hit⟩
      rcases lt_or_gt_of_ne (no_eq i (j+2) act hu off') with left|right
      · exact (r (c.no_hidden mix ix hf bits hj.1 hu lt long' (by simp [bj0]) large'
          (fun i h => (hj.2 i h).elim) off' act.1 (gap.right _ act.1 after) left).1).elim
      exact ⟨_,_,bu,(f.valid b).lt _ _ hj.1 hu (by omega),right,up⟩
  obtain ⟨small,heavy⟩ := Cut49.buffered_heavy g ix mix _ gap mark buffer
  rw [(c.after_iff bits).1] at heavy
  intro y same
  exact f.blocked_row mix hj.1 (x:=b) small heavy y (same.trans bj0.symm)

theorem short_both (mix : PairMix T) (ix : Index (nextRoots T hn) N p O) (hf : Records f B)
    (hj : Missing N M (g.v x) Y j) (left : ¬silent B j false) (right : ¬silent B j true) :
    ((∃ l r, (entry B j).F l false r ≤ 46*(entry B j).p) ∨
      (∀ l r, (entry B j).F l false r ≤ 72*(entry B j).p)) ∧
    ∀ u v, (entry B j).tag u false v = false := by
  obtain _|j := j
  · exact (Nat.lt_irrefl _ hj.1.1).elim
  have ht : On M j := hf.isOn.mp (of_not_not fun no => left (.inl no))
  have hu : On M (j+2) := hf.isOn.mp (of_not_not fun no => right (.inl no))
  have choice (t) : ∃ l : Bool, (∀ i, MatchSites N M (g.v x) Y i t → x i = l) ∧
      (Missing N M (g.v x) Y t → l = false) := by
    by_cases hit : ∃ i, MatchSites N M (g.v x) Y i t
    · obtain ⟨i,h⟩ := hit
      refine ⟨x i,?_,fun no => (no.2 i h).elim⟩
      intro u hu
      rw [hu.left_unique h (g.valid x).toOrdered]
    · exact ⟨false,fun i h => (hit ⟨i,h⟩).elim,fun _ => rfl⟩
  obtain ⟨l,fl,ol⟩ := choice j
  obtain ⟨r,fr,or'⟩ := choice (j+2)
  let b := Cube.patch (j+1) l false r
  have support (i) (hi : On M i) (on : b i = true) :
      ∃ u, MatchSites N M (g.v x) Y u i := by
    by_contra! miss
    have h : Missing N M (g.v x) Y i := ⟨hi,miss⟩
    simp only [b,Cube.patch,Nat.add_sub_cancel] at on
    split at on
    · contradiction
    split at on
    · next eq => rw [ol (eq ▸ h)] at on; contradiction
    split at on
    · next eq => rw [or' (eq ▸ h)] at on; contradiction
    contradiction
  obtain ⟨a,ab⟩ := MatchBits.of_right f.pin_start support
  have atL : ∀ i, MatchSites N M (g.v x) Y i j → x i = b j := by
    simpa [b,Cube.patch] using fl
  have atR : ∀ i, MatchSites N M (g.v x) Y i (j+2) → x i = b (j+2) := by
    simpa [b,Cube.patch] using fr
  have on := hf.isOn.mpr hj.1
  by_cases missing : f.mark b (j+1) 45
  · have nz := ht.1
    have lo := f.off_wide (b:=b) ht (by simp [b,Cube.patch,show j-1 ≠ j+1 by omega,
      show j-1 ≠ j by omega,show j-1 ≠ j+1+1 by omega]) (by simp [b,Cube.patch])
    have up := f.off_wide (b:=b) hu (by simp [b,Cube.patch]) (by simp [b,Cube.patch,show j+2+1 ≠ j by omega])
    have all := c.short_between mix ix hf hj ab ht hu left right
      (c.room_at ab ht atL) (c.room_at ab hu atR) atL atR lo up missing
    refine ⟨.inr ?_,?_⟩
    · intro z y
      rw [hf.reading _ on,hf.period _ on]
      have w := all (Cube.patch (j+1) z false y) (by simp [Cube.patch])
      exact_mod_cast w.le
    · intro z y
      rw [Bool.eq_false_iff,Ne,hf.tags _ on]
      intro mark
      have w := all (Cube.patch (j+1) z false y) (by simp [Cube.patch])
      have high : 85*q (j+1) ≤ f.w (Cube.patch (j+1) z false y) (j+1) := Marked.width mark
      omega
  have all := hf.untagged hj.1 missing
  rw [show b (j+1) = false by simp [b,Cube.patch]] at all
  refine ⟨.inl ⟨l,r,?_⟩,all⟩
  rw [hf.reading _ on,hf.period _ on]
  have short : f.w b (j+1) < 46*q (j+1) := by
    by_contra! high
    exact missing (Marked.of_long ((f.valid b).bar _ hj.1) high)
  exact_mod_cast short.le

end Contact
end Burnside253.Paths.Track
end
