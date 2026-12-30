module
public import CyclicBase
public import Stage03
public import Stage04
public import Stage06

@[expose] public section

-- Burnside253/SquareBase
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Two marked images and the four possible states of their two bits. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry

structure Span where
  start : ℕ
  width : ℕ
  deriving DecidableEq

def Span.stop (i : Span) : ℕ := i.start + i.width
def Span.reflect (i : Span) (n : ℕ) : Span := ⟨n-i.stop, i.width⟩

structure Vertex (m : ℕ) where
  word : Wd m
  left : Span
  right : Span

variable {m n k : ℕ}

/-- The designated span in W is turned to its corresponding span in W'. -/
def Side (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (p : ℕ) (W W' : Wd m) (I I' : Span) : Prop :=
  ∃ L U R a S X G Y : Wd m, Ready T D L U R a S ∧ Corresponds T D L R S X G Y ∧
    p = a.length ∧ W = L++U++R ∧ W' = X++G++Y ∧
    I.start = L.length ∧ I'.start = X.length ∧
    I.width = U.length ∧ I'.width = G.length

end Burnside253.Paths.Square
end

-- Burnside253/Square
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! A table realization for a square of two marks. No table estimates
are required from the caller, only geometric certificates at the four
edges, one neighbour comparison per fixed bit, order and coverage. -/
namespace Burnside253.Paths

open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (Chain State live site next flat SetB)
open Marks (chain Frame)
open Sweep (len)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}

theorem Neighbors.symm {p q : ℕ} {u v : ℤ} {hn : 1 ≤ n}
    (h : Neighbors T D hn p q u v) : Neighbors T D hn p q v u := by
  rcases h with eq|⟨L,U,R,a,S,X,G,Y,z,j,e,f,r,g,hq,hz,pz,rz,jl,el,lg,rf,b⟩
  · exact .inl eq.symm
  exact .inr ⟨L,U,R,a,S,X,G,Y,z,j,e,f,r,g,hq,hz,pz,rz,jl,el,lg,rf,b.symm⟩

namespace Square

abbrev Diagram (m : ℕ) := Bool → Bool → Vertex m
abbrev Label (m : ℕ) := Marks.Mark (Fin m × Bool)
abbrev Priority (m : ℕ) := Label m → SetB → SetB → Bool

def span (u : Label m) : Span := ⟨u.start,u.width⟩

def Covers (a b : Label m) (v : Vertex m) (u : Label m) : Prop :=
  (v.left = span u ∧ a.line.p = u.line.p) ∨
  (v.right = span u ∧ b.line.p = u.line.p)

/-- The first bit controls the left mark. The nonzero vertices are
the only ones for which additional coverage has to be supplied. -/
structure Data (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 229 ≤ n)
    (a b : Label m) (V : Diagram m) : Prop where
  baseLeft : (V false false).left = span a
  baseRight : (V false false).right = span b
  turnLeft : ∀ j, Side T D a.line.p (V false j).word (V true j).word
    (V false j).left (V true j).left
  turnRight : ∀ i, Side T D b.line.p (V i false).word (V i true).word
    (V i false).right (V i true).right
  nearLeft : ∀ i, Neighbors T D (by omega) a.line.p b.line.p
    (V i false).left.width (V i true).left.width
  nearRight : ∀ j, Neighbors T D (by omega) b.line.p a.line.p
    (V false j).right.width (V true j).right.width
  order : ∀ i j, (V i j).left.start ≤ (V i j).right.start
  cover : ∀ i j, i = true ∨ j = true → ∀ u, u ∈ Marks.selected T (by omega) (V i j).word →
    95*u.line.p < u.width → Covers a b (V i j) u

variable {a b : Label m} {V : Diagram m}

def words (V : Diagram m) (x : State) : Wd m := (V (x 1) (x 2)).word
def starts (V : Diagram m) (x : State) (i : ℕ) : ℕ :=
  if i = 1 then (V (x 1) (x 2)).left.start else (V (x 1) (x 2)).right.start

/-- The two missing-neighbour columns are duplicated by construction.
The free coordinates are chosen solely to realize the four lengths. -/
def leftFrame (V : Diagram m) (t : SetB → SetB → Bool) : Frame where
  leftSelf := 0
  rightSelf := -((V true false).left.width : ℤ)
  leftNeighbour := fun _ => 0
  rightNeighbour := fun i =>
    if i then -((V true true).left.width : ℤ) else (V false true).left.width
  tie := t

def rightFrame (V : Diagram m) (b : Label m) (t : SetB → SetB → Bool) : Frame where
  leftSelf := (V false true).right.width
  rightSelf := 0
  leftNeighbour := fun j =>
    if j then (V true true).right.width else (b.width : ℤ) - (V true false).right.width
  rightNeighbour := fun j => if j then 0 else b.width
  tie := t

def defaultTie : Priority m := fun _ _ _ => false

def frame (V : Diagram m) (a : Label m) (t : Priority m) (u : Label m) : Frame :=
  if u.start = a.start then leftFrame V (t u) else rightFrame V u (t u)

def cells (V : Diagram m) (a b : Label m) (t : Priority m) : Chain :=
  [(leftFrame V (t a)).cell a,(rightFrame V b (t b)).cell b]

theorem chain_eq (V : Diagram m) (t : Priority m) {E : Windows.Roots (Fin m × Bool)}
    {W : Wd m} (two : Marks.all E.family W = [a,b]) :
    chain E W (frame V a t) = cells V a b t := by
  have ord := Marks.ordered E.family W
  rw [two,List.pairwise_cons] at ord
  have lt : a.start < b.start := (ord.1 b (by simp)).1
  simp [chain,two,frame,cells,lt.ne']

theorem left_value (base : (V false false).left = span a)
    (t : SetB → SetB → Bool) (l i j : Bool) :
    (leftFrame V t).F a l i j = ((V i j).left.width : ℤ) := by
  cases l <;> cases i <;> cases j <;>
    simp [leftFrame,Frame.F,Frame.left,Frame.right,base,span]

theorem right_value (base : (V false false).right = span b)
    (t : SetB → SetB → Bool) (i j r : Bool) :
    (rightFrame V b t).F b i j r = ((V i j).right.width : ℤ) := by
  cases i <;> cases j <;> cases r <;>
    simp [rightFrame,Frame.F,Frame.left,Frame.right,base,span]


theorem live_iff {i : ℕ} {t : Priority m} :
    live (cells V a b t) i ↔ i = 1 ∨ i = 2 := by
  simp only [live,cells,List.length_cons,List.length_nil]
  omega

theorem covers_all {hn : 229 ≤ n} (d : Data T D hn a b V)
    (two : Marks.selected T (by omega) (V false false).word = [a,b])
    (i j : Bool) (u : Label m) (hu : u ∈ Marks.selected T (by omega) (V i j).word)
    (long : 95*u.line.p < u.width) : Covers a b (V i j) u := by
  by_cases active : i = true ∨ j = true
  · exact d.cover i j active u hu long
  have ei : i = false := Bool.eq_false_iff.mpr (fun e => active (.inl e))
  have ej : j = false := Bool.eq_false_iff.mpr (fun e => active (.inr e))
  subst i j
  rw [two,List.mem_cons,List.mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact .inl ⟨d.baseLeft,rfl⟩
  · exact .inr ⟨d.baseRight,rfl⟩

theorem all_neighbors {p q : ℕ} {f : Bool → ℕ} {hp : 1 ≤ n}
    (h : Neighbors T D hp p q (f false) (f true)) (i j : Bool) :
    Neighbors T D hp p q (f i) (f j) := by
  cases i <;> cases j
  · exact .inl rfl
  · exact h
  · exact h.symm
  · exact .inl rfl

variable (t : Priority m)

theorem left_cell (base : (V false false).left = span a) (l i j : Bool) :
    (site (cells V a b t) 1 true).F l i j = ((V i j).left.width : ℤ) :=
  left_value base (t a) l i j

theorem right_cell (base : (V false false).right = span b) (i j r : Bool) :
    (site (cells V a b t) 2 true).F i j r = ((V i j).right.width : ℤ) :=
  right_value base (t b) i j r

theorem left_len (base : (V false false).left = span a) (x : State) :
    len (cells V a b t) x 1 = ((V (x 1) (x 2)).left.width : ℤ) :=
  left_cell t base _ _ _

theorem right_len (base : (V false false).right = span b) (x : State) :
    len (cells V a b t) x 2 = ((V (x 1) (x 2)).right.width : ℤ) :=
  right_cell t base _ _ _

theorem left_p : (site (cells V a b t) 1 true).p = a.line.p := rfl
theorem right_p : (site (cells V a b t) 2 true).p = b.line.p := rfl

theorem neighbor {hn : 229 ≤ n} (d : Data T D hn a b V) (i : ℕ) (hi : live (cells V a b t) i)
    (dir l s r r' : Bool) :
    let u := site (cells V a b t) i dir
    Neighbors T D (by omega) u.p u.q (u.F l s r) (u.F l s r') := by
  rcases live_iff.mp hi with rfl|rfl
  · cases dir
    · exact .inl ((left_cell (b:=b) t d.baseLeft r s l).trans
        (left_cell t d.baseLeft r' s l).symm)
    · dsimp only
      rw [left_cell t d.baseLeft,left_cell t d.baseLeft]
      exact all_neighbors (f:=fun j => (V s j).left.width) (d.nearLeft s) r r'
  · cases dir
    · change Neighbors T D _ b.line.p a.line.p
        ((site (cells V a b t) 2 true).F r s l) ((site (cells V a b t) 2 true).F r' s l)
      rw [right_cell t d.baseRight,right_cell t d.baseRight]
      exact all_neighbors (f:=fun j => (V j s).right.width) (d.nearRight s) r r'
    · exact .inl ((right_cell (a:=a) t d.baseRight l s r).trans
        (right_cell t d.baseRight l s r').symm)

theorem ends {hn : 229 ≤ n} (d : Data T D hn a b V) (i : ℕ) (hi : live (cells V a b t) i)
    (dir : Bool) (miss : ¬live (cells V a b t) (next i dir)) :
    flat (site (cells V a b t) i dir) := by
  intro l s
  rcases live_iff.mp hi with rfl|rfl
  · cases dir
    · exact (left_cell (b:=b) t d.baseLeft false s l).trans
        (left_cell t d.baseLeft true s l).symm
    · exact (miss (live_iff.mpr (.inr rfl))).elim
  · cases dir
    · exact (miss (live_iff.mpr (.inl rfl))).elim
    · exact (right_cell (a:=a) t d.baseRight l s false).trans
        (right_cell t d.baseRight l s true).symm


/-- First realize the square on the explicit two-entry list. -/
theorem cells_sheet (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 (V false false).word)
    (two : Marks.selected T (by omega) (V false false).word = [a,b])
    (d : Data T D hn a b V) (t : Priority m) :
    Sheet T D (cells V a b t) (words V) (starts V) hn := by
  have one : live (cells V a b t) 1 := live_iff.mpr (.inl rfl)
  have second : live (cells V a b t) 2 := live_iff.mpr (.inr rfl)
  refine ⟨sel,hx,?_,?_,?_,neighbor t d,(by intro i hi;rcases live_iff.mp hi with rfl|rfl <;> intro f <;> cases f),ends t d,?_,?_⟩
  · intro i hi
    unfold Marks.selected at two
    rcases live_iff.mp hi with rfl|rfl
    · have ha : a ∈ Marks.all (nextRoots T (by omega)).family (V false false).word := by
        rw [two]; simp
      rw [left_p,left_len t d.baseLeft]
      simp only [zero,d.baseLeft,span]
      exact_mod_cast (Marks.mem_iff.mp ha).bounds.2.2
    · have hb : b ∈ Marks.all (nextRoots T (by omega)).family (V false false).word := by
        rw [two]; simp
      rw [right_p,right_len t d.baseRight]
      simp only [zero,d.baseRight,span]
      exact_mod_cast (Marks.mem_iff.mp hb).bounds.2.2
  · intro x y eq
    unfold words
    rw [eq _ one,eq _ second]
  · intro x i hi
    rcases live_iff.mp hi with rfl|rfl
    · obtain ⟨L,U,R,q,S,X,G,Y,ready,corr,p,wi,wo,si,so,li,lo⟩ := d.turnLeft (x 2)
      refine ⟨L,U,R,q,S,X,G,Y,ready,corr,p,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [words,starts,left_len t d.baseLeft,wi,wo,si,so,li,lo]
    · obtain ⟨L,U,R,q,S,X,G,Y,ready,corr,p,wi,wo,si,so,li,lo⟩ := d.turnRight (x 1)
      refine ⟨L,U,R,q,S,X,G,Y,ready,corr,p,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [words,starts,right_len t d.baseRight,wi,wo,si,so,li,lo]
  · intro x i hi
    rcases live_iff.mp hi with rfl|rfl
    · exact d.order (x 1) (x 2)
    · exact le_rfl
  · intro x u hu long
    rcases covers_all d two (x 1) (x 2) u hu long with ⟨eq,p⟩|⟨eq,p⟩
    · refine ⟨1,one,congrArg Span.start eq,p,?_⟩
      rw [left_len t d.baseLeft,eq]; rfl
    · refine ⟨2,second,congrArg Span.start eq,p,?_⟩
      rw [right_len t d.baseRight,eq]; rfl

/-- The real list obtained from the initial word is used here. The tie
priority is arbitrary and can be replaced by the word-defined one. -/
theorem sheet (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 (V false false).word)
    (two : Marks.selected T (by omega) (V false false).word = [a,b])
    (d : Data T D hn a b V) (t : Priority m) :
    Sheet T D (chain (nextRoots T (by omega)) (V false false).word (frame V a t))
      (words V) (starts V) hn := by
  rw [chain_eq V t two]
  exact cells_sheet hn sel hx two d t

/-- Existential form with the same interface as the isolated case. -/
theorem realize (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    {W : Wd m} (hx : Strip T D 84 W)
    (two : Marks.selected T (by omega) W = [a,b])
    (d : Data T D hn a b V) (base : W = (V false false).word) :
    ∃ (f : Label m → Frame), ∃ w s,
      Sheet T D (chain (nextRoots T (by omega)) W f) w s hn ∧ W = w zero := by
  subst W
  exact ⟨frame V a defaultTie,words V,starts V,sheet hn sel hx two d defaultTie,rfl⟩

theorem output (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 (V false false).word)
    (two : Marks.selected T (by omega) (V false false).word = [a,b])
    (d : Data T D hn a b V) (t : Priority m) :
    ∃ B, Orbit T D hn (V false false).word B ∧ Strip T D 44 B ∧
      Connected T D (n-40) (V false false).word B := by
  have g := sheet hn sel hx two d t
  exact ⟨_,⟨_,_,_,g,rfl,rfl⟩,⟨g.can _,g.models.output (by omega)⟩,g.trajectory⟩

end Square
end Burnside253.Paths
end

-- Burnside253/Isolated
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Isolated marks. No assumption on the behaviour of fresh marks
is required for a word with at most one input mark. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (Chain State live site)
open Sweep (len)
open Marks (chain Frame)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a L U R S X G Y : Wd m} {F : Roots (Fin m × Bool)}
    {u : Marks.Mark (Fin m × Bool)}

/-- A distinct long mark has to reach into a flank, outside the
maximal corresponding reading. Both flanks here allow 63 periods. -/
theorem central (left : Fits F.set 126 X) (right : Fits F.set 126 Y)
    {y : Line (Fin m × Bool)} (cy : F.family.current y)
    (run : Run (X++G++Y) y X.length (X.length+G.length))
    (size : 11*y.p ≤ G.length)
    (hu : u ∈ Marks.all F.family (X++G++Y)) (long : 74*u.line.p ≤ u.width) :
    u.start = X.length ∧ u.width = G.length ∧ u.line.p = y.p := by
  have h := Marks.mem_iff.mp hu
  have hp := u.line.pos
  have hq := y.pos
  have big := h.long
  have tail := tail_bound_at (d:=63) (P:=X++G) right _ _ _ h.current h.run
  rw [List.length_append] at tail
  have pre : X.length ≤ u.start+63*u.line.p ∨ u.stop ≤ u.start+63*u.line.p := by
    by_cases e : u.start ≤ X.length
    · have rd : Reads X u.line u.start (min X.length u.stop) := by
        refine ⟨by have := h.run.order;omega,by omega,?_⟩
        intro i l r
        have z := h.run.at_pos i l (by omega)
        rw [List.append_assoc,List.getElem?_append_left (show i < X.length by omega)] at z
        exact z
      have := Marks.reading_fit left h.current rd
      omega
    · omega
  unfold Marks.Mark.width at long ⊢
  rcases le_total X.length u.start with st|st
  · by_cases e : u.stop ≤ X.length+G.length
    · obtain ⟨eq,l,r⟩ := no_cover h.current cy h.run run.toReads (by omega)
        (by omega) st e (by intro;omega)
      exact ⟨l.symm,by omega,by rw [eq]⟩
    · by_cases lt : X.length < u.start
      · have := (run.ordered_overlap h.run cy h.current lt (by omega)).2.1
        omega
      · have := no_cover cy h.current run h.run.toReads (by omega)
          (by omega) (by omega) (by omega) (by intro;omega)
        omega
  · by_cases e : X.length+G.length ≤ u.stop
    · obtain ⟨eq,l,r⟩ := no_cover cy h.current run h.run.toReads (by omega)
        (by omega) st e (by intro;omega)
      exact ⟨l,by omega,by rw [eq]⟩
    · by_cases lt : u.start < X.length
      · have := (h.run.ordered_overlap run h.current cy lt (by omega)).1
        omega
      · have := no_cover h.current cy h.run run.toReads (by omega)
          (by omega) (by omega) (by omega) (by intro;omega)
        omega

theorem alone (eq : Marks.all F.family (L++U++R) = [u]) (st : u.start = L.length)
    (sp : u.stop = L.length+U.length) :
    Fits F.set 106 L ∧ Fits F.set 106 R := by
  constructor
  · intro b hb V sub fr
    by_contra! bad
    obtain ⟨P,Q,e⟩ := sub
    have full : L++U++R = P++V++(Q++U++R) := by rw [← e];simp [List.append_assoc]
    obtain ⟨v,hv,_,le,_⟩ := Marks.cover hb fr full (by omega)
    rw [eq,List.mem_singleton] at hv
    subst v
    have p := congrArg List.length e
    simp only [List.length_append] at p
    omega
  · intro b hb V sub fr
    by_contra! bad
    obtain ⟨P,Q,e⟩ := sub
    have full : L++U++R = (L++U++P)++V++Q := by rw [← e];simp [List.append_assoc]
    obtain ⟨v,hv,_,_,le,_⟩ := Marks.cover hb fr full (by omega)
    rw [eq,List.mem_singleton] at hv
    subst v
    simp only [List.length_append] at le
    omega

theorem Ready.flanks (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y)
    {q : ℕ} (left : Fits (nextRoots T h.pos).set q L)
    (right : Fits (nextRoots T h.pos).set q R) :
    Fits (nextRoots T h.pos).set (q+20) X ∧ Fits (nextRoots T h.pos).set (q+20) Y := by
  obtain ⟨_,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,_⟩ := g
  have ax := selected_axioms h.pos sel
  have short {Z} (hz : ((setData T D).toTower.ctxS (k+1) 10).Side Z) :
      Fits (nextRoots T h.pos).set 20 Z := by
    rw [nextRoots_ctx T D h.pos sel]
    intro b hb W sub fr
    have := ax.runs hz hb fr sub
    change W.length < 10*b.length at this
    omega
  have ld := short ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := short ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  have l : Fits (nextRoots T h.pos).set q L' :=
    left.infix ⟨[],d₁,by simp [cut.hL]⟩
  have r : Fits (nextRoots T h.pos).set q R' :=
    right.infix ⟨e₂,[],by simp [cut.hR]⟩
  exact ⟨(l.append ld).infix ⟨[],P,by rw [List.nil_append,hp]⟩,
    ((re.append r).infix ⟨Q,[],by rw [List.append_nil,hq]⟩).mono (by omega)⟩

theorem Ready.central (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y)
    (left : Fits (nextRoots T h.pos).set 106 L)
    (right : Fits (nextRoots T h.pos).set 106 R)
    (hu : u ∈ Marks.all (nextRoots T h.pos).family (X++G++Y)) (long : 74*u.line.p ≤ u.width) :
    u.start = X.length ∧ u.width = G.length ∧ u.line.p = a.length := by
  have e := nextRoots_ctx T D h.pos sel
  obtain ⟨_,_,big,fg⟩ := h.cost sel g
  obtain ⟨y,cy,per,run⟩ := run_of_maxOcc e g.1
    ((at_root sel h.pos).mpr (h.root.inverse le_rfl)) fg
  rw [FreeGroup.invRev_length] at per
  have sides := h.flanks sel g left right
  obtain ⟨s,b,p⟩ := Paths.central sides.1 sides.2 cy run (by omega) hu long
  exact ⟨s,b,p.trans per⟩

namespace Single
def frame (M : ℕ) (v : Marks.Mark (Fin m × Bool)) : Frame :=
  ⟨0,-(M:ℤ),fun _ => 0,fun b => if b then -(M:ℤ) else (v.width:ℤ),fun _ _ => false,false,fun _ _ _ => false⟩

theorem frame_value (M : ℕ) (v : Marks.Mark (Fin m × Bool)) (l b r : Bool) :
    (frame M v).F v l b r = if b then (M:ℤ) else v.width := by
  cases l <;> cases b <;> cases r <;> simp [frame,Marks.Frame.F,Marks.Frame.left,Marks.Frame.right]

def words (A B : Wd m) (x : State) : Wd m := if x 1 then B else A
def starts (i j : ℕ) (x : State) (_ : ℕ) : ℕ := if x 1 then j else i

variable (M : ℕ)
theorem live_iff {i : ℕ} :
    live [(frame M u).cell u] i ↔ i = 1 := by
  simp only [live,List.length_cons,List.length_nil];omega

theorem cell (d l b r : Bool) :
    (site [(frame M u).cell u] 1 d).F l b r = if b then (M:ℤ) else u.width := by
  have he : Descending.entry [(frame M u).cell u] 1 = (frame M u).cell u := by
    rw [Descending.entry,dite_eq_left ((live_iff M).mpr rfl)]
    rfl
  unfold Descending.site
  rw [he]
  cases d
  · exact frame_value _ _ r b l
  · exact frame_value _ _ l b r

theorem period : (site [(frame M u).cell u] 1 true).p = u.line.p := by
  unfold Descending.site
  simp only [Descending.entry,dite_eq_left ((live_iff (u:=u) M).mpr rfl)]
  rfl

theorem sheet (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 (L++U++R))
    (one : Marks.all (nextRoots T (by omega)).family (L++U++R) = [u])
    (st : u.start = L.length) (sp : u.stop = L.length+U.length) (per : u.line.p = a.length)
    (h : Ready T D L U R a S) (g : Corresponds T D L R S X G Y) :
    Sheet T D [(frame G.length u).cell u] (words (L++U++R) (X++G++Y))
      (starts L.length X.length) hn := by
  have wid : u.width = U.length := by unfold Marks.Mark.width;omega
  have sides := alone one st sp
  have hit : u ∈ Marks.all (nextRoots T (by omega)).family (L++U++R) := by rw [one];simp
  refine ⟨sel,hx,?_,?_,?_,?_,(by intro i hi;obtain rfl := (live_iff _).mp hi; intro e;cases e),?_,?_,?_⟩
  · intro i hi
    obtain rfl := (live_iff _).mp hi
    rw [period,len,cell]
    exact_mod_cast (Marks.mem_iff.mp hit).bounds.2.2
  · intro x y e
    unfold words;rw [e 1 ((live_iff _).mpr rfl)]
  · intro x i hi
    obtain rfl := (live_iff _).mp hi
    refine ⟨L,U,R,a,S,X,G,Y,h,g,(period _).trans per,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [words,starts,len,cell,wid]
  · intro i hi d l b r r'
    obtain rfl := (live_iff _).mp hi
    exact Or.inl ((cell _ _ _ _ _).trans (cell _ _ _ _ _).symm)
  · intro i hi d _ l b
    obtain rfl := (live_iff _).mp hi
    exact (cell _ _ _ _ _).trans (cell _ _ _ _ _).symm
  · intro x i _
    exact le_rfl
  · intro x v hv long
    refine ⟨1,(live_iff _).mpr rfl,?_⟩
    rw [period,len,cell]
    unfold words at hv
    unfold starts
    cases b : x 1
    · simp only [b,Bool.false_eq_true,↓reduceIte,one,List.mem_singleton] at hv
      subst v
      simp [st]
    · simp only [b,↓reduceIte] at hv
      obtain ⟨l,w,p⟩ := h.central sel g sides.1 sides.2 hv (by omega)
      simp [l,w,p,per]
end Single

/-- The selected mark itself always supplies the complete input for
the two-triangle construction. -/
theorem ready_of_mark {W : Wd m} (hn : 146 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 W) (hit : u ∈ Marks.selected T (by omega) W) :
    ∃ L U R a S, W = L++U++R ∧ u.start = L.length ∧ u.stop = L.length+U.length ∧
      u.line.p = a.length ∧ Ready T D L U R a S := by
  obtain ⟨L,U,R,a,eq,st,sp,_,ha,per,fr,hm,big⟩ :=
    Marks.literal (nextRoots_ctx T D (by omega) sel) hit
  have rt := (at_root sel (by omega)).mp ha
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot rt.prim.length_pos fr
  have bound := hx.2 a (by rw [← rt_eq T D];exact ha) U ⟨L,R,eq.symm⟩ fr
  rw [Nat.add_mul] at bound
  have aux := Nat.mul_le_mul_right a.length hn
  have p : U <+: (List.replicate n (a.rotate j)).flatten := by
    apply S44b.prefix_pow_comparable pre (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate]
    omega
  obtain ⟨S,h⟩ := p
  refine ⟨L,U,R,_,S,eq,st.symm,sp.symm,?_,
    ⟨by rw [← eq];exact hx.1,rt.rotate (by omega) le_rfl j,hm,h,?_,?_⟩⟩ <;>
    rw [List.length_rotate] <;> omega

theorem empty_sheet {W : Wd m} (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 W) (nil : Marks.selected T (by omega) W = []) :
    Sheet T D [] (fun _ => W) (fun _ _ => 0) hn := by
  have empty : ∀ j, ¬live [] j := by simp [live]; omega
  refine ⟨sel,hx,fun j a => (empty j a).elim,fun _ _ _ => rfl,fun _ j a => (empty j a).elim,
    fun j a => (empty j a).elim,fun j a => (empty j a).elim,fun j a => (empty j a).elim,fun _ _ _ => le_rfl,?_⟩
  intro x v hit
  unfold Marks.selected at nil
  rw [nil] at hit;contradiction

/-- No geometric hypothesis on the family. This constructs its
two states or the unique state directly from the word. -/
theorem isolated {W : Wd m} (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 W) (small : (Marks.selected T (by omega) W).length ≤ 1) :
    ∃ (f : Marks.Mark (Fin m × Bool) → Frame), ∃ w s,
      Sheet T D (chain (nextRoots T (by omega)) W f) w s hn ∧ W = w zero := by
  unfold Marks.selected at small
  cases eq : Marks.all (nextRoots T (by omega)).family W with
  | nil =>
    refine ⟨Single.frame 0,fun _ => W,fun _ _ => 0,?_,rfl⟩
    rw [chain,eq,List.map_nil]
    exact empty_sheet hn sel hx eq
  | cons v c =>
    rw [eq,List.length_cons] at small
    have ec : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst c
    have hit : v ∈ Marks.selected T (by omega) W := by unfold Marks.selected;rw [eq];simp
    obtain ⟨L,U,R,a,S,rfl,st,sp,p,h⟩ := ready_of_mark (by omega) sel hx hit
    obtain ⟨X,G,Y,g⟩ := h.exists_corresponding sel
    refine ⟨Single.frame G.length,Single.words (L++U++R) (X++G++Y),
      Single.starts L.length X.length,?_,rfl⟩
    rw [chain,eq,List.map_cons,List.map_nil]
    exact Single.sheet hn sel hx eq st sp p h g

theorem isolated_output {W : Wd m} (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 W) (small : (Marks.selected T (by omega) W).length ≤ 1) :
    ∃ B, Orbit T D hn W B ∧ Strip T D 44 B ∧ Connected T D (n-40) W B := by
  obtain ⟨_,_,_,g,e⟩ := isolated hn sel hx small
  refine ⟨_,⟨_,_,_,g,e,rfl⟩,⟨g.can _,g.models.output (by omega)⟩,?_⟩
  conv => lhs; rw [e]
  exact g.trajectory

end Burnside253.Paths
end

-- Burnside253/ReverseEdge
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a b L P V Q R U S X G Y : Wd m}

theorem Ready.left_change_plus (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y) :
    ∃ y z l c d, y.p = a.length ∧
      LeftChange (nextRoots T h.pos).family (L++U++R) (X++G++Y) y z
        L.length (L.length+U.length) l c d ∧
      Run (X++G++Y) z X.length (X.length+G.length) ∧ X.length ≤ c ∧ c < X.length+10*z.p ∧ d ≤ X.length+G.length := by
  have ax := selected_axioms h.pos sel
  have ha := (at_root sel h.pos).mpr h.root
  have e := nextRoots_ctx T D h.pos sel
  obtain ⟨y,hy,py,ry⟩ := run_of_maxOcc e h.maximal ha
    ⟨n,(show U <+: _ from ⟨S,h.eq⟩).isInfix⟩
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := g
  obtain ⟨_,_,lp,_,len,fg⟩ := h.margins sel cut hp hq hm
  obtain ⟨z,hz,pz,rz⟩ := run_of_maxOcc e hm ((at_root sel h.pos).mpr (h.root.inverse le_rfl)) fg
  rw [FreeGroup.invRev_length] at pz
  have hd : Sec72.Free (nextRoots T h.pos).set 10 d₁ := by
    rw [e]; exact ax.side_runs d₁ ⟨_,_,_,cut.triD,.inl rfl⟩
  have hd' : Sec72.Free (nextRoots T h.pos).set 10 d₃ := by
    rw [e]; exact ax.side_runs d₃ ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have w : X++(P++V++Q)++Y = L'++d₃++(V++Q++Y) := by
    rw [hp];simp only [List.append_assoc]
  have pl := congrArg List.length hp
  simp only [List.length_append] at pl rz
  refine ⟨y,z,L'.length,L'.length+d₃.length,L'.length+d₃.length+V.length,py,
    ⟨ry,rz.restrict (by omega) (by omega) (by omega),hy,hz,py.trans pz.symm,
      ?_,by omega,?_,?_,?_,by omega,?_⟩,by simpa only [List.length_append] using rz,?_⟩
  · rw [cut.hL,List.length_append]; omega
  · intro i hi
    rw [w,cut.hL]
    simp only [List.append_assoc,List.getElem?_append_left hi]
  · simp only [cut.hL,List.length_append,List.append_assoc (L'++d₁)]
    exact side_of_free _ hd _ _
  · rw [w];exact side_of_free _ hd' _ _
  · intro t ht rd
    have := (rz.contains rd (by omega) (by omega)).1
    omega
  · simp only [List.length_append]; omega

open FreeGroup (invRev)
theorem reverse_occ (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (h : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R) :
    ((setData T D).toTower.ctxS (k+1) 10).MaxOcc (invRev R) (invRev U) (invRev L) := by
  have t := (selected_axioms hn sel).maxOcc_winv h
  change ((setData T D).toTower.ctxS (k+1) 10).MaxOcc (winv TowerGlue.linv R)
    (winv TowerGlue.linv U) (winv TowerGlue.linv L) at t
  simpa only [TowerGlue.winv_linv] using t

theorem Ready.mirror_edge (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) :
    Ready T D (invRev R) (invRev U) (invRev L) ((invRev a).rotate S.length) (invRev S) := by
  have ri := h.root.inverse le_rfl
  refine ⟨?_,ri.rotate h.pos le_rfl _,reverse_occ h.pos sel h.maximal,?_,?_,?_⟩
  · simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl h.can
  · rw [← L515.pow_rotate ri.prim.length_pos,← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,
      ← FreeGroup.invRev_length (L₁:=S),List.rotate_append_length_eq]
  · simpa only [List.length_rotate,FreeGroup.invRev_length] using h.large
  · simpa only [List.length_rotate,FreeGroup.invRev_length] using h.room

theorem Corresponds.mirror_edge (h : Corresponds T D L R S X G Y)
    (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    Corresponds T D (invRev R) (invRev L) (invRev S) (invRev Y) (invRev G) (invRev X) := by
  obtain ⟨hm,L',d₁,d₂,d₃,V',e₁,e₂,e₃,R',P',Q',cut,hp,hq,rfl⟩ := h
  refine ⟨reverse_occ hn sel hm,invRev R',invRev e₂,invRev e₁,invRev e₃,
    invRev V',invRev d₂,invRev d₁,invRev d₃,invRev L',invRev Q',invRev P',?_,?_,?_,?_⟩
  · refine ⟨by rw [cut.hR,FreeGroup.invRev_append],by rw [cut.hL,FreeGroup.invRev_append],
      by rw [cut.hv]; simp only [FreeGroup.invRev_append,List.append_assoc],?_,?_,?_,?_⟩
    · have e := cut.hres
      change (setData T D).can k _ = _ at e ⊢
      rw [setData_can_of_le T D le_rfl] at e ⊢
      have hh := congrArg invRev e
      rw [← T.ih7 k le_rfl] at hh
      simpa only [FreeGroup.invRev_append,List.append_assoc] using hh
    · intro bad
      apply cut.hne
      simpa using congrArg invRev bad
    · exact (setData T D).toTower.tri_invRev (i:=k) (by simp) cut.triE
    · exact (setData T D).toTower.tri_invRev (i:=k) (by simp) cut.triD
  · simpa only [FreeGroup.invRev_append] using congrArg invRev hq
  · simpa only [FreeGroup.invRev_append] using congrArg invRev hp
  · simp only [FreeGroup.invRev_append,List.append_assoc]
end Burnside253.Paths
end

-- Burnside253/SpanRun
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Intervals with an actual active run, including those shorter than
the 52-period threshold at which an input mark is recorded. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Wd m} {I J K M : Span} {F : Roots (Fin m × Bool)}

@[simp] theorem Span.width_reflect (I : Span) (N : ℕ) : (I.reflect N).width = I.width := rfl

theorem Span.eq (st : I.start = J.start) (wd : I.width = J.width) : I = J := by
  cases I; cases J; simp_all

theorem Span.refl_twice {N : ℕ} (h : I.stop ≤ N) : (I.reflect N).reflect N = I := by
  refine Span.eq ?_ rfl
  simp only [Span.reflect,Span.stop] at *
  omega

theorem Span.end_refl {N : ℕ} (h : I.stop ≤ N) : (I.reflect N).stop = N-I.start := by
  simp only [Span.reflect,Span.stop] at *
  omega

def Bar (F : Roots (Fin m × Bool)) (A : Wd m) (p : ℕ) (I : Span) : Prop :=
  (10*p ≤ I.width ∧ Closed F A I.start I.stop) ∧
  ∃ x, F.family.current x ∧ x.p = p ∧ Run A x I.start I.stop

theorem Bar.large (h : Bar F A p I) : 10*p ≤ I.width := h.1.1
theorem Bar.protected (h : Bar F A p I) : Closed F A I.start I.stop := h.1.2

theorem Bar.of_long {x : Line (Fin m × Bool)} (len : 11*p ≤ I.width)
    (hx : F.family.current x) (px : x.p = p) (r : Run A x I.start I.stop) :
    Bar F A p I :=
  ⟨⟨by omega,Closed.of_long hx r (by unfold Span.stop;omega)⟩,x,hx,px,r⟩

theorem Bar.of_clean {x : Line (Fin m × Bool)} {a : ℕ} (hx : F.family.current x)
    (px : x.p = p) (r : Run A x I.start I.stop) (l : I.start ≤ a) (t : a+10*p ≤ I.stop)
    (c : x.clean a) : Bar F A p I :=
  ⟨⟨by unfold Span.stop at t;omega,Closed.of_clean hx r l (by omega) c⟩,x,hx,px,r⟩

def Rich (F : Roots (Fin m × Bool)) (A : Wd m) (p : ℕ) (I : Span) : Prop :=
  ∃ x, F.family.current x ∧ x.p=p ∧ Run A x I.start I.stop ∧ x.rich45 I.start I.stop

theorem Rich.hit (h : Rich F A p I) :
    ∃ u ∈ Marks.all F.family A, u.line.p = p ∧ I = ⟨u.start,u.width⟩ := by
  obtain ⟨x,cur,rfl,r,rich45⟩ := h
  refine ⟨⟨x,I.start,I.stop⟩,Marks.mem_iff.mpr ⟨cur,r,rich45⟩,rfl,?_⟩
  refine Span.eq rfl ?_
  simp [Marks.Mark.width,Span.stop]

theorem Rich.width (h : Rich F A p I) : 45*p ≤ I.width := by
  obtain ⟨x,_,rfl,_,a,lo,hi,_⟩ := h
  unfold Span.stop at hi
  omega

theorem Bar.rich45 (h : Bar F A p I) (big : 52*p ≤ I.width) : Rich F A p I := by
  obtain ⟨_,x,cur,rfl,r⟩ := h
  exact ⟨x,cur,rfl,r,x.rich45_of_long (Nat.add_le_add_left big _)⟩

theorem Bar.bound (h : Bar F A p I) : I.stop ≤ A.length := by
  obtain ⟨_,x,_,_,r⟩ := h
  exact r.bound

theorem Bar.pos (h : Bar F A p I) : 0 < p := by
  obtain ⟨_,x,_,rfl,_⟩ := h
  exact x.pos

theorem Bar.hit (h : Bar F A p I) (long : 52*p ≤ I.width) :
    ∃ u ∈ Marks.all F.family A, u.line.p = p ∧ I = ⟨u.start,u.width⟩ := by
  obtain ⟨_,x,cur,rfl,r⟩ := h
  refine ⟨⟨x,I.start,I.stop⟩,Marks.mem_iff.mpr ⟨cur,r,x.rich45_of_long (Nat.add_le_add_left long _)⟩,rfl,?_⟩
  refine Span.eq rfl ?_
  simp [Marks.Mark.width,Span.stop]

theorem Bar.inject (h : Bar F A p I) (g : Bar F A q J) (st : I.start = J.start) :
    I = J ∧ p = q := by
  obtain ⟨⟨l,a⟩,x,cx,rfl,r⟩ := h
  obtain ⟨⟨l',b⟩,y,cy,rfl,ry⟩ := g
  have e : I.stop = J.stop := by
    rcases le_total I.stop J.stop with le|le
    · exact (a cy ry.toReads st.ge le).2
    · exact (b cx r.toReads st.le le).2.symm
  have same : x = y := by
    by_contra ne
    have mt : Match x y I.start I.width := by simpa only [Span.stop,Nat.add_sub_cancel_left] using r.common ry.toReads le_rfl st.ge le_rfl e.le
    have := (overlap cx cy ne mt).2.1
    unfold Span.stop at e
    omega
  unfold Span.stop at e
  exact ⟨Span.eq st (by omega),by rw [same]⟩

theorem Bar.order (h : Bar F A p I) (g : Bar F A q J) (st : I.start < J.start) :
    I.stop < J.stop := by
  obtain ⟨_,x,cx,_,r⟩ := h
  by_contra! bad
  exact st.ne (g.protected cx r.toReads st.le bad).1
variable {hn : 1 ≤ n}
theorem Bar.mirror (h : Bar (nextRoots T hn) A p I) (sel : D.Rel = Selection.nextRel T k) :
    Bar (nextRoots T hn) (invRev A) p (I.reflect A.length) := by
  obtain ⟨lg,x,cx,rfl,r⟩ := h
  have eq := nextRoots_ctx T D hn sel
  obtain ⟨L,U,R,b,e,l,u,hb,per,fr,occ⟩ := split_closed eq cx r lg.2
  have ht := ((at_root sel hn).mp hb).inverse le_rfl
  obtain ⟨y,cy,py,run⟩ := run_of_maxOcc eq (reverse_occ hn sel occ)
    ((at_root sel hn).mpr ht) (fracPower_invRev fr)
  rw [FreeGroup.invRev_length,per] at py
  have cl : Closed _ _ _ _ := Closed.of_maxOcc eq (reverse_occ hn sel occ)
  have a : (I.reflect A.length).start = (invRev R).length := by
    rw [FreeGroup.invRev_length]
    simp only [Span.reflect,Span.stop,e,List.length_append,l,u];omega
  refine ⟨⟨lg.1,?_⟩,y,cy,py,?_⟩ <;>
    rw [Span.stop,a,Span.width_reflect,← u,e,FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc]
  · simpa only [Closed,FreeGroup.invRev_length] using @cl
  · simpa only [FreeGroup.invRev_length] using run

theorem Side.mirror (h : Side T D p A B I J) (sel : D.Rel = Selection.nextRel T k) :
    Side T D p (invRev A) (invRev B) (I.reflect A.length) (J.reflect B.length) := by
  obtain ⟨L,U,R,a,S,X,G,Y,t,g,rfl,rfl,rfl,l,x,u,w⟩ := h
  refine ⟨_,_,_,_,_,_,_,_,t.mirror_edge sel,g.mirror_edge t.pos sel,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [List.length_rotate,FreeGroup.invRev_length,FreeGroup.invRev_append,
      List.append_assoc,List.length_append,Span.reflect,Span.stop,l,x,u,w] <;> omega

theorem Side.bars (h : Side T D p A B I J) (sel : D.Rel = Selection.nextRel T k) (hn : 1 ≤ n) :
    Bar (nextRoots T hn) A p I ∧ Bar (nextRoots T hn) B p J := by
  obtain ⟨L,U,R,a,S,X,G,Y,t,g,rfl,rfl,rfl,l,x,u,w⟩ := h
  obtain ⟨y,z,_,_,_,py,change,newRun,_⟩ := t.left_change_plus sel g
  refine ⟨⟨⟨by rw [u];exact t.large,?_⟩,_,change.oldCurrent,py,?_⟩,
    Bar.of_long (by rw [w];exact (t.cost sel g).2.2.1) change.newCurrent (change.lengthEq.symm.trans py) ?_⟩
  · rw [Span.stop,l,u];exact Closed.of_maxOcc (nextRoots_ctx T D hn sel) t.maximal
  · rw [Span.stop,l,u]; exact change.old
  · rw [Span.stop,x,w]; exact newRun

theorem Side.can (h : Side T D p A B I J) : B ∈ T.Can k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,g,_,_,rfl,_⟩ := h
  rw [← g.result]
  exact T.toTower.can_mem _ le_rfl _

theorem Side.cost (h : Side T D p A B I J) (sel : D.Rel = Selection.nextRel T k) :
    n*p+2 ≤ I.width+J.width+20*p ∧ I.width+J.width+2 ≤ n*p+20*p := by
  obtain ⟨_,_,_,_,_,_,_,_,t,g,rfl,_,_,_,_,u,w⟩ := h
  rw [u,w]; exact ⟨(t.cost sel g).1,(t.cost sel g).2.1⟩
theorem Bar.turn (h : Bar (nextRoots T hn) A p I) (sel : D.Rel = Selection.nextRel T k)
    (can : A ∈ T.Can k) (room : I.width+31*p ≤ n*p+2) :
    ∃ B J, Side T D p A B I J := by
  have pos := h.pos
  obtain ⟨lg,x,cx,rfl,r⟩ := h
  obtain ⟨L,U,R,b,e,l,u,hb,per,fr,occ⟩ := split_closed (nextRoots_ctx T D hn sel) cx r lg.2
  have rt := (at_root sel hn).mp hb
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot rt.prim.length_pos fr
  have pref : U <+: (List.replicate n (b.rotate j)).flatten := by
    apply S44b.prefix_pow_comparable pre (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate,per,u];omega
  obtain ⟨S,pow⟩ := pref
  have t : Ready T D L U R (b.rotate j) S :=
    ⟨e ▸ can,rt.rotate hn le_rfl j,occ,pow,by rw [List.length_rotate,per,u];exact lg.1,
      by rw [List.length_rotate,per,u];exact room⟩
  obtain ⟨X,G,Y,g⟩ := t.exists_corresponding sel
  exact ⟨_,⟨X.length,G.length⟩,_,_,_,_,_,_,_,_,t,g,by rw [List.length_rotate,per],
    e,rfl,l.symm,rfl,u.symm,rfl⟩

end Burnside253.Paths.Square
end

-- Burnside253/SpanCover
section
-- SPDX-License-Identifier: GPL-3.0-only




/-!
Coverage through one or two turns. A long reading other than the
turned image pulls back to the input with a loss below 21 periods.
Reflecting the configuration treats the opposite flank without
constructing an inverse turn.
-/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)

variable {m n k p q r t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B : Wd m} {I J I' J' M : Span} {F : Roots (Fin m × Bool)}
    {a b u : Label m} {v : Vertex m} {hn : 1 ≤ n}

def Full (F : Roots (Fin m × Bool)) (A : Wd m) (p q : ℕ) (I J : Span) (t : ℕ) : Prop :=
  ∀ {r : ℕ} {M : Span}, Bar F A r M → t*r < M.width →
    (M = I ∧ r = p) ∨ (M = J ∧ r = q)

theorem Full.first (two : Marks.all F.family A = [a,b]) :
    Full F A a.line.p b.line.p (span a) (span b) 52 := by
  intro r M bar big
  obtain ⟨z,hz,hp,eq⟩ := bar.hit big.le
  rw [two,List.mem_cons,List.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact .inl ⟨eq,hp.symm⟩
  · exact .inr ⟨eq,hp.symm⟩

theorem Full.mono {s : ℕ} (h : Full F A p q I J t) (le : t ≤ s) :
    Full F A p q I J s :=
  fun {_ _} bar big => h bar (lt_of_le_of_lt (Nat.mul_le_mul_right _ le) big)

theorem marked_bar (hu : u ∈ Marks.all F.family A) :
    Bar F A u.line.p (span u) := by
  have g := Marks.mem_iff.mp hu
  have wd := g.bounds.2.2
  have stop : (span u).stop = u.stop := by
    have := g.run.order
    simp only [span,Span.stop,Marks.Mark.width]; omega
  refine Bar.of_long (by change 11*u.line.p ≤ u.width;omega) g.current rfl ?_
  rw [stop]; exact g.run

theorem Full.covers (h : Full F v.word a.line.p b.line.p v.left v.right 95)
    (hu : u ∈ Marks.all F.family v.word) (long : 95*u.line.p < u.width) : Covers a b v u := by
  rcases h (marked_bar hu) long with ⟨eq,per⟩|⟨eq,per⟩
  · exact .inl ⟨eq.symm,per.symm⟩
  · exact .inr ⟨eq.symm,per.symm⟩

theorem Full.mirror (h : Full (nextRoots T hn) A p q I J t)
    (sel : D.Rel = Selection.nextRel T k) :
    Full (nextRoots T hn) (invRev A) q p (J.reflect A.length) (I.reflect A.length) t := by
  intro r M bar big
  have bound := bar.bound
  have back := bar.mirror sel
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at back
  rw [FreeGroup.invRev_length] at bound
  rcases h back big with ⟨eq,per⟩|⟨eq,per⟩
  · exact .inr ⟨by rw [← eq,Span.refl_twice bound],per⟩
  · exact .inl ⟨by rw [← eq,Span.refl_twice bound],per⟩

/-- Pull back an output run lying strictly to the left of the new
image. Its absolute start is unchanged, even if its length changes. -/
theorem Side.pullLeft (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (bar : Bar (nextRoots T hn) B r M) (lt : M.start < J'.start)
    (ge : 52 ≤ t) (big : (t+21)*r < M.width) :
    ∃ K, Bar (nextRoots T hn) A r K ∧ t*r < K.width ∧ K.start = M.start ∧ K.start < J.start := by
  have early := bar.order (ed.bars sel hn).2 lt
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,c,d,py,change,run,hc,_,hd⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  have large := ready.large
  have low := Nat.mul_le_mul_right x.p ge
  rw [Nat.add_mul] at big
  change M.stop < J'.start + J'.width at early
  rw [st',wd'] at early
  obtain ⟨e,old,lo,_,stay,_,cost⟩ := change.pull_closed read cx (by omega) early
    (by unfold Span.stop;omega) run hc hd
    (fun r low high => (Closed.of_maxOcc (nextRoots_ctx T D hn sel) ready.maximal cx r low high).1)
  refine ⟨⟨M.start,e-M.start⟩,Bar.of_long ?_ cx rfl ?_,?_,rfl,by exact lo.trans_eq st.symm⟩
  · dsimp only;omega
  · have stop : (⟨M.start,e-M.start⟩ : Span).stop = e := by unfold Span.stop;dsimp;omega
    rw [stop]; exact old
  · unfold Span.stop at cost
    dsimp only;omega


/-- If the rightmost input image is turned, there can be no output
run above the increased threshold strictly to its right. -/
theorem Full.no_right (h : Full (nextRoots T hn) A p q I J t)
    (sel : D.Rel = Selection.nextRel T k) (ed : Side T D q A B J J')
    (old : Bar (nextRoots T hn) A p I) (lt : I.start < J.start) (ge : 52 ≤ t)
    (bar : Bar (nextRoots T hn) B r M) (big : (t+21)*r < M.width)
    (later : J'.start < M.start) : False := by
  obtain ⟨src,dst⟩ := ed.bars sel hn
  have earlier := old.order src lt
  have after := dst.order bar later
  have bound := bar.bound
  have rev : (M.reflect B.length).start < (J'.reflect B.length).start := by
    simp only [Span.reflect];omega
  obtain ⟨K,bk,bigk,_,low⟩ :=
    (ed.mirror sel).pullLeft sel (bar.mirror sel) rev ge big
  rcases h.mirror sel bk bigk with ⟨eq,_⟩|⟨eq,_⟩
  · rw [eq] at low
    exact Nat.lt_irrefl _ low
  · rw [eq] at low
    simp only [Span.reflect] at low
    omega

/-- A turn of the second image raises the coverage threshold by 21.
The left image is identified from its start, without any assumed
agreement of the two lists of maximal occurrences. -/
theorem Full.nextRight (h : Full (nextRoots T hn) A p q I J t)
    (sel : D.Rel = Selection.nextRel T k) (ed : Side T D q A B J J')
    (old : Bar (nextRoots T hn) A p I) (nw : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (st : I.start = I'.start) (ge : 52 ≤ t) :
    Full (nextRoots T hn) B p q I' J' (t+21) := by
  intro r M bar big
  rcases lt_trichotomy M.start J'.start with left|eq|right
  · obtain ⟨K,bk,bigk,start,low⟩ := ed.pullLeft sel bar left ge big
    rcases h bk bigk with ⟨eq,_⟩|⟨eq,_⟩
    · exact .inl (bar.inject nw (start.symm.trans ((congrArg Span.start eq).trans st)))
    · rw [eq] at low
      exact (Nat.lt_irrefl _ low).elim
  · exact .inr (bar.inject (ed.bars sel hn).2 eq)
  · exact (h.no_right sel ed old lt ge bar big right).elim

/-- The symmetric step uses the distance to the right end of the
word as the invariant start in the reversed picture. -/
theorem Full.nextLeft (h : Full (nextRoots T hn) A p q I J t)
    (sel : D.Rel = Selection.nextRel T k) (ed : Side T D p A B I I')
    (old : Bar (nextRoots T hn) A q J) (nw : Bar (nextRoots T hn) B q J')
    (lt : I.start < J.start) (st : A.length-J.stop = B.length-J'.stop) (ge : 52 ≤ t) :
    Full (nextRoots T hn) B p q I' J' (t+21) := by
  obtain ⟨src,dst⟩ := ed.bars sel hn
  have order := src.order old lt
  have bound := old.bound
  have rev : (J.reflect A.length).start < (I.reflect A.length).start := by
    simp only [Span.reflect];omega
  have back : Full (nextRoots T hn) (invRev B) q p
      (J'.reflect B.length) (I'.reflect B.length) (t+21) :=
    Full.nextRight (h.mirror sel) sel (ed.mirror sel)
      (old.mirror sel) (nw.mirror sel) rev st ge
  have result : Full (nextRoots T hn) (invRev (invRev B)) p q
      ((I'.reflect B.length).reflect (invRev B).length)
      ((J'.reflect B.length).reflect (invRev B).length) (t+21) := back.mirror sel
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice dst.bound,
    Span.refl_twice nw.bound] at result
  exact @result

end Burnside253.Paths.Square
end

-- Burnside253/DiamondAuto
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! # Commutation using only the outer coordinates of two new readings

A 32-period source retains eleven periods towards the unchanged end.
Maximality at that coordinate then forces the phase, with no condition
on the new length beyond that already in Ready. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind Geometry Windows
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
variable {a a' b b' L U R S P V Q W L' U' R' S' P' V' Q' W' M : Wd m}

namespace Diamond

/-- At a fixed start a long maximal reading cannot be properly contained
in a different current reading. -/
theorem ordered_ends (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (sel : D.Rel = Selection.nextRel T k)
    (same : L++U++R = P++V++Q) (ord : L.length < P.length) :
    L.length+U.length < P.length+V.length := by
  have roots := nextRoots_ctx T D left.pos sel
  obtain ⟨x,hx,px,run⟩ := run_of_maxOcc roots left.maximal ((at_root sel left.pos).mpr left.root)
    ⟨n,(show U <+: _ from ⟨S,left.eq⟩).isInfix⟩
  obtain ⟨y,hy,py,other⟩ := run_of_maxOcc roots right.maximal ((at_root sel left.pos).mpr right.root)
    ⟨n,(show V <+: _ from ⟨W,right.eq⟩).isInfix⟩
  rw [same] at run
  have := left.large
  have := right.large
  by_contra! bad
  have e := Closed.of_maxOcc roots right.maximal hx run.toReads ord.le bad
  omega

private theorem keep_prefix {α : Type} {A B : List α} {l t : ℕ}
    (h : SamePrefix A B l) (le : t ≤ l) : A.take t = B.take t := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < t
  · rw [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj]
    exact h j (by omega)
  · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
      List.getElem?_eq_none (by rw [List.length_take];omega)]

theorem keep_start (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (sel : D.Rel = Selection.nextRel T k)
    (same : L++U++R = P++V++Q) (ord : L.length < P.length)
    (left' : Ready T D L' U' R' a' S')
    (after : T.can k (P++invRev W++Q) = L'++U'++R')
    (big : 32*a.length ≤ U.length) (pos : L.length = L'.length) :
    L = L' ∧ U.take (11*a.length) <+: U' := by
  have ends := ordered_ends left right sel same ord
  have roots := nextRoots_ctx T D right.pos sel
  obtain ⟨x,hx,px,run⟩ := run_of_maxOcc roots left.maximal ((at_root sel right.pos).mpr left.root)
    ⟨n,(show U <+: _ from ⟨S,left.eq⟩).isInfix⟩
  rw [same] at run
  obtain ⟨X,G,Y,corr⟩ := right.exists_corresponding sel
  obtain ⟨y,z,l,c,d,_,change,_⟩ := right.left_change sel corr
  have bound := (change.old_cost run hx ord ends (by omega)).1
  have eq := keep_prefix (t := L.length+11*a.length) change.same (by omega)
  rw [← corr.result,after,← same] at eq
  obtain ⟨u,hu,pu,run'⟩ := run_of_maxOcc roots left'.maximal
    ((at_root sel right.pos).mpr left'.root)
    ⟨n,(show U' <+: _ from ⟨S',left'.eq⟩).isInfix⟩
  have unchanged : Reads (L'++U'++R') x L.length (L.length+11*a.length) := by
    have ch := change.same
    rw [← corr.result,after] at ch
    have lbig := change.newRead.bound
    have cut := change.newCut
    have cd := change.newRead.order
    rw [← corr.result,after] at lbig
    exact (run.restrict (by omega) (by omega) (by omega)).copy ch (by omega) (by omega)
  have long : 11*a.length ≤ U'.length := by
    have := left'.large
    by_contra! bad
    have e := Closed.of_maxOcc roots left'.maximal hx unchanged (by omega) (by omega)
    omega
  have cut {A B C : Wd m} (sz : 11*a.length ≤ B.length) :
      (A++B++C).take (A.length+11*a.length) = A++B.take (11*a.length) := by
    rw [List.append_assoc,List.take_length_add_append,
      List.take_append_of_le_length sz]
  rw [cut (by omega : 11*a.length ≤ U.length),pos,cut long] at eq
  have e := congrArg (List.take L.length) eq
  rw [List.take_left,pos,List.take_left] at e
  refine ⟨e,?_⟩
  rw [e] at eq
  rw [List.append_cancel_left eq]
  exact List.take_prefix _ _

end Diamond


theorem Diamond.keep_end (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (sel : D.Rel = Selection.nextRel T k)
    (same : L++U++R = P++V++Q) (ord : L.length < P.length)
    (right' : Ready T D P' V' Q' b' W')
    (after : T.can k (L++invRev S++R) = P'++V'++Q')
    (big : 32*b.length ≤ V.length) (pos : Q.length = Q'.length) :
    Q = Q' ∧ V.drop (V.length-11*b.length) <:+ V' := by
  have ends := Diamond.ordered_ends left right sel same ord
  have len := congrArg List.length same
  simp only [List.length_append] at len
  have same' : invRev Q++invRev V++invRev P = invRev R++invRev U++invRev L := by
    simpa only [FreeGroup.invRev_append,List.append_assoc] using congrArg invRev same.symm
  have after' : T.can k (invRev R++invRev (invRev S)++invRev L) =
      invRev Q'++invRev V'++invRev P' := by
    have e := congrArg invRev after
    rw [← T.ih7 k le_rfl] at e
    simpa only [FreeGroup.invRev_append,List.append_assoc] using e
  obtain ⟨q,pre⟩ := Diamond.keep_start (right.mirror_edge sel) (left.mirror_edge sel)
    sel same' (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega)
    (right'.mirror_edge sel) after'
    (by simpa only [List.length_rotate,FreeGroup.invRev_length] using big)
    (by simpa only [FreeGroup.invRev_length] using pos)
  refine ⟨by simpa only [FreeGroup.invRev_invRev] using congrArg invRev q,?_⟩
  rw [List.length_rotate,FreeGroup.invRev_length] at pre
  have e : invRev (V.drop (V.length-11*b.length)) <+: invRev V' := by
    apply List.IsPrefix.trans _ pre
    apply List.prefix_of_prefix_length_le (prefix_invRev_of_suffix (List.drop_suffix _ _))
      (List.take_prefix _ _)
    rw [FreeGroup.invRev_length,List.length_drop,List.length_take,FreeGroup.invRev_length]
    omega
  obtain ⟨X,hX⟩ := e
  refine ⟨invRev X,?_⟩
  simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev] using congrArg invRev hX

/-- Both second turns are fixed by the outer coordinates alone, given
maximal readings of at least eleven periods at those coordinates. -/
theorem Ready.diamond_auto (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (sel : D.Rel = Selection.nextRel T k)
    (same : L++U++R = P++V++Q) (order : L.length < P.length)
    (left' : Ready T D L' U' R' a' S') (right' : Ready T D P' V' Q' b' W')
    (afterLeft : T.can k (L++invRev S++R) = P'++V'++Q')
    (afterRight : T.can k (P++invRev W++Q) = L'++U'++R')
    (bigLeft : 32*a.length ≤ U.length) (bigRight : 32*b.length ≤ V.length)
    (lenLeft : L.length = L'.length) (lenRight : Q.length = Q'.length) :
    T.can k (P'++invRev W'++Q') = T.can k (L'++invRev S'++R') := by
  obtain ⟨rfl,beg⟩ := Diamond.keep_start left right sel same order left' afterRight bigLeft lenLeft
  obtain ⟨rfl,tail⟩ := Diamond.keep_end left right sel same order right' afterLeft bigRight lenRight
  exact left.diamond right same order left' right' afterLeft afterRight (by omega) (by omega) beg tail

end Burnside253.Paths
end

-- Burnside253/SpanDiamond
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! # Two ordered turns expressed in span coordinates -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C X Y : Wd m} {I I' J J' K K' M M' : Span}

theorem Side.diamond (left : Side T D p A B I I') (right : Side T D q A C J J')
    (sel : D.Rel = Selection.nextRel T k) (ord : I.start < J.start)
    (left' : Side T D p C Y K K') (right' : Side T D q B X M M')
    (bigLeft : 32*p ≤ I.width) (bigRight : 32*q ≤ J.width)
    (lenLeft : I.start = K.start) (lenRight : A.length-J.stop = B.length-M.stop) :
    X = Y := by
  obtain ⟨L,U,R,a,S,_,_,_,l,g,pa,ea,eb,st,_,wd,_⟩ := left
  obtain ⟨P,V,Q,b,W,_,_,_,r,h,qb,ea',ec,sj,_,wj,_⟩ := right
  obtain ⟨L',U',R',a',S',_,_,_,l',g',_,ec',ey,sk,_,_,_⟩ := left'
  obtain ⟨P',V',Q',b',W',_,_,_,r',h',_,eb',ex,sm,_,wm,_⟩ := right'
  rw [ex,ey,← h'.result,← g'.result]
  refine l.diamond_auto r sel (ea.symm.trans ea') (by omega) l' r'
    (g.result.trans (eb.symm.trans eb')) (h.result.trans (ec.symm.trans ec'))
    (by omega) (by omega) (by omega) ?_
  simp only [Span.stop,ea',eb',sj,wj,sm,wm,List.length_append] at lenRight
  omega

theorem Side.keep (left : Side T D p A B I I') (right : Side T D q A C J J')
    (sel : D.Rel = Selection.nextRel T k) (ord : I.start < J.start)
    (left' : Side T D p C Y K K') (bigLeft : 32*p ≤ I.width)
    (lenLeft : I.start = K.start) :
    A.take (I.start+11*p) = C.take (K.start+11*p) := by
  obtain ⟨L,U,R,a,S,_,_,_,l,_,pa,ea,_,st,_,wd,_⟩ := left
  obtain ⟨P,V,Q,b,W,_,_,_,r,h,_,ea',ec,sj,_,_,_⟩ := right
  obtain ⟨L',U',R',a',S',_,_,_,l',_,pa',ec',_,sk,_,_,_⟩ := left'
  obtain ⟨e,keep⟩ := Diamond.keep_start l r sel (ea.symm.trans ea') (by omega) l'
    (h.result.trans (ec.symm.trans ec')) (by omega) (by omega)
  have size := keep.length_le
  rw [List.length_take] at size
  have eq := List.prefix_iff_eq_take.mp keep
  rw [List.length_take,Nat.min_eq_left (by omega)] at eq
  rw [ea,ec',st,sk,pa,List.append_assoc,List.append_assoc,
    List.take_length_add_append,List.take_length_add_append,
    List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega),eq,e]

end Burnside253.Paths.Square
end

-- Burnside253/Anchor
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A fixed block in the inverse image. Its initial vertex is determined
by the old prefix and the phase alone. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a L U R S X G Y : Wd m}

def ten (a : Wd m) := (List.replicate 10 a).flatten

theorem ten_size (a : Wd m) : (ten (invRev a)).length = 10*a.length := by
  rw [ten,length_flatten_replicate,FreeGroup.invRev_length]

theorem Ready.anchor (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y) :
    ∃ P Q, X++G++Y = P++ten (invRev a)++Q ∧ X.length ≤ P.length ∧
      P.length+10*a.length ≤ X.length+G.length ∧
      T.can k P = T.can k (L++ten (invRev a)) := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',F,H,cut,hp,hq,rfl⟩ := g
  obtain ⟨hd,he,lf,lh,lv,_⟩ := h.margins sel cut hp hq hm
  have size := congrArg List.length h.eq
  have invsize := congrArg List.length cut.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size invsize
  have len : 20*a.length ≤ d₂.length+V.length := by
    have := h.room
    have := h.root.prim.length_pos
    omega
  have long : 20 ≤ n := by
    by_contra! hn
    have := Nat.mul_le_mul_right a.length (show n ≤ 19 by omega)
    have := h.root.prim.length_pos
    omega
  have base : (d₂++V) <+: (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,cut.hv]
    exact ⟨e₁++invRev U,by simp only [List.append_assoc]⟩
  let b := ten (invRev a)
  have lb : b.length = 10*a.length := ten_size a
  have twice : b++b <+: (List.replicate n (invRev a)).flatten := by
    rw [show b++b = (List.replicate (10+10) (invRev a)).flatten by rw [flatten_replicate_add];rfl]
    exact S41.pow_prefix_pow _ long
  have pre : b++b <+: d₂++V :=
    List.prefix_of_prefix_length_le twice base (by simp only [List.length_append,lb];omega)
  have init : d₂ <+: b := List.prefix_of_prefix_length_le
    (List.prefix_append _ V) ((List.prefix_append _ b).trans pre) (by omega)
  obtain ⟨C,hC⟩ := init
  obtain ⟨E,hE⟩ := pre
  have hv : C++b++E = V := by
    have aux : d₂++(C++b++E) = d₂++V := calc
      _ = (d₂++C)++b++E := by simp only [List.append_assoc]
      _ = _ := by rw [hC,hE]
    exact List.append_cancel_left aux
  have lengths := congrArg List.length hv
  have lens := congrArg List.length hp
  simp only [List.length_append,lb] at lengths lens
  refine ⟨L'++d₃++C,E++H++Y,?_,?_,?_,?_⟩
  · change _ = _ ++ b ++ _
    rw [← hv,← List.append_assoc X,← List.append_assoc X,← hp]
    simp only [List.append_assoc]
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · change _ = T.can k (L++b)
    rw [cut.hL,← hC,← setData_can_of_le T D le_rfl]
    apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
    have tr := (setData T D).toTower.triAt_cls (i:=k) cut.triD
    simp only [(setData T D).toTower.cls_append,← tr,mul_assoc]
end Burnside253.Paths
end

-- Burnside253/AnchorPosition
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The inverse image has a fixed outside endpoint, even when
the other boundary of the original reading has moved. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Wd m} {I J K M : Span} {F : Roots (Fin m × Bool)}

theorem Bar.shared {P V R S : Wd m}
    (h : Bar F (P++V++R) p I) (g : Bar F (P++V++S) p J)
    (hp : p ≤ V.length) (a : I.start ≤ P.length) (b : P.length+p ≤ I.stop)
    (c : J.start ≤ P.length) (d : P.length+p ≤ J.stop) :
    I.start = J.start := by
  obtain ⟨_,x,hx,px,rx⟩ := h
  obtain ⟨_,y,hy,py,ry⟩ := g
  have same : SamePrefix (P++V++R) (P++V++S) (P.length+V.length) := by
    intro i hi
    have hi' : i < (P++V).length := by rw [List.length_append];omega
    rw [List.getElem?_append_left hi',List.getElem?_append_left hi']
  have matchxy : Match x y P.length p := by
    intro i hi hj
    exact Option.some.inj ((rx.at_pos i (by omega) (by omega)).symm.trans
      ((same i (by omega)).trans (ry.at_pos i (by omega) (by omega))))
  have eq := eq_of_one matchxy (px.trans py.symm) px.le
  subst y
  rcases lt_trichotomy I.start J.start with lt|e|gt
  · exact (ry.left (J.start-1) (by omega)
      ((same _ (by omega)).symm.trans (rx.at_pos _ (by omega) (by omega)))).elim
  · exact e
  · exact (rx.left (I.start-1) (by omega)
      ((same _ (by omega)).trans (ry.at_pos _ (by omega) (by omega)))).elim

theorem same_period_prefix {a a' U U' S S' : Wd m} (hn : 1 ≤ n)
    (x : U++S = (List.replicate n a).flatten)
    (y : U'++S' = (List.replicate n a').flatten)
    (pa : a.length = p) (pb : a'.length = p)
    (long : 10*p ≤ U.length) (pre : U.take (10*p) = U'.take (10*p)) : a = a' := by
  have pr (b : Wd m) : b <+: (List.replicate n b).flatten := by
    simpa using S41.pow_prefix_pow b hn
  have one : a <+: U.take (10*p) :=
    List.prefix_of_prefix_length_le (pr a) ((List.take_prefix _ U).trans ⟨S,x⟩)
      (by rw [List.length_take];omega)
  have two : a' <+: U.take (10*p) :=
    List.prefix_of_prefix_length_le (pr a')
      ((show U.take (10*p) <+: U' by rw [pre]; exact List.take_prefix _ _).trans ⟨S',y⟩)
      (by rw [List.length_take];omega)
  exact (List.prefix_of_prefix_length_le one two (by omega)).eq_of_length (by omega)

theorem Side.fixed_start10 (h : Side T D p A B I J) (g : Side T D p C E K M)
    (sel : D.Rel = Selection.nextRel T k) (st : I.start = K.start)
    (pre : A.take (I.start+10*p) = C.take (K.start+10*p)) :
    J.start = M.start := by
  have hn : 1 ≤ n := by obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := h;exact r.pos
  have j := (h.bars sel hn).2
  have t := (g.bars sel hn).2
  have cb := h.can
  have ce := g.can
  obtain ⟨L,U,R,a,S,X,G,Y,r,w,pa,rfl,rfl,l,x,u,y⟩ := h
  obtain ⟨L',U',R',a',S',X',G',Y',r',w',pa',rfl,rfl,l',x',u',y'⟩ := g
  have ub := r.large
  have ub' := r'.large
  rw [l,l',List.append_assoc,List.append_assoc,List.take_length_add_append,
    List.take_length_add_append,List.take_append_of_le_length (by omega),
    List.take_append_of_le_length (by omega)] at pre
  obtain ⟨rfl,same⟩ := List.append_inj pre (by omega)
  have hphase := same_period_prefix hn r.eq r'.eq pa.symm pa'.symm (by omega) same
  subst a'
  obtain ⟨P,Q,b,out,le,hP⟩ := r.anchor sel w
  obtain ⟨P',Q',b',out',le',hP'⟩ := r'.anchor sel w'
  rw [b] at cb j
  rw [b'] at ce t
  have inv := r.root.inverse le_rfl
  have mark : Marker T k (ten (invRev a)) := ⟨_,inv.prim,inv.red,inv.fresh,rfl⟩
  have sameP := fixed_prefix T le_rfl mark cb ce (hP.trans hP'.symm)
  subst P'
  exact j.shared t (by rw [ten_size];omega) (by omega) (by unfold Span.stop;omega)
    (by omega) (by unfold Span.stop;omega)

theorem Side.fixed_start (h : Side T D p A B I J) (g : Side T D p C E K M)
    (sel : D.Rel = Selection.nextRel T k) (st : I.start = K.start)
    (pre : A.take (I.start+11*p) = C.take (K.start+11*p)) :
    J.start = M.start := by
  apply h.fixed_start10 g sel st
  have eq := congrArg (fun W => List.take (I.start+10*p) W) pre
  simp only [List.take_take, Nat.min_eq_left (by omega : I.start+10*p ≤ I.start+11*p),
    Nat.min_eq_left (by omega : I.start+10*p ≤ K.start+11*p)] at eq
  rwa [←st]

variable {I' J' K' M' : Span}

theorem Side.parallel (left : Side T D p A B I I') (right : Side T D q A C J J')
    (sel : D.Rel = Selection.nextRel T k) (ord : I.start < J.start)
    (left' : Side T D p C E K K') (bigLeft : 32*p ≤ I.width)
    (lenLeft : I.start = K.start) : I'.start = K'.start :=
  left.fixed_start left' sel lenLeft (left.keep right sel ord left' bigLeft lenLeft)
theorem Side.parallel_right (left : Side T D p A B I I') (right : Side T D q A C J J')
    (sel : D.Rel = Selection.nextRel T k) (ord : I.start < J.start)
    (right' : Side T D q B E M M') (bigRight : 32*q ≤ J.width)
    (lenRight : A.length-J.stop = B.length-M.stop) :
    C.length-J'.stop = E.length-M'.stop := by
  have hn : 1 ≤ n := by obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := left;exact r.pos
  have i := (left.bars sel hn).1
  have j := (right.bars sel hn).1
  have lt := i.order j ord
  have sz := j.bound
  exact (right.mirror sel).parallel (left.mirror sel) sel
    (by simp only [Span.reflect];omega) (right'.mirror sel) bigRight lenRight

end Burnside253.Paths.Square
end

-- Burnside253/SpanCarry
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Carrying a bar along a side of a two-mark square. The unchanged
end is measured from the left for a left neighbour and from the right
for a right neighbour. Both directions produce the actual witness for
the neighbour relation used by a sheet. -/

namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B : Wd m} {I J I' J' : Span} {hn : 1 ≤ n}

/-- Carry a left bar along a turn of the bar on its right. The common
absolute phase and the two runs witness `Neighbors` directly. -/
theorem Side.carry (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (lt : I.start < J.start)
    (big : 32*p ≤ I.width) :
    ∃ K, Bar (nextRoots T hn) B p K ∧ I.start = K.start ∧ K.start < J'.start ∧
      I.width < K.width+21*p ∧ K.width < I.width+21*p ∧
      Neighbors T D hn p q I.width K.width := by
  have early := old.order (ed.bars sel hn).1 lt
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,rfl,rfl,rfl,st,st',wd,_⟩ := ed
  obtain ⟨y,z,l,c,d,_,change,run,hc,_,hd⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  rw [st] at lt
  change I.stop < J.start + J.width at early
  rw [st,wd] at early
  have long : I.start + 32*x.p ≤ I.stop := Nat.add_le_add_left big _
  obtain ⟨f,carried,lo,_,stay,loss,gain⟩ := change.carry_order read cx lt early long run hc hd
  let K : Span := ⟨I.start,f-I.start⟩
  have stop : K.stop = f := by simp only [K,Span.stop]; omega
  have bar : Bar (nextRoots T hn) (X++G++Y) x.p K := by
    refine Bar.of_long (by dsimp only [K]; omega) cx rfl ?_
    rw [stop]; exact carried
  unfold Span.stop at loss gain
  refine ⟨K,bar,rfl,lo.trans_eq st'.symm,by dsimp only [K]; omega,by dsimp only [K]; omega,?_⟩
  refine .inr ⟨L,U,R,a,S,X,G,Y,x,I.start,I.stop,f,ready,corr,rfl,cx,rfl,read,lt,early,
    by omega,carried,.inl ⟨?_,?_⟩⟩
  · unfold Span.stop; omega
  · dsimp only [K]; omega

/-- Reflect the whole turn, carry, and reflect the result back.
The untouched coordinate is the distance to the end of the word. -/
theorem Side.carryRight (ed : Side T D p A B I I') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A q J) (lt : I.start < J.start)
    (big : 32*q ≤ J.width) :
    ∃ K, Bar (nextRoots T hn) B q K ∧ A.length-J.stop = B.length-K.stop ∧
      I'.start < K.start ∧ J.width < K.width+21*q ∧ K.width < J.width+21*q ∧
      Neighbors T D hn q p J.width K.width := by
  obtain ⟨before,after⟩ := ed.bars sel hn
  have lt' : (J.reflect A.length).start < (I.reflect A.length).start := by
    have := before.order old lt
    have := old.bound
    simp only [Span.reflect]; omega
  obtain ⟨M,bar,same,ord,loss,gain,near⟩ :=
    (ed.mirror sel).carry sel (old.mirror sel) lt' big
  have back := bar.mirror sel
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at back
  have e := bar.order (after.mirror sel) ord
  have bound := bar.bound
  rw [FreeGroup.invRev_length] at bound
  refine ⟨M.reflect B.length,back,?_,?_,loss,gain,near⟩
  · rw [Span.end_refl bound]
    change A.length-J.stop = M.start at same
    unfold Span.stop at bound
    omega
  · rw [Span.end_refl after.bound] at e
    simp only [Span.reflect]; omega

end Burnside253.Paths.Square
end

-- Burnside253/Face
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! A face with two freely specified active places, including
intersecting readings and arbitrary other marks. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Wd m} {I J K M : Span} {F : Roots (Fin m × Bool)}

variable {I' J' K' M' : Span} {hn : 1 ≤ n}

/-- Margins sufficient for both choices at the adjacent mark. -/
def Roomy (n p : ℕ) (I : Span) : Prop :=
  32*p ≤ I.width ∧ I.width+52*p ≤ n*p+2

theorem Roomy.of_strip (hn : 188 ≤ n) (big : 32*p ≤ I.width)
    (fit : 2*I.width ≤ (n+84)*p) : Roomy n p I := by
  have := Nat.mul_le_mul_right p hn
  rw [Nat.add_mul] at fit
  exact ⟨big,by omega⟩

theorem Side.opposite_big (h : Side T D p A B I I') (sel : D.Rel = Selection.nextRel T k)
    (r : Roomy n p I) : 32*p ≤ I'.width := by
  have := (h.cost sel).1
  have := r.2
  omega

theorem Bar.ends (h : Bar F A p I) (g : Bar F A q J)
    (e : A.length-I.stop = A.length-J.stop) : I = J := by
  have := h.bound
  have := g.bound
  rcases lt_trichotomy I.start J.start with lt|eq|gt
  · have := h.order g lt;omega
  · exact (h.inject g eq).1
  · have := g.order h gt;omega

/-- All four edges. Both outer endpoints, before and after a turn,
are given in the metric of their own word. -/
structure Face (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (p q : ℕ) (A B C E : Wd m) (I J I' M K J' K' M' : Span) : Prop where
  left : Side T D p A B I I'
  right : Side T D q A C J J'
  leftAfter : Side T D p C E K K'
  rightAfter : Side T D q B E M M'
  before : I.start < J.start
  afterLeft : I'.start < M.start
  afterRight : K.start < J'.start
  afterBoth : K'.start < M'.start
  fixedLeft : I.start = K.start
  fixedRight : A.length-J.stop = B.length-M.stop
  fixedLeft' : I'.start = K'.start
  fixedRight' : C.length-J'.stop = E.length-M'.stop
  nearLeft : Neighbors T D hn p q I.width K.width
  nearRight : Neighbors T D hn q p J.width M.width
  nearLeft' : Neighbors T D hn p q I'.width K'.width
  nearRight' : Neighbors T D hn q p J'.width M'.width

theorem Side.complete (l : Side T D p A B I I') (r : Side T D q A C J J')
    (sel : D.Rel = Selection.nextRel T k) (hn : 1 ≤ n) (ord : I.start < J.start)
    (li : Roomy n p I) (rj : Roomy n q J) :
    ∃ E K M K' M', Face T D hn p q A B C E I J I' M K J' K' M' := by
  obtain ⟨bi,bi'⟩ := l.bars sel hn
  obtain ⟨bj,bj'⟩ := r.bars sel hn
  obtain ⟨K,bk,lk,ordC,_,upK,nl⟩ := r.carry sel bi ord li.1
  obtain ⟨M,bm,rM,ordB,_,upM,nr⟩ := l.carryRight sel bj ord rj.1
  obtain ⟨E,K',l'⟩ := bk.turn sel r.can (by have := li.2;omega)
  obtain ⟨Y,M',r'⟩ := bm.turn sel l.can (by have := rj.2;omega)
  have same := l.diamond r sel ord l' r' li.1 rj.1 lk rM
  subst Y
  have lk' := l.parallel r sel ord l' li.1 lk
  have rM' := l.parallel_right r sel ord r' rj.1 rM
  obtain ⟨V,bv,e,ordE,_,_,nl'⟩ := r'.carry sel bi' ordB (l.opposite_big sel li)
  obtain ⟨W,bw,f,_,_,_,nr'⟩ := l'.carryRight sel bj' ordC (r.opposite_big sel rj)
  have v := (bv.inject (l'.bars sel hn).2 (e.symm.trans lk')).1
  have w := bw.ends (r'.bars sel hn).2 (f.symm.trans rM')
  subst V W
  exact ⟨E,K,M,K',M',l,r,l',r',ord,ordB,ordC,ordE,lk,rM,lk',rM',nl,nr,nl',nr'⟩

theorem face (sel : D.Rel = Selection.nextRel T k) (can : A ∈ T.Can k)
    (bi : Bar (nextRoots T hn) A p I) (bj : Bar (nextRoots T hn) A q J)
    (ord : I.start < J.start) (li : Roomy n p I) (rj : Roomy n q J) :
    ∃ B C E I' J' K M K' M', Face T D hn p q A B C E I J I' M K J' K' M' := by
  obtain ⟨B,I',l⟩ := bi.turn sel can (by have := li.2;omega)
  obtain ⟨C,J',r⟩ := bj.turn sel can (by have := rj.2;omega)
  obtain ⟨E,K,M,K',M',result⟩ := l.complete r sel hn ord li rj
  exact ⟨B,C,E,I',J',K,M,K',M',result⟩

end Burnside253.Paths.Square
end

-- Burnside253/FirstCreditBase
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A quantitative form of independent correction at the left end. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)

variable {m n k : ℕ}

/-- Every possible right extension with this prefix has the indicated saving. -/
def FirstCredit (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (A : Wd m) (p i e : ℕ) : Prop :=
  ∀ {B Y I I'}, Square.Side T D p B Y I I' → I.start = i →
    B.take (i+11*p) = A.take (i+11*p) → n*p+e ≤ I.width+I'.width+21*p

/-- A clean occurrence of fifty periods. -/
def Clean50 (F : Roots (Fin m × Bool)) (X : Wd m) (u : ℕ) (K : Span) : Prop :=
  ∃ x, F.family.current x ∧ x.p = u ∧ Run X x K.start K.stop ∧
    ∃ a, K.start ≤ a ∧ a+50*u ≤ K.stop ∧ x.clean a

/-- A neighbour used to obtain the credit has to be present in all
registrations. The upper test only looks as far as the next start. -/
def PriorGuard (F : Roots (Fin m × Bool)) (X : Wd m) (u : ℕ) (K : Span) (i : ℕ) : Prop :=
  Clean50 F X u K ∨ (K.stop < i+2*u ∧
    ∀ r J, Bar F X r J → Square.Rich F X r J → J.start < K.start → J.stop < K.start+2*u)

def PriorSmall (F : Roots (Fin m × Bool)) (X : Wd m) (p i : ℕ) : Prop :=
  ∃ u K, Bar F X u K ∧ Square.Rich F X u K ∧ u ≤ p ∧ K.start < i ∧
    PriorGuard F X u K i ∧
    ∀ r J, Bar F X r J → Square.Rich F X r J → K.start < J.start → J.start < i → False

variable {p i e : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B L U R a S X G Y : Wd m} {I J : Span}

theorem FirstCredit.mono (h : FirstCredit T D A p i e) {d} (sm : d ≤ e) :
    FirstCredit T D A p i d := by
  intro V W H K side start eq
  have := h side start eq
  omega

theorem FirstCredit.change (h : FirstCredit T D A p i e)
    (eq : B.take (i+11*p) = A.take (i+11*p)) : FirstCredit T D B p i e := by
  intro V W H K side start keep
  exact h side start (keep.trans eq)

end Burnside253.Paths.Track
end

-- Burnside253/Two
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Realizing a square directly from the input. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Wd m} {I J K M : Span} {F : Roots (Fin m × Bool)}

variable {a b : Label m} {I' J' K' M' : Span} {hn : 1 ≤ n}

theorem marked_room (lb : 188 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 A) (ha : a ∈ Marks.selected T (by omega) A) :
    Roomy n a.line.p (span a) := by
  have hit := Marks.mem_iff.mp ha
  have fit : Fits (nextRoots T (by omega)).set (n+84) A := by
    rw [nextRoots_eq T D (by omega) sel];exact hx.2
  have lg := hit.bounds.2.2
  exact Roomy.of_strip lb (by change 32*a.line.p ≤ a.width;omega)
    (Marks.reading_fit fit hit.current hit.run.toReads)

/-- Any two actual marks, even in a longer list. -/
theorem two_marks (lb : 188 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 A) (ha : a ∈ Marks.selected T (by omega) A)
    (hb : b ∈ Marks.selected T (by omega) A) (lt : a.start < b.start) :
    ∃ B C E I' J' K M K' M', Face T D (by omega) a.line.p b.line.p A B C E
      (span a) (span b) I' M K J' K' M' :=
  face sel hx.1 (marked_bar ha) (marked_bar hb) lt (marked_room lb sel hx ha)
    (marked_room lb sel hx hb)

def diagram (A B C E : Wd m) (I J I' M K J' K' M' : Span) : Diagram m
  | false,false => ⟨A,I,J⟩
  | true,false => ⟨B,I',M⟩
  | false,true => ⟨C,K,J'⟩
  | true,true => ⟨E,K',M'⟩

theorem Face.full (h : Face T D hn p q A B C E I J I' M K J' K' M')
    (sel : D.Rel = Selection.nextRel T k) (zero : Full (nextRoots T hn) A p q I J 52)
    (i j : Bool) :
    let v := diagram A B C E I J I' M K J' K' M' i j
    Full (nextRoots T hn) v.word p q v.left v.right 95 := by
  obtain ⟨bi,bi'⟩ := h.left.bars sel hn
  obtain ⟨bj,bj'⟩ := h.right.bars sel hn
  obtain ⟨bk,bk'⟩ := h.leftAfter.bars sel hn
  obtain ⟨bm,bm'⟩ := h.rightAfter.bars sel hn
  have left : Full (nextRoots T hn) B p q I' M 73 :=
    zero.nextLeft sel h.left bj bm h.before h.fixedRight le_rfl
  have right : Full (nextRoots T hn) C p q K J' 73 :=
    zero.nextRight sel h.right bi bk h.before h.fixedLeft le_rfl
  dsimp only
  intro r N bar big
  cases i <;> cases j
  · exact zero.mono (s:=95) (by decide) bar big
  · exact right.mono (s:=95) (by decide) bar big
  · exact left.mono (s:=95) (by decide) bar big
  · exact left.nextRight sel h.rightAfter bi' bk' h.afterLeft h.fixedLeft' (by decide) bar (by have := Nat.mul_le_mul_right r (show 73+21 ≤ 95 by decide);omega)

theorem build (lb : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 A) (two : Marks.selected T (by omega) A = [a,b]) :
    ∃ V, Data T D lb a b V ∧ A = (V false false).word := by
  have pair := Marks.ordered (nextRoots T (by omega)).family A
  unfold Marks.selected at two
  rw [two] at pair
  have lt := ((List.pairwise_cons.mp pair).1 b (by simp)).1
  obtain ⟨B,C,E,U,V,K,M,K',M',h⟩ := two_marks (by omega) sel hx
    (a:=a) (b:=b) (by unfold Marks.selected;rw [two];simp)
    (by unfold Marks.selected;rw [two];simp) lt
  let v := diagram A B C E (span a) (span b) U M K V K' M'
  refine ⟨v,⟨rfl,rfl,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · rintro (_|_)
    · exact h.left
    · exact h.leftAfter
  · rintro (_|_)
    · exact h.right
    · exact h.rightAfter
  · rintro (_|_)
    · exact h.nearLeft
    · exact h.nearLeft'
  · rintro (_|_)
    · exact h.nearRight
    · exact h.nearRight'
  · intro i j
    cases i <;> cases j
    · exact h.before.le
    · exact h.afterRight.le
    · exact h.afterLeft.le
    · exact h.afterBoth.le
  · intro i j _ u hu big
    exact Full.covers (v:=v i j) (h.full sel (Full.first two) i j) hu big

end Burnside253.Paths.Square

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind Geometry LocalGeometry Marks
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {W : Wd m}

theorem up_to_two (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 W) (small : (Marks.selected T (by omega) W).length ≤ 2) :
    ∃ (f : Marks.Mark (Fin m × Bool) → Frame), ∃ w s,
      Sheet T D (chain (nextRoots T (by omega)) W f) w s hn ∧ W = w zero := by
  by_cases le : (Marks.selected T (by omega) W).length ≤ 1
  · exact isolated hn sel hx le
  have two : ∃ a b, Marks.selected T (by omega) W = [a,b] := by
    generalize h : Marks.selected T (by omega) W = xs at *
    match xs with
    | [] => simp at le
    | [_] => simp at le
    | [a,b] => exact ⟨a,b,rfl⟩
    | _::_::_::_ => simp at small
  obtain ⟨a,b,eq⟩ := two
  obtain ⟨V,d,start⟩ := Square.build hn sel hx eq
  exact Square.realize hn sel hx eq d start

theorem two_output (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 W) (small : (Marks.selected T (by omega) W).length ≤ 2) :
    ∃ B, Orbit T D hn W B ∧ Strip T D 44 B ∧ Connected T D (n-40) W B := by
  obtain ⟨_,_,_,g,e⟩ := up_to_two hn sel hx small
  exact ⟨_,⟨_,_,_,g,e,rfl⟩,⟨g.can _,g.models.output (by omega)⟩,by
    conv => lhs; rw [e]
    exact g.trajectory⟩
end Burnside253.Paths
end

-- Burnside253/Track
section
-- SPDX-License-Identifier: GPL-3.0-only






def Burnside253.Paths.Square.Span.contact (I J : Burnside253.Paths.Square.Span) : ℕ := I.stop-J.start

/-! Ordered images of a finite list. The outside coordinates
of each image are measured in the current word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k : ℕ}

def On (N i : ℕ) : Prop := 0 < i ∧ i ≤ N
instance (N i : ℕ) : Decidable (On N i) := by unfold On;infer_instance

structure Config (m : ℕ) where
  w : Wd m
  s : ℕ → Span

structure Ordered (F : Roots (Fin m × Bool)) (N : ℕ) (p : ℕ → ℕ) (A : Config m) : Prop where
  bar : ∀ i, On N i → Bar F A.w (p i) (A.s i)
  lt : ∀ i j, On N i → On N j → i < j → (A.s i).start < (A.s j).start
  off : ∀ i, ¬On N i → A.s i = ⟨0,0⟩

def Marked (F : Roots (Fin m × Bool)) (A : Wd m) (p : ℕ) (I : Span) (j : ℕ) : Prop :=
  ∃ x, F.family.current x ∧ x.p = p ∧ Run A x I.start I.stop ∧
    ∃ a, I.start ≤ a ∧ a+j*p ≤ I.stop ∧ x.clean a

def unpaid (s : Finset ℕ) (j : ℕ) :=
  if j-1 ∉ s ∧ j+1 ∉ s then 45 else if j-1 ∈ s ∧ j+1 ∈ s then 10 else 25

/-- For i < j, the largest loss at i on turning j. -/
def cost (i j p : ℕ) : ℕ := if i+1 = j then 21*p else 0

structure Front (p d : ℕ) (A B : Wd m) (I J : Span) : Prop where
  same : I.start = J.start
  loss : I.width ≤ J.width+d
  gain : J.width ≤ I.width+d
  keep : A.take (I.stop-d) = B.take (I.stop-d)
  full : A.take (I.start+10*p) = B.take (J.start+10*p)

def Back (p d : ℕ) (A B : Wd m) (I J : Span) : Prop :=
  Front p d (invRev A) (invRev B) (I.reflect A.length) (J.reflect B.length)

structure Step (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) (i : ℕ) (A B : Config m) : Prop where
  side : Square.Side T D (p i) A.w B.w (A.s i) (B.s i)
  left : ∀ j, On N j → j < i → Front (p j) (cost j i (p j)) A.w B.w (A.s j) (B.s j)
  right : ∀ j, On N j → i < j → Back (p j) (cost i j (p j)) A.w B.w (A.s j) (B.s j)
  near : ∀ j, On N j → j+1 = i ∨ i+1 = j →
    Neighbors T D hn (p j) (p i) (A.s j).width (B.s j).width

def debt (s : Finset ℕ) (j q : ℕ) : ℕ :=
  (if j-1 ∈ s then 21*q else 0) + (if j+1 ∈ s then 21*q else 0)

section
variable {N i j : ℕ} {s : Finset ℕ}
theorem debt_charge (no : i ∉ s) (pos : 0 < j) (q : ℕ) :
    debt (insert i s) j q = debt s j q + cost j i q + cost i j q := by
  have eq : j-1 = i ↔ i+1 = j := by omega
  unfold debt cost
  by_cases l : j-1 = i
  · have r : j+1 ≠ i := by omega
    simp only [Finset.mem_insert,l,eq.mp l,r,no,true_or,false_or,
      ite_true,ite_false]
    omega
  · by_cases r : j+1 = i
    · simp [Finset.mem_insert,r,l,mt eq.mpr l,no]
    · simp [Finset.mem_insert,r,l,mt eq.mpr l]

end

/-- Actual intersection at the seam between j and j+1, zero if
either endpoint is absent. -/
def touch (N : ℕ) (A : Config m) (j : ℕ) : ℕ :=
  if On N j ∧ On N (j+1) then (A.s j).contact (A.s (j+1)) else 0

/-- Only one of the two contacts must be small. Once that side has
been turned, the ordinary clean-cut bound is restored. -/
def Discount (N : ℕ) (A : Config m) (s : Finset ℕ) (j q : ℕ) : Prop :=
  (j-1 ∉ s ∧ touch N A (j-1) ≤ 2*q) ∨ (j+1 ∉ s ∧ touch N A j ≤ 2*q)

instance (N : ℕ) (A : Config m) (s : Finset ℕ) (j q : ℕ) : Decidable (Discount N A s j q) := by
  unfold Discount;infer_instance

def charge (q t : ℕ) := if t ≤ 2*q then 5*q else max (10*q) t

theorem charge_ge (q t : ℕ) : t ≤ charge q t ∧ 5*q ≤ charge q t := by
  unfold charge;split <;> omega

theorem charge_le (q t : ℕ) : charge q t ≤ max (10*q) t := by
  unfold charge;split <;> omega

def due (N : ℕ) (A : Config m) (s : Finset ℕ) (j q : ℕ) :=
  if Discount N A s j q then unpaid s j else
  10 + (if j-1 ∈ s then 0 else 20) + (if j+1 ∈ s then 0 else 20)

theorem due_low (N : ℕ) (A : Config m) (s : Finset ℕ) (j q : ℕ) : unpaid s j ≤ due N A s j q := by
  unfold due unpaid
  by_cases l : j-1 ∈ s <;> by_cases r : j+1 ∈ s <;> by_cases c : Discount N A s j q <;> simp [l,r,c]

def SafeSeed (F : Roots (Fin m × Bool)) (N : ℕ) (p : ℕ → ℕ) (A : Config m) : Prop :=
  ∀ j, On N j → Marked F A.w (p j) (A.s j) 50 ∨ Discount N A ∅ j (p j)

def spent (N : ℕ) (A : Config m) (s : Finset ℕ) (j q : ℕ) : ℕ :=
  (if j-1 ∈ s then 10*q+touch N A (j-1) else 0) +
  (if j+1 ∈ s then 10*q+touch N A j else 0)

def remaining (N : ℕ) (A : Config m) (s : Finset ℕ) (j q : ℕ) : ℕ :=
  (if j-1 ∈ s then 0 else 10*q+(if j ∈ s then touch N A (j-1) else charge q (touch N A (j-1)))) +
  (if j+1 ∈ s then 0 else 10*q+(if j ∈ s then touch N A j else charge q (touch N A j)))

/-- At an endpoint the missing neighbor never changes the reading.
Its ten-period budget can be used already in the initial word. -/
def edgeCredit (N i q : ℕ) : ℕ :=
  (if On N (i-1) then 0 else 10*q) + (if On N (i+1) then 0 else 10*q)

def HasSmall (N : ℕ) (p : ℕ → ℕ) (j : ℕ) : Prop :=
  (On N (j-1) ∧ p (j-1) ≤ p j) ∨ (On N (j+1) ∧ p (j+1) ≤ p j)

instance (N : ℕ) (p : ℕ → ℕ) (j : ℕ) : Decidable (HasSmall N p j) := by
  unfold HasSmall
  infer_instance

def allowance (N : ℕ) (p : ℕ → ℕ) (j : ℕ) :=
  max (edgeCredit N j (p j)) (if HasSmall N p j then 7*p j else 0)

/-- A one-turn test propagated by comparing the two exterior bars of a square. -/
def Future (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (N : ℕ) (p : ℕ → ℕ)
    (s : Finset ℕ) (A : Config m) (c : ℕ → ℕ) : Prop :=
  ∀ {D : RankData m}, D.Rel = Selection.nextRel T k → ∀ {j B}, On N j → j ∉ s →
    Step T D hn N p j A B → Ordered (nextRoots T hn) N p B →
    51*p j + 2 ≤ (B.s j).width + debt s j (p j) + c j

def edge (N : ℕ) (p : ℕ → ℕ) (j : ℕ) := edgeCredit N j (p j)

/-- An upper bound for unturned bars and a lower bound for all bars.
A turned bar may have only 52 periods before paying for its neighbours. -/
structure Reserve (n N : ℕ) (p : ℕ → ℕ) (s : Finset ℕ) (A : Config m) : Prop where
  low : ∀ j, On N j → (if j ∈ s then 51*p j else 45*p j) ≤
    (A.s j).width + debt s j (p j) + (if j ∈ s then edgeCredit N j (p j) else 0)
  high : ∀ j, On N j → j ∉ s →
    (A.s j).width + 72*p j ≤ n*p j + spent N A s j (p j) + allowance N p j
  keep : ∀ j, On N j → (if j ∈ s then 11*p j else 10*p j) + remaining N A s j (p j) ≤ (A.s j).width
  stamp : ∀ j, On N j → j ∉ s → ∀ F, Ordered F N p A →
    Marked F A.w (p j) (A.s j) (due N A s j (p j))
  inside : ∀ i ∈ s, On N i

open Burnside253.Step (withRoots)

def Permit (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (X : Wd m) (p : ℕ) (I : Span) : Prop :=
  I.width+65*p ≤ n*p ∧ HasShortGate T ∧ PriorSmall (nextRoots T hn) X p I.start ∧
    FirstCredit T (withRoots T) X p I.start (I.width+72*p-n*p+2)

def Qualified (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (X : Wd m) (p : ℕ) (I : Span) : Prop :=
  I.width+72*p ≤ n*p ∨ Permit T hn X p I ∨ Permit T hn (invRev X) p (I.reflect X.length)

def Flexible (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (X : Wd m) : Prop :=
  X ∈ T.Can k ∧ ∀ {p I}, Bar (nextRoots T hn) X p I → 52*p ≤ I.width → Qualified T hn X p I

structure Valid (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (N : ℕ)
    (p : ℕ → ℕ) (s : Finset ℕ) (A : Config m) : Prop extends Ordered (nextRoots T hn) N p A where
  can : A.w ∈ T.Can k
  low : ∀ j, On N j → 45*p j ≤ (A.s j).width + debt s j (p j)
  turned : ∀ j, On N j → j ∈ s → 51*p j ≤ (A.s j).width + debt s j (p j)
  high : ∀ j, On N j → j ∉ s → (A.s j).width + 65*p j ≤ n*p j + debt s j (p j)
  high_long : ∀ j, On N j → j ∉ s → ¬ HasShortGate T →
    (A.s j).width + 72*p j ≤ n*p j + debt s j (p j)
  future : Future T hn N p s A (fun _ => 0)
  origin : s = ∅ → ∀ j, On N j → Qualified T hn A.w (p j) (A.s j)

  reserve : Reserve n N p s A

variable {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n} {N i j : ℕ} {A : Config m}
    {p : ℕ → ℕ} {s : Finset ℕ}

theorem Reserve.clean (h : Reserve n N p s A) (j : ℕ) (hj : On N j)
    (own : j ∉ s) (F : Roots (Fin m × Bool)) (ord : Ordered F N p A) :
    Marked F A.w (p j) (A.s j) (unpaid s j) := by
  obtain ⟨x,c,p,r,a,l,u,cl⟩ := h.stamp j hj own F ord
  exact ⟨x,c,p,r,a,l,(Nat.add_le_add_left (Nat.mul_le_mul_right _ (due_low ..)) _).trans u,cl⟩

theorem Reserve.fresh_beside (h : Reserve n N p s A) (hj : On N j)
    (own : j ∉ s) (no : i ∉ s) (near : j+1 = i ∨ i+1 = j) :
    25*p j ≤ (A.s j).width := by
  have keep := h.keep j hj
  simp only [remaining,ite_eq_right own] at keep
  have := charge_ge (p j) (touch N A (j-1))
  have := charge_ge (p j) (touch N A j)
  have := charge_ge (p j) (touch N A i)
  rcases near with l|r
  · rw [l,ite_eq_right no] at keep
    omega
  rw [show j-1=i by omega,ite_eq_right no] at keep
  omega

theorem Valid.beside (h : Valid T hn N p s A) (hj : On N j)
    (no : i ∉ s) (near : j+1 = i ∨ i+1 = j) : 25*p j ≤ (A.s j).width := by
  by_cases own : j ∈ s
  · have low := h.turned j hj own
    unfold debt at low
    rcases near with l|r
    · rw [l,ite_eq_right no] at low
      split at low <;> omega
    · rw [show j-1 = i by omega,ite_eq_right no] at low
      split at low <;> omega
  exact h.reserve.fresh_beside hj own no near

end Burnside253.Paths.Track
end

-- Burnside253/CornerBars
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Bounds in terms of actual neighbouring intersections. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k p q r j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I I' J J' K : Span}


theorem Bar.contact (old : Bar F A p I) (next : Bar F A q J)
    (lt : I.start < J.start) : I.contact J < 11*p ∧ I.contact J < 11*q := by
  have early := old.order next lt
  obtain ⟨_,x,cx,rfl,rx⟩ := old
  obtain ⟨_,y,cy,rfl,ry⟩ := next
  have := rx.ordered_overlap ry cx cy lt early
  have := x.pos
  have := y.pos
  unfold Span.contact
  omega

/-- For widths at least (j+10)p the joint budget for the two contacts
is strictly below 21p plus the excess over (j+10)p. -/
theorem Bar.contacts (left : Bar F A q I) (middle : Bar F A p J) (right : Bar F A r K)
    (lt : I.start < J.start) (gt : J.start < K.start)
    (wide : j*p+10*p ≤ J.width) :
    j*p + I.contact J + J.contact K < J.width+11*p := by
  have lu := (left.contact middle lt).2
  have rv := (middle.contact right gt).1
  by_cases lo : J.start ≤ I.stop
  swap
  · have : I.contact J = 0 := Nat.sub_eq_zero_of_le (by omega)
    omega
  by_cases ro : K.start ≤ J.stop
  swap
  · have : J.contact K = 0 := Nat.sub_eq_zero_of_le (by omega)
    omega
  have lstop := left.order middle lt
  have rstop := middle.order right gt
  obtain ⟨_,y,cy,rfl,ry⟩ := left
  obtain ⟨_,x,cx,rfl,rx⟩ := middle
  obtain ⟨_,z,cz,rfl,rz⟩ := right
  have h : Match x y J.start (I.contact J) :=
    rx.common ry.toReads le_rfl lt.le lstop.le le_rfl
  have g : Match x z K.start (J.contact K) :=
    rx.common rz.toReads gt.le le_rfl le_rfl rstop.le
  have w : J.start+j*x.p+10*x.p ≤ K.start+J.contact K := by
    rw [Span.contact,Nat.add_sub_of_le ro,Span.stop]
    omega
  have bound := two_ends cx cy cz (ry.distinct rx lt lstop lo).symm
    (rx.distinct rz gt rstop ro) h g w
  unfold Span.contact Span.stop at ro bound ⊢
  omega

/-- Two charges of 10p plus the corresponding final contacts, added
to an initial width at most (j−31)p, cannot reach (j+10)p. -/
theorem Bar.both_room (left : Bar F A q I) (middle : Bar F A p J) (right : Bar F A r K)
    (lt : I.start < J.start) (gt : J.start < K.start)
    (upper : J.width + 11*p ≤ j*p + I.contact J + J.contact K) :
    J.width < j*p+10*p :=
  Nat.lt_of_not_ge fun wide => upper.not_gt (left.contacts middle right lt gt wide)

/-- On turning the right bar, only its actual new intersection with
the left bar can be charged in addition to the short triangle side. -/
theorem Side.gain_left_paid (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (same : I.start = I'.start)
    (big : 31*p ≤ I.width ∨ 20*p+I.contact J ≤ I.width) :
    I'.width < I.width + 10*p + I'.contact J' := by
  have early := old.order (ed.bars sel hn).1 lt
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,st',wd,_⟩ := ed
  obtain ⟨y,z,l,c,d,_,change,_,hc,_,_⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  unfold Span.contact at big
  rw [st] at lt big
  change I.stop < J.start + J.width at early
  rw [st,wd] at early
  obtain ⟨f,run,_,start,keep,_,_,unchanged⟩ := one_end_paid
    change read cx lt early (by unfold Span.stop at big ⊢;omega)
  obtain ⟨wide,u,_,pu,sight⟩ := now
  have pos := x.pos
  have same_line := eq_of_one (run.common sight.toReads (l:=I.start) (r:=I.start+x.p)
    le_rfl same.ge (by omega) (by unfold Span.stop;omega)) pu.symm (by omega)
  subst u
  have stop := (run.coincide sight (by omega) (by unfold Span.stop;omega)).2
  by_cases short : I.stop < l
  · have := unchanged short
    unfold Span.stop at stop this
    omega
  have mid := change.newCut
  have side := change.newSide.bound cx
    (run.restrict (a:=l) (b:=min f c) (by omega) (by omega) (by omega))
    le_rfl (min_le_right ..)
  unfold Span.contact
  unfold Span.stop at stop short ⊢
  omega

theorem Side.gain_left (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (same : I.start = I'.start)
    (big : 31*p ≤ I.width) :
    I'.width < I.width + 10*p + I'.contact J' :=
  ed.gain_left_paid sel old now lt same (.inl big)

/-- The same estimate for a turn of the left neighbour. -/
theorem Side.gain_right_paid (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : J.start < I.start) (same : A.length-I.stop = B.length-I'.stop)
    (big : 31*p ≤ I.width ∨ 20*p+J.contact I ≤ I.width) :
    I'.width < I.width + 10*p + J'.contact I' := by
  have lt' : (I.reflect A.length).start < (J.reflect A.length).start := by
    have := (ed.bars sel hn).1.order old lt
    have := old.bound
    unfold Span.reflect
    simp only
    omega
  have len : (I.reflect A.length).contact (J.reflect A.length) = J.contact I := by
    have := (ed.bars sel hn).1.bound
    have := old.bound
    simp only [Span.reflect, Span.contact, Span.stop] at *
    omega
  have e := (ed.mirror sel).gain_left_paid sel (old.mirror sel) (now.mirror sel) lt' same
    (by rw [len, Span.width_reflect];exact big)
  have := (ed.bars sel hn).2.bound
  have := now.bound
  rw [Span.width_reflect,Span.width_reflect,Span.contact,Span.end_refl now.bound] at e
  simp only [Span.reflect] at e
  unfold Span.contact
  unfold Span.stop at *
  omega

theorem Side.gain_right (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : J.start < I.start) (same : A.length-I.stop = B.length-I'.stop)
    (big : 31*p ≤ I.width) :
    I'.width < I.width + 10*p + J'.contact I' :=
  ed.gain_right_paid sel old now lt same (.inl big)

end Burnside253.Paths.Square
end
