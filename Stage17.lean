module
public import Stage05
public import Stage10
public import Stage12
public import Stage14
public import Stage15
public import Stage16

@[expose] public section

-- Burnside253/CornerChain
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! The realized chain excludes the numerical obstruction of Room227
for every live site, every direction and every pair of neighbour bits. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
section records
variable {hn : 1 ≤ n}
open Descending (State Chain live site entry)
open Cube (patch)
variable {O : Config m} {g : Cube227 T D hn N p O} {Z : Chain}

structure Records227 (g : Cube227 T D hn N p O) (Z : Chain) : Prop where
  length : Z.length = N
  period : ∀ i, live Z i → (entry Z i).p = p i
  reading : ∀ i, live Z i → ∀ l b r,
    (entry Z i).F l b r = (g.w (patch i l b r) i : ℤ)

  tags : ∀ i, live Z i → ∀ l b r,
    (entry Z i).tag l b r = true ↔ g.mark (patch i l b r) i 85
  boost : ∀ i, live Z i → (entry Z i).bonus = decide (n = 191)

namespace Records227
variable (h : Records227 g Z)
include h

theorem isOn : live Z i ↔ On N i := by unfold live On;rw [h.length]

theorem length_at (hi : live Z i) (x : State) :
    Sweep.len Z x i = (((g.v x).s i).width : ℤ) := by
  unfold Sweep.len
  change (entry Z i).F (x (i-1)) (x i) (x (i+1)) = (g.w x i : ℤ)
  rw [h.reading i hi,← g.reduce (h.isOn.mp hi)]

theorem ends (hi : live Z i) (d : Bool) (off : ¬ live Z (Descending.next i d)) :
    Descending.flat (site Z i d) := by
  intro a b
  rw [h.isOn] at off
  cases d
  · change (entry Z i).F false b a = (entry Z i).F true b a
    rw [h.reading _ hi,h.reading _ hi,Cube227.w,Cube227.w,g.flatL off]
  · change (entry Z i).F a b false = (entry Z i).F a b true
    rw [h.reading _ hi,h.reading _ hi,Cube227.w,Cube227.w,g.flatR off]

theorem edit (hi : live Z i) (d l b : Bool) :
    let t := site Z i d
    Neighbors T D hn t.p t.q (t.F l b false) (t.F l b true) := by
  by_cases hj : live Z (Descending.next i d)
  swap
  · exact .inl (h.ends hi d hj l b)
  have oi := h.isOn.mp hi
  have big := oi.1
  have oj := h.isOn.mp hj
  cases d
  · have e := (g.pair oj (patch i false b l)).near i oi (.inr (show i-1+1=i by omega))
    change On N (i-1) at oj
    simp only [Descending.next,Bool.false_eq_true,↓reduceIte,Cube.updL oi] at e
    simp only [site,Descending.next,Bool.false_eq_true,↓reduceIte] at hj ⊢
    rw [h.period i hi,h.period _ hj,h.reading i hi,h.reading i hi]
    exact e
  · have e := (g.pair oj (patch i l b false)).near i oi (.inl rfl)
    simp only [Descending.next,↓reduceIte,Cube.updR] at e
    simp only [site,Descending.next,↓reduceIte] at hj ⊢
    rw [h.period i hi,h.period _ hj,h.reading i hi,h.reading i hi]
    exact e


theorem strict_room (hi : live Z i) (l r : Bool) :
    (entry Z i).F l false r + 31*(entry Z i).p < (n:ℤ)*(entry Z i).p := by
  rw [h.reading _ hi,h.period _ hi]
  exact_mod_cast g.turn_room (patch i l false r) (h.isOn.mp hi) (by simp [patch])

theorem fits (hi : live Z i) (d : Bool) : Room.Fits (site Z i d) n := by
  intro l r
  have a := h.strict_room hi l r
  have b := h.strict_room hi r l
  cases d <;> simp only [site,Bool.false_eq_true,↓reduceIte] <;> omega

theorem no_corner (eq : n = 227) (hi : live Z i) (d : Bool) :
    site Z i d ≠ Room227.exampleSite := by
  intro bad
  have q := h.fits hi d
  rw [bad,eq] at q
  exact Room227.arithmetic_obstruction.2.2.2.2 q

theorem at_eleven (eq : n = 227) (hi : live Z i) (per : (entry Z i).p = 11)
    (l r : Bool) : (entry Z i).F l false r ≤ 2155 := by
  have a := h.strict_room hi l r
  rw [per,eq] at a
  norm_num at a
  omega

theorem sheet (lb : 227 ≤ n) (hw : Strip T D 83 O.w)
    (initial : Coverage (nextRoots T hn) N ∅ O) :
    Sheet227 T D Z (fun x => (g.v x).w) (fun x i => ((g.v x).s i).start) lb := by
  refine ⟨g.rules.selected,by rw [g.start];exact hw,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have low := (g.valid zero).reserve.low i (h.isOn.mp hi)
    simp only [active_zero,debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero] at low
    rw [h.length_at hi]
    change 45 * ((entry Z i).p:ℤ) ≤ _
    rw [h.period i hi]
    exact_mod_cast low
  · intro x y a
    rw [g.agree (x:=x) (y:=y) (fun i hi => a i (h.isOn.mpr hi))]
  · intro x i hi
    obtain ⟨L,U,R,a,S,X,G,Y,t,c,e,a₁,a₂,s₁,s₂,w₁,w₂⟩ := (g.pair (h.isOn.mp hi) x).side
    exact ⟨L,U,R,a,S,X,G,Y,t,c,(h.period i hi).trans e,a₁,a₂,s₁,s₂,
      (h.length_at hi _).trans (congrArg Nat.cast w₁),
      (h.length_at hi _).trans (congrArg Nat.cast w₂)⟩
  · intro i hi d l b r r'
    cases r <;> cases r'
    · exact Or.inl rfl
    · exact h.edit hi d l b
    · exact (h.edit hi d l b).symm
    · exact Or.inl rfl
  · intro i hi;rw [h.boost _ hi];simp;omega
  · exact fun _ hi => h.ends hi
  · intro x i hi
    by_cases e : i = Z.length
    · rw [e]
    · have fin : live Z Z.length := ⟨hi.1.trans_le hi.2,le_rfl⟩
      exact ((g.valid x).lt _ _ (h.isOn.mp hi) (h.isOn.mp fin) (lt_of_le_of_ne hi.2 e)).le
  · intro x u hu lg
    obtain ⟨i,oi,e,per⟩ := ((g.reach x).coverage g.rules.selected initial).final
      (g.valid x).toOrdered u hu lg
    have hi := h.isOn.mpr oi
    exact ⟨i,hi,by rw [e];rfl,(h.period i hi).trans per,
      by rw [h.length_at hi,e];rfl⟩

end Records227

end records
open Descending (State live entry SetB site)
open Marks (chain Frame)
variable {O : Config m} {W : Wd m}

theorem Cube227.frames {hn : 1 ≤ n} (g : Cube227 T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (ties : Priorities) :
    ∃ A : Descending.Chain, Records227 g A ∧
      ∀ i, live A i → (entry A i).tie = ties i := by
  classical
  let value : ℕ → Descending.Entry := fun i =>
    ⟨p i,fun l b r => (g.w (Cube.patch i l b r) i : ℤ),ties i,
      fun l b r => decide (g.mark (Cube.patch i l b r) i 85),decide (n=191)⟩
  let A : Descending.Chain := List.ofFn (fun k : Fin N => value (k.val+1))
  have len : A.length = N := by simp [A]
  have atI (i) (hi : live A i) : entry A i = value i := by
    rw [entry,dite_eq_left hi]
    simp only [A,List.getElem_ofFn,Nat.sub_add_cancel hi.1]
  refine ⟨A,⟨len,?_,?_,?_,?_⟩,?_⟩
  · intro i hi; rw [atI i hi]
  · intro i hi l b r; rw [atI i hi]
  · intro i hi l b r; rw [atI i hi];exact decide_eq_true_iff
  · intro i hi; rw [atI i hi]
  · intro i hi; rw [atI i hi]

structure FamilyAt227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (lb : 227 ≤ n) (W : Wd m) (ties : Priorities) where
  frame : Descending.Chain
  w : State → Wd m
  start : State → ℕ → ℕ
  sheet : Sheet227 T D frame w start lb
  room : ∀ i, live frame i → ∀ d,
    Room.Fits (site frame i d) n
  base : W = w zero
  priority : ∀ i, live frame i →
    (entry frame i).tie = ties i

theorem build_all227 (lb : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) (ties : Priorities) : Nonempty (FamilyAt227 T D lb W ties) := by
  obtain ⟨N,p,O,rfl,valid,cover,ix⟩ := initial227 lb sel hx
  let g := Cube227.make (rules227 sel) valid
  obtain ⟨f,records,pri⟩ := g.frames ix ties
  exact ⟨⟨f,fun x => (g.v x).w,fun x i => ((g.v x).s i).start, records.sheet lb hx cover,
    fun _ hi => records.fits hi,by rw [g.start],pri⟩⟩

noncomputable def family227 (lb : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) (ties : Priorities) : FamilyAt227 T D lb W ties :=
  Classical.choice (build_all227 lb sel hx ties)

namespace FamilyAt227
variable {lb : 227 ≤ n} {ties : Priorities} (g : FamilyAt227 T D lb W ties)

noncomputable def answer : Wd m :=
  g.w (Incoming.solve g.frame n)

theorem orbit : Orbit227 T D lb W g.answer :=
  ⟨_,_,_,g.sheet,g.base,rfl⟩

theorem output : Strip T D 44 g.answer :=
  ⟨g.sheet.can _,g.sheet.models.output (by omega)⟩

theorem path : Connected T D (n-40) W g.answer := by
  conv => lhs;rw [g.base]
  exact g.sheet.trajectory

theorem invariant :
    (setData T D).toTower.cls (k+1) g.answer = (setData T D).toTower.cls (k+1) W ∧
      (W ≠ [] ↔ g.answer ≠ []) :=
  Paths.invariant g.sheet.selected (by omega) g.path

theorem models : Models (roots D n) n W g.answer := by
  conv => arg 3;rw [g.base]
  exact g.sheet.models

theorem small (fit : Fits (roots D n) (n-44) W) : g.answer = W :=
  g.models.small (by omega) fit

end FamilyAt227

theorem all_output227 (lb : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) :
    ∃ B, Orbit227 T D lb W B ∧ Strip T D 44 B ∧ Connected T D (n-40) W B ∧
      (setData T D).toTower.cls (k+1) B = (setData T D).toTower.cls (k+1) W ∧
      (W ≠ [] ↔ B ≠ []) := by
  let g := family227 lb sel hx (fun _ _ _ => false)
  exact ⟨_,g.orbit,g.output,g.path,g.invariant⟩

end Burnside253.Paths.Track
end

-- Burnside253/CornerSweep
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Sweep from offset 83 to 41 at exponent 227. All its long turns
lift to every other family containing the source. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State)
open Sweep (Width Flip)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Chain} {w : State → Wd m} {s : State → ℕ → ℕ} {hn : 227 ≤ n}

namespace Sheet227
variable {x : State}

theorem closure125 (h : Sheet227 T D A w s hn) {Y : Wd m} (hx : Strip T D 125 (w x))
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

theorem source125 (h : Sheet227 T D A w s hn) {y : State}
    (hx : Width A n 125 x) (f : Flip A 190 x y) : ChartWords.LongTurn T D (w x) (w y) := by
  obtain ⟨i,hi,big,rfl⟩ := f
  obtain ⟨L,U,R,a,S,eq,_,per,u,root,occ,pow,out⟩ := h.turn_at (hx.mono (by omega)) hi
  rw [u,per] at big
  exact ⟨L,U,R,a,S,eq,root,occ,pow,by omega,out⟩

/-- Lift the entire path without specifying any alignment of indices
between the sheet running the sweep and the sheet following it. -/
theorem follow (h : Sheet227 T D A w s hn) {Y : Wd m}
    (path : LongPath T D (w x) Y) : ∃ y, w y = Y := by
  induction path with
  | refl => exact ⟨x,rfl⟩
  | tail _ e ih =>
    obtain ⟨y,hy⟩ := ih
    rw [← hy] at e
    exact h.closure125 e.1 e.2.2

theorem sweep83 (h : Sheet227 T D A w s hn) (hx : Strip T D 83 (w x)) :
    ∃ y, Core T D (w y) ∧ LongPath T D (w x) (w y) := by
  obtain ⟨y,hy,path⟩ := Sweep.core_keep_width h.good (by omega) (by decide) (h.reads.width hx)
  refine ⟨y,h.fit y 41 le_rfl hy,?_⟩
  clear hy
  induction path with
  | refl => exact .refl
  | tail _ e ih =>
    exact .tail ih ⟨h.fit _ 125 (by decide) e.1,h.fit _ 125 (by decide) e.2.1,
      h.source125 e.1 e.2.2⟩

end Sheet227

theorem LongPath.connected227 {X Y : Wd m} (hn : 227 ≤ n) (p : LongPath T D X Y) :
    Connected T D (n-40) X Y := by
  induction p with
  | refl => exact .refl _
  | tail _ e ih =>
    obtain ⟨u,v,L,U,R,a,S,eq,root,occ,pow,big,out⟩ := e
    refine .trans _ _ _ ih (.rel _ _ ⟨widen u (by omega),widen v (by omega),
      L,U,R,a,S,eq,root,occ,pow,?_,out⟩)
    rw [show n-(n-22)=22 by omega]
    omega

end Burnside253.Paths
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open FreeGroup (invRev)
variable {m n k c q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {X Y : Wd m}

private theorem invert_data {L U R a S : Wd m} (sel : D.Rel = Selection.nextRel T k)
    (hn : 1 ≤ n) (eq : X = L++U++R) (root : Selection.Root T k a)
    (maximal : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R)
    (pow : U++S = (List.replicate n a).flatten)
    (out : T.can k (L++invRev S++R) = Y) :
    ∃ b : Wd m, invRev X = invRev R++invRev U++invRev L ∧ Selection.Root T k b ∧
      ((setData T D).toTower.ctxS (k+1) 10).MaxOcc (invRev R) (invRev U) (invRev L) ∧
      invRev U++invRev S = (List.replicate n b).flatten ∧ b.length = a.length ∧
      T.can k (invRev R++invRev (invRev S)++invRev L) = invRev Y := by
  have ri := root.inverse le_rfl
  refine ⟨(invRev a).rotate S.length,?_,ri.rotate hn le_rfl _,reverse_occ hn sel maximal,
    ?_,by rw [List.length_rotate,FreeGroup.invRev_length],?_⟩
  · rw [eq,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  · rw [← L515.pow_rotate ri.prim.length_pos,← S41.invRev_pow,← pow,FreeGroup.invRev_append,
      ← FreeGroup.invRev_length (L₁:=S),List.rotate_append_length_eq]
  · rw [← out,← T.ih7 k le_rfl,FreeGroup.invRev_append,FreeGroup.invRev_append,
      List.append_assoc]

theorem ChartWords.LongTurn.inv227 {X Y : Wd m} (h : ChartWords.LongTurn T D X Y)
    (sel : D.Rel = Selection.nextRel T k) (hn : 227 ≤ n) :
    ChartWords.LongTurn T D (invRev X) (invRev Y) := by
  obtain ⟨L,U,R,a,S,eq,root,occ,pow,big,out⟩ := h
  obtain ⟨b,e,rb,rev,p,size,o⟩ := invert_data sel (by omega) eq root occ pow out
  exact ⟨_,_,_,b,_,e,rb,rev,p,by rw [size,FreeGroup.invRev_length];exact big,o⟩

end Burnside253.Paths

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {X Y Z U V : Wd m}

theorem empty227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 227 ≤ n) :
    Core T D [] := by
  constructor
  · have h := T.toTower.can_mem k le_rfl []
    rwa [T.toTower.can_nil (by omega) le_rfl] at h
  · intro a ha u hu _
    have := hu.length_le
    simp at this
    simp [this]

structure Reduction227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) where
  lower : 227 ≤ n
  selected : D.Rel = Selection.nextRel T k
  proj : Wd m → Wd m
  core : ∀ X, Core T D (proj X)
  path : ∀ X, Strip T D 83 X → LongPath T D X (proj X)

theorem exists_core227 (hn : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 X) : ∃ Y, Core T D Y ∧ LongPath T D X Y := by
  obtain ⟨g⟩ := Track.build_all227 hn sel hx (fun _ _ _ => false)
  have hz : Strip T D 83 (g.w zero) := by rw [← g.base];exact hx
  obtain ⟨y,cy,p⟩ := g.sheet.sweep83 hz
  exact ⟨_,cy,Eq.mp (congrArg (fun z => LongPath T D z (g.w y)) g.base.symm) p⟩

noncomputable def reduce227 (hn : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    Reduction227 T D := by
  classical
  have h (X : Wd m) : ∃ Y, Core T D Y ∧ (Strip T D 83 X → LongPath T D X Y) := by
    by_cases hx : Strip T D 83 X
    · obtain ⟨Y,hy,p⟩ := exists_core227 hn sel hx
      exact ⟨Y,hy,fun _ => p⟩
    · exact ⟨[],empty227 T D hn,fun a => (hx a).elim⟩
  exact ⟨hn,sel,fun X => (h X).choose,fun X => (h X).choose_spec.1,
    fun X => (h X).choose_spec.2⟩

theorem mirror_long227 (sel : D.Rel = Selection.nextRel T k) (hn : 227 ≤ n)
    (path : LongPath T D X Y) : LongPath T D (invRev X) (invRev Y) := by
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih ⟨strip_inv T D (by omega) sel e.1,
      strip_inv T D (by omega) sel e.2.1,e.2.2.inv227 sel hn⟩

theorem meeting227 (hx : Strip T D 83 X) (hu : Core T D U) (hv : Core T D V)
    (p : LongPath T D X U) (q : LongPath T D X V)
    (hn : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k) : Travel T D U V := by
  obtain ⟨g⟩ := Track.build_all227 hn sel hx (fun _ _ _ => false)
  rw [g.base] at p q
  obtain ⟨u,rfl⟩ := g.sheet.follow p
  obtain ⟨v,rfl⟩ := g.sheet.follow q
  exact g.sheet.connect sel (g.sheet.reads.core hu) (g.sheet.reads.core hv)

namespace Reduction227
variable (r : Reduction227 T D)

def code (X : Wd m) : Point T D :=
  ⟨{Y | Travel T D (r.proj X) Y},_,r.core X,rfl⟩

theorem code_iff : r.code X = r.code Y ↔ Travel T D (r.proj X) (r.proj Y) := by
  constructor
  · intro eq
    have e : r.proj Y ∈ (r.code X).val := by
      rw [eq]
      exact Relation.EqvGen.refl _
    exact e
  · intro e
    apply Subtype.ext
    ext Z
    change Travel T D (r.proj X) Z ↔ Travel T D (r.proj Y) Z
    exact ⟨fun p => .trans _ _ _ (.symm _ _ e) p,fun p => .trans _ _ _ e p⟩

theorem retract (hx : Core T D X) : Travel T D (r.proj X) X :=
  meeting227 (widen (p:=41) hx (by decide)) (r.core X) hx
    (r.path X (widen (p:=41) hx (by decide))) .refl r.lower r.selected

theorem on_core (hx : Core T D X) (hy : Core T D Y) :
    r.code X = r.code Y ↔ Travel T D X Y := by
  rw [r.code_iff]
  exact ⟨fun p => .trans _ _ _ (.symm _ _ (r.retract hx)) (.trans _ _ _ p (r.retract hy)),
    fun p => .trans _ _ _ (r.retract hx) (.trans _ _ _ p (.symm _ _ (r.retract hy)))⟩

theorem onto (q : Point T D) : ∃ X, Core T D X ∧ r.code X = q := by
  obtain ⟨Q,X,hx,rfl⟩ := q
  refine ⟨X,hx,?_⟩
  apply Subtype.ext
  ext Z
  change Travel T D (r.proj X) Z ↔ Travel T D X Z
  exact ⟨fun p => .trans _ _ _ (.symm _ _ (r.retract hx)) p,
    fun p => .trans _ _ _ (r.retract hx) p⟩

theorem long (hx : Strip T D 83 X) (hy : Strip T D 83 Y)
    (p : ChartWords.LongTurn T D X Y) : r.code X = r.code Y := by
  have q : LongPath T D X Y :=
    .single ⟨widen hx (by decide),widen hy (by decide),p⟩
  exact r.code_iff.mpr (meeting227 hx (r.core _) (r.core _) (r.path _ hx)
    (Relation.ReflTransGen.trans q (r.path _ hy)) r.lower r.selected)

theorem insert20 (hx : Strip T D 83 X) (hy : Strip T D 83 Y)
    (a : Insertion T 20 X Y) : r.code X = r.code Y := by
  have hn := r.lower
  obtain ⟨L,U,R,b,S,eq,rt,occ,pow,len,out⟩ :=
    realize r.selected (by omega) (by omega) hx a
  have := Nat.mul_le_mul_right b.length (show 191 ≤ n-20 by omega)
  have := rt.prim.length_pos
  exact r.long hx hy ⟨L,U,R,b,S,eq,rt,occ,pow,by omega,out⟩

theorem move (e : Move T D 83 X Y) : r.code X = r.code Y := by
  have hn := r.lower
  rcases orient r.selected (by omega) (by omega) e.1 e.2.2 with a|a
  · exact r.insert20 e.1 e.2.1 a
  · exact (r.insert20 e.2.1 e.1 a).symm

theorem same (p : Connected T D 83 X Y) : r.code X = r.code Y := by
  induction p with
  | rel _ _ e => exact r.move e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem insert41 (hx : Strip T D 83 X) (hy : Strip T D 83 Y)
    (a : Insertion T 41 X Y) : r.code X = r.code Y := by
  have hn := r.lower
  obtain ⟨L,U,R,b,S,eq,rt,occ,pow,len,out⟩ :=
    realize r.selected (by omega) (by omega) hx a
  apply r.move
  have := Nat.mul_le_mul_right b.length (show 22 ≤ n-41 by omega)
  exact ⟨hx,hy,L,U,R,b,S,eq,rt,occ,pow,by rw [show n-(n-22)=22 by omega];omega,out⟩

theorem inv_proj (hx : Strip T D 83 X) : r.code (invRev X) = r.code (invRev (r.proj X)) := by
  have hn := r.lower
  have a := strip_inv T D (by omega) r.selected hx
  have b : Core T D (invRev (r.proj X)) :=
    strip_inv T D (by omega) r.selected (q:=41) (r.core X)
  apply r.code_iff.mpr
  exact .trans _ _ _ (meeting227 a (r.core _) b (r.path _ a)
    (mirror_long227 r.selected hn (r.path _ hx)) hn r.selected) (.symm _ _ (r.retract b))

theorem inverse (hx : Strip T D 83 X) (hy : Strip T D 83 Y) (eq : r.code X = r.code Y) :
    r.code (invRev X) = r.code (invRev Y) :=
  (r.inv_proj hx).trans ((r.same ((travel_path (r.code_iff.mp eq)).inv r.selected
    (le_trans (by decide) r.lower))).trans (r.inv_proj hy).symm)

end Reduction227
end Burnside253.Paths.Hub
end

-- Burnside253/CornerBoundary
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! At the lower exponent the last old image can fall below the marking
threshold. Instead minimize at the rightmost image that is still marked.
The minimax prefix tolerates this change and every later image stays small. -/
namespace Burnside253.Sweep
open Descending Adaptive
variable {A : Chain} {n : ℤ}

def Boundary (A : Chain) (n : ℤ) (y : State) : Prop :=
  ∀ j, live A j → ¬ bound A n 20 y j → ∃ i, live A i ∧ j < i ∧
    52 * (site A i true).p ≤ len A y i

theorem boundary (g : Descending.Good A n) (hn : 187 ≤ n) (x : State) :
    ∃ y, Width A n 41 y ∧ Boundary A n y := by
  classical
  let z := leftTarget A x
  let S := (Finset.range (A.length+1)).filter fun i =>
    live A i ∧ 52 * (site A i true).p ≤ len A z i
  have mem (i) : i ∈ S ↔ live A i ∧ 52 * (site A i true).p ≤ len A z i := by
    simp only [S,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun h => ⟨by have := h.1.2;omega,h⟩⟩
  have hiN (i) := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (site A i true).p)
  have big (i) (hi : live A i) (bad : ¬ bound A n 20 z i) : i ∈ S := by
    apply (mem i).mpr
    unfold bound at bad
    rw [add_mul] at bad
    exact ⟨hi,by have := hiN i;omega⟩
  by_cases ne : S.Nonempty
  swap
  · exact ⟨z,left_core g x,fun j hj bad => (ne ⟨_,big j hj bad⟩).elim⟩
  let i := S.max' ne
  obtain ⟨hi,lg⟩ := (mem i).mp (S.max'_mem ne)
  have high (j) (mj : j ∈ S) : j ≤ i := S.le_max' j mj
  by_cases cheap : bound A n 20 z i
  · refine ⟨z,left_core g x,?_⟩
    intro j hj bad
    exact ⟨i,hi,lt_of_le_of_ne (high j (big j hj bad)) (by rintro rfl;contradiction),lg⟩
  let y := Function.update z i (!(z i))
  have mid : bound A n 20 y i ∧ 52 * (site A i true).p ≤ len A y i := by
    have u := left_core g x i hi
    change bound A n 41 z i at u
    have h := (g.table _ hi true).sum (z (i-1)) (z i) (z (i+1))
    have pos := hi.1
    unfold bound len at cheap u
    rw [add_mul] at cheap u
    simp only [Site.H] at h
    simp only [bound,len,y,Function.update_self,Function.update_of_ne (show i-1 ≠ i by omega),
      Function.update_of_ne (show i+1 ≠ i by omega),add_mul]
    have := hiN i
    omega
  have later (j) (hj : live A j) (lt : i < j) : bound A n 20 y j := by
    have small : len A z j < 52 * (site A j true).p :=
      lt_of_not_ge fun h => (high _ ((mem j).mpr ⟨hj,h⟩)).not_gt lt
    have row := (g.table _ hj true).row (y (j-1)) (z (j-1)) (z j) (z (j+1))
    unfold len at small
    unfold bound len
    rw [show y j = z j by simp [y,lt.ne'],show y (j+1) = z (j+1) by simp [y,show j+1 ≠ i by omega],
      add_mul]
    have := hiN j
    omega
  refine ⟨y,?_,?_⟩
  · intro j hj
    rcases lt_trichotomy j i with lt|rfl|gt
    · unfold bound len
      rw [show y j = leftTarget A x j by simp [y,lt.ne,z],
        show y (j-1) = leftTarget A x (j-1) by simp [y,z,show j-1 ≠ i by omega],left_eq x hj]
      exact (chosen_bound (g.table j hj false) (y (j+1)) _).le
    · exact mid.1.mono (by decide)
    · exact (later j hj gt).mono (by decide)
  · intro j hj bad
    exact ⟨i,hi,lt_of_not_ge (fun h => bad (h.eq_or_lt.elim (by rintro rfl;exact mid.1)
      (later j hj))),mid.2⟩
end Burnside253.Sweep
end

-- Burnside253/BridgeEdge
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Canonicalized factors have a short extra word on either side.
A mark meeting such an end is an extreme mark. Each extreme costs
one fewer neighboring change in the cube construction. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span Label span)
variable {m n k N i p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {I J : Span} {X L V R P M Q W : Wd m}

theorem end_stop (cut : X = L++R) (hr : Fits F.set 20 R)
    (bar : Bar F X p I) (after : Bar F X q J) (big : 45*q ≤ J.width)
    (lt : I.start < J.start) : I.stop ≤ L.length := by
  have aux := (bar.contact after lt).2
  obtain ⟨_,y,h,rfl,w⟩ := after
  rw [cut] at w
  have b := tail_bound hr _ _ _ h w
  have := y.pos
  unfold Span.contact Span.stop at *
  omega

theorem end_start {one : 1 ≤ n} (sel : D.Rel = Selection.nextRel T k)
    (cut : X = L++R) (fl : Fits (nextRoots T one).set 20 L)
    (bar : Bar (nextRoots T one) X p I) (before : Bar (nextRoots T one) X q J)
    (big : 45*q ≤ J.width) (lt : J.start < I.start) : L.length ≤ I.start := by
  have hi := bar.bound
  have hj := before.bound
  have t := end_stop (X:=invRev X) (L:=invRev R) (by rw [cut,FreeGroup.invRev_append])
    (next_inv_fit T one fl) (bar.mirror sel) (before.mirror sel) big
    (by have := before.order bar lt;unfold Span.reflect;dsimp;omega)
  rw [Span.end_refl hi,FreeGroup.invRev_length,cut,List.length_append] at t
  omega

private theorem left_cut (eq : L++V = P++M++Q) (left : L.length ≤ P.length) :
    ∃ H, V = H++M++Q := by
  have le : L <+: P :=
    List.prefix_of_prefix_length_le (List.prefix_append L V)
      (show P <+: L++V from ⟨M++Q,by rw [eq,List.append_assoc]⟩) left
  obtain ⟨H,rfl⟩ := le
  exact ⟨H,List.append_cancel_left (by simpa only [List.append_assoc] using eq :
    L++V = L++(H++M++Q))⟩

private theorem right_cut (eq : V++R = P++M++Q) (right : P.length+M.length ≤ V.length) :
    ∃ H, V = P++M++H := by
  have le : P++M <+: V :=
    List.prefix_of_prefix_length_le (List.prefix_append (P++M) Q)
      (show V <+: P++M++Q from ⟨R,eq⟩) (by rw [List.length_append];exact right)
  exact le.imp (fun _ h => h.symm)

theorem edge_width (hn : 191 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (eq : W = L++V++R) (fl : Fits (roots D n) 20 L) (fv : Fits (roots D n) (n+44) V)
    (fr : Fits (roots D n) 20 R) {g : ℕ → ℕ} {O : Config m} (word : O.w = W)
    (ord : Ordered (nextRoots T (by omega)) N g O)
    (large : ∀ j, On N j → Square.Rich (nextRoots T (by omega)) O.w (g j) (O.s j))
    (hi : On N i) : (O.s i).width + 72*g i ≤ n*g i + edgeCredit N i (g i) := by
  have a := ord.bar _ hi
  have b := large i hi
  have left : On N (i-1) → L.length ≤ (O.s i).start := by
    intro hl
    apply end_start sel (X:=O.w) (R:=V++R) (by rw [word,eq,List.append_assoc]) _
      a (ord.bar _ hl) (large _ hl).width (ord.lt _ _ hl hi (by have := hi.1;omega))
    rwa [nextRoots_eq T D _ sel]
  have right : On N (i+1) → (O.s i).stop ≤ (L++V).length := by
    intro hr
    apply end_stop (X:=O.w) (R:=R) (by rw [word,eq]) _ a
      (ord.bar _ hr) (large _ hr).width (ord.lt _ _ hi hr (by omega))
    rwa [nextRoots_eq T D _ sel]
  obtain ⟨u,hu,hp,hs⟩ := b.hit
  obtain ⟨P,M,Q,c,e,s,t,w,hc,p,f,_⟩ :=
    Marks.literal (nextRoots_ctx T D (by omega) sel) hu
  change c ∈ BurnsideOdd.S72.Rt (setData T D).toTower (k+1) at hc
  rw [rt_eq T D] at hc
  rw [hp] at p
  have whole := (word.trans eq).symm.trans e
  have pos := Nat.mul_le_mul_right (g i) hn
  rw [hs] at left right ⊢
  simp only [Span.stop,Marks.Mark.width,List.length_append] at right
  change On N (i-1) → L.length ≤ u.start at left
  change u.width + _ ≤ _
  rw [← w]
  unfold edgeCredit
  by_cases hl : On N (i-1)
  · rw [ite_eq_left hl]
    by_cases hr : On N (i+1)
    · rw [ite_eq_left hr]
      obtain ⟨H,h⟩ := right_cut whole (by rw [List.length_append];have := right hr;omega)
      obtain ⟨K,k⟩ := left_cut h (by have := left hl;omega)
      have bd := fv _ hc M ⟨K,H,k.symm⟩ f
      rw [p,Nat.add_mul] at bd
      omega
    · rw [ite_eq_right hr]
      rw [List.append_assoc] at whole
      obtain ⟨K,h⟩ := left_cut whole (by have := left hl;omega)
      have bd := (fv.append fr) _ hc M ⟨K,Q,h.symm⟩ f
      rw [p,Nat.add_mul,Nat.add_mul] at bd
      omega
  · rw [ite_eq_right hl]
    by_cases hr : On N (i+1)
    · rw [ite_eq_left hr]
      obtain ⟨H,h⟩ := right_cut whole (by rw [List.length_append];have := right hr;omega)
      have bd := (fl.append fv) _ hc M ⟨P,H,h.symm⟩ f
      rw [p,Nat.add_mul,Nat.add_mul] at bd
      omega
    · rw [ite_eq_right hr]
      have bd := ((fl.append fv).append fr) _ hc M ⟨P,Q,whole.symm⟩ f
      rw [p,Nat.add_mul,Nat.add_mul,Nat.add_mul] at bd
      omega

end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Square (Label span)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {F : Roots (Fin m × Bool)} {p : ℕ → ℕ} {O : Config m} {W : Wd m}

theorem initial_ends_of {A V B : Wd m} (hn : 191 ≤ n) (sel : D.Rel = Selection.nextRel T k) {O : Config m} {r : ℕ → ℕ} (hx : O.w ∈ T.Can k)
    (eq : O.w = A++V++B) (fl : Fits (roots D n) 20 A)
    (fv : Fits (roots D n) (n+44) V) (fr : Fits (roots D n) 20 B)
    (ix : Index (nextRoots T (by omega)) N r O) (ord : Ordered (nextRoots T (by omega)) N r O) :
    Valid227 T (by omega) N r ∅ O := by
  have low (j) (hj : On N j) := ix.rich45 hj
  refine ⟨ord,hx,?_,?_⟩
  swap
  · intro D' sel' i B hi _ step _
    have := edge_width hn sel eq fl fv fr (O:=O) rfl ord low hi
    have := (step.side.cost sel').1
    unfold edge
    omega
  constructor
  · intro i hi
    simpa [debt] using (low i hi).width
  · intro i hi _
    have := edge_width hn sel eq fl fv fr (O:=O) rfl ord low hi
    unfold allowance
    omega
  · intro j hj
    exact ord.start_room hj (low j hj) (ix.safe j hj)
  · intro i hi _ F ord'
    exact (ord.start_stamp hi (ix.rich45 hi) (ix.safe i hi)).reroot (ord'.bar i hi)
  · simp

theorem initial_ends {A V B : Wd m} (hn : 191 ≤ n) (sel : D.Rel = Selection.nextRel T k) (hx : W ∈ T.Can k)
    (eq : W = A++V++B) (fl : Fits (roots D n) 20 A)
    (fv : Fits (roots D n) (n+44) V) (fr : Fits (roots D n) 20 B) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧ Valid227 T (by omega) N p ∅ O ∧
      Coverage (nextRoots T (by omega)) N ∅ O ∧ Index (nextRoots T (by omega)) N p O := by
  let E := nextRoots T (by omega)
  obtain ⟨N,p,O,rfl,ix,_,ord⟩ := Index.make (Anchors.required E W)
  have low (j) (hj : On N j) := ix.rich45 hj
  refine ⟨N,p,O,rfl,⟨ord,hx,?_,?_⟩,ix.coverage,ix⟩
  swap
  · intro D' sel' i B hi _ step _
    have := edge_width hn sel eq fl fv fr (O:=O) rfl ord low hi
    have := (step.side.cost sel').1
    unfold edge
    omega
  constructor
  · intro i hi
    simpa [debt] using (low i hi).width
  · intro i hi _
    have := edge_width hn sel eq fl fv fr (O:=O) rfl ord low hi
    unfold allowance
    omega
  · intro j hj
    exact ord.start_room hj (low j hj) (ix.safe j hj)
  · intro i hi _ F ord'
    exact (ord.start_stamp hi (ix.rich45 hi) (ix.safe i hi)).reroot (ord'.bar i hi)
  · simp

end Burnside253.Paths.Track
end

-- Burnside253/ExtraSpread
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Charge both changes to the actual contacts on the larger reading. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open Descending (State Chain live entry site swap SetB)
open Cube (patch)
variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {A : Chain}
  {g : Cube T D hn N p O} {f : Cube227 T D hn N p O}

private theorem price_left (sel : D.Rel = Selection.nextRel T k)
    {X Y : Config m} (e : Step T D hn N p (i-1) X Y)
    (old : Ordered (nextRoots T hn) N p X) (now : Ordered (nextRoots T hn) N p Y)
    (hi : On N i) (hl : On N (i-1)) :
    (52*p i ≤ (X.s i).width → (X.s i).width ≤ (Y.s i).width+10*p i+touch N X (i-1)) ∧
    (52*p i ≤ (Y.s i).width → (Y.s i).width ≤ (X.s i).width+10*p i+touch N Y (i-1)) := by
  have lt : i-1<i := by have := hi.1;omega
  have h := e.right i hi lt
  constructor
  · intro big
    have := (old.touches hi).1
    rw [touch_left hi hl] at this ⊢
    exact (e.side.loss_right sel (old.bar _ hi) (now.bar _ hi) (Front.same h) (by omega)).le
  · intro big
    have gain := Front.gain h
    simp only [cost,Span.width_reflect,Nat.sub_add_cancel hi.1,ite_true] at gain
    rw [touch_left hi hl]
    exact (e.side.gain_right sel (old.bar _ hi) (now.bar _ hi) (old.lt _ _ hl hi lt)
      (Front.same h) (by omega)).le

private theorem price_right (sel : D.Rel = Selection.nextRel T k)
    {X Y : Config m} (e : Step T D hn N p (i+1) X Y)
    (old : Ordered (nextRoots T hn) N p X) (now : Ordered (nextRoots T hn) N p Y)
    (hi : On N i) (hr : On N (i+1)) :
    (52*p i ≤ (X.s i).width → (X.s i).width ≤ (Y.s i).width+10*p i+touch N X i) ∧
    (52*p i ≤ (Y.s i).width → (Y.s i).width ≤ (X.s i).width+10*p i+touch N Y i) := by
  have h := e.left i hi (by omega)
  constructor
  · intro big
    have := (old.touches hi).2
    rw [touch_right hi hr] at this ⊢
    exact (e.side.loss_left sel (old.bar _ hi) (now.bar _ hi) h.same (by omega)).le
  · intro big
    have gain := h.gain
    simp only [cost,ite_true] at gain
    rw [touch_right hi hr]
    exact (e.side.gain_left sel (old.bar _ hi) (now.bar _ hi) (old.lt _ _ hi hr (by omega))
      h.same (by omega)).le

private theorem frame_spread (sel : D.Rel = Selection.nextRel T k)
    (v : State → Config m) (valid : ∀ x, Ordered (nextRoots T hn) N p (v x))
    (pair : ∀ {a}, On N a → ∀ x, Step T D hn N p a (v (Function.update x a false))
      (v (Function.update x a true))) (hi : On N i) (b : Bool)
    (flatL : ¬On N (i-1) → ∀ r, v (patch i false b r) = v (patch i true b r))
    (flatR : ¬On N (i+1) → ∀ l, v (patch i l b false) = v (patch i l b true))
    (add : ((v (patch i true b true)).s i).width + ((v (patch i false b false)).s i).width =
      ((v (patch i true b false)).s i).width + ((v (patch i false b true)).s i).width)
    (l r l₀ r₀ : Bool) (small : ((v (patch i l₀ b r₀)).s i).width ≤ 45*p i) :
    ((v (patch i l b r)).s i).width < 86*p i := by
  by_contra! big
  let X := v (patch i l b r)
  have high : 52*p i ≤ (X.s i).width := by unfold X;omega
  have le : (X.s i).width ≤ ((v (patch i l₀ b r)).s i).width + 10*p i + touch N X (i-1) := by
    by_cases hl : On N (i-1)
    · have ed := pair hl (patch i l b r)
      rw [Cube.updL hi,Cube.updL hi] at ed
      obtain ⟨a,c⟩ := price_left sel ed (valid _) (valid _) hi hl
      unfold X at high ⊢
      cases l <;> cases l₀ <;> first | exact a high | exact c high | omega
    · unfold X
      cases l <;> cases l₀ <;> (try simp only [flatL hl]) <;> omega
  have ri : (X.s i).width ≤ ((v (patch i l b r₀)).s i).width + 10*p i + touch N X i := by
    by_cases hr : On N (i+1)
    · have ed := pair hr (patch i l b r)
      rw [Cube.updR,Cube.updR] at ed
      obtain ⟨a,c⟩ := price_right sel ed (valid _) (valid _) hi hr
      unfold X at high ⊢
      cases r <;> cases r₀ <;> first | exact a high | exact c high | omega
    · unfold X
      cases r <;> cases r₀ <;> (try simp only [flatR hr]) <;> omega
  have eq : (X.s i).width + ((v (patch i l₀ b r₀)).s i).width =
      ((v (patch i l₀ b r)).s i).width + ((v (patch i l b r₀)).s i).width := by
    unfold X
    cases l <;> cases r <;> cases l₀ <;> cases r₀ <;> omega
  have joint := (valid (patch i l b r)).joint (t:=76) hi (by omega)
  unfold X at le ri eq
  omega

private theorem frame_untagged (sel : D.Rel = Selection.nextRel T k)
    (v : State → Config m) (valid : ∀ x, Ordered (nextRoots T hn) N p (v x))
    (pair : ∀ {a}, On N a → ∀ x, Step T D hn N p a (v (Function.update x a false))
      (v (Function.update x a true))) (hi : On N i) (b : Bool)
    (flatL : ¬On N (i-1) → ∀ r, v (patch i false b r) = v (patch i true b r))
    (flatR : ¬On N (i+1) → ∀ l, v (patch i l b false) = v (patch i l b true))
    (add : ((v (patch i true b true)).s i).width + ((v (patch i false b false)).s i).width =
      ((v (patch i true b false)).s i).width + ((v (patch i false b true)).s i).width)
    (l r l₀ r₀ : Bool) (small : ((v (patch i l₀ b r₀)).s i).width ≤ 45*p i) :
    ¬Marked (nextRoots T hn) (v (patch i l b r)).w (p i) ((v (patch i l b r)).s i) 85 := by
  intro h
  have big := h.width
  let X := v (patch i l b r)
  have high : 52*p i ≤ (X.s i).width := by unfold X;omega
  have le : (X.s i).width ≤ ((v (patch i l₀ b r)).s i).width + 10*p i + touch N X (i-1) := by
    by_cases hl : On N (i-1)
    · have ed := pair hl (patch i l b r)
      rw [Cube.updL hi,Cube.updL hi] at ed
      obtain ⟨a,c⟩ := price_left sel ed (valid _) (valid _) hi hl
      unfold X at high ⊢
      cases l <;> cases l₀ <;> first | exact a high | exact c high | omega
    · unfold X
      cases l <;> cases l₀ <;> (try simp only [flatL hl]) <;> omega
  have ri : (X.s i).width ≤ ((v (patch i l b r₀)).s i).width + 10*p i + touch N X i := by
    by_cases hr : On N (i+1)
    · have ed := pair hr (patch i l b r)
      rw [Cube.updR,Cube.updR] at ed
      obtain ⟨a,c⟩ := price_right sel ed (valid _) (valid _) hi hr
      unfold X at high ⊢
      cases r <;> cases r₀ <;> first | exact a high | exact c high | omega
    · unfold X
      cases r <;> cases r₀ <;> (try simp only [flatR hr]) <;> omega
  have eq : (X.s i).width + ((v (patch i l₀ b r₀)).s i).width =
      ((v (patch i l₀ b r)).s i).width + ((v (patch i l b r₀)).s i).width := by
    unfold X
    cases l <;> cases r <;> cases l₀ <;> cases r₀ <;> omega
  have joint := (valid (patch i l b r)).marked_sum hi h
  unfold X at le ri eq
  omega

theorem Records.raw_spread (h : Records g A) (hi : live A i) {b l₀ r₀ : Bool}
    (small : (entry A i).F l₀ b r₀ ≤ 45*(entry A i).p) (l r : Bool) :
    (entry A i).F l b r < 86*(entry A i).p := by
  rw [h.period _ hi,h.reading _ hi] at small ⊢
  have on := h.isOn.mp hi
  exact_mod_cast frame_spread g.rules.selected g.v (fun x => (g.valid x).toOrdered)
    (fun hh x => g.pair hh x) on b (fun e => g.flatL e _) (fun e l => g.flatR e l _)
    (g.additive on b) l r l₀ r₀ (by exact_mod_cast small)

theorem Records.no_tag (h : Records g A) (hi : live A i) {b l₀ r₀ : Bool}
    (small : (entry A i).F l₀ b r₀ ≤ 45*(entry A i).p) (l r : Bool) :
    (entry A i).tag l b r = false := by
  rw [Bool.eq_false_iff,Ne,h.tags _ hi]
  rw [h.period _ hi,h.reading _ hi] at small
  have on := h.isOn.mp hi
  exact frame_untagged g.rules.selected g.v (fun x => (g.valid x).toOrdered)
    (fun hh x => g.pair hh x) on b (fun e => g.flatL e _) (fun e l => g.flatR e l _)
    (g.additive on b) l r l₀ r₀ (by exact_mod_cast small)

theorem Records227.spread (h : Records227 f A) (hi : live A i) {b l₀ r₀ : Bool}
    (small : (entry A i).F l₀ b r₀ ≤ 45*(entry A i).p) (l r : Bool) :
    (entry A i).F l b r < 86*(entry A i).p := by
  rw [h.period _ hi,h.reading _ hi] at small ⊢
  have on := h.isOn.mp hi
  exact_mod_cast frame_spread f.rules.selected f.v (fun x => (f.valid x).toOrdered)
    (fun hh x => f.pair hh x) on b (fun e => f.flatL e _) (fun e l => f.flatR e l _)
    (f.additive on b) l r l₀ r₀ (by exact_mod_cast small)



theorem Cube.mark_slide (g : Cube T D hn N p O) (hi : On N i) (x : State)
    (near : i+1 = j ∨ j+1 = i) (v : Bool) {a : ℕ} (big : 45 ≤ a)
    (h : g.mark (Function.update x j v) i (a+20)) : g.mark x i a := by
  by_cases hj : On N j
  swap
  · have eq : g.v (Function.update x j v) = g.v x := by
      apply g.agree
      intro u hu
      exact Function.update_of_ne (by rintro rfl;contradiction) ..
    unfold mark at h ⊢
    rw [eq] at h
    exact Marked.weaken h
  have e := g.pair hj x
  have old := (g.valid (Function.update x j false)).toOrdered
  have now := (g.valid (Function.update x j true)).toOrdered
  have move :
      (g.mark (Function.update x j false) i (a+20) → g.mark (Function.update x j true) i a) ∧
      (g.mark (Function.update x j true) i (a+20) → g.mark (Function.update x j false) i a) := by
    rcases near with right|left
    · exact Marked.slide_front e.side g.rules.selected (old.bar _ hi) (now.bar _ hi)
        (old.lt _ _ hi hj (by omega)) (now.lt _ _ hi hj (by omega))
        (e.left _ hi (by omega)) big (by unfold cost;split <;> omega)
    · exact Marked.slide_back e.side g.rules.selected (old.bar _ hi) (now.bar _ hi)
        (old.lt _ _ hj hi (by omega)) (now.lt _ _ hj hi (by omega))
        (e.right _ hi (by omega)) big (by unfold cost;split <;> omega)
  have base : g.mark (Function.update x j (x j)) i a := by
    cases v <;> cases x j <;> first | exact move.1 h | exact move.2 h | exact Marked.weaken h
  rwa [Function.update_eq_self] at base

theorem Records.unmarked (h : Records g A) (hi : On N i) {x : State} (missing : ¬g.mark x i 45)
    (l r : Bool) :
    (entry A i).F l (x i) r < 86*(entry A i).p := by
  let y := Function.update x (i+1) r
  let z := Function.update y (i-1) l
  have hi' := hi.1
  have eq : g.w z i = g.w (patch i l (x i) r) i := by
    rw [g.reduce hi z]
    simp [z,y,show i-1 ≠ i+1 by omega,show i+1 ≠ i-1 by omega,
      show i ≠ i-1 by omega,show i ≠ i+1 by omega]
  have on := h.isOn.mpr hi
  rw [h.reading _ on,h.period _ on,←eq]
  suffices g.w z i < 86*p i by exact_mod_cast this
  by_contra! big
  have first : g.mark z i 85 := Marked.of_long ((g.valid z).bar _ hi) big
  have mid : g.mark y i 65 := g.mark_slide hi y (j:=i-1) (.inr (by omega)) l (by decide) first
  exact missing (g.mark_slide hi x (j:=i+1) (.inl rfl) r (by decide) mid)

theorem Records.untagged (h : Records g A) (hi : On N i) {x : State} (missing : ¬g.mark x i 45)
    (l r : Bool) : (entry A i).tag l (x i) r = false := by
  let y := Function.update x (i+1) r
  let z := Function.update y (i-1) l
  have hi' := hi.1
  have tag := h.tag_at hi z
  have left : z (i-1) = l := by simp [z]
  have right : z (i+1) = r := by simp [z,y,show i+1 ≠ i-1 by omega]
  have center : z i = x i := by simp [z,y,show i ≠ i-1 by omega]
  rw [left,right,center] at tag
  rw [Bool.eq_false_iff,Ne,tag]
  intro first
  have mid : g.mark y i 65 := g.mark_slide hi y (j:=i-1) (.inr (by omega)) l (by decide) first
  exact missing (g.mark_slide hi x (j:=i+1) (.inl rfl) r (by decide) mid)

end Burnside253.Paths.Track
end

-- Burnside253/PhasePrice227
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry site orientedTag live State)
open Incoming (Variation price proposed eligible)
variable {m n k N i j p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {I J : Span} {X Y : Config m} {r : ℕ → ℕ}
    {O : Config m} {A : Chain} {g : Cube227 T D hn N r O}

open Cube (patch)
namespace Cube227
variable (g : Cube227 T D hn N r O)

theorem mark_far (hi : On N i) (hj : On N j) (away : j+1 < i ∨ i+1 < j)
    (x : State) : g.mark (Function.update x j false) i 85 ↔ g.mark (Function.update x j true) i 85 := by
  have e := g.pair hj x
  have eq := g.far hi hj away x
  unfold mark
  rcases away with lt|gt
  · exact Marked.equal_back ((g.valid _).bar _ hi) ((g.valid _).bar _ hi)
      (e.right _ hi (by omega)) eq g.rules.selected
  · exact Marked.equal_front ((g.valid _).bar _ hi) ((g.valid _).bar _ hi)
      (e.left _ hi (by omega)) eq

theorem mark_reduce (hi : On N i) (x : State) :
    g.mark x i 85 ↔ g.mark (patch i (x (i-1)) (x i) (x (i+1))) i 85 := by
  by_cases h : ∃ j ∈ active N x, j+1 < i ∨ i+1 < j
  · obtain ⟨j,mj,away⟩ := h
    obtain ⟨hj,hx⟩ := mem_active.mp mj
    have eq := g.mark_far hi hj away x
    rw [← hx,Function.update_eq_self] at eq
    rw [← eq,mark_reduce hi (Function.update x j false)]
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
    unfold mark
    rw [same]
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mj

end Cube227

theorem Records227.tag_at {g : Cube227 T D hn N r O} (h : Records227 g A)
    (hi : On N i) (x : State) : (entry A i).tag (x (i-1)) (x i) (x (i+1)) = true ↔ g.mark x i 85 :=
  (h.tags _ (h.isOn.mpr hi) _ _ _).trans (g.mark_reduce hi x).symm


theorem Records227.variation (h : Records227 g A) (hi : live A i) (d l s a b : Bool) :
    let t := site A i d; let tag := orientedTag A i d
    Variation t.p t.q (t.F l s a) (t.F l s b) (tag l s a) (tag l s b) := by
  have on := h.isOn.mp hi
  have pos := on.1
  cases d
  · change Variation (entry A i).p (entry A (i-1)).p ((entry A i).F a s l)
      ((entry A i).F b s l) ((entry A i).tag a s l) ((entry A i).tag b s l)
    rw [h.reading _ hi,h.reading _ hi,h.period _ hi]
    apply column_var (g.valid (patch i a s l)).toOrdered (g.valid (patch i b s l)).toOrdered
      on (h.tags _ hi _ _ _) (h.tags _ hi _ _ _) _ g.rules.selected
    by_cases hj : On N (i-1)
    · have e := g.pair hj (patch i false s l)
      rw [Cube.updL on,Cube.updL on] at e
      cases a <;> cases b
      · exact .inl rfl
      · exact .inr ⟨_,hj,h.period _ (h.isOn.mpr hj),.inr (by omega),.inl e⟩
      · exact .inr ⟨_,hj,h.period _ (h.isOn.mpr hj),.inr (by omega),.inr e⟩
      · exact .inl rfl
    exact .inl (by cases a <;> cases b <;> simp [g.flatL hj])
  · change Variation (entry A i).p (entry A (i+1)).p ((entry A i).F l s a)
      ((entry A i).F l s b) ((entry A i).tag l s a) ((entry A i).tag l s b)
    rw [h.reading _ hi,h.reading _ hi,h.period _ hi]
    apply column_var (g.valid (patch i l s a)).toOrdered (g.valid (patch i l s b)).toOrdered
      on (h.tags _ hi _ _ _) (h.tags _ hi _ _ _) _ g.rules.selected
    by_cases hj : On N (i+1)
    · have e := g.pair hj (patch i l s false)
      rw [Cube.updR,Cube.updR] at e
      cases a <;> cases b
      · exact .inl rfl
      · exact .inr ⟨_,hj,h.period _ (h.isOn.mpr hj),.inl rfl,.inl e⟩
      · exact .inr ⟨_,hj,h.period _ (h.isOn.mpr hj),.inl rfl,.inr e⟩
      · exact .inl rfl
    exact .inl (by cases a <;> cases b <;> simp [g.flatR hj])

theorem Records227.eligible (h : Records227 g A) (good : Incoming.Valid A n) (hi : live A i) :
    Incoming.eligible A i := by
  intro d l s a b
  have t := good.table _ hi d
  have v := h.variation hi d l s a b
  have pair := v.adjust (flag:=(entry A i).bonus) (f':=(site A i d).F l (!s) a) (g':=(site A i d).F l (!s) b)
    (a':=orientedTag A i d l (!s) a) (b':=orientedTag A i d l (!s) b)
    (t.col l s a b) (fun small => t.small small l s a b)
  refine ⟨pair.1,pair.2,?_⟩
  intro e e'
  simp only [proposed,e,e',v.flat e,(h.variation hi d l (!s) a b).flat e']


open Incoming (paySite pay_as band)

theorem Records227.paid_low (h : Records227 g A) (good : Incoming.Valid A n) (hi : live A i)
    (lb : 191 ≤ n) {l s b : Bool} (miss : (entry A i).tag l s b = false) :
    (paySite A i true).F l s b < (paySite A i true).F l (!s) b := by
  have on := h.isOn.mp hi
  have step := g.pair on (patch i l false b)
  rw [Cube.updC,Cube.updC] at step
  have high : (entry A i).tag l (!s) b = true := by
    have tags : (entry A i).tag l false b = true ∨ (entry A i).tag l true b = true := by
      rw [h.tags _ hi,h.tags _ hi]
      exact complementary_marks (hn:=hn) step.side g.rules.selected (by omega)
    cases s <;> simp_all only [Bool.not_false,Bool.not_true,Bool.false_eq_true,false_or,or_false]
  have lo : (entry A i).F l s b < 86*(entry A i).p := by
    rw [h.reading _ hi,h.period _ hi]
    suffices g.w (patch i l s b) i < 86*r i by exact_mod_cast this
    by_contra! big
    have := (h.tags _ hi l s b).mpr (Marked.of_long ((g.valid _).bar _ on) big)
    rw [miss] at this
    cases this
  have sum : 171*(entry A i).p+2 ≤ (entry A i).F l s b+(entry A i).F l (!s) b := by
    rw [h.reading _ hi,h.reading _ hi,h.period _ hi]
    have t := (step.side.cost g.rules.selected).1
    have u := Nat.mul_le_mul_right (r i) lb
    norm_cast
    unfold Cube227.w
    cases s <;> simp only [Bool.not_true,Bool.not_false] <;> omega
  rw [pay_as (h.eligible good hi),pay_as (h.eligible good hi)]
  simp only [proposed,site,orientedTag,↓reduceIte,Bool.not_not,miss,high]
  rw [h.boost i hi]
  by_cases eq : n = 191
  · rw [decide_eq_true eq]
    exact compare_price lo sum
  have t := ((good.table i hi true).sum l s b).1
  have big := mul_le_mul_of_nonneg_right (show (192:ℤ) ≤ n by omega) (Int.natCast_nonneg (entry A i).p)
  simp only [site,↓reduceIte,Adaptive.Site.H] at t
  simp only [price,decide_eq_false eq,Bool.false_eq_true,false_and,↓reduceIte]
  omega

end Burnside253.Paths.Track
end

-- Burnside253/FastJoint
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Geometry
open BurnsideOdd
variable {α : Type} {x y z : Line α} {S : Family α}
  {l r a b s t u v d e j : ℕ}

theorem Match.one_shift (h : Match x y s u) (j : ℕ) (hd : y.p+d = x.p) :
    ∀ i, s+j*x.p+y.p ≤ i → i < s+j*x.p+u → x.letter (i+d) = x.letter i := by
  intro i lo hi
  let k := i-j*x.p-y.p
  have eq : i = k+y.p+j*x.p := by unfold k; omega
  rw [eq,Nat.add_right_comm,periodic_add_mul x.periodic,periodic_add_mul x.periodic,
    Nat.add_assoc,hd,x.periodic]
  rw [h k (by omega) (by omega),h (k+y.p) (by omega) (by omega),y.periodic]

theorem two_small (hx : S.current x) (hy : S.current y) (hz : S.current z)
    (xy : x ≠ y) (xz : x ≠ z) (h : Match x y s u) (g : Match x z t v)
    (yl : y.p ≤ x.p) (zr : z.p ≤ x.p) (wide : s+j*x.p+x.p ≤ t+v) :
    s+j*x.p+u < t+2*x.p := by
  by_contra! bad
  obtain ⟨_,u₂,eu⟩ := overlap hx hy xy h
  obtain ⟨_,v₂,ev⟩ := overlap hx hz xz g
  have ly : y.p < x.p := lt_of_le_of_ne yl (fun eq => by have := eu eq.symm;omega)
  have lz : z.p < x.p := lt_of_le_of_ne zr (fun eq => by have := ev eq.symm;omega)
  let d := x.p-y.p
  let e := x.p-z.p
  have hd : y.p+d = x.p := Nat.add_sub_of_le ly.le
  have he : z.p+e = x.p := Nat.add_sub_of_le lz.le
  have first := h.one_shift j hd
  have second := g.one_shift 0 he
  rw [zero_mul,Nat.add_zero] at second
  have := x.two_shifts (by omega : 0 < d) (by omega : 0 < e) first second
    (by omega) (by omega) (by omega)
  have := y.pos
  omega
end Burnside253.Geometry

namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m p q r j : ℕ} {F : Roots (Fin m × Bool)} {A : Wd m} {I J K : Span}

theorem Bar.smaller_contact (old : Bar F A p I) (next : Bar F A q J)
    (lt : I.start < J.start) : I.contact J < p+q := by
  have early := old.order next lt
  obtain ⟨_,x,cx,rfl,rx⟩ := old
  obtain ⟨_,y,cy,rfl,ry⟩ := next
  have := rx.ordered_overlap ry cx cy lt early
  have := x.pos
  have := y.pos
  unfold Span.contact
  omega

theorem Bar.small_contacts (left : Bar F A q I) (middle : Bar F A p J) (right : Bar F A r K)
    (lt : I.start < J.start) (gt : J.start < K.start) (ql : q ≤ p) (rr : r ≤ p)
    (wide : j*p+p ≤ J.width) :
    j*p + I.contact J + J.contact K < J.width+2*p := by
  have lu := left.smaller_contact middle lt
  have rv := middle.smaller_contact right gt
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
  have w : J.start+j*x.p+x.p ≤ K.start+J.contact K := by
    rw [Span.contact,Nat.add_sub_of_le ro,Span.stop]
    omega
  have bound := two_small cx cy cz (ry.distinct rx lt lstop lo).symm
    (rx.distinct rz gt rstop ro) h g ql rr w
  unfold Span.contact Span.stop at ro bound ⊢
  omega

end Burnside253.Paths.Square
end

-- Burnside253/FastRefine
section
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open Cube (patch)
variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O}

theorem Records.allow_small (h : Records g A) (hi : live A i) (d : Bool)
    (hd : Incoming.allow A n zero i d true = true) :
    On N (next i d) ∧ p (next i d) ≤ p i := by
  have hs : ¬silent A i d := by intro hs;simp [Incoming.allow,hs] at hd
  have hj : live A (next i d) := by by_contra no; exact hs (.inl no)
  refine ⟨h.isOn.mp hj,?_⟩
  rw [←h.period _ hi,←h.period _ hj]
  by_contra! lt
  simp [Incoming.allow,hs,lt,zero] at hd

theorem Cube.joint_width (g : Cube T (withRoots T) hn N p O) (hi : On N i)
    (wide : 52*p i ≤ (O.s i).width) (more : j*p i+p i ≤ (O.s i).width)
    (sl : On N (i-1) ∧ p (i-1) ≤ p i) (sr : On N (i+1) ∧ p (i+1) ≤ p i) :
    j*p i < g.w (patch i true false true) i + 22*p i := by
  rw [← g.start] at wide more
  have old := (g.valid zero).toOrdered
  have left := old.bar _ sl.1
  have middle := old.bar _ hi
  have right := old.bar _ sr.1
  have lt : i-1<i := by have := hi.1;omega
  have early := old.lt _ _ sl.1 hi lt
  have late := old.lt _ _ hi sr.1 (by omega)
  have joint := left.small_contacts middle right early late sl.2 sr.2 more
  have a := left.smaller_contact middle early
  have b := middle.smaller_contact right late
  have l := g.next sl.1 (x:=zero) rfl
  have r := g.next sr.1 (x:=zero) rfl
  have u := l.side.loss_right g.rules.selected middle ((g.valid _).bar _ hi)
    (Front.same (l.right i hi lt)) (by omega)
  have v := r.side.loss_left g.rules.selected middle ((g.valid _).bar _ hi)
    (r.left i hi (by omega)).same (by omega)
  have add := g.additive hi false
  unfold w at add ⊢
  rw [←updL hi false false false true,←updR i false false false true,base_patch] at add
  omega


theorem Records.near_width (h : Records g A) (fixed : Incoming.solve A n = zero)
    (hi : On N i) (wide : 52*p i ≤ (O.s i).width) (more : j*p i+p i ≤ (O.s i).width) :
    j*p i < ((g.v (Function.update zero i true)).s i).width + 22*p i := by
  have v := h.force_valid
  have li := h.isOn.mpr hi
  obtain ⟨a,b,best⟩ := v.best li
  have act (d) : Incoming.Usable A n i d false := by
    have use := v.actual i d
    rwa [fixed] at use
  have lo := (v.rectangle li (act false) (act true) best).2.1 true
  have l : i-1 ≠ i := by have := hi.1;omega
  have htrue := h.length_at li (Function.update zero i true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self, Function.update_of_ne l, Function.update_of_ne
    (show i+1 ≠ i by omega)] at htrue
  change (entry A i).F false true false = _ at htrue
  have width : (entry A i).F false false false = ((O.s i).width:ℤ) := by
    rw [← g.start];exact h.length_at li zero
  rw [fixed] at lo
  simp only [site,↓reduceIte,zero,h.period _ li] at lo
  have gap : j*p i ≤ 107*p i ∨ 108*p i ≤ j*p i := by
    rcases le_or_gt j 107 with small|large
    · exact .inl (Nat.mul_le_mul_right _ small)
    exact .inr (Nat.mul_le_mul_right _ large)
  have left := best.left
  have right := best.right
  by_cases ha : a = false
  · subst a
    have cheap := v.cheap li (act true) (.inr right) false false
    change (entry A i).F false false false < (entry A i).F false false b + 12*(entry A i).p at cheap
    rw [h.period _ li] at cheap
    omega
  by_cases hb : b = false
  · subst b
    have cheap := v.cheap li (act false) (.inr left) false false
    change (entry A i).F false false false < (entry A i).F a false false + 12*(entry A i).p at cheap
    rw [h.period _ li] at cheap
    omega
  have ta : a = true := by cases a <;> simp_all
  have tb : b = true := by cases b <;> simp_all
  subst a b
  rw [fixed] at left right
  have joint := g.joint_width hi wide more (h.allow_small li false left) (h.allow_small li true right)
  rw [h.reading _ li] at lo
  omega

theorem Records.fixed_half (h : Records g A) (fixed : Incoming.solve A n = zero)
    (hi : On N i) (large : 52 ≤ j) (size : n+25 ≤ j+j)
    (total : (O.s i).width + ((g.v (Function.update zero i true)).s i).width ≤ n*p i + 4*p i) :
    (O.s i).width < (j+1)*p i := by
  by_contra! high
  have big := Nat.mul_le_mul_right (p i) large
  have bd := Nat.mul_le_mul_right (p i) size
  rw [Nat.add_mul, Nat.add_mul] at bd
  rw [Nat.succ_mul] at high
  have := h.near_width fixed hi (by omega) high
  omega
end Burnside253.Paths.Track
end

-- Burnside253/BridgePanel
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A chart of the full marking at offset 61. Its intermediate vertices
need not themselves be admissible initial words. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (Chain State live site next flat)
open Sweep (Width len bound Flip Guard)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Chain} {w : State → Wd m} {s : State → ℕ → ℕ} {i : ℕ} {x : State}

/-- The hypotheses concern positions of images, the two cuts at a
single turn, and coverage of long readings. In each state x, s x i
is the start in letters of the image of mark i. -/
structure Sheet205 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (A : Chain) (w : State → Wd m) (s : State → ℕ → ℕ) (hn : 191 ≤ n) : Prop where
  selected : D.Rel = Selection.nextRel T k
  initial : w zero ∈ T.Can k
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

namespace Sheet205
variable {hn : 191 ≤ n}

open Sheet (length_update)

theorem good (h : Sheet205 T D A w s hn) : Descending.Good A n := by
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

theorem valid (h : Sheet205 T D A w s hn) : Incoming.Valid A n := ⟨h.good⟩

theorem locate (h : Sheet205 T D A w s hn) (x : State) (hi : live A i) :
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

theorem reads (h : Sheet205 T D A w s hn) : ChartWords.Reads D n A w := by
  intro x i hi
  obtain ⟨L,U,R,a,b,_,p,u,ra,_,fr,_⟩ := h.locate x hi
  exact ⟨a,by rw [← rt_eq T D];exact (at_root h.selected (by omega)).mpr ra,
    U,⟨L,R,b.symm⟩,fr,p,u.le⟩

theorem can (h : Sheet205 T D A w s hn) (x : State) : w x ∈ T.Can k := by
  by_cases hi : ∃ i, live A i
  · obtain ⟨i,hj⟩ := hi
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hc⟩ := h.locate x hj
    exact hc
  · rw [h.same x zero (fun i a => (hi ⟨i,a⟩).elim)]
    exact h.initial

theorem turn_at (h : Sheet205 T D A w s hn) (hx : Width A n n x) (hi : live A i) :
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

theorem covered (h : Sheet205 T D A w s hn) {a U : Wd m} (x : State)
    (ha : a ∈ roots D n) (sub : U <:+: w x) (fr : FracPower a U)
    (long : 95*a.length < U.length) :
    ∃ i, live A i ∧ (site A i true).p = a.length ∧ (U.length:ℤ) ≤ len A x i := by
  obtain ⟨L,R,eq⟩ := sub
  rw [← nextRoots_eq T D (by omega) h.selected] at ha
  obtain ⟨u,hu,p,_,_,le⟩ := Marks.cover ha fr eq.symm (by omega)
  obtain ⟨i,hi,_,per,len⟩ := h.cover x u hu (by omega)
  exact ⟨_,hi,per.trans p,by omega⟩

theorem fit (h : Sheet205 T D A w s hn) (x : State) (q : ℕ) (_ : 41 ≤ q)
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

end Sheet205
end Burnside253.Paths
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
section records
variable {hn : 1 ≤ n}
open Descending (State Chain live site entry)
open Cube (patch)
variable {O : Config m} {g : Cube227 T D hn N p O} {Z : Chain}

namespace Records227
variable (h : Records227 g Z)
include h
theorem sheet205 (lb : 191 ≤ n) (hw : O.w ∈ T.Can k)
    (initial : Coverage (nextRoots T hn) N ∅ O) :
    Sheet205 T D Z (fun x => (g.v x).w) (fun x i => ((g.v x).s i).start) lb := by
  refine ⟨g.rules.selected,by rw [g.start];exact hw,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have low := (g.valid zero).reserve.low i (h.isOn.mp hi)
    simp only [active_zero,debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero] at low
    rw [h.length_at hi]
    change 45 * ((entry Z i).p:ℤ) ≤ _
    rw [h.period i hi]
    exact_mod_cast low
  · intro x y a
    rw [g.agree (x:=x) (y:=y) (fun i hi => a i (h.isOn.mpr hi))]
  · intro x i hi
    obtain ⟨L,U,R,a,S,X,G,Y,t,c,e,a₁,a₂,s₁,s₂,w₁,w₂⟩ := (g.pair (h.isOn.mp hi) x).side
    exact ⟨L,U,R,a,S,X,G,Y,t,c,(h.period i hi).trans e,a₁,a₂,s₁,s₂,
      (h.length_at hi _).trans (congrArg Nat.cast w₁),
      (h.length_at hi _).trans (congrArg Nat.cast w₂)⟩
  · intro i hi d l b r r'
    cases r <;> cases r'
    · exact Or.inl rfl
    · exact h.edit hi d l b
    · exact (h.edit hi d l b).symm
    · exact Or.inl rfl
  · intro i hi;rw [h.boost _ hi];simp;omega
  · exact fun _ hi => h.ends hi
  · intro x i hi
    by_cases e : i = Z.length
    · rw [e]
    · have fin : live Z Z.length := ⟨hi.1.trans_le hi.2,le_rfl⟩
      exact ((g.valid x).lt _ _ (h.isOn.mp hi) (h.isOn.mp fin) (lt_of_le_of_ne hi.2 e)).le
  · intro x u hu lg
    obtain ⟨i,oi,e,per⟩ := ((g.reach x).coverage g.rules.selected initial).final
      (g.valid x).toOrdered u hu lg
    have hi := h.isOn.mpr oi
    exact ⟨i,hi,by rw [e];rfl,(h.period i hi).trans per,
      by rw [h.length_at hi,e];rfl⟩

end Records227

end records
end Burnside253.Paths.Track

namespace Burnside253.Paths.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}

open FreeGroup (invRev)

/-- The extra 20 units in the chart come from a correction at one end.
The central factor still carries the smaller bound. -/
def PanelWord (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (X : Wd m) : Prop :=
  Strip T D 61 X ∧ ∃ L V R, X = L++V++R ∧ Fits (roots D n) 20 L ∧
    Fits (roots D n) (n+44) V ∧ Fits (roots D n) 20 R

private theorem fit_empty (S : Set (Wd m)) : Fits S 20 [] := by
  intro a ha u sub _
  have := sub.length_le
  rw [List.length_nil] at this
  omega

theorem panel_of_core {X : Wd m} (h : Core T D X) : PanelWord T D X :=
  ⟨widen (p:=41) h (by decide),[],X,[],by simp,fit_empty _,h.2.mono (by omega),fit_empty _⟩

theorem panel_of_tail {X V R : Wd m} (can : X ∈ T.Can k) (e : X = V++R)
    (fv : Fits (roots D n) (n+41) V) (fr : Fits (roots D n) 20 R) : PanelWord T D X :=
  ⟨⟨can,by rw [e,show n+61=n+41+20 by omega]; exact fv.append fr⟩,[],V,R,by simpa using e,
    fit_empty _,fv.mono (by omega),fr⟩

theorem PanelWord.inv {X : Wd m} (h : PanelWord T D X) (hn : 110 ≤ n)
    (sel : D.Rel = Selection.nextRel T k) : PanelWord T D (invRev X) := by
  obtain ⟨st,L,V,R,e,fl,fv,fr⟩ := h
  refine ⟨strip_inv T D hn sel st,invRev R,invRev V,invRev L,?_,?_⟩
  · rw [e,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  · rw [←nextRoots_eq T D (by omega) sel] at fl fv fr ⊢
    exact ⟨next_inv_fit T (by omega) fr,next_inv_fit T (by omega) fv,next_inv_fit T (by omega) fl⟩

structure Panel (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) where
  lb : 191 ≤ n
  N : ℕ
  p : ℕ → ℕ
  O : Config m
  g : Cube227 T D (by omega) N p O
  ix : Index (nextRoots T (by omega)) N p O
  A : Chain
  h : Records227 g A
  initial : PanelWord T D O.w

namespace Panel
variable (P : Panel T D)
abbrev w (x : State) : Wd m := (P.g.v x).w
abbrev b (x : State) (i : ℕ) := (P.g.v x).s i
abbrev s (x : State) (i : ℕ) := (P.b x i).start

theorem start : P.w zero = P.O.w := by unfold w; rw [P.g.start]

theorem create (lb : 191 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    {X : Wd m} (hx : PanelWord T D X) : ∃ P : Panel T D, P.w zero = X := by
  obtain ⟨L,V,R,eq,fl,fv,fr⟩ := hx.2
  obtain ⟨N,p,O,rfl,v,_,ix⟩ := initial_ends lb sel hx.1.1 eq fl fv fr
  let g := Cube227.make (rules227 sel) v
  obtain ⟨f,h,_⟩ := g.frames ix (fun _ _ _ => false)
  let P : Panel T D := ⟨lb,N,p,O,g,ix,_,h,hx⟩
  exact ⟨P,P.start⟩

theorem sheet : Sheet205 T D P.A P.w P.s P.lb :=
  P.h.sheet205 P.lb P.initial.1.1 P.ix.coverage

theorem target (x : State) : Core T D (P.w (Sweep.target P.A x)) :=
  P.sheet.fit _ 41 le_rfl (Sweep.target_core P.sheet.good x)

end Panel
end Burnside253.Paths.Bridge
end

-- Burnside253/BridgeSupport
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Every bit used by the minimax sweep is present in the full list
after adjoining a letter. The extreme changed bit starts above 77,
and all earlier changes have a later marked witness. -/
namespace Burnside253.Paths.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard mix target)
open Square (Bar Span)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {i j q : ℕ} {X Y U V L : Wd m} {I : Span} {F : Roots (Fin m × Bool)}

theorem post_bar (h : Bar F (L++U) q I) (big : 52*q ≤ I.width)
    (hu : Fits F.set 20 U)
    (away : 63*q ≤ I.width ∨ ∃ J r, Bar F (L++U) r J ∧ I.start < J.start ∧ 52*r ≤ J.width)
    (V : Wd m) :
    ∃ K, Bar F (L++V) q K ∧ 52*q ≤ K.width ∧ I.start = K.start ∧
      (L++U).take (I.start+10*q) = (L++V).take (K.start+10*q) := by
  have cut : I.start + 52*q ≤ L.length := by
    by_cases early : I.stop < L.length
    · unfold Span.stop at early; omega
    rcases away with hi|⟨J,r,g,lt,lg⟩
    · obtain ⟨_,x,hx,rfl,run⟩ := h
      have b := tail_bound (P:=L) hu _ _ _ hx run
      have := x.pos
      unfold Span.stop at b
      omega
    · obtain ⟨u,hu',pu,eu⟩ := h.hit big
      obtain ⟨v,hv',pv,ev⟩ := g.hit lg
      have late : L.length ≤ v.stop := by
        have := h.order g lt
        rw [ev] at this
        simp only [Span.stop,Marks.Mark.width] at this early
        have := (Marks.mem_iff.mp hv').run.order
        omega
      have hit : v ∈ Marks.touching L.length (Marks.all F.family (L++U)) :=
        List.mem_filter.mpr ⟨hv',by simpa using late⟩
      have a := (Marks.reach hu hit).2.1
      rw [eu,ev] at lt
      have e := ((Marks.mem_iff.mp hu').overlap (Marks.mem_iff.mp hv') lt).2
      rw [eu] at early
      simp only [Span.stop,Marks.Mark.width] at early
      have := (Marks.mem_iff.mp hu').run.order
      omega
  obtain ⟨_,x,hx,rfl,run⟩ := h
  have same : SamePrefix (L++U) (L++V) L.length := by
    intro j hj
    rw [List.getElem?_append_left hj,List.getElem?_append_left hj]
  have cp := (run.restrict le_rfl (by omega : I.start ≤ I.start+52*x.p)
    (by unfold Span.stop;omega)).copy same cut (by simp)
  obtain ⟨a,b,lo,hi,t⟩ := Windows.maximal cp
  have st : a = I.start := by
    by_contra! bad
    have ne := x.pos
    have e := t.at_pos (I.start-1) (by omega) (by omega)
    rw [← same _ (by omega)] at e
    exact run.left _ (by omega) e
  subst a
  refine ⟨⟨I.start,b-I.start⟩,Bar.of_long (by dsimp;omega) hx rfl ?_,by dsimp;omega,rfl,?_⟩
  · simp only [Span.stop,Nat.add_sub_cancel' (show I.start ≤ b by omega)]
    exact t
  · dsimp
    rw [List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]

namespace Panel
variable (P : Panel T D) {x : State}

theorem mark (x : State) (hi : live P.A i) :
    Bar (nextRoots T (by have := P.lb;omega)) (P.w x) (P.p i) (P.b x i) :=
  (P.g.valid x).bar i (P.h.isOn.mp hi)

theorem find (h : Bar (nextRoots T (by have := P.lb;omega)) (P.w zero) q I)
    (big : 52*q ≤ I.width) : ∃ i, live P.A i ∧ P.b zero i = I ∧ P.p i = q := by
  rw [P.start] at h
  obtain ⟨u,hu,per,e⟩ := h.hit big
  obtain ⟨j,on,start,p⟩ := P.ix.covers _ hu (.inl (by
    rw [Anchors.Full,per]
    change I = Square.span u at e
    rw [←e]
    exact Marked.of_long h (by omega)))
  exact ⟨j,P.h.isOn.mpr on,by unfold b;rw [P.g.start,start,e];rfl,p.trans per⟩

theorem support (hi : live P.A i) (ne : x i ≠ Sweep.target P.A x i) :
    52 * P.p i ≤ (P.b x i).width ∧
    (63 * P.p i ≤ (P.b x i).width ∨ x (i+1) ≠ Sweep.target P.A x (i+1)) := by
  have hn : (188:ℤ) ≤ n := by exact_mod_cast (show 188 ≤ n by have := P.lb; omega)
  have low := Sweep.target_step P.sheet.good x i hi ne
  have bound := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (P.p i))
  have lenx := P.h.length_at hi x
  have aux := (P.sheet.good.table i hi true).col (x (i-1)) (x i)
    (Sweep.target P.A x (i+1)) (x (i+1))
  rw [Sweep.mix_here,sub_mul] at low
  unfold len at lenx
  change 52 * P.p i ≤ ((P.g.v x).s i).width ∧
    (63 * P.p i ≤ ((P.g.v x).s i).width ∨ _)
  rw [← (show (site P.A i true).p = P.p i from P.h.period i hi)] at bound ⊢
  constructor
  · omega
  · by_cases h : x (i+1) = Sweep.target P.A x (i+1)
    · rw [← h] at low
      left;omega
    · exact .inr h

theorem post_find (Q : Panel T D) (z : Fin m × Bool) (eq : T.can k (P.w x++[z]) = Q.w zero)
    (hi : live P.A i) (ne : x i ≠ Sweep.target P.A x i) :
    ∃ j, live Q.A j ∧ 52 * Q.p j ≤ (Q.b zero j).width ∧ P.p i = Q.p j ∧ P.s x i = Q.s zero j ∧
      (P.w x).take (P.s x i+10*P.p i) = (Q.w zero).take (Q.s zero j + 10*Q.p j) := by
  have hn := P.lb
  obtain ⟨L,U,V,e,e',u,_⟩ := tails T D (by omega) P.g.rules.selected (P.sheet.can x) z
  rw [eq] at e'
  rw [← nextRoots_eq T D (by omega) P.g.rules.selected] at u
  have h := P.mark x hi
  rw [e] at h
  obtain ⟨lo,t⟩ := P.support hi ne
  have alt : 63 * P.p i ≤ (P.b x i).width ∨
      ∃ J r, Bar (nextRoots T (by omega)) (L++U) r J ∧ (P.b x i).start < J.start ∧ 52*r ≤ J.width := by
    rcases t with t|t
    · exact .inl t
    have hj : live P.A (i+1) := by_contra fun no => t (Sweep.target_out _ _ _ no)
    have b := P.mark x hj
    rw [e] at b
    have c := (P.support hj t).1
    exact .inr ⟨_,_,b,(P.g.valid x).lt _ _ (P.h.isOn.mp hi) (P.h.isOn.mp hj) (by omega),by omega⟩
  obtain ⟨K,m,big,st,pre⟩ := post_bar h (by omega) u alt V
  rw [← e'] at m
  obtain ⟨j,hj,ej,pj⟩ := Q.find m big
  refine ⟨j,hj,by rw [pj,ej];exact big,pj.symm,?_,?_⟩
  · unfold s;rw [ej];exact st
  · unfold s;rw [e,e',pj,ej];exact pre

end Panel
end Burnside253.Paths.Bridge
end

-- Burnside253/BridgeFront
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Based insertions during the right-to-left sweep. For an initial
mark the first eleven periods are unaffected until the sweep reaches
the mark. We work with actual starting positions in the two words. -/
namespace Burnside253.Paths.Bridge.Panel
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard mix)
open Square (Bar Span)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {i j q : ℕ} {x y : State}
variable (P : Panel T D)

def key (x : State) (i : ℕ) :=
  (P.s x i,(P.w x).take (P.s x i + 10*P.p i))

theorem margin (hi : live P.A i) (big : 52*P.p i ≤ (P.b x i).width)
    (same : ∀ a, a ≤ i → x a = y a) : 31*P.p i ≤ (P.b y i).width := by
  have l := P.h.length_at hi x
  have r := P.h.length_at hi y
  unfold len at l r
  rw [← same _ (Nat.sub_le _ _),← same _ le_rfl] at r
  have b := (P.sheet.good.table i hi true).col (x (i-1)) (x i) (x (i+1)) (y (i+1))
  rw [show (site P.A i true).p = P.p i from P.h.period i hi] at b
  unfold Panel.b at big ⊢
  omega

theorem switch (hi : live P.A i) (hj : live P.A j) (lt : i < j)
    (big : 52*P.p i ≤ (P.b x i).width)
    (same : ∀ a, a ≤ i → x a = y a) (d : Bool) :
    P.key y i = P.key (Function.update y j d) i := by
  have b := P.margin (y:=Function.update y j false) hi big (by
    intro a ha;rw [Function.update_of_ne (show a ≠ j by omega),same _ ha])
  have f := (P.g.pair (P.h.isOn.mp hj) y).left i (P.h.isOn.mp hi) lt
  have e : P.key (Function.update y j false) i = P.key (Function.update y j true) i := by
    exact Prod.ext f.same (f.take11 (by
      unfold Panel.b at b
      unfold cost;split <;> omega))
  have aux (a : Bool) :
      P.key (Function.update y j a) i = P.key (Function.update y j true) i := by
    cases a
    · exact e
    · rfl
  exact (by simpa only [Function.update_eq_self] using aux (y j) :
    P.key y i = P.key (Function.update y j true) i).trans (aux d).symm

theorem front (hi : live P.A i) (big : 52*P.p i ≤ (P.b x i).width)
    (same : ∀ a, a ≤ i → x a = y a) : P.key x i = P.key y i := by
  have aux : ∀ t, t ≤ P.A.length → i ≤ t → P.key x i = P.key (mix x y t) i := by
    intro t ht
    induction ht using Nat.decreasingInduction with
    | self =>
      intro _
      have e : P.g.v (mix x y P.A.length) = P.g.v x :=
        P.g.agree (fun j hj => by simp [mix,(P.h.isOn.mpr hj).2])
      simp only [key,s,b,w,e]
    | of_succ t ht ih =>
      intro h
      have live' : live P.A (t+1) := ⟨Nat.succ_pos _,ht⟩
      have eq : mix x y t = Function.update (mix x y (t+1)) (t+1) (y (t+1)) :=
        Sweep.mix_update (Nat.succ_pos _)
      rw [eq]
      exact (ih (by omega)).trans (P.switch hi live' (by omega) big
        (fun a ha => by simp [mix,show a ≤ t+1 by omega]) _)
  have e : mix x y i = y := by
    funext a
    by_cases h : a ≤ i
    · simp [mix,h,same _ h]
    · simp [mix,h]
  exact e ▸ aux i hi.2 le_rfl

theorem wide (hx : Strip T D 61 (P.w x)) (i : ℕ) :
    Width P.A n n (mix x (Sweep.target P.A x) i) := by
  intro j hj
  have lb := P.lb
  rcases le_or_gt j i with h|h
  · have a := P.sheet.reads.width hx j hj
    unfold bound len at a
    unfold bound
    rw [Sweep.mixed_left h,add_mul]
    rw [add_mul] at a
    have := (P.sheet.good.table _ hj true).col (x (j-1)) (x j)
      (mix x (Sweep.target P.A x) i (j+1)) (x (j+1))
    have := mul_le_mul_of_nonneg_right (show (103:ℤ) ≤ n by omega)
      (Int.natCast_nonneg (site P.A j true).p)
    omega
  · exact (Sweep.mix_target_bound P.sheet.good hj h x).mono (by omega)

theorem act_at (Q : Panel T D) (z : Fin m × Bool)
    (hx : Width P.A n n x) (hi : live P.A i) (hj : live Q.A j) (hy : y j = false)
    (eq : T.can k (P.w x ++ [z]) = Q.w y) (per : P.p i = Q.p j)
    (same : P.key x i = Q.key y j) :
    T.can k (P.w (Function.update x i (!(x i))) ++ [z]) =
      Q.w (Function.update y j true) := by
  obtain ⟨L,U,R,a,S,e,l,p,wd,root,_,whole,out⟩ := P.sheet.turn_at hx hi
  have side := (Q.g.next (Q.h.isOn.mp hj) hy).side
  obtain ⟨L',U',R',a',S',_,_,_,r,g,p',e',e'',l',_,_,_⟩ := side
  change Q.w y = _ at e'
  change Q.w (Function.update y j true) = _ at e''
  change Q.s y j = _ at l'
  have sz := (P.mark x hi).1
  have per' : P.p i = a.length := (P.h.period i hi).symm.trans p
  have width := P.h.length_at hi x
  change _ = ((P.b x i).width:ℤ) at width
  rw [wd] at width
  rw [per'] at sz
  have ub : 10*a.length ≤ U.length := by omega
  have ub' := r.large
  have st := congrArg Prod.fst same
  have pre := congrArg Prod.snd same
  simp only [key,l,l',e,e',per',p',List.append_assoc,List.take_length_add_append,
    List.take_append_of_le_length ub,List.take_append_of_le_length ub'] at st pre
  obtain ⟨rfl,copy⟩ := List.append_inj pre st
  have pl : a.length = a'.length := per'.symm.trans (per.trans p')
  rw [← pl] at copy
  have agreeP := Square.same_period_prefix r.pos whole r.eq rfl pl.symm ub copy
  have agree := whole.trans ((congrArg (fun z => (List.replicate n z).flatten) agreeP).trans r.eq.symm)
  have rel := congrArg (T.toTower.cls k) eq
  rw [T.toTower.cls_can le_rfl,T.toTower.cls_append,e,e'] at rel
  have result : T.toTower.cls k (P.w (Function.update x i (!(x i))) ++ [z]) =
      T.toTower.cls k (Q.w (Function.update y j true)) := by
    rw [T.toTower.cls_append,← out,e'',← g.result,Diamond.leftClass T L U R S,
      Diamond.leftClass T L U' R' S',agree,mul_assoc,rel]
  exact ((T.toTower.cls_eq_iff le_rfl).mp result).trans
    (T.ih6 _ le_rfl _ (Q.sheet.can _))

end Burnside253.Paths.Bridge.Panel
end

-- Burnside253/BridgeLift
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The post-image of the common target belongs to each of the newly
indexed cubes. Only the three endpoint bounds are used. -/
namespace Burnside253.Paths.Bridge.Panel
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard mix)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {x y : State}
variable (P Q : Panel T D)

theorem post_lift (z : Fin m × Bool) (hx : Strip T D 61 (P.w x))
    (eq : T.can k (P.w x ++ [z]) = Q.w zero) :
    ∃ y, T.can k (P.w (Sweep.target P.A x) ++ [z]) = Q.w y := by
  let t := Sweep.target P.A x
  have aux : ∀ i, i ≤ P.A.length → ∃ y,
      T.can k (P.w (mix x t i) ++ [z]) = Q.w y ∧
      ∀ a, live P.A a → a ≤ i → ∀ b, live Q.A b → Q.s zero b ≤ P.s x a → y b = false := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      refine ⟨zero,?_,fun _ _ _ _ _ _ => rfl⟩
      rw [Sweep.mix_last (Sweep.target_out P.A x)]
      exact eq
    | of_succ i hi ih =>
      obtain ⟨y,e,prior⟩ := ih
      have l : live P.A (i+1) := ⟨Nat.succ_pos _,hi⟩
      have update : mix x t i = Function.update (mix x t (i+1)) (i+1) (t (i+1)) :=
        Sweep.mix_update (Nat.succ_pos _)
      have v : mix x t (i+1) (i+1) = x (i+1) := by simp [mix]
      by_cases ne : x (i+1) = t (i+1)
      · refine ⟨y,?_,fun a ha h => prior a ha (by omega)⟩
        rw [update,← ne,← v,Function.update_eq_self];exact e
      obtain ⟨j,hj,b,per,st,pre⟩ := P.post_find Q z eq l ne
      have le : ∀ a, a ≤ j → live Q.A a → Q.s zero a ≤ Q.s zero j := by
        intro a h ha
        rcases lt_or_eq_of_le h with lt|rfl
        · exact ((Q.g.valid zero).lt _ _ (Q.h.isOn.mp ha) (Q.h.isOn.mp hj) lt).le
        · exact le_rfl
      have hz (a) (h : a ≤ j) (ha : live Q.A a) : y a = false :=
        prior _ l le_rfl _ ha ((le _ h ha).trans st.ge)
      -- The exterior bit is irrelevant. The construction below keeps it false.
      have same : P.key (mix x t (i+1)) (i+1) = Q.key y j := by
        have old := (P.support l ne).1
        have first := P.front (x:=x) (y:=mix x t (i+1)) l (by omega) (by
          intro a h; simp [mix,h])
        have eqv : Q.g.v (Function.update y 0 false) = Q.g.v y := by
          apply Q.g.agree
          intro a ha
          exact Function.update_of_ne (show a ≠ 0 by have := ha.1;omega) _ _
        have last := Q.front (x:=zero) (y:=Function.update y 0 false) hj b (by
          intro a h
          by_cases e : a = 0
          · rw [e,Function.update_self];rfl
          rw [Function.update_of_ne e,hz a h ⟨by omega,h.trans hj.2⟩];rfl)
        simp only [key,s,Panel.b,w,eqv] at last
        exact first.symm.trans ((Prod.ext st pre).trans last)
      refine ⟨Function.update y j true,?_,?_⟩
      · have diff : t (i+1) = !(mix x t (i+1) (i+1)) := by
          rw [v]
          cases a : x (i+1) <;> cases b : t (i+1) <;> simp_all
        rw [update,diff]
        exact P.act_at Q z (P.wide hx _) l hj (hz j le_rfl hj) e per same
      · intro a ha low b hb sb
        have left : P.s x a < P.s x (i+1) :=
          (P.g.valid x).lt _ _ (P.h.isOn.mp ha) (P.h.isOn.mp l) (by omega)
        rw [Function.update_of_ne (show b ≠ j by rintro rfl;omega)]
        exact prior _ ha (by omega) _ hb sb
  obtain ⟨y,eq,_⟩ := aux 0 (Nat.zero_le _)
  rw [Sweep.mix_zero (Sweep.target_out P.A x)] at eq
  exact ⟨y,eq⟩

end Burnside253.Paths.Bridge.Panel
end

-- Burnside253/BridgePair
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Reflection and passage to a core vertex shared by every panel
containing the chosen word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Descending (State)
open FreeGroup (invRev)
open Square (Bar Span)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {A B C E O Y : Config m} {p q : ℕ → ℕ}

namespace Cube227
variable (g : Cube227 T D hn N p O)

theorem reflect_from (f : Cube227 T D hn N q Y)
    (base : Reflected N p q O Y) {x y : State}
    (bits : ∀ i, On N i → y (N+1-i) = x i) :
    Reflected N p q (g.v x) (f.v y) := by
  by_cases h : ∃ i, i ∈ active N x
  · obtain ⟨i,mem⟩ := h
    obtain ⟨hi,xi⟩ := mem_active.mp mem
    have yi := (bits i hi).trans xi
    have eq : ∀ j, On N j →
        Function.update y (N+1-i) false (N+1-j) = Function.update x i false j := by
      intro j hj
      by_cases e : j = i
      · subst j; simp
      have ne : N+1-j ≠ N+1-i := by have := hi.2;have := hj.2;omega
      rw [Function.update_of_ne ne,Function.update_of_ne e,bits _ hj]
    have small := reflect_from f base eq
    have u := g.pair hi x
    have v := f.pair hi.reverse y
    rw [← xi,Function.update_eq_self] at u
    rw [← yi,Function.update_eq_self] at v
    exact small.step g.rules.selected (g.valid _).toOrdered (g.valid _).toOrdered
      (f.valid _).toOrdered hi u v
  · have a : ∀ i, On N i → x i = false := by
      intro i hi
      cases e : x i
      · rfl
      exact (h ⟨i,mem_active.mpr ⟨hi,e⟩⟩).elim
    have b : ∀ j, On N j → y j = false := by
      intro j hj
      have z := (bits _ hj.reverse).trans (a _ hj.reverse)
      rw [show N+1-(N+1-j) = j by have := hj.2;omega] at z
      exact z
    rw [g.agree (y:=zero) a,f.agree (y:=zero) b,g.start,f.start]
    exact base
termination_by (active N x).card
decreasing_by
  rw [active_minus]
  exact Finset.card_erase_lt_of_mem mem

end Cube227

theorem Reach227.value {s : Finset ℕ} (sel : D.Rel = Selection.nextRel T k)
    (h : Reach227 T D hn N p O s A) : (setData T D).toTower.cls (k+1) A.w = (setData T D).toTower.cls (k+1) O.w := by
  induction h with
  | base => rfl
  | turn _ _ _ _ e ih =>
    obtain ⟨L,V,R,b,S,X,G,Y,h,f,_,u,v,_⟩ := e.side
    exact (insert_class sel (forget (c:=n)
      ⟨L,V,R,b,S,u,h.root,h.maximal,h.eq,by simp,f.result.trans v.symm⟩)).trans ih

end Burnside253.Paths.Track

namespace Burnside253.Paths.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard mix)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {X Y Z U V : Wd m} {x y : State}

def Together (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (X Y : Wd m) : Prop :=
  ∃ (P : Panel T D) (x y : State), P.w x = X ∧ P.w y = Y

namespace Panel
variable (P : Panel T D)

theorem value (x : State) : (setData T D).toTower.cls (k+1) (P.w x) =
    (setData T D).toTower.cls (k+1) P.O.w :=
  (P.g.reach x).value P.g.rules.selected

theorem empties (x y : State) (z : P.w x = []) : P.w y = [] := by
  have off : ∀ i, ¬ live P.A i := by
    intro i h
    obtain ⟨_,a,hc,_,run⟩ := P.mark x h
    rw [z] at run
    have o := run.bound
    rw [List.length_nil] at o
    have := (P.mark x h).1
    have := (P.mark x h).pos
    unfold Square.Span.stop at o
    omega
  exact (P.sheet.same _ _ (fun i hi => (off i hi).elim)).trans z

theorem mirror (x y : State) : Together T D (invRev (P.w x)) (invRev (P.w y)) := by
  have hn := P.lb
  obtain ⟨q,Y,base,iy,ord⟩ := P.ix.mirrored
  have inv := P.initial.inv (by omega) P.g.rules.selected
  rw [←base.word] at inv
  obtain ⟨L,V,R,eq,fl,fv,fr⟩ := inv.2
  have v := initial_ends_of hn P.g.rules.selected inv.1.1 eq fl fv fr iy ord
  let f := Cube227.make (rules227 P.g.rules.selected) v
  obtain ⟨B,hf,_⟩ := f.frames iy (fun _ _ _ => false)
  let Q : Panel T D := ⟨hn,P.N,q,Y,f,iy,B,hf,inv⟩
  let rev := fun (x : State) (j : ℕ) => x (P.N+1-j)
  have ok (u : State) (i : ℕ) (hi : On P.N i) : rev u (P.N+1-i) = u i := by
    unfold rev;rw [show P.N+1-(P.N+1-i) = i by have := hi.2;omega]
  exact ⟨Q,rev x,rev y,(P.g.reflect_from f base (ok x)).word,(P.g.reflect_from f base (ok y)).word⟩

/-- A reading can be followed at any vertex if its width exceeds
95 periods. At the origin 52 already suffices. -/
theorem follow (hx : Strip T D 103 (P.w x)) {L M R a S : Wd m}
    (eq : P.w x = L++M++R) (rt : Selection.Root T k a)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L M R)
    (pow : M++S = (List.replicate n a).flatten)
    (big : 95*a.length < M.length ∨ x = zero ∧ 52*a.length ≤ M.length)
    (result : T.can k (L++invRev S++R) = Y) : ∃ y, P.w y = Y := by
  have hn := P.lb
  obtain ⟨z,⟨hit,l,r,p⟩,_⟩ := Marks.of_maxOcc (nextRoots_ctx T D (by omega) P.g.rules.selected)
    eq occ ((at_root P.g.rules.selected (by omega)).mpr rt)
    ⟨n,(show M <+: _ from ⟨S,pow⟩).isInfix⟩ (by omega)
  have wd : z.width = M.length := by unfold Marks.Mark.width;omega
  have sup : ∃ i, live P.A i ∧ P.s x i = z.start ∧ len P.A x i = (z.width:ℤ) := by
    rcases big with b|⟨rfl,b⟩
    · obtain ⟨i,hi,st,_,le⟩ := P.sheet.cover x z hit (by omega)
      exact ⟨_,hi,st,le⟩
    · obtain ⟨i,hi,st,_⟩ := P.find (Square.marked_bar hit) (by
        change 52*z.line.p ≤ z.width;omega)
      exact ⟨i,hi,by unfold s;rw [st];rfl,by
        rw [P.h.length_at hi];change ((P.b zero i).width:ℤ) = _;rw [st];rfl⟩
  obtain ⟨i,hi,st,le⟩ := sup
  obtain ⟨L',U',R',a',S',eq',st',_,le',rt',_,pow',out'⟩ :=
    P.sheet.turn_at ((P.sheet.reads.width hx).mono (by omega)) hi
  have same := eq.symm.trans eq'
  rw [List.append_assoc,List.append_assoc] at same
  obtain ⟨rfl,tail⟩ := List.append_inj same (by omega)
  obtain ⟨rfl,rfl⟩ := List.append_inj tail (by omega)
  have ra := coincident rt rt' ⟨S,pow⟩ ⟨S',pow'⟩ (by omega)
  subst a'
  have rs := List.append_cancel_left (pow.trans pow'.symm)
  subst S'
  exact ⟨_,out'.symm.trans result⟩

end Panel
end Burnside253.Paths.Bridge
end

-- Burnside253/BridgeProjection
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Attach a core word to each word in the chart. Any chosen
panel containing the word contains its attachment as well. -/
namespace Burnside253.Paths.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard mix)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {X Y Z U V : Wd m} {x y : State}

theorem Panel.core_for (P : Panel T D) :
    ∃ X, Core T D X ∧ ∀ (Q : Panel T D) (y : State), Q.w y = P.w zero →
      ∃ z, Q.w z = X := by
  have hn := P.lb
  have st : Strip T D 61 (P.w zero) := by rw [P.start];exact P.initial.1
  obtain ⟨a,b,path⟩ := Sweep.core_keep_width P.sheet.good (by omega) (by decide)
    (P.sheet.reads.width st)
  refine ⟨P.w a,P.sheet.fit _ 41 le_rfl b,?_⟩
  intro Q y ey
  clear b
  induction path with
  | refl => exact ⟨y,ey⟩
  | tail _ e ih =>
    obtain ⟨c,ec⟩ := ih
    obtain ⟨hs,_,i,hi,big,rfl⟩ := e
    obtain ⟨L,U,R,a,S,eq,_,p,u,rt,occ,pow,out⟩ :=
      P.sheet.turn_at (hs.mono (by omega)) hi
    rw [p,u] at big
    exact Q.follow (x:=c) (by rw [ec];exact P.sheet.fit _ 103 (by decide) hs)
      (ec.trans eq) rt occ pow (.inl (by omega)) out

abbrev CoreWord (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) :=
  {X : Wd m // Core T D X}

def Direct (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (X Y : CoreWord T D) := Together T D X.val Y.val

abbrev Linked (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) :=
  Relation.EqvGen (Direct T D)

abbrev Point (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) :=
  Quot (Direct T D)

abbrev tag (U : CoreWord T D) : Point T D := Quot.mk _ U

theorem tag_eq {U V : CoreWord T D} (h : tag U = tag V) : Linked T D U V :=
  Quot.eqvGen_exact h

theorem Together.sound (e : Together T D X Y) :
    (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) Y ∧
    (X = [] ↔ Y = []) := by
  obtain ⟨P,x,y,rfl,rfl⟩ := e
  exact ⟨(P.value x).trans (P.value y).symm, P.empties x y,P.empties y x⟩

theorem tag_sound {U V : CoreWord T D} (h : tag U = tag V) :
    (setData T D).toTower.cls (k+1) U.val = (setData T D).toTower.cls (k+1) V.val ∧
    (U.val = [] ↔ V.val = []) := by
  have p := tag_eq h
  clear h
  induction p with
  | rel _ _ e => exact Together.sound e
  | refl => exact ⟨rfl,Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1,ih.2.trans ih'.2⟩

theorem nil_core (hn : 191 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) :
    Core T D [] := by
  constructor
  · have h := T.toTower.can_mem k le_rfl []
    rwa [T.toTower.can_nil (by omega) le_rfl] at h
  · intro a ha u hu _
    have := hu.length_le
    simp at this
    simp [this]

structure Projection (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) where
  lb : 191 ≤ n
  sel : D.Rel = Selection.nextRel T k
  lift : Wd m → CoreWord T D
  common : ∀ X, PanelWord T D X → ∀ (Q : Panel T D) (y : State), Q.w y = X →
    ∃ z, Q.w z = (lift X).val

noncomputable def project (hn : 191 ≤ n) (sel : D.Rel = Selection.nextRel T k) : Projection T D := by
  classical
  have h (X : Wd m) : ∃ U : CoreWord T D, PanelWord T D X →
      ∀ (Q : Panel T D) (y : State), Q.w y = X → ∃ z, Q.w z = U.val := by
    by_cases hx : PanelWord T D X
    · obtain ⟨P,rfl⟩ := Panel.create hn sel hx
      obtain ⟨U,u,e⟩ := P.core_for
      exact ⟨⟨U,u⟩,fun _ => e⟩
    · exact ⟨⟨_,nil_core hn T D⟩,fun a => (hx a).elim⟩
  exact ⟨hn,sel,fun X => (h X).choose,fun X => (h X).choose_spec⟩

namespace Projection
variable (r : Projection T D)

abbrev code (X : Wd m) : Point T D := tag (r.lift X)

theorem attached (h : PanelWord T D X) : Together T D X (r.lift X).val := by
  obtain ⟨P,x⟩ := Panel.create r.lb r.sel h
  obtain ⟨z,e⟩ := r.common _ h P _ x
  exact ⟨P,_,_,x,e⟩

theorem same (a : PanelWord T D X) (b : PanelWord T D Y)
    (e : Together T D X Y) : r.code X = r.code Y := by
  obtain ⟨P,x,y,ex,ey⟩ := e
  obtain ⟨u,eu⟩ := r.common _ a P x ex
  obtain ⟨v,ev⟩ := r.common _ b P y ey
  exact Quot.sound (show Direct T D (r.lift X) (r.lift Y) from ⟨P,u,v,eu,ev⟩)

theorem tag_code (U : CoreWord T D) : tag U = r.code U.val :=
  Quot.sound (show Direct T D U (r.lift U.val) from r.attached (panel_of_core U.property))

theorem onto (q : Point T D) : ∃ U : CoreWord T D, r.code U.val = q := by
  obtain ⟨U,rfl⟩ := Quot.exists_rep q
  exact ⟨U,(r.tag_code U).symm⟩

noncomputable def rep (q : Point T D) : Wd m := (r.onto q).choose.val

theorem spec (q : Point T D) : Core T D (r.rep q) ∧ r.code (r.rep q) = q :=
  ⟨(r.onto q).choose.property,(r.onto q).choose_spec⟩

end Projection
end Burnside253.Paths.Bridge
end
