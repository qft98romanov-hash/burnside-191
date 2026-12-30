module
public import CyclicBase
public import Stage07
public import Stage08
public import Stage10
public import Stage11
public import Stage13
public import Stage19
public import Stage20
public import Stage28

@[expose] public section

-- Burnside253/WindowBridge
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Rigid shifts on actual words, their visible cells and the four-cell
obstruction. A separator pair may have a nonempty gap. -/
namespace Burnside253.Windows
open BurnsideOdd Burnside253.Geometry

variable {α : Type} {D : Roots α} {P Q V w Z : List α}
  {q v l r s i : Nat} {G : Grid}

/-- A rigid shift contains a separator but cannot itself be read on any
current line. -/
structure Rigid (D : Roots α) (Z : List α) : Prop where
  separator : ∃ b ∈ D.set, (List.replicate 10 b).flatten <:+: Z
  blocked : ∀ b ∈ D.set, ¬FracPower b Z

/-- Every cell of the chosen finite grid is the same literal word Z. -/
structure Cells (w Z : List α) (G : Grid) : Prop where
  width : G.width = Z.length
  at_pos : ∀ i, i < G.size → ∀ j, j < Z.length → w[G.lo i+j]? = Z[j]?

def shifts (P V : List α) (h : Nat) (pos : 0 < V.length) : Grid :=
  ⟨P.length+h,V.length,V.length,9,pos,Nat.le_refl _⟩

theorem nine_shifts (P Q V : List α) {h : Nat} (pos : 0 < V.length) (hh : h ≤ V.length) :
    Cells (P++(List.replicate 10 V).flatten++Q) (V.rotate h) (shifts P V h pos) := by
  constructor
  · rw [List.length_rotate]; rfl
  intro i hi j hj
  change i < 9 at hi
  change (P++(List.replicate 10 V).flatten++Q)[P.length+h+i*V.length+j]? = _
  have bound := Nat.mul_le_mul_right V.length (show i ≤ 8 by omega)
  rw [show P.length+h+i*V.length+j = P.length+(j+h+i*V.length) by omega,
    at_middle P _ Q (by rw [length_flatten_replicate]; rw [List.length_rotate] at hj; omega),
    Sec72.getElem?_pow (by rw [List.length_rotate] at hj; omega),
    periodic_add_mul (pw_add_length V),← pw_of_lt hj,Sec72.pw_rotate]

theorem Cells.not_line (cells : Cells w Z G) (rigid : Rigid D Z)
    (hi : i < G.size) {y : Line α} (cy : D.family.current y)
    (rd : Reads w y l r) (hl : l ≤ G.lo i) (hr : G.hi i ≤ r) : False := by
  obtain ⟨b,hb,a,rfl⟩ := cy
  apply rigid.blocked _ hb
  apply fracPower_of_letters (D.primitive _ hb).length_pos (ρ:=a+G.lo i)
  intro j hj
  rw [← cells.at_pos i hi j hj,
    rd.at_pos _ (by omega) (by unfold Grid.hi at hr; have := cells.width; omega),
    lineOf_pw,Nat.add_assoc]

/-- Locate the separator at actual positions inside any grid cell. -/
theorem Cells.pin (cells : Cells w Z G) (rigid : Rigid D Z)
    (hi : i < G.size) (hr : G.hi i ≤ w.length) :
    ∃ y z, D.family.current y ∧ G.lo i ≤ z ∧ z+10*y.p ≤ G.hi i ∧ Reads w y z (z+10*y.p) := by
  obtain ⟨b,hb,L,R,he⟩ := rigid.separator
  let T := (List.replicate 10 b).flatten
  let z := G.lo i+L.length
  have hlen : Z.length = L.length+10*b.length+R.length := by
    rw [← he,List.length_append,List.length_append,length_flatten_replicate]
  have hhi : z+10*b.length ≤ G.hi i := by
    rw [Grid.hi,cells.width]; unfold z; omega
  obtain ⟨u,align'⟩ := align (D.primitive _ hb) 0 0 z
  refine ⟨lineOf b (D.primitive _ hb) u,z,⟨b,hb,u,rfl⟩,by unfold z; omega,hhi,?_⟩
  change Reads w _ z (z+10*b.length)
  refine ⟨by omega,by omega,?_⟩
  intro t ht h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  have hj : j < 10*b.length := by omega
  have eq := cells.at_pos i hi (L.length+j) (by omega)
  rw [← he,at_middle L _ R (by rw [length_flatten_replicate]; omega),Sec72.getElem?_pow hj] at eq
  rw [align',lineOf_pw,Nat.zero_add,Nat.zero_add]
  unfold z
  rw [Nat.add_assoc,eq]

theorem Cells.no_whole (cells : Cells w Z G) (rigid : Rigid D Z) (hr : r ≤ w.length)
    (part : (∃ y, D.family.current y ∧ Reads w y l r) ∨ Side D.family w l r) :
    G.whole l r = 0 := by
  by_contra! bad
  unfold Grid.whole at bad
  obtain ⟨hi,hl,he⟩ := (G.contains_iff (a:=l) (b:=r) (i:=G.starts l)).mpr ⟨le_rfl,by omega⟩
  rcases part with ⟨y,cy,rd⟩ | free
  · exact cells.not_line rigid hi cy rd hl he
  · obtain ⟨u,z,cu,hz,hz',rd⟩ := cells.pin rigid hi (by omega)
    have := free.bound cu rd (by omega) (by omega)
    omega


variable {c : Nat} {mark : Nat → Nat → Prop}

/-- The two-separator comparison for the four-cell argument.
The two powers may be separated by a gap. -/
def PairClear (D : Roots α) (w : List α) (l r : Nat) (mark : Nat → Nat → Prop) : Prop :=
  ∀ y z a b, D.family.current y → D.family.current z → l ≤ a → a+10*y.p ≤ b →
    b+10*z.p ≤ r → Reads w y a (a+10*y.p) → Reads w z b (b+10*z.p) →
      ∃ L R, mark L R ∧ L < b+10*z.p ∧ a < R

/-- One comparison principle suffices for both the 22-period argument
and the four-cell argument. -/
theorem PairClear.adjacent (h : PairClear D w l r mark)
    (y : Line α) (cy : D.family.current y) (z : Nat) (hl : l ≤ z)
    (hr : z+20*y.p ≤ r) (rd : Reads w y z (z+20*y.p)) :
    ∃ L R, mark L R ∧ L < z+20*y.p ∧ z < R := by
  obtain ⟨L,R,m,hL,hR⟩ := h y y z (z+10*y.p) cy cy hl le_rfl (by omega)
    (rd.restrict le_rfl (by omega) (by omega))
    (rd.restrict (by omega) (by omega) (by omega))
  exact ⟨L,R,m,by omega,hR⟩

theorem next_cell (G : Grid) (j : Nat) : G.hi j ≤ G.lo (j+1) := by
  rw [Grid.hi,Grid.lo,Grid.lo,Nat.add_mul,Nat.one_mul]
  have := G.fits
  omega

/-- The two middle separators of four consecutive cells force a mark.
Entry through either end contains an entire rigid cell. A mark confined
to the interior violates shortness. The endpoints of the mark may be
clipped to the arm. -/
theorem Cells.four (cells : Cells w Z G) (rigid : Rigid D Z)
    (hr : r ≤ w.length) (arm : ArmWords D w l r c mark)
    (pair : PairClear D w l r mark) : G.whole l r ≤ 3 := by
  by_contra! bad
  unfold Grid.whole at bad
  let k := G.starts l
  have sub (j : Nat) (lo : k ≤ j) (hi : j ≤ k+3) :
      j < G.size ∧ l ≤ G.lo j ∧ G.hi j ≤ r := by
    apply G.contains_iff.mpr
    unfold k at *
    omega
  obtain ⟨i₀,l₀,r₀⟩ := sub k le_rfl (by omega)
  obtain ⟨i₁,l₁,r₁⟩ := sub (k+1) (by omega) (by omega)
  obtain ⟨i₂,l₂,r₂⟩ := sub (k+2) (by omega) (by omega)
  obtain ⟨i₃,l₃,r₃⟩ := sub (k+3) (by omega) le_rfl
  obtain ⟨y,a,cy,la,ra,ry⟩ := cells.pin rigid i₁ (by omega)
  obtain ⟨z,b,cz,lb,rb,rz⟩ := cells.pin rigid i₂ (by omega)
  have e₁ := next_cell G k
  have e₂ : G.hi (k+1) ≤ G.lo (k+2) := next_cell G (k+1)
  have e₃ : G.hi (k+2) ≤ G.lo (k+3) := next_cell G (k+2)
  obtain ⟨L,R,m,hL,hR⟩ := pair y z a b cy cz (by omega) (by omega) (by omega) ry rz
  obtain ⟨u,cu,extent,rd⟩ := arm.project L R m (by omega) (by omega)
  have left : l < L := by
    by_contra! no
    exact cells.not_line rigid i₀ cu rd (by omega) (by omega)
  have right : R < r := by
    by_contra! no
    exact cells.not_line rigid i₃ cu rd (by omega) (by omega)
  rw [Nat.max_eq_right (Nat.le_of_lt left),Nat.min_eq_right (Nat.le_of_lt right)] at rd
  exact Nat.not_lt_of_ge (extent left right)
    (arm.short u cu L R (by omega) (by omega) rd)


/-- This predicate includes empty pieces without requiring an arbitrary
choice of a current root for the empty word. -/
def Outer (D : Roots α) (w : List α) (l r : Nat) : Prop :=
  (∃ y, D.family.current y ∧ Reads w y l r) ∨ Side D.family w l r

theorem Outer.empty (D : Roots α) (w : List α) (l : Nat) : Outer D w l l := by
  right
  intro y _ a _ ha h
  have := y.pos
  omega

/-- A literal occurrence of a fractional power gives an outer piece. -/
theorem Outer.frac {L M R b : List α} (hb : b ∈ D.set) (hf : FracPower b M) :
    Outer D (L++M++R) L.length (L.length+M.length) := by
  obtain ⟨u,hu⟩ := (frac_iff (D.primitive _ hb) L M R).mp hf
  exact .inl ⟨_,⟨b,hb,u,rfl⟩,hu⟩

theorem Outer.free {L M R : List α} (h : Sec72.Free D.set 10 M) :
    Outer D (L++M++R) L.length (L.length+M.length) :=
  .inr (side_of_free D h L R)

/-- The four physical outer cuts force a copy containing at least five
whole consecutive cells. No capacity assumption is used. -/
theorem Cells.five {a b d e : Nat}
    (cells : Cells w Z G) (rigid : Rigid D Z)
    (num : 9 ≤ G.whole a e) (order : b ≤ e ∧ l ≤ e ∧ d ≤ e ∧ e ≤ w.length)
    (left : Outer D w a b) (outL : Outer D w b l)
    (outR : Outer D w r d) (right : Outer D w d e) :
    5 ≤ G.whole l r := by
  have nl := cells.no_whole rigid (by omega : b ≤ w.length) left
  have nr := cells.no_whole rigid order.2.2.2 right
  have ol := cells.no_whole rigid (by omega : l ≤ w.length) outL
  have or' := cells.no_whole rigid (by omega : d ≤ w.length) outR
  exact G.copy (δ:=0) (τ:=0) num (by rw [nl,nr]) ol or'

/-- Rigid shifts are impossible in the prefix case. All requirements
are word-level: the two flanks, two sides, free middle and the
two-separator comparison on the only arm. -/
theorem prefix_no_rigid {a b d e z : Nat}
    (cells : Cells w Z G) (num : 9 ≤ G.whole a e)
    (order : a ≤ b ∧ b ≤ l ∧ l ≤ r ∧ r ≤ z ∧ z ≤ d ∧ d ≤ e ∧ e ≤ w.length)
    (left : Outer D w a b) (outL : Outer D w b l)
    (outR : Outer D w z d) (right : Outer D w d e)
    (tail : Outer D w r z) (arm : ArmWords D w l r c mark)
    (pair : PairClear D w l r mark) : ¬ Rigid D Z := by
  intro rigid
  have copy := cells.five rigid num (by omega) left outL outR right
  have m := cells.no_whole rigid (by omega : z ≤ w.length) tail
  have cap := cells.four rigid (by omega : r ≤ w.length) arm pair
  have one := G.one_cut l r z
  omega


/-- End-to-end version for a real prefix window with the original
RankCtx. In particular the four-cell bound is not an input. -/
theorem prefix_literal {C : RankCtx α} {b d z h : Nat}
    (eqRoots : D.set = C.Root)
    (window : w = P++(List.replicate 10 V).flatten++Q)
    (prim : Primitive V) (foreign : V ∉ D.set)
    (none : NoInner C w P.length V.length c) (threshold : 11 ≤ c)
    (order : P.length ≤ b ∧ b ≤ l ∧ l ≤ r ∧ r ≤ z ∧ z ≤ d ∧ d ≤ P.length+10*V.length)
    (left : Outer D w P.length b) (outL : Outer D w b l)
    (outR : Outer D w z d) (right : Outer D w d (P.length+10*V.length))
    (tail : Outer D w r z)
    (visible : ∀ i e, mark i e → VisibleMark C w l r c i e)
    (pair : PairClear D w l r mark)
    (phase : h ≤ V.length) : ¬ Rigid D (V.rotate h) := by
  obtain ⟨v,pv,rd⟩ := ten_reads prim P Q
  have non := foreign_of_nonroot foreign pv rd
  rw [← window,← pv] at rd
  have full : P.length+10*V.length ≤ w.length := by rw [← pv]; exact rd.bound
  rw [← pv] at none
  have arm := projected_arm eqRoots rd non none threshold (by omega : P.length ≤ l)
    (by omega : r ≤ P.length+10*v.p) visible pair.adjacent
  have cells := nine_shifts P Q V prim.length_pos phase
  rw [← window] at cells
  let g := shifts P V h prim.length_pos
  have num : 9 ≤ g.whole P.length (P.length+10*V.length) := by
    apply Grid.nine
    · change P.length ≤ P.length+h; omega
    · change P.length+h ≤ P.length+V.length; omega
    · exact le_rfl
  exact prefix_no_rigid cells num (by omega) left outL outR right tail arm pair

end Burnside253.Windows
end

-- Burnside253/ClearTerminal
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Whole cyclic marks at the ends of a tenfold window. The hypothesis
at either end forbids reading a full mark and two more periods of the
preceding or following one, in the orientation from that end. -/
namespace Burnside253.Windows.Terminal
variable {q h v w ρ b c d e : Nat}

def delta (h v w : Nat) : Nat := if h+w ≤ v then 1 else 0
def back (h v w : Nat) : Nat := (2-delta h v w)*v-(h+w)
def grid (q h v w : Nat) (pos : 0 < w) (fit : w ≤ v) : Grid :=
  ⟨q+h,v,w,9+delta h v w,pos,fit⟩

def endOK (h v w ρ len : Nat) : Prop :=
  h+w ≤ len → h+w < v+2*ρ ∧ len < h+v+2*ρ

theorem back_spec (phase : h < v) (pos : 0 < w) (fit : w ≤ v) :
    back h v w < v ∧ h+(8+delta h v w)*v+w+back h v w = 10*v ∧
      delta (back h v w) v w = delta h v w ∧ back (back h v w) v w = h := by
  by_cases hit : h+w ≤ v
  · have rev : v-(h+w)+w ≤ v := by omega
    have d : delta h v w = 1 := ite_eq_left hit
    have b : back h v w=v-(h+w) := by rw [back,d];omega
    have e : delta (back h v w) v w = 1 := by rw [b];exact ite_eq_left rev
    rw [show back (back h v w) v w = (2-delta (back h v w) v w)*v-(back h v w+w) by rfl,e,d,b]
    omega
  have rev : ¬2*v-(h+w)+w ≤ v := by omega
  have d : delta h v w = 0 := ite_eq_right hit
  have b : back h v w=2*v-(h+w) := by rw [back,d]
  have e : delta (back h v w) v w = 0 := by rw [b];exact ite_eq_right rev
  rw [show back (back h v w) v w = (2-delta (back h v w) v w)*v-(back h v w+w) by rfl,e,d,b]
  omega

theorem partial_sum (phase : h < v) (pos : 0 < w) (fit : w ≤ v)
    (nine : delta h v w = 0) :
    (h+w-v)+(back h v w+w-v) = w := by
  have spec := (back_spec phase pos fit).2.1
  rw [nine] at spec
  unfold delta at nine
  split at nine <;> omega

theorem total (phase : h < v) (pos : 0 < w) (fit : w ≤ v) :
    (grid q h v w pos fit).whole q (q+10*v) = 9+delta h v w := by
  let G := grid q h v w pos fit
  have h0 : G.starts q = 0 := by
    by_contra! bad
    have := (G.starts_spec.mp (Nat.pos_of_ne_zero bad)).2
    change q+h+0*v < q at this
    omega
  have hl : 8+delta h v w < G.ends (q+10*v) := by
    apply G.ends_spec.mpr
    have := (back_spec phase pos fit).2.1
    exact ⟨show 8+delta h v w<9+delta h v w by omega,show q+h+(8+delta h v w)*v+w ≤ q+10*v by omega⟩
  have hr : G.ends (q+10*v) ≤ 9+delta h v w := by
    by_contra! bad
    exact Nat.lt_irrefl _ (G.ends_spec.mp bad).1
  change G.ends (q+10*v)-G.starts q = _
  omega


theorem bound (phase : h < v) (pos : 0 < w) (fit : w ≤ v) (big : 10*ρ ≤ w)
    (left : endOK h v w ρ (b-q))
    (right : endOK (back h v w) v w ρ (q+10*v-e)) :
    (grid q h v w pos fit).whole q b + (grid q h v w pos fit).whole e (q+10*v) ≤
      1+delta h v w := by
  let G := grid q h v w pos fit
  have last := (back_spec phase pos fit).2.1
  have l (on : 0 < G.whole q b) : h+w < v+2*ρ ∧ G.whole q b ≤ 1 := by
    have first := (G.ends_spec.mp (show 0 < G.ends b by unfold Grid.whole at on;omega)).2
    change q+h+0*v+w ≤ b at first
    obtain ⟨edge,len⟩ := left (by omega)
    refine ⟨edge,?_⟩
    by_contra! bad
    have two := (G.ends_spec.mp (show 1 < G.ends b by unfold Grid.whole at bad;omega)).2
    change q+h+1*v+w ≤ b at two
    omega
  have r (on : 0 < G.whole e (q+10*v)) :
      back h v w+w < v+2*ρ ∧ G.whole e (q+10*v) ≤ 1 := by
    have mx : G.ends (q+10*v) ≤ 9+delta h v w := by
      by_contra! bad
      exact Nat.lt_irrefl _ (G.ends_spec.mp bad).1
    have first : e ≤ q+h+(8+delta h v w)*v := by
      by_contra! bad
      have := G.starts_spec.mpr ⟨show 8+delta h v w < G.size by
        change _ < 9+delta h v w;omega, show G.lo (8+delta h v w) < e from bad⟩
      unfold Grid.whole at on
      omega
    obtain ⟨edge,len⟩ := right (by omega)
    refine ⟨edge,?_⟩
    have two : q+h+(7+delta h v w)*v < e := by
      rw [Nat.add_mul] at last ⊢
      omega
    have := G.starts_spec.mpr ⟨show 7+delta h v w < G.size by
      change _ < 9+delta h v w;omega,show G.lo (7+delta h v w)<e from two⟩
    unfold Grid.whole
    omega
  change G.whole q b + G.whole e (q+10*v) ≤ _
  by_cases lo : 0 < G.whole q b
  · obtain ⟨le,lw⟩ := l lo
    by_cases ro : 0 < G.whole e (q+10*v)
    · obtain ⟨re,rw⟩ := r ro
      by_cases nine : delta h v w = 0
      · have := partial_sum phase pos fit nine
        omega
      omega
    omega
  by_cases ro : 0 < G.whole e (q+10*v)
  · have := r ro
    omega
  omega

theorem four (phase : h < v) (pos : 0 < w) (fit : w ≤ v) (big : 10*ρ ≤ w)
    (left : endOK h v w ρ (b-q))
    (right : endOK (back h v w) v w ρ (q+10*v-e))
    (sideL : (grid q h v w pos fit).whole b c = 0)
    (sideR : (grid q h v w pos fit).whole d e = 0) :
    4 ≤ (grid q h v w pos fit).whole c d := by
  have := (grid q h v w pos fit).copy (total phase pos fit).ge
    (bound phase pos fit big left right) sideL sideR
  omega

end Burnside253.Windows.Terminal
end

-- Burnside253/ClearKeepBase
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A segment of the output retained in the original word with its two
adjacent letters. Positions are expressed relative to the original ends
of the active sources, including the two open-ended gaps. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)

variable {m : ℕ}

structure ClearCopy (O Z : Config m) (S : Finset ℕ) (j c w s : ℕ) : Prop where
  pos : 0 < c
  oldPos : 0 < s
  bound : c+w < Z.w.length
  oldBound : s+w < O.w.length
  letter : ∀ u, u ≤ w+1 → Z.w[c-1+u]? = O.w[s-1+u]?
  left : ∀ i ∈ S, i ≤ j → (O.s i).stop < s
  right : ∀ i ∈ S, j < i → s+w < (O.s i).start
  first : (∀ i ∈ S, j < i) → s = c
  last : (∀ i ∈ S, i ≤ j) → O.w.length-s = Z.w.length-c
  prefix_same : (∀ i ∈ S, j < i) → Z.w.take (c+w+1) = O.w.take (s+w+1)
  suffix_same : (∀ i ∈ S, i ≤ j) → Z.w.drop (c-1) = O.w.drop (s-1)

theorem transport_bar {F : Roots (Fin m × Bool)} {X Y : Wd m}
    {p l : ℕ} {I : Span} (h : Bar F X p I) (pre : SamePrefix X Y l)
    (strict : I.stop < l) (bd : l ≤ Y.length) : Bar F Y p I := by
  have into : l ≤ X.length := by
    by_contra! bad
    have e := pre _ bad
    rw [List.getElem?_eq_none le_rfl,List.getElem?_eq_getElem (bad.trans_le bd)] at e
    contradiction
  obtain ⟨⟨big,cl⟩,x,cx,px,r⟩ := h
  have guard : Closed F Y I.start I.stop := by
    intro z a b cz q left right
    have back : SamePrefix Y X l := fun j hj => (pre _ hj).symm
    have endp := r.bound
    have ord := r.order
    have eq := cl cz ((q.restrict (a:=a) (b:=min b (I.stop+1))
      le_rfl (by omega) (by omega)).copy back (by omega) (by omega)) left (by omega)
    omega
  exact ⟨⟨big,guard⟩,x,cx,px,r.copy pre strict bd⟩

namespace ClearCopy
variable {O Z : Config m} {S : Finset ℕ} {j c w s a B d : ℕ}
    {F : Roots (Fin m × Bool)}

theorem at_pos (h : ClearCopy O Z S j c w s) (u : ℕ) (hu : u ≤ w) :
    Z.w[c+u]? = O.w[s+u]? := by
  have cp := h.pos
  have sp := h.oldPos
  have e := h.letter (u+1) (by omega)
  rwa [show c-1+(u+1)=c+u by omega,show s-1+(u+1)=s+u by omega] at e

/-- Either endpoint may coincide with the boundary of the kept interval.
The outside letters ensure maximality even at equality. -/
theorem bar (h : ClearCopy O Z S j c w s) (hit : Bar F Z.w d ⟨a,B⟩)
    (lo : c ≤ a) (hi : a+B ≤ c+w) :
    Bar F O.w d ⟨s+(a-c),B⟩ := by
  obtain ⟨big,x,cx,per,run⟩ := hit
  change Run Z.w x a (a+B) at run
  obtain ⟨y,cy,py,align⟩ := F.translate cx (c-1) (s-1)
  have cp := h.pos
  have sp := h.oldPos
  have sb := h.oldBound
  have cl : Closed F O.w (s+(a-c)) (s+(a-c)+B) := by
    intro v l r cv read left right
    obtain ⟨u,cu,_,f⟩ := F.translate cv (s-1) (c-1)
    let b := if l < s+(a-c) then a-1 else a
    let t := if s+(a-c)+B < r then a+B+1 else a+B
    have hb : c-1 ≤ b ∧ b ≤ a ∧ l ≤ s-1+(b-(c-1)) := by unfold b;split <;> omega
    have ht : a+B ≤ t ∧ t ≤ c+w+1 ∧ s-1+(t-(c-1)) ≤ r := by unfold t;split <;> omega
    have z : Reads Z.w u b t := by
      have := h.bound
      refine ⟨by omega,by omega,?_⟩
      intro i lo' hi'
      let k := i-(c-1)
      have e := h.letter k (by unfold k;omega)
      have ik : c-1+k = i := by unfold k;omega
      rw [←ik, e,read.at_pos _ (by unfold k;omega) (by unfold k;omega),f]
    have eq := big.2 cu z hb.2.1 ht.1
    change b = a ∧ a+B=t at eq
    unfold b t at eq
    split_ifs at eq <;> omega
  refine ⟨⟨big.1,cl⟩,y,cy,py.trans per,?_⟩
  change Run O.w y (s+(a-c)) (s+(a-c)+B)
  refine ⟨⟨by omega,by omega,?_⟩,?_,?_⟩
  · intro i li ri
    let u := i-(s-1)
    have iu : s-1+u = i := by unfold u;omega
    have e := h.letter u (by omega)
    rw [iu] at e
    rw [← e,run.at_pos _ (by omega) (by omega),← iu,align]
  · intro i li
    have e := h.letter (a-c) (by omega)
    have f := align (a-c)
    rw [show s-1+(a-c)=i by omega] at e f
    rw [← e,f]
    exact run.left _ (by omega)
  · have e := h.letter (a-c+B+1) (by omega)
    have f := align (a-c+B+1)
    rw [show s-1+(a-c+B+1)=s+(a-c)+B by omega,
      show c-1+(a-c+B+1)=a+B by omega] at e f
    rw [← e,f]
    exact run.right

end ClearCopy
end Burnside253.Paths.Track
end

-- Burnside253/ClearKeepGates
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A guard is a ten-period portion of the output. It has no maximality
requirement. One letter at its far end survives cancellation of a turn. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
variable {m n k d a t c : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B P Q b : Wd m} {F : Roots (Fin m × Bool)} {I J : Span}

def ClearGate (F : Roots (Fin m × Bool)) (W : Wd m) (a t : ℕ) : Prop :=
  ∃ x, F.family.current x ∧ t = a+10*x.p ∧ Reads W x a t

namespace ClearGate
theorem bounds (h : ClearGate F B a t) : a < t ∧ t ≤ B.length := by
  obtain ⟨x,_,_,h⟩ := h
  have := x.pos
  exact ⟨by omega,h.bound⟩

theorem part (h : Bar F B d I) (left : I.start ≤ a) (right : a+10*d ≤ I.stop) :
    ClearGate F B a (a+10*d) := by
  obtain ⟨_,x,cx,rfl,run⟩ := h
  exact ⟨x,cx,rfl,run.restrict left (by omega) right⟩

theorem copy (h : ClearGate F B a t) (keep : SamePrefix B A c)
    (le : t ≤ c) (bound : c ≤ A.length) : ClearGate F A a t := by
  obtain ⟨x,cx,e,rd⟩ := h
  exact ⟨x,cx,e,rd.copy keep le bound⟩

theorem ten_block (hb : Selection.Root T k b) (eq : B = P++ten b++Q) :
    ClearGate (nextRoots T hn) B P.length (P++ten b).length := by
  obtain ⟨u,h⟩ := (frac_iff hb.prim P (ten b) Q).mp ⟨10,List.infix_refl _⟩
  rw [←eq] at h
  rw [List.length_append]
  exact ⟨_,⟨b,hb,u,rfl⟩,by rw [ten,length_flatten_replicate];rfl,h⟩

theorem mirror (h : ClearGate (nextRoots T hn) B a t) :
    ClearGate (nextRoots T hn) (invRev B) (B.length-t) (B.length-a) := by
  obtain ⟨x,⟨b,hb,r,rfl⟩,len,rd⟩ := h
  change t = a+10*b.length at len
  have bound := rd.bound
  let L := B.take a
  let M := (B.drop a).take (t-a)
  let R := (B.drop a).drop (t-a)
  have eq : B = L++M++R := by
    unfold L M R
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have ll : L.length = a := by unfold L;rw [List.length_take];omega
  have lm : M.length = t-a := by unfold M;rw [List.length_take,List.length_drop];omega
  have lr : R.length = B.length-t := by unfold R;rw [List.length_drop,List.length_drop];omega
  have fr : FracPower b M := by
    apply (frac_iff hb.prim L M R).mpr
    rw [←eq,ll,lm,Nat.add_sub_of_le (by omega : a ≤ t)]
    exact ⟨r,rd⟩
  have ib := hb.inverse le_rfl
  obtain ⟨u,read⟩ := (frac_iff ib.prim (invRev R) (invRev M) (invRev L)).mp
    (fracPower_invRev fr)
  have rev : invRev B = invRev R++invRev M++invRev L := by
    rw [eq,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  rw [←rev,FreeGroup.invRev_length,FreeGroup.invRev_length,lr,lm,
    show B.length-t+(t-a)=B.length-a by omega] at read
  refine ⟨_,⟨_,ib,u,rfl⟩,?_,read⟩
  change B.length-a = B.length-t+10*(invRev b).length
  rw [FreeGroup.invRev_length];omega
end ClearGate

theorem Square.Side.clear_gate (ed : Square.Side T D d A B I J)
    (sel : D.Rel = Selection.nextRel T k) (gate : ClearGate (nextRoots T hn) B a t)
    (le : t ≤ J.start) :
    SamePrefix B A (a+1) ∧ a < I.start := by
  obtain ⟨L,W,R,b,S,X,G,Y,w,f,_,rfl,rfl,st,st',_⟩ := ed
  obtain ⟨_,_,l,_,_,_,ch,_,lo,_⟩ := w.left_change_plus sel f
  obtain ⟨x,cx,sz,rd⟩ := gate
  have cut : a < l := by
    by_contra! bad
    rw [st'] at le
    have impossible := ch.newSide.bound cx rd bad (le.trans lo)
    omega
  exact ⟨fun i hi => (ch.same i (by omega)).symm,by rw [st];exact cut.trans_le ch.oldCut⟩
end Burnside253.Paths
end

-- Burnside253/ClearKeepLeft
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Undo the remaining left turns. Their last source fixes the suffix
coordinate. Every site to the right of the kept interval returns to its
original position and width in that coordinate. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N i j a b c d s w t u B : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {hn : 1 ≤ n}
    {O Z : Config m} {S : Finset ℕ} {p : ℕ → ℕ}

namespace Reach

theorem clear_old (h : Reach T D hn N p O S Z) :
    Ordered (nextRoots T hn) N p O := by
  induction h with
  | base init => exact init.toOrdered
  | turn _ _ _ _ _ ih => exact ih

theorem clear_left (h : Reach T D hn N p O S Z) (rules : Rules T D hn N p)
    (pos : 0 < c) (bound : c ≤ Z.w.length)
    (left : ∀ i ∈ S, ∃ a, ClearGate (nextRoots T hn) Z.w a c ∧ (Z.s i).stop ≤ a) :
    ∃ s, 0 < s ∧ s ≤ O.w.length ∧ O.w.length-s = Z.w.length-c ∧
      (∀ i ∈ S, (O.s i).stop < s) ∧
      SamePrefix (invRev Z.w) (invRev O.w) (Z.w.length-c+1) ∧
      (S = ∅ → O = Z ∧ s = c) := by
  by_cases ne : S.Nonempty
  · let i := S.max' ne
    have hi : i ∈ S := S.max'_mem ne
    have oi := h.on _ hi
    obtain ⟨a,gate,early⟩ := left _ hi
    obtain ⟨Y,past,ed⟩ := h.pop rules hi
    obtain ⟨same,cut⟩ := (ed.side.mirror rules.selected).clear_gate rules.selected gate.mirror
      (show Z.w.length-a ≤ Z.w.length-(Z.s i).stop by omega)
    change Z.w.length-c < Y.w.length-(Y.s i).stop at cut
    obtain ⟨fix,copy⟩ := past.suffix11 oi (fun z hz => lt_of_le_of_ne
      (S.le_max' z (Finset.mem_of_mem_erase hz)) (Finset.mem_erase.mp hz).1)
    let s := O.w.length-(Z.w.length-c)
    have si : (O.s i).stop < s := by unfold s;omega
    have bd : s ≤ O.w.length := Nat.sub_le _ _
    have old := h.clear_old
    refine ⟨s,by omega,bd,by unfold s;omega,?_,?_,?_⟩
    · intro j hj
      rcases (show j ≤ i from S.le_max' j hj).eq_or_lt with rfl|lt
      · exact si
      exact ((old.bar j (h.on j hj)).order (old.bar i oi)
        (old.lt j i (h.on j hj) oi lt)).trans si
    · intro u hu
      have l : u < Y.w.length-(Y.s i).stop+10*p i := by omega
      have r : u < O.w.length-(O.s i).stop+10*p i := by omega
      rw [same _ hu,← List.getElem?_take_of_lt l,←copy,List.getElem?_take_of_lt r]
    · intro nil
      exact False.elim (ne.ne_empty nil)
  · have nil := Finset.not_nonempty_iff_eq_empty.mp ne
    subst S
    have eq : O = Z := by
      generalize e : (∅ : Finset ℕ) = s at h
      cases h with
      | base _ => rfl
      | @turn t _ _ i _ _ _ _ _ =>
        have : i ∈ (∅ : Finset ℕ) := e.symm ▸ Finset.mem_insert_self i t
        simp at this
    subst Z
    exact ⟨c,pos,bound,rfl,by simp,fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem clear_site (h : Reach T D hn N p O S Z) (rules : Rules T D hn N p)
    (old : Ordered (nextRoots T hn) N p O) (hi : On N i) (later : ∀ r ∈ S, r < i)
    (same : SamePrefix (invRev Z.w) (invRev O.w) (Z.w.length-c+1))
    (bd : Z.w.length-c < O.w.length) (after : c ≤ (Z.s i).start) :
    ((O.s i).reflect O.w.length) = ((Z.s i).reflect Z.w.length) := by
  have bar := h.valid.bar _ hi
  have copy : Bar (nextRoots T hn) (invRev O.w) (p i) ((Z.s i).reflect Z.w.length) := by
    exact transport_bar (bar.mirror rules.selected) same (by rw [Span.end_refl bar.bound];omega)
      (by rw [FreeGroup.invRev_length];omega)
  exact (((old.bar _ hi).mirror rules.selected).inject copy (h.suffix11 hi later).1).1

private theorem revtake (W : Wd m) (u : ℕ) :
    (invRev W).take (W.length-u) = invRev (W.drop u) := by
  have eq := congrArg invRev (List.take_append_drop u W)
  rw [FreeGroup.invRev_append] at eq
  have len : (invRev (W.drop u)).length = W.length-u := by
    rw [FreeGroup.invRev_length,List.length_drop]
  rw [← eq,← len,List.take_left]

theorem clear_drop (A B : Wd m) (hc : 0 < c) (hs : 0 < s)
    (bc : c ≤ A.length) (bs : s ≤ B.length) (eq : B.length-s = A.length-c)
    (copy : SamePrefix (invRev A) (invRev B) (A.length-c+1)) :
    A.drop (c-1) = B.drop (s-1) := by
  have e : (invRev A).take (A.length-(c-1)) = (invRev B).take (B.length-(s-1)) := by
    rw [show B.length-(s-1)=A.length-(c-1) by omega]
    apply List.ext_getElem?
    intro i
    by_cases small : i < A.length-(c-1)
    · rw [List.getElem?_take_of_lt small,List.getElem?_take_of_lt small,copy i (by omega)]
    · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
        List.getElem?_eq_none (by rw [List.length_take];omega)]
  rw [revtake,revtake] at e
  simpa only [FreeGroup.invRev_invRev] using congrArg invRev e

end Reach
end Burnside253.Paths.Track
end

-- Burnside253/ClearKeepRight
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Cancel the turns to the right of the interval, furthest first.
An intervening active image retains the entire remaining guard. For the
last cancellation its first letter is sufficient. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N i j a b c d s w t u B : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {hn : 1 ≤ n}
    {O Z : Config m} {S : Finset ℕ} {p : ℕ → ℕ}

namespace Reach

theorem clear_right {S : Finset ℕ} {Z : Config m} (h : Reach T D hn N p O S Z) (rules : Rules T D hn N p)
    (bound : b < Z.w.length)
    (left : ∀ i ∈ S, i ≤ j → (Z.s i).stop ≤ b)
    (right : ∀ i ∈ S, j < i →
      ∃ t, ClearGate (nextRoots T hn) Z.w b t ∧ t ≤ (Z.s i).start) :
    ∃ Y, Reach T D hn N p O (S.filter (· ≤ j)) Y ∧
      b < Y.w.length ∧ SamePrefix Z.w Y.w (b+1) ∧
      (∀ i ∈ S, i ≤ j → Y.s i = Z.s i) ∧
      (∀ i ∈ S, j < i → b < (Y.s i).start) ∧
      ((∀ i ∈ S, i ≤ j) → Y = Z) := by
  by_cases any : ∃ i ∈ S, j < i
  · obtain ⟨i,hi,ji⟩ := any
    have ne : S.Nonempty := ⟨i,hi⟩
    let r := S.max' ne
    have hr : r ∈ S := S.max'_mem ne
    have jr : j < r := ji.trans_le (S.le_max' _ hi)
    obtain ⟨C,past,ed⟩ := h.pop rules hr
    have lt (a : ℕ) (ha : a ∈ S.erase r) : a < r :=
      lt_of_le_of_ne (S.le_max' _ (Finset.mem_of_mem_erase ha)) (Finset.mem_erase.mp ha).1
    obtain ⟨t,gate,endp⟩ := right r hr jr
    obtain ⟨same,early⟩ := ed.side.clear_gate rules.selected gate endp
    have bnd : b < C.w.length := by
      have k := (past.valid.bar r (h.on _ hr)).bound
      unfold Span.stop at k
      omega
    have keep (a : ℕ) (ha : a ∈ S) (aj : a ≤ j) : C.s a = Z.s a := by
      have on := h.on _ ha
      have bar := h.valid.bar a on
      have copy : Bar (nextRoots T hn) C.w (p a) (Z.s a) := by
        exact transport_bar bar same (Nat.lt_succ_of_le (left _ ha aj)) bnd
      exact ((past.valid.bar a on).inject copy (ed.left a on (by omega)).same).1
    have lft : ∀ a ∈ S.erase r, a ≤ j → (C.s a).stop ≤ b := by
      intro a ha aj
      have mem := Finset.mem_of_mem_erase ha
      rw [keep a mem aj]
      exact left _ mem aj
    have rgt : ∀ a ∈ S.erase r, j < a →
        ∃ t, ClearGate (nextRoots T hn) C.w b t ∧ t ≤ (C.s a).start := by
      intro a ha ja
      have on := past.on _ ha
      obtain ⟨v,g,le⟩ := right a (Finset.mem_of_mem_erase ha) ja
      have f := ed.left a on (lt _ ha)
      have e := f.take11 (past.valid.leftRoom on (Finset.notMem_erase _ _) (lt _ ha))
      rw [← f.same] at le e
      refine ⟨v,g.copy (c := v) ?_ le_rfl ?_,le⟩
      · intro l hl
        have small : l < (C.s a).start + 10*p a := by omega
        rw [← List.getElem?_take_of_lt small,← e,List.getElem?_take_of_lt small]
      · have k := (past.valid.bar a on).bound
        unfold Span.stop at k
        omega
    obtain ⟨Y,hy,bd,pre,kl,kr,last⟩ := clear_right past rules bnd lft rgt
    have eq : (S.erase r).filter (· ≤ j) = S.filter (· ≤ j) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_erase]
      grind
    rw [eq] at hy
    refine ⟨Y,hy,bd,fun l hl => (same _ hl).trans (pre _ hl),?_,?_,?_⟩
    · intro a ha aj
      exact (kl a (Finset.mem_erase.mpr ⟨by omega,ha⟩) aj).trans (keep a ha aj)
    · intro a ha ja
      by_cases ar : a = r
      · subst a
        by_cases more : ∃ a ∈ S.erase r, j < a
        · obtain ⟨a,ha,ja⟩ := more
          exact (kr _ ha ja).trans (hy.valid.lt _ _ (past.on _ ha) (h.on _ hr) (lt _ ha))
        · rw [last (fun a ha => Nat.le_of_not_gt (fun ja => more ⟨a,ha,ja⟩))]
          exact early
      exact kr _ (Finset.mem_erase.mpr ⟨ar,ha⟩) ja
    · exact fun eq => False.elim (jr.not_ge (eq r hr))
  · have eq : S.filter (· ≤ j) = S :=
      Finset.filter_true_of_mem (fun i hi => Nat.le_of_not_gt (fun lt => any ⟨i,hi,lt⟩))
    rw [eq]
    exact ⟨Z,h,bound,fun _ _ => rfl,fun _ _ _ => rfl,
      fun a ha ja => False.elim (any ⟨a,ha,ja⟩),fun _ => rfl⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hr

end Reach
end Burnside253.Paths.Track
end

-- Burnside253/ClearKeep
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Between two guard readings of the output, the letters and both
blockers are identical in the original word. The interval is located
strictly between the corresponding sources. When one of the two sets
of sources is empty, we retain the entire corresponding end of the word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N i j a b c d s w t u B : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {hn : 1 ≤ n}
    {O Z : Config m} {S : Finset ℕ} {p : ℕ → ℕ}

/-- The guards can be different periods. On a side without active sites
no guard is required. -/
theorem Reach.clear_copy (h : Reach T D hn N p O S Z) (rules : Rules T D hn N p)
    (pos : 0 < c) (bound : c+w < Z.w.length)
    (left : ∀ i ∈ S, i ≤ j →
      ∃ a, ClearGate (nextRoots T hn) Z.w a c ∧ (Z.s i).stop ≤ a)
    (right : ∀ i ∈ S, j < i →
      ∃ t, ClearGate (nextRoots T hn) Z.w (c+w) t ∧ t ≤ (Z.s i).start) :
    ∃ s, ClearCopy O Z S j c w s := by
  have early : ∀ i ∈ S, i ≤ j → (Z.s i).stop ≤ c+w := by
    intro i hi ij
    obtain ⟨_,gate,le⟩ := left _ hi ij
    have := gate.bounds.1
    omega
  obtain ⟨Y,hy,yb,pre,kl,kr,last⟩ := h.clear_right rules bound early right
  have keep : ∀ i ∈ S.filter (· ≤ j),
      ∃ a, ClearGate (nextRoots T hn) Y.w a c ∧ (Y.s i).stop ≤ a := by
    intro i hi
    obtain ⟨mem,le⟩ := Finset.mem_filter.mp hi
    obtain ⟨a,gate,lt⟩ := left i mem le
    exact ⟨a,gate.copy pre (by omega) yb,by rwa [kl i mem le]⟩
  obtain ⟨s,sp,sb,align,before,post,nil⟩ := hy.clear_left rules pos (by omega) keep
  have suffix := Reach.clear_drop Y.w O.w pos sp (by omega) sb align post
  have first (front : ∀ i ∈ S, j < i) : O = Y ∧ s = c := by
    apply nil
    ext i
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    exact fun hi => (front i hi.1).not_ge hi.2
  refine ⟨s,pos,sp,bound,by omega,?_,?_,?_,fun e => (first e).2,?_,?_,?_⟩
  · intro u hu
    have e := congrArg (fun W => W[u]?) suffix
    simp only [List.getElem?_drop] at e
    exact (pre _ (by omega)).trans e
  · intro i hi ij
    exact before i (Finset.mem_filter.mpr ⟨hi,ij⟩)
  · intro i hi ji
    have late := kr i hi ji
    have eq := hy.clear_site rules h.clear_old (h.on _ hi)
      (fun _ mem => (Finset.mem_filter.mp mem).2.trans_lt ji) post (by omega) (by omega)
    have e := congrArg Span.stop eq
    have by' := (hy.valid.bar _ (h.on _ hi)).bound
    have bo := (h.clear_old.bar _ (h.on _ hi)).bound
    rw [Span.end_refl bo,Span.end_refl by'] at e
    unfold Span.stop at bo by'
    omega
  · intro back
    rwa [←last back]
  · intro front
    rw [(first front).1,(first front).2]
    apply List.ext_getElem?
    intro i
    by_cases small : i < c+w+1
    · rw [List.getElem?_take_of_lt small,List.getElem?_take_of_lt small,pre i small]
    · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
        List.getElem?_eq_none (by rw [List.length_take];omega)]
  · intro back
    rwa [←last back]

namespace Cube
variable (g : Cube T D hn N p O) {x : State}

/-- The first and last free bars need not be translates of one another.
Only their ends facing the active sites are used. -/
theorem clear_bars {I J : Span} {e : ℕ}
    (fst : Bar (nextRoots T hn) (g.v x).w d I)
    (lst : Bar (nextRoots T hn) (g.v x).w e J)
    (big : 31*d ≤ I.width) (big' : 31*e ≤ J.width)
    (space : I.start+21*d ≤ J.stop-21*e)
    (left : ∀ i ∈ active N x, i ≤ j → ((g.v x).s i).start < I.start)
    (right : ∀ i ∈ active N x, j < i → J.start < ((g.v x).s i).start) :
    ∃ s, ClearCopy O (g.v x) (active N x) j (I.start+21*d)
      (J.stop-21*e-(I.start+21*d)) s := by
  have pd := fst.pos
  have pe := lst.pos
  have lim := lst.bound
  have eq : I.start+21*d+(J.stop-21*e-(I.start+21*d)) = J.stop-21*e :=
    Nat.add_sub_of_le space
  apply (g.reach x).clear_copy g.rules (by omega) (by omega)
  · intro i hi ij
    have lt := left _ hi ij
    have bar := (g.valid x).bar i (mem_active.mp hi).1
    have en := bar.order fst lt
    refine ⟨I.start+11*d,?_,?_⟩
    · rw [show I.start+21*d=I.start+11*d+10*d by omega]
      exact ClearGate.part fst (by omega) (by unfold Span.stop; omega)
    obtain ⟨_,l,cl,_,run⟩ := bar
    obtain ⟨_,r,cr,per,rd⟩ := fst
    have := (run.ordered_overlap rd cl cr lt en).2.1
    omega
  · intro i hi ji
    have lt := right _ hi ji
    have bar := (g.valid x).bar i (mem_active.mp hi).1
    have en := lst.order bar lt
    rw [eq]
    refine ⟨J.stop-21*e+10*e,ClearGate.part lst (by unfold Span.stop;omega) (by omega),?_⟩
    obtain ⟨_,l,cl,per,run⟩ := lst
    obtain ⟨_,r,cr,_,rd⟩ := bar
    have := (run.ordered_overlap rd cl cr lt en).1
    omega

/-- Two translates in the same active gap retain the full central
slice as well as its two adjacent letters. -/
theorem clear_keep (fst : Bar (nextRoots T hn) (g.v x).w d ⟨a,B⟩)
    (lst : Bar (nextRoots T hn) (g.v x).w d ⟨b,B⟩)
    (big : 31*d ≤ B) (space : a+21*d ≤ b+B-21*d)
    (left : ∀ i ∈ active N x, i ≤ j → ((g.v x).s i).start < a)
    (right : ∀ i ∈ active N x, j < i → b < ((g.v x).s i).start) :
    ∃ s, ClearCopy O (g.v x) (active N x) j (a+21*d) (b+B-21*d-(a+21*d)) s :=
  g.clear_bars fst lst big big space left right

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/ClearTrim
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! At width 31 periods, choose the guard immediately after the last
active overlap if its length exceeds ten periods. The joint two-end
bound rules out any spill across the far end of this run. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
open FreeGroup (invRev)
variable {m n k a b B c d j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {Z : Wd m} {F : Roots (Fin m × Bool)}

theorem reverse_read {x : Line (Fin m × Bool)}
    (cx : (nextRoots T one).family.current x) (rd : Reads Z x a b) :
    ∃ y, (nextRoots T one).family.current y ∧ y.p=x.p ∧
      Reads (invRev Z) y (Z.length-b) (Z.length-a) := by
  obtain ⟨v,root,u,rfl⟩ := cx
  let L := Z.take a
  let M := (Z.drop a).take (b-a)
  let R := (Z.drop a).drop (b-a)
  have eq : Z = L++M++R := by
    unfold L M R
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have le := rd.order
  have ge := rd.bound
  have ll : L.length = a := by unfold L;rw [List.length_take];omega
  have lm : M.length = b-a := by unfold M;rw [List.length_take,List.length_drop];omega
  have lr : R.length = Z.length-b := by unfold R;rw [List.length_drop,List.length_drop];omega
  have fr : FracPower v M := by
    apply (frac_iff root.prim L M R).mpr
    rw [←eq,ll,lm,Nat.add_sub_of_le le]
    exact ⟨u,rd⟩
  have rev := root.inverse le_rfl
  obtain ⟨t,read⟩ := (frac_iff rev.prim (invRev R) (invRev M) (invRev L)).mp
    (fracPower_invRev fr)
  have word : invRev Z = invRev R++invRev M++invRev L := by
    rw [eq,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  rw [←word,FreeGroup.invRev_length,FreeGroup.invRev_length,lr,lm,
    show Z.length-b+(b-a)=Z.length-a by omega] at read
  exact ⟨_,⟨_,rev,t,rfl⟩,FreeGroup.invRev_length,read⟩

def NoSpill (F : Roots (Fin m × Bool)) (Z : Wd m) (a B c : ℕ) : Prop :=
  ∀ x, F.family.current x → Reads Z x (a+c) (a+B+1) → False

theorem noSpill_eighteen (fst : Bar F Z d ⟨a,B⟩) (wide : 22*d < B) :
    NoSpill F Z a B (11*d) := by
  obtain ⟨_,x,cx,px,rx⟩ := fst
  change Run Z x a (a+B) at rx
  intro z cz rz
  have ne : x ≠ z := fun e => by
    subst z
    exact rx.right (rz.at_pos _ (by omega) (by omega))
  have ov := rx.toReads.common rz (l:=a+11*d) (r:=a+B)
    (by omega) le_rfl le_rfl (by omega)
  have := (overlap cx cz ne ov).1
  omega

theorem noSpill_short (fst : Marked F Z d ⟨a,B⟩ 30)
    (small : c ≤ 20*d) : NoSpill F Z a B c := by
  obtain ⟨x,cx,rfl,rx,t,l,r,cl⟩ := fst
  change Run Z x a (a+B) at rx
  change a ≤ t at l
  change t+30*x.p ≤ a+B at r
  intro z cz rz
  have ne : x ≠ z := fun e => by
    subst z
    exact rx.right (rz.at_pos _ (by omega) (by omega))
  have ov := rx.toReads.common rz (l:=a+c) (r:=a+B)
    (by omega) le_rfl le_rfl (by omega)
  exact ov.no_clean_left cx cz ne (r:=t+20*x.p) (by omega) (by omega)
    ((x.clean_mul t 20).mpr cl)

theorem trim_left (fst : Bar F Z d ⟨a,B⟩) (mark : Marked F Z d ⟨a,B⟩ 30)
    (S : Finset ℕ) (R : ℕ → Span)
    (previous : ∀ i ∈ S, ∃ p, Bar F Z p (R i) ∧ (R i).start < a) :
    ∃ c, 20*d ≤ c ∧ c ≤ 21*d ∧ NoSpill F Z a B c ∧
      ∀ i ∈ S, (R i).stop+10*d ≤ a+c := by
  obtain ⟨x,cx,rfl,rx,t,l,r,cl⟩ := mark
  change Run Z x a (a+B) at rx
  change a ≤ t at l
  change t+30*x.p ≤ a+B at r
  let c := min (t+20*x.p-a) (21*x.p)
  have le : 20*x.p ≤ c := by unfold c;omega
  have hi : c ≤ 21*x.p := by unfold c;omega
  have bd : a+c ≤ t+20*x.p := by unfold c;omega
  refine ⟨c,le,hi,?_,?_⟩
  · intro z cz rz
    have ne : x ≠ z := fun e => by
      subst z
      exact rx.right (rz.at_pos _ (by omega) (by omega))
    have ov := rx.toReads.common rz (l:=a+c) (r:=a+B)
      (by omega) le_rfl le_rfl (by omega)
    exact ov.no_clean_left cx cz ne (r:=t+20*x.p) (by omega) (by omega)
      ((x.clean_mul t 20).mpr cl)
  intro i hi
  obtain ⟨_,bar,low⟩ := previous i hi
  have stop : (R i).stop < a+B := bar.order fst low
  obtain ⟨_,y,cy,_,ry⟩ := bar
  have small := (ry.ordered_overlap rx cy cx low stop).2.1
  by_cases sep : (R i).stop ≤ a
  · omega
  have ne : x ≠ y := fun e => by
    subst y
    have := rx.contains ry.toReads (by omega) (by omega)
    omega
  have ov := rx.toReads.common ry.toReads (l:=a) (r:=(R i).stop)
    le_rfl low.le stop.le le_rfl
  have := ov.clean_left cx cy ne l cl
  unfold c
  omega

end Burnside253.Paths.Track
end

-- Burnside253/SideFace
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A left cut of the literal copy. The two adjacent triangle sides
are recorded by their coordinates in the source and target words. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows

variable {m n k : ℕ}

structure LeftFace (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (O Y : Config m) (z f c π d : ℕ) : Prop where
  old : (O.s z).stop ≤ π
  absorbed : Geometry.Side (nextRoots T one).family O.w (O.s z).stop π
  start : (Y.s z).start ≤ f
  stop : f ≤ (Y.s z).stop
  cut : f ≤ c
  output : Geometry.Side (nextRoots T one).family Y.w f c
  order : c ≤ d
  bound : d ≤ Y.w.length
  oldBound : π+(d-c) ≤ O.w.length
  copy : ∀ j, j < d-c → O.w[π+j]? = Y.w[c+j]?

end Burnside253.Paths.Track
end

-- Burnside253/SideFaceCut
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Locate both actual right sides of the type-two triangle in one
turn. Its maximal extension beyond the residual is itself ten-free. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Span)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {a L P V Q R U S X Y : Wd m}

/-- IH9 in the old word bounds the extension by one of the two
triangle sides that supply its letters. -/
theorem Ready.right_free (h : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    {L' d₁ d₂ d₃ e₁ e₂ e₃ R' : Wd m}
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 L R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R')
    (hq : e₃++R' = Q++Y) (len : 11*a.length ≤ V.length)
    (fr : FracPower (invRev a) (P++V++Q)) :
    Sec72.Free (nextRoots T h.pos).set 10 Q := by
  have ax := selected_axioms h.pos sel
  have ha := (at_root sel h.pos).mpr h.root
  have hc : ((setData T D).toTower.ctxS (k+1) 10).IsCompl a U (invRev S) :=
    ⟨S,h.eq,(TowerGlue.winv_linv _).symm⟩
  have base : d₂++V++(e₁++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  obtain ⟨N,_,suff,_⟩ := align h.pos (h.root.inverse le_rfl)
    (h.root.inverse le_rfl) base (by rw [FreeGroup.invRev_length];omega) fr
  have l : 10*a.length ≤ U.length := by have := h.large;omega
  have u : U.length < n*a.length := by have := h.room;have := h.root.prim.length_pos;omega
  rw [← TowerGlue.winv_linv a,← TowerGlue.winv_linv U] at suff
  have pref : Q <+: e₃++R' := ⟨Y,hq.symm⟩
  have bound := ax.lemma_4_35_right a ha L U R _ h.ctxCan h.maximal hc l u
    _ _ _ _ _ _ _ _ _ cut Q N pref suff
  rw [nextRoots_ctx T D h.pos sel]
  rcases le_max_iff.mp bound with small|small
  · have sub : Q <+: e₁ := List.prefix_of_prefix_length_le suff
      ((List.prefix_append _ _).trans (List.prefix_append _ _)) small
    exact fun b hb bad => ax.side_runs e₁ ⟨_,_,_,cut.triE,.inl rfl⟩ b hb
      (bad.trans sub.isInfix)
  · have sub : Q <+: e₃ := List.prefix_of_prefix_length_le pref (List.prefix_append _ _) small
    exact fun b hb bad => ax.side_runs e₃ ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩ b hb
      (bad.trans sub.isInfix)

namespace Square

/-- Coordinates in the single turn. The two sides are the actual second
and third sides of a rank triangle. -/
structure FaceCut (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (one : 1 ≤ n) (A B : Wd m) (I J : Span) (p f c π : ℕ) : Prop where
  old : I.stop ≤ π
  cut : f ≤ c
  stop : f ≤ J.stop
  inner : J.start + 11*p ≤ f
  short : J.stop < f + 10*p
  absorbed : Geometry.Side (nextRoots T one).family A I.stop π
  output : Geometry.Side (nextRoots T one).family B f c
  extended : Geometry.Side (nextRoots T one).family B f J.stop
  suffix : B.drop c = A.drop π
  pos : π ≤ A.length
  bound : c ≤ B.length
  sides : ∃ e₁ e₂ e₃,
    ((setData T D).toTower.ctxS (k+1) 10).Tri e₁ e₂ e₃ ∧
    A.drop I.stop = e₂++A.drop π ∧ B.drop f = e₃++A.drop π ∧
    π = I.stop + e₂.length ∧ c = f + e₃.length

variable {A B : Wd m} {I J : Span} {p : ℕ}

theorem Side.face_cut (ed : Square.Side T D p A B I J)
    (sel : D.Rel = Selection.nextRel T k) :
    ∃ f c π, FaceCut T D one A B I J p f c π := by
  obtain ⟨L,U,R,a,S,X,G,Y,h,cor,rfl,rfl,rfl,old,out,size,width⟩ := ed
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := cor
  obtain ⟨_,_,_,limit,live,fr⟩ := h.margins sel cut hp hq hm
  let A₀ := L++U
  let B₀ := X++P++V
  have eqA : L++U++R = A₀++e₂++R' := by rw [cut.hR,List.append_assoc A₀]
  have eqB : X++(P++V++Q)++Y = B₀++e₃++R' := by
    rw [List.append_assoc B₀,hq]
    simp only [B₀,List.append_assoc]
  have eqQ : X++(P++V++Q)++Y = B₀++Q++Y := by simp only [B₀,List.append_assoc]
  have first : I.stop = A₀.length := by rw [Span.stop,old,size];simp [A₀]
  have last : J.stop = B₀.length+Q.length := by
    rw [Span.stop,out,width];simp [B₀,Nat.add_assoc]
  have cA : (L++U++R).drop (A₀.length+e₂.length) = R' := by
    rw [eqA,← List.length_append,List.drop_left]
  have cB : (X++(P++V++Q)++Y).drop (B₀.length+e₃.length) = R' := by
    rw [eqB,← List.length_append,List.drop_left]
  have fe₂ : Sec72.Free (nextRoots T one).set 10 e₂ := by
    rw [nextRoots_ctx T D one sel]
    exact (selected_axioms one sel).side_runs e₂ ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
  have fe₃ : Sec72.Free (nextRoots T one).set 10 e₃ := by
    rw [nextRoots_ctx T D one sel]
    exact (selected_axioms one sel).side_runs e₃ ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  refine ⟨B₀.length,B₀.length+e₃.length,A₀.length+e₂.length,
    ?_,by omega,?_,?_,?_,?_,?_,?_,cB.trans cA.symm,?_,?_,?_⟩
  · rw [first];omega
  · rw [last];omega
  · simp only [out,B₀,List.length_append];omega
  · rw [last];omega
  · rw [eqA,first];exact side_of_free _ fe₂ _ _
  · rw [eqB];exact side_of_free _ fe₃ _ _
  · rw [eqQ,last];exact side_of_free _ (h.right_free sel cut hq live fr) _ _
  · rw [eqA]; simp only [List.length_append]; omega
  · rw [eqB]; simp only [List.length_append]; omega
  · refine ⟨e₁,e₂,e₃,cut.triE,?_,?_,by rw [first],rfl⟩
    · rw [cA,eqA,first,List.append_assoc A₀,List.drop_left]
    · rw [cA,eqB,List.append_assoc B₀,List.drop_left]

end Square
end Burnside253.Paths
end

-- Burnside253/SideFaceReach
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Keep the final site on the left, while cancelling all earlier ones.
The last eleven periods suffice to recover the right triangle side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N z b e : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {O Z Y : Config m} {p : ℕ → ℕ} {x : State}

/-- Move the last active site to the first step, without changing
the suffix coordinate of the stop or the last eleven periods. -/
theorem Reach.single_suffix {S : Finset ℕ} {C : Config m}
    (h : Reach T D one N p O S C) (rules : Rules T D one N p)
    (last : ∀ i ∈ S, i ≤ z) (hz : z ∈ S)
    (alone : Reach T D one N p O {z} Z) :
    Z.w.length - (Z.s z).stop = C.w.length - (C.s z).stop ∧
      (invRev Z.w).take (Z.w.length - (Z.s z).stop + 10*p z) =
      (invRev C.w).take (C.w.length - (C.s z).stop + 10*p z) := by
  by_cases any : ∃ i ∈ S, i < z
  · obtain ⟨i,hi,lt⟩ := any
    obtain ⟨A,ha,ed⟩ := h.pop rules hi
    obtain ⟨same,keep⟩ := single_suffix ha rules
      (fun j hj => last j (Finset.mem_of_mem_erase hj))
      (Finset.mem_erase.mpr ⟨lt.ne',hz⟩) alone
    have edge := ed.right z (h.on _ hz) lt
    have copy := Front.take11 edge (ha.valid.rightRoom (h.on _ hz) (Finset.notMem_erase _ _) lt)
    exact ⟨same.trans (Front.same edge),keep.trans copy⟩
  · have eq : S = {z} := by
      ext i
      rw [Finset.mem_singleton]
      exact ⟨fun hi => (last i hi).eq_or_lt.resolve_right (fun lt => any ⟨i,hi,lt⟩),
        by rintro rfl;exact hz⟩
    rw [eq] at h
    rw [h.unique rules alone]
    exact ⟨rfl,rfl⟩
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

namespace Cube
variable (g : Cube T D one N p O)

theorem single_side (hz : On N z) :
    let Z := g.v (patch z false true false)
    Reach T D one N p O {z} Z ∧ Step T D one N p z O Z := by
  have eq : patch z false true false = Function.update zero z true := by
    funext i
    by_cases hi : i = z
    · simp [hi,patch]
    · simp [hi,patch,zero]
  dsimp only
  rw [eq]
  have reach := g.reach (Function.update zero z true)
  have ed := g.next (x:=zero) hz rfl
  rw [g.start] at ed
  rw [active_plus hz (by rfl),active_zero] at reach
  exact ⟨reach,ed⟩

/-- Keep a prefix through the first letter of the gate, then identify
the same suffix in the one-step word by the stop coordinate. -/
theorem face_suffix (hz : z ∈ active N x)
    (gate : ClearGate (nextRoots T one) (g.v x).w b e)
    (left : ((g.v x).s z).stop ≤ b)
    (right : ∀ i ∈ active N x, z < i → e ≤ ((g.v x).s i).start) :
    let Y := g.v x
    let Z := g.v (patch z false true false)
    ∃ C : Config m, Reach T D one N p O ((active N x).filter (· ≤ z)) C ∧
      b < C.w.length ∧ SamePrefix Y.w C.w (b+1) ∧ C.s z = Y.s z ∧
      Z.w.length - (Z.s z).stop = C.w.length - (C.s z).stop ∧
      (invRev Z.w).take (Z.w.length - (Z.s z).stop + 10*p z) =
      (invRev C.w).take (C.w.length - (C.s z).stop + 10*p z) := by
  have h := g.reach x
  have on := h.on _ hz
  have past : ∀ i ∈ active N x, i ≤ z → ((g.v x).s i).stop ≤ b := by
    intro i hi le
    rcases le.eq_or_lt with rfl|lt
    · exact left
    have oi := h.on _ hi
    exact ((h.valid.bar i oi).order (h.valid.bar z on)
      (h.valid.lt i z oi on lt)).le.trans left
  obtain ⟨C,r,bound,pre,keep,_⟩ := h.clear_right g.rules
    (gate.bounds.1.trans_le gate.bounds.2) past (fun i hi lt => ⟨e,gate,right i hi lt⟩)
  exact ⟨C,r,bound,pre,keep z hz le_rfl,r.single_suffix g.rules
    (fun _ hi => (Finset.mem_filter.mp hi).2)
    (Finset.mem_filter.mpr ⟨hz,le_rfl⟩) (g.single_side on).1⟩
end Cube
end Burnside253.Paths.Track
end

-- Burnside253/SoftRawFar
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Right boundary of a positive copy. The side is given directly
in the coordinates of the left face on the reflected word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k : ℕ}

def Far (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (A : Wd m) (r : ℕ) : Prop :=
  ∃ I p, Bar (nextRoots T one) A p I ∧ r ≤ I.start ∧
    Geometry.Side (nextRoots T one).family (invRev A) (A.length-I.start) (A.length-r)

end Burnside253.Paths.Track
end

-- Burnside253/SideFaceSingle
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! An isolated turn can use the very same suffix as a left face.
A guard in that suffix leaves at least one letter beyond the image. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
variable {m n k z f c π d t e f₀ c₀ p : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {O Y Z : Config m} {F : Roots (Fin m × Bool)} {A B : Wd m}

/-- Transfer ten-freeness from a translated interval, allowing either
endpoint of the source interval to be cut off. -/
theorem face_side (h : Geometry.Side F.family A f₀ c₀)
    (room : f₀+(c-f) ≤ c₀)
    (keep : ∀ j, j < c-f → A[f₀+j]? = B[f+j]?) :
    Geometry.Side F.family B f c := by
  intro x cx a u lower upper rd
  apply h x cx (f₀+(a-f)) u (by omega) (by omega)
  intro j hj
  rw [Nat.add_assoc,keep (a-f+j) (by omega),← Nat.add_assoc,Nat.add_sub_of_le lower]
  exact rd j hj

theorem face_before (h : Geometry.Side F.family A f c)
    (gate : ClearGate F A t e) (le : f ≤ t) : c < e := by
  obtain ⟨x,cx,len,rd⟩ := gate
  by_contra! bad
  have := h.bound cx rd le bad
  omega

/-- The coordinates in the single-turn word are recorded existentially,
since comparisons of the isolated turn will use its literal suffix. -/
def SingleFace (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (O Z : Config m) (z π : ℕ) : Prop :=
  ∃ d f c, (O.s z).stop ≤ π ∧ π ≤ O.w.length ∧
    f ≤ c ∧ c ≤ Z.w.length ∧ (Z.s z).start+11*d ≤ f ∧
    f ≤ (Z.s z).stop ∧ (Z.s z).stop < f+10*d ∧
    Z.w.drop c = O.w.drop π ∧
    Geometry.Side (nextRoots T one).family Z.w f c ∧
    Geometry.Side (nextRoots T one).family Z.w f (Z.s z).stop

theorem SingleFace.of_cut (h : Square.FaceCut T D one O.w Z.w (O.s z) (Z.s z) p f c π) :
    SingleFace T one O Z z π :=
  ⟨p,f,c,h.old,h.pos,h.cut,h.bound,h.inner,h.stop,h.short,h.suffix,h.output,h.extended⟩

theorem SingleFace.prefix (h : SingleFace T one O Z z π) :
    ∃ P : Wd m, Z.w = P ++ O.w.drop π ∧
      ∀ t e, π ≤ t → ClearGate (nextRoots T one) O.w t e →
        (Z.s z).stop < P.length + (e-π) := by
  obtain ⟨_,f,c,_,_,fc,bound,_,_,_,suff,_,side⟩ := h
  refine ⟨Z.w.take c,by rw [←suff,List.take_append_drop],?_⟩
  intro t e le gate
  rw [List.length_take,min_eq_left bound]
  by_contra! bad
  have part : Geometry.Side (nextRoots T one).family Z.w c (Z.s z).stop :=
    fun x cx a u lo hi => side x cx a u (fc.trans lo) hi
  have back : Geometry.Side (nextRoots T one).family O.w π e := by
    refine face_side part bad ?_
    intro j hj
    have keep := congrArg (fun w => w[j]?) suff
    simp only [List.getElem?_drop] at keep
    exact keep
  exact (lt_irrefl _) (face_before back gate le)

/-- The additional width beyond the residual is identical in the
single turn and at the displayed end of the copy. -/
def ExactFace (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (one : 1 ≤ n)
    (O Y Z : Config m) (z p f c π d : ℕ) : Prop :=
  ∃ f₀ c₀, Square.FaceCut T D one O.w Z.w (O.s z) (Z.s z) p f₀ c₀ π ∧
    (Z.s z).stop + f = (Y.s z).stop + f₀ ∧
    c₀ + f = c + f₀ ∧
    (∀ j, j < d-f → Z.w[f₀+j]? = Y.w[f+j]?)

theorem ExactFace.single (h : ExactFace T D one O Y Z z p f c π d) :
    SingleFace T one O Z z π := by
  obtain ⟨_,_,cut,_⟩ := h
  exact .of_cut cut

theorem ExactFace.extended (h : ExactFace T D one O Y Z z p f c π d)
    (le : (Y.s z).stop ≤ d) :
    Geometry.Side (nextRoots T one).family Y.w f (Y.s z).stop := by
  obtain ⟨a,b,cut,eq,_,keep⟩ := h
  have := cut.stop
  exact face_side cut.extended (by omega) (fun j hj => keep j (by omega))

/-- If E₃K contains a separator, the whole image and its next letter
are strictly before the chosen suffix coordinate in the isolated word. -/
theorem ExactFace.before (h : ExactFace T D one O Y Z z p f c π d)
    (le : (Y.s z).stop ≤ d) (gate : ClearGate (nextRoots T one) Y.w t e)
    (early : f ≤ t) {q : ℕ} (late : e ≤ c+(q-π)) :
    ∃ P : Wd m, Z.w = P ++ O.w.drop π ∧ (Z.s z).stop < P.length+(q-π) := by
  have lt := face_before (h.extended le) gate early
  obtain ⟨a,b,cut,eq,eq',_⟩ := h
  refine ⟨Z.w.take b,by rw [←cut.suffix,List.take_append_drop],?_⟩
  rw [List.length_take,min_eq_left cut.bound]
  omega

end Burnside253.Paths.Track
end

-- Burnside253/SideFaceGlue
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A left face for a gap with two guards. The right-hand guard protects
the prefix against later turns. The first guard locates the right end of
the output side in this prefix. No lower bound on the exponent is used. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N z p u v b d e f₀ c₀ π : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {O Z Y C : Config m}

private theorem face_letters (cut : Square.FaceCut T D one O.w Z.w (O.s z) (Z.s z) p f₀ c₀ π)
    (bar : Bar (nextRoots T one) Y.w p (Y.s z))
    (endp : (Y.s z).stop < d)
    (old : d ≤ C.w.length) (pre : SamePrefix Y.w C.w d)
    (align : Z.w.length - (Z.s z).stop = C.w.length - (Y.s z).stop)
    (post : (invRev Z.w).take (Z.w.length - (Z.s z).stop + 10*p) =
      (invRev C.w).take (C.w.length - (Y.s z).stop + 10*p)) :
    ∃ f, (Y.s z).start ≤ f ∧ f ≤ (Y.s z).stop ∧
      (Z.s z).stop + f = (Y.s z).stop + f₀ ∧
      f₀ + (d-f) ≤ Z.w.length ∧
      (∀ j, j < d-f → Z.w[f₀+j]? = Y.w[f+j]?) := by
  let f := (Y.s z).stop - ((Z.s z).stop-f₀)
  have a := cut.stop
  have b := cut.short
  have width := bar.large
  have start : (Y.s z).start ≤ f := by unfold f Span.stop at *;omega
  have stop : f ≤ (Y.s z).stop := Nat.sub_le _ _
  have eq : (Z.s z).stop + f = (Y.s z).stop + f₀ := by
    unfold f Span.stop at *;omega
  have suffix : C.w.drop f = Z.w.drop f₀ := by
    refine Reach.clear_drop C.w Z.w (c:=f+1) (s:=f₀+1)
      (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    intro i hi
    have small : i < C.w.length - (Y.s z).stop + 10*p := by omega
    have small' : i < Z.w.length - (Z.s z).stop + 10*p := by omega
    rw [← List.getElem?_take_of_lt small,← post,List.getElem?_take_of_lt small']
  refine ⟨f,start,stop,eq,by omega,?_⟩
  intro j hj
  have keep := congrArg (fun W => W[j]?) suffix
  simp only [List.getElem?_drop] at keep
  exact keep.symm.trans (pre (f+j) (by omega)).symm

theorem face_glue (cut : Square.FaceCut T D one O.w Z.w (O.s z) (Z.s z) p f₀ c₀ π)
    (bar : Bar (nextRoots T one) Y.w p (Y.s z))
    (gate : ClearGate (nextRoots T one) Y.w u v)
    (left : (Y.s z).stop ≤ u) (gap : v ≤ d)
    (bound : d ≤ Y.w.length)
    (old : d ≤ C.w.length) (pre : SamePrefix Y.w C.w d)
    (align : Z.w.length - (Z.s z).stop = C.w.length - (Y.s z).stop)
    (post : (invRev Z.w).take (Z.w.length - (Z.s z).stop + 10*p) =
      (invRev C.w).take (C.w.length - (Y.s z).stop + 10*p)) :
    ∃ f c, LeftFace T one O Y z f c π d ∧ c < v ∧ ExactFace T D one O Y Z z p f c π d := by
  have lt := gate.bounds.1
  obtain ⟨f,start,stop,eq,room,letters⟩ := face_letters (C:=C) cut bar (by omega)
    old pre align post
  let c := f+(c₀-f₀)
  have low : f ≤ c := Nat.le_add_right _ _
  have eq' : c₀ + f = c + f₀ := by have := cut.cut;unfold c;omega
  have side : Geometry.Side (nextRoots T one).family Y.w f (min c d) :=
    face_side cut.output (by omega) (fun j hj => letters j (by omega))
  have early : c < v := by
    have less := face_before side gate (stop.trans left)
    omega
  have output : Geometry.Side (nextRoots T one).family Y.w f c := by
    rwa [min_eq_left (by omega : c ≤ d)] at side
  have len := congrArg List.length cut.suffix
  rw [List.length_drop,List.length_drop] at len
  have pos := cut.pos
  refine ⟨f,c,⟨cut.old,cut.absorbed,start,stop,low,output,by omega,bound,by omega,?_⟩,
    early,f₀,c₀,cut,eq,eq',letters⟩
  intro j hj
  have e := congrArg (fun W => W[j]?) cut.suffix
  simp only [List.getElem?_drop] at e
  rw [← e,show c₀+j = f₀+(c-f+j) by omega,letters (c-f+j) (by omega)]
  congr 1
  omega

namespace Cube
variable {q : ℕ → ℕ} (g : Cube T D one N q O) {x : State}

theorem left_face_exact (hz : z ∈ active N x)
    (first : ClearGate (nextRoots T one) (g.v x).w u v)
    (second : ClearGate (nextRoots T one) (g.v x).w b e)
    (left : ((g.v x).s z).stop ≤ u) (gap : v ≤ b)
    (right : ∀ i ∈ active N x, z < i → e ≤ ((g.v x).s i).start) :
    ∃ f c π, LeftFace T one O (g.v x) z f c π (b+1) ∧ c < v ∧
      ExactFace T D one O (g.v x) (g.v (patch z false true false)) z (q z) f c π (b+1) := by
  obtain ⟨C,_,bound,pre,keep,align,post⟩ :=
    g.face_suffix hz second (left.trans (first.bounds.1.le.trans gap)) right
  rw [keep] at align post
  have on := (mem_active.mp hz).1
  obtain ⟨a,l,r,cut⟩ := (g.single_side on).2.side.face_cut (one:=one) g.rules.selected
  obtain ⟨f,c,h⟩ := face_glue (C:=C) cut ((g.valid x).bar _ on) first left
    (Nat.le_succ_of_le gap) (second.bounds.1.trans_le second.bounds.2)
    bound pre align post
  exact ⟨f,c,r,h⟩

theorem left_face (hz : z ∈ active N x)
    (first : ClearGate (nextRoots T one) (g.v x).w u v)
    (second : ClearGate (nextRoots T one) (g.v x).w b e)
    (left : ((g.v x).s z).stop ≤ u) (gap : v ≤ b)
    (right : ∀ i ∈ active N x, z < i → e ≤ ((g.v x).s i).start) :
    ∃ f c π, LeftFace T one O (g.v x) z f c π (b+1) ∧ c < v ∧
      SingleFace T one O (g.v (patch z false true false)) z π := by
  obtain ⟨f,c,r,h,early,single⟩ := g.left_face_exact hz first second left gap right
  exact ⟨f,c,r,h,early,single.single⟩

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/ClearResidue
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Terminal coverage of cyclic marks. Arithmetic on relative phases
is carried out on the actual phased lines, including a full-width mark. -/
namespace Burnside253.Geometry
open BurnsideOdd
variable {α : Type} {x y V : Line α} {s w : ℕ} {S : Family α}

theorem Line.no_divisor (hit : Match V y s V.p) (lt : y.p < V.p) : V.p%y.p ≠ 0 := by
  intro bad
  have mult := Nat.mod_add_div' V.p y.p
  rw [bad,zero_add] at mult
  have loop (i) : y.letter (i+V.p) = y.letter i := by
    conv => lhs;rw [←mult]
    exact periodic_add_mul y.periodic _ _
  have e : V = y := by
    apply eq_of_tail (s:=s)
    intro i hi
    have h := Nat.mod_add_div' (i-s) V.p
    have sm := Nat.mod_lt (i-s) V.pos
    rw [show i = (s+(i-s)%V.p)+(i-s)/V.p*V.p by omega,
      periodic_add_mul V.periodic,periodic_add_mul loop]
    exact hit _ (by omega) (by omega)
  rw [e] at lt
  exact lt_irrefl _ lt

/-- A line covering a whole mark and two periods of the next
would either violate the preceding blocker, or give a smaller
period of the mark. Here 's' is the start of the first mark. -/
theorem terminal_forward (hx : S.current x) (hy : S.current y)
    (mark : Match V x s w) (wide : 10*x.p ≤ w) (fit : w ≤ V.p)
    (block : w < V.p → V.letter (s+V.p-1) ≠ x.letter (s+x.p-1))
    (full : Match V y s (V.p+2*x.p)) : False := by
  have pos := x.pos
  have small : y.p < 10*x.p := by
    by_contra! le
    exact S.exclude hx hy le s s fun i hi =>
      (mark _ (by omega) (by omega)).symm.trans (full _ (by omega) (by omega))
  have diff : V ≠ y := fun h => (by have := congrArg Line.p h; omega)
  have large : 2*x.p < y.p := by
    by_contra! bad
    exact diff (eq_of_sum full (by omega))
  have agree : Match x y s w := fun i lo hi =>
    (mark i lo hi).symm.trans (full i lo (by omega))
  have gap : w < x.p + y.p := by
    by_contra! bad
    have := congrArg Line.p (eq_of_sum agree bad)
    omega
  let r := V.p%y.p
  have rp : 0 < r := Nat.pos_of_ne_zero (Line.no_divisor
    (full.inside (a:=s) le_rfl (by omega)) (by omega))
  have lt : r < y.p := Nat.mod_lt _ y.pos
  have split : r+V.p/y.p*y.p = V.p := Nat.mod_add_div' _ _
  have pad : y.p ≤ V.p/y.p*y.p := by
    have : 0 < V.p/y.p := Nat.div_pos (by omega) y.pos
    exact Nat.le_mul_of_pos_left _ this
  have shift (i : ℕ) (lo : s ≤ i) (hi : i < s+2*x.p) :
      y.letter (i+r) = x.letter i := by
    rw [←periodic_add_mul y.periodic (i+r) (V.p/y.p),Nat.add_assoc,split,
      ←full _ (by omega) (by omega),V.periodic,mark _ lo (by omega)]
  by_cases fits : r+x.p ≤ w
  · have h (i : ℕ) (lo : s ≤ i) (hi : i < s+x.p) : x.letter (i+r) = x.letter i := by
      rw [agree _ (by omega) (by omega),shift _ lo (by omega)]
    have ge := x.shift_bound rp h
    apply block (by omega)
    rw [full _ (by omega) (by omega),show s+V.p-1=s+r-1+V.p/y.p*y.p by omega,
      periodic_add_mul y.periodic,←agree _ (by omega) (by omega),
      ←x.periodic (s+r-1),show s+r-1+x.p=s+x.p-1+r by omega,h _ (by omega) (by omega)]
  · have ge := x.shift_bound (r:=s) (show 0 < y.p-r by omega) (by
      intro i lo hi
      rw [←shift (i+(y.p-r)) (by omega) (by omega),show i+(y.p-r)+r=i+y.p by omega,
        y.periodic,←agree i lo (by omega)])
    omega

end Burnside253.Geometry
end

-- Burnside253/SoftRawReturnEdge
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Recover the exact junction in the product of the first word
with the augmented input. Maximality at the *specified* left end
of the turned reading is what stops the cancellation. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {L U R a S X G Y Z I P Q A B C V H : Wd m}

/-- Truncate a phased suffix to the bounded number of available
periods and attach the right-hand extension along that same phase. -/
private theorem return_line (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a)
    (pow : A++V++B = (List.replicate n a).flatten)
    (lv : 11*a.length ≤ V.length)
    (hm : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y)
    (suf : U <:+ (List.replicate n a).flatten) (small : P.length < U.length) :
    ∃ H, H++P = U++A ∧ 0 < H.length ∧ FracPower a (H++P++V++Q) := by
  obtain ⟨b,hb,fr⟩ := hm.1
  obtain ⟨N,left,right,_,_⟩ := align hn rt ((at_root sel hn).mp hb) pow lv fr
  have ext : ∀ {Z : Wd m} {p : ℕ}, Z <:+ (List.replicate p a).flatten++A → p ≤ n+N →
      Z <:+ (List.replicate (n+N) a).flatten++A := by
    intro Z p sub le
    obtain ⟨K,e⟩ := TowerFull.pow_suffix_le (a:=a) le
    exact sub.trans ⟨K,by rw [←List.append_assoc,e]⟩
  have longer := ext left (by omega)
  obtain ⟨C,hc⟩ := suf
  have last : U++A <:+ (List.replicate n a).flatten++A :=
    ⟨C,by rw [←List.append_assoc,hc]⟩
  obtain ⟨H,eq⟩ := List.suffix_of_suffix_length_le longer (ext last (by omega))
    (by rw [List.length_append];omega)
  have sz := congrArg List.length eq
  simp only [List.length_append] at sz
  obtain ⟨J,hj⟩ := right
  refine ⟨H,eq,by omega,n+n+N,C,J,?_⟩
  rw [eq,flatten_replicate_add,flatten_replicate_add,←pow]
  rw [←pow] at hc
  rw [show C ++ (U ++ A ++ V ++ Q) ++ J = (C++U)++(A++V)++(Q++J) by
    simp only [List.append_assoc],hc,hj]
  simp only [List.append_assoc]

/-- First product and augmented operand have a literal common
cancelled block, with no further letters to cancel. -/
theorem Ready.return_edge (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (corr : Corresponds T D L R S X G Y) :
    ∃ I J : Wd m,
      T.can k (L++invRev (List.replicate n a).flatten++invRev L) = X++I ∧
      L++(List.replicate n a).flatten++U++R = invRev I++J ∧
      ∀ (c : Fin m × Bool) P Q, X = P++[c] → J = invRev [c]++Q → False := by
  obtain ⟨A,V,B,P,Q,pow,out,first,_,_,small,long⟩ := h.first sel corr
  have mx := corr.1
  rw [out] at mx
  have power : A++V++B = (List.replicate n (invRev a)).flatten :=
    pow.symm.trans (S41.invRev_pow ..)
  have suf : invRev U <:+ (List.replicate n (invRev a)).flatten :=
    ⟨invRev S,by rw [←S41.invRev_pow,←h.eq,FreeGroup.invRev_append]⟩
  obtain ⟨H,base,pos,fr⟩ := return_line h.pos sel (h.root.inverse le_rfl) power
    (by rw [FreeGroup.invRev_length];exact long) mx suf
    (by rw [FreeGroup.invRev_length];have := h.large;omega)
  let I := P++V++B++invRev L
  have split : L++(List.replicate n a).flatten++U = invRev I ++ invRev H := by
    have pre : H++I = invRev (L++(List.replicate n a).flatten++U) := by
      rw [FreeGroup.invRev_append,FreeGroup.invRev_append,pow]
      unfold I
      rw [←List.append_assoc H,←List.append_assoc H,←List.append_assoc H,base]
      simp only [List.append_assoc]
    have inv := congrArg invRev pre
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append] at inv
    exact inv.symm
  refine ⟨I,invRev H++R,by rw [first];simp only [I,List.append_assoc],
    by rw [split,List.append_assoc],?_⟩
  intro c P' Q' eX eJ
  have one : invRev [c] <+: invRev H := List.prefix_of_prefix_length_le
    (show invRev [c] <+: invRev H++R from ⟨Q',eJ.symm⟩) (List.prefix_append _ _)
    (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];simpa)
  obtain ⟨K,hk⟩ := one
  have eq := congrArg invRev hk
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev] at eq
  have sub : [c]++(P++V++Q)++[] <:+: H++P++V++Q := by
    rw [←eq]
    exact ⟨invRev K,[],by simp only [List.append_nil,List.append_assoc]⟩
  have bad := (mx.2 [c] [] P' Y eX (List.nil_append _).symm
    ⟨_,(at_root sel h.pos).mpr (h.root.inverse le_rfl),S44.frac_infix fr sub⟩).1
  contradiction

end Burnside253.Paths
end

-- Burnside253/SoftRawReturnPrefix
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Return with a replacement prefix. One letter of the common gate
survives, even when it immediately precedes the marked occurrence. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {L U R a S X G Y Z I P Q A B C V H b M : Wd m}
local notation "cv" => T.toTower.cls k

private theorem return_kept (eq : A++B = Q++I++C) (free : ¬ I <:+: B) :
    Q.length < A.length ∧ Q++I.take 1 <+: A := by
  have first : Q.length < A.length := by
    by_contra! le
    have sub : A <+: Q := List.prefix_of_prefix_length_le
      (show A <+: Q++I++C from ⟨B,eq⟩)
      ((List.prefix_append _ I).trans (List.prefix_append _ _)) le
    obtain ⟨J,hj⟩ := sub
    rw [←hj,List.append_assoc A J,List.append_assoc A] at eq
    exact free ⟨J,C,(List.append_cancel_left eq).symm⟩
  have small : Q++I.take 1 <+: Q++I++C := by
    refine ⟨I.drop 1++C,?_⟩
    rw [List.append_assoc Q,←List.append_assoc (I.take 1),List.take_append_drop,
      List.append_assoc]
  exact ⟨first,List.prefix_of_prefix_length_le small (show A <+: _ from ⟨B,eq⟩)
    (by rw [List.length_append,List.length_take];omega)⟩

/-- A separator lying before the designated *output* image forces
the unchanged prefix up to its first letter in the input. -/
theorem Ready.old_gate (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (corr : Corresponds T D L R S X G Y)
    (rt : Selection.Root T k b) (gate : Q++ten b <+: X) :
    Q.length < L.length ∧ Q++(ten b).take 1 <+: L := by
  obtain ⟨C,hc⟩ := gate
  obtain ⟨_,L',D₁,D₂,D₃,_,_,_,_,_,P,_,cut,eq,_⟩ := corr
  have free : ¬ ten b <:+: D₃ := (selected_axioms h.pos sel).side_runs D₃
    ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩ b ((at_root sel h.pos).mpr rt)
  rw [←hc,List.append_assoc (Q++ten b)] at eq
  obtain ⟨lt,pre⟩ := return_kept eq free
  rw [cut.hL]
  exact ⟨lt.trans_le (by rw [List.length_append];omega),pre.trans (List.prefix_append _ _)⟩

private theorem return_noextra {J : Wd m}
    (ne : 0 < I.length)
    (old : ∀ (c : Fin m × Bool) P Z, Q++I++C = P++[c] → J = invRev [c]++Z → False) :
    ∀ (c : Fin m × Bool) P Z, M++I++C = P++[c] → J = invRev [c]++Z → False := by
  intro c P Z hp hj
  rw [List.append_assoc] at hp
  have last : [c] <:+ I++C := List.suffix_of_suffix_length_le
    (show [c] <:+ M++(I++C) from ⟨_,hp.symm⟩) (List.suffix_append _ _)
    (by rw [List.length_append,List.length_singleton];omega)
  obtain ⟨K,hk⟩ := last
  exact old c (Q++K) Z (by rw [List.append_assoc Q,List.append_assoc Q,hk]) hj

private theorem replace_cls {J : Wd m}
    (first : T.can k (L++invRev (List.replicate n a).flatten++invRev L) = Q++V++I)
    (aug : L++(List.replicate n a).flatten++U++R = invRev I++J) :
    T.can k ((M++V++I)++(invRev I++J)) =
      T.can k (M++invRev Q++(L++U++R)) := by
  have shift : cv (M++V++I) = cv M * (cv Q)⁻¹ * cv (L++invRev (List.replicate n a).flatten++invRev L) := by
    rw [←T.toTower.cls_can le_rfl (L++_++invRev L),first]
    simp only [T.toTower.cls_append]
    group
  apply (T.toTower.cls_eq_iff le_rfl).mp
  rw [T.toTower.cls_append,shift,←aug]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

/-- One letter survives both before and after the change of prefix.
The gate and the turning site are allowed to be adjacent. -/
theorem Ready.return_prefix (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (corr : Corresponds T D L R S X G Y)
    (rt : Selection.Root T k b) (gate : Q++ten b <+: X)
    (old : ∃ H, M++ten b++H ∈ T.Can k) :
    Q.length < L.length ∧ Q++(ten b).take 1 <+: L ∧
      M++(ten b).take 1 <+: T.can k (M++invRev Q++(L++U++R)) := by
  obtain ⟨lt,pre⟩ := h.old_gate sel corr rt gate
  refine ⟨lt,pre,?_⟩
  obtain ⟨I,J,first,aug,bound⟩ := h.return_edge sel corr
  obtain ⟨C,hc⟩ := gate
  rw [←hc] at first bound
  have mem : Q++ten b++(C++I) ∈ T.Can k := by
    rw [←List.append_assoc,←first]
    exact T.toTower.can_mem k le_rfl _
  obtain ⟨H,base⟩ := old
  have sep : Marker T k (ten b) := ⟨b,rt.prim,rt.red,rt.fresh,rfl⟩
  have mix := splice_marker T le_rfl sep base mem
  rw [←List.append_assoc] at mix
  have more := h.augmented
  rw [aug] at more
  have size : 0 < (ten b).length := by
    rw [ten,length_flatten_replicate];have := rt.prim.length_pos;omega
  have no := return_noextra (M:=M) size bound
  let T' := setData T D
  have left : M++ten b++C++I ∈ T'.Can k := by
    rwa [setData_Can_of_le T D le_rfl]
  have right : invRev I++J ∈ T'.Can k := by
    rwa [setData_Can_of_le T D le_rfl]
  obtain ⟨A,D₁,D₂,D₃,B,tri,cut,_,word⟩ := T'.toTower.ih10_step le_rfl left right no
  have side := T'.toTower.sideFree_zero k (selected_ih3 T D h.pos sel)
  have free : ¬ ten b <:+: D₁ := (side _ _ _ tri).1 b ((at_root sel h.pos).mpr rt)
  have kept := (return_kept cut.symm free).2
  have result := replace_cls (M:=M) (V:=ten b++C) (by simpa only [List.append_assoc] using first) aug
  change (setData T D).can k _ = _ at word
  rw [setData_can_of_le T D le_rfl,List.append_assoc M (ten b)] at word
  rw [←result,word]
  exact kept.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))

end Burnside253.Paths
end

-- Burnside253/TransportLong
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! # From a long reading in a cube to a periodic list of marks

The reading is repeated in copies 2 through 4. Its length alone forces
its period to be strictly smaller than the ambient period. If its
maximal extension reached a boundary, the common interval would have
length at least the sum of the two periods. Thus both blockers are
inside the power, even with arbitrary surrounding words. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open Geometry Windows LocalGeometry
variable {m n k N M K u : ℕ} {L a R : Wd m} {p : ℕ → ℕ}
  {O : Track.Config m}

namespace Track.Index

/-- Keep the actual threshold of the reading, which may be larger
than the lower bound 52 for appearing in the index. -/
theorem long_of_cube {F : Roots (Fin m × Bool)} (ix : Index F N p O) (core : ix.Core)
    (word : O.w = L ++ (List.replicate M a).flatten ++ R)
    (hm : 5 ≤ M) (hu : u+4 ≤ M) (pa : Primitive a)
    {b X : Wd m} (hb : b ∈ F.set) (frac : FracPower b X)
    (sub : X <:+: (List.replicate 3 a).flatten)
    (hk : 52 ≤ K) (large : K*b.length ≤ X.length) :
    ∃ i r, LongList N O p i r L a M K u := by
  have h53 := (Nat.mul_le_mul_right b.length hk).trans large
  have len := sub.length_le
  rw [length_flatten_replicate] at len
  have pos := (F.primitive _ hb).length_pos
  have small : b.length < a.length := by omega
  obtain ⟨A,B,middle⟩ := sub
  let P := L ++ (List.replicate 1 a).flatten ++ A
  let Q := B ++ (List.replicate (M-4) a).flatten ++ R
  have cut : O.w = P ++ X ++ Q := by
    have split : (List.replicate M a).flatten =
        (List.replicate 1 a).flatten ++ (List.replicate 3 a).flatten ++
          (List.replicate (M-4) a).flatten := by
      rw [← flatten_replicate_add, ← flatten_replicate_add,
        show 1+3+(M-4)=M by omega]
    rw [word,split,← middle]
    simp only [P,Q,List.append_assoc]
  obtain ⟨v,hit,per,lo,hi,width⟩ := Marks.cover hb frac cut h53
  have midlen := congrArg List.length middle
  simp only [List.length_append,length_flatten_replicate] at midlen
  have lower : L.length + a.length ≤ P.length := by
    simp [P]
  have upper : P.length + X.length + a.length ≤ L.length + M*a.length := by
    have room := Nat.mul_le_mul_right a.length hm
    simp only [P,List.length_append,length_flatten_replicate,one_mul]
    omega
  obtain ⟨t,block⟩ := (frac_iff pa L _ R).mp
    (show FracPower a (List.replicate M a).flatten from ⟨M,List.infix_refl _⟩)
  rw [length_flatten_replicate,← word] at block
  let V := lineOf a pa t
  have vp : V.p = a.length := rfl
  have diff : V ≠ v.line := fun eq =>
    small.ne (per.symm.trans ((congrArg Line.p eq.symm).trans vp))
  have run := (Marks.mem_iff.mp hit).run
  have left : L.length < v.start := by
    by_contra! bad
    have both : Match V v.line L.length (P.length+X.length-L.length) :=
      block.common run.toReads le_rfl bad (by omega) hi
    exact diff (eq_of_sum both (by omega))
  have right : v.stop < L.length + M*a.length := by
    by_contra! bad
    have both : Match V v.line P.length (L.length+M*a.length-P.length) :=
      block.common run.toReads (by omega) lo le_rfl bad
    exact diff (eq_of_sum both (by omega))
  exact ix.long_list core (by omega) word hu (Pair.band_of_inner (V:=V) block hit left right
    (by rw [per]; exact large.trans width) (by rw [per,vp]; exact small.le))

end Track.Index
end Burnside253.Paths
end

-- Burnside253/GapDoors
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Track.Bridge
open BurnsideOdd BurnsideOdd.Ind Geometry Windows LocalGeometry
open Square (Bar Span)
variable {m n k p q r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {X : Wd m} {I J K : Span}

theorem two_doors (left : Bar (nextRoots T hn) X p I)
    (middle : Bar (nextRoots T hn) X r J) (right : Bar (nextRoots T hn) X q K)
    (u : I.start < J.start) (v : J.start < K.start) (wide : 30*r ≤ J.width)
    (a : 15*p < 2*r) (b : 15*q < 2*r) :
    ∃ P l h R : Wd m, Selection.Root T k l ∧ Selection.Root T k h ∧
      X = P++ten l++ten h++R ∧ I.stop ≤ P.length ∧ (P++ten l++ten h).length ≤ K.start := by
  have lc := (left.contact middle u).1
  have rc := (middle.contact right v).2
  unfold Span.contact Span.stop at lc rc
  obtain ⟨P,l,R₀,hl,sl,pl,ex⟩ := block (d:=2*r) (e:=0) middle (by omega)
  obtain ⟨Q,h,R,hh,sh,ql,ey⟩ := block (d:=12*r) (e:=0) middle (by omega)
  have m : P++ten l <+: X := ⟨R₀,ex.symm⟩
  have n : Q <+: X := ⟨ten h++R,by rw [← List.append_assoc];exact ey.symm⟩

  have same : P++ten l = Q := by
    rw [List.prefix_iff_eq_take.mp m,List.prefix_iff_eq_take.mp n]
    congr 1
    rw [List.length_append,ten,length_flatten_replicate,sl]
    omega
  refine ⟨P,l,h,R,hl,hh,by rw [same];exact ey,by unfold Span.stop;omega,?_⟩
  rw [same,List.length_append,ten,length_flatten_replicate,sh]
  omega
end Burnside253.Paths.Track.Bridge
end

-- Burnside253/FlipBridge
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Splicing through an arbitrary phase of a fractional power.
Two complete copies exclude a return to the initial vertex,
and six copies permit a canonical join. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {b S L R P Q : Wd m}

private theorem flip_prefix {u : ℕ} (hb : Selection.Root T k b)
    (fr : FracPower b S) (long : u*b.length ≤ S.length) :
    ∃ a F Z : Wd m, Selection.Root T k a ∧ Z ∈ T.Can k ∧
      ten a <:+: Z ∧ (List.replicate u a).flatten ++ F = S := by
  have one : 1 ≤ n := by
    have zero := hb.fresh 0 (Nat.zero_le _)
    by_contra! bad
    rw [T.ih3_zero,show n=0 by omega] at zero
    simp at zero
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot hb.prim.length_pos fr
  have ha := hb.rotate one le_rfl j
  obtain ⟨Z,cz,hz⟩ := ha.short one
  have sub : (List.replicate u (b.rotate j)).flatten <+: S :=
    S44b.prefix_pow_comparable (List.prefix_refl _) pre
      (by rw [length_flatten_replicate,List.length_rotate]; exact long)
  obtain ⟨F,eq⟩ := sub
  exact ⟨_,F,Z,ha,cz,hz,eq⟩

theorem reverse_clash (mix : Mix T) (hb : Selection.Root T k b) (fr : FracPower b S)
    (long : 2*b.length ≤ S.length) (c1 : L++S++R ∈ T.Can k)
    (c2 : P++invRev S++Q ∈ T.Can k) (eq : T.toTower.cls k P = T.toTower.cls k (L++S)) :
    False := by
  obtain ⟨a,F,Z,ha,cz,hz,rfl⟩ := flip_prefix hb fr long
  have left : joinAt a 2 L (F++R) ∈ T.Can k := by
    simpa only [joinAt,List.append_assoc] using c1
  have right : joinAt a 2 (invRev Q) (F++invRev P) ∈ T.Can k := by
    simpa only [joinAt,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
      using T.invRev_mem_can le_rfl c2
  apply mix ha.prim ha.red ha.fresh cz hz left right
  apply (T.toTower.cls_eq_one_iff _ _).mp
  rw [joinAt,←List.append_assoc,List.append_assoc L _ F,
    T.toTower.cls_append,T.toTower.cls_invRev,←eq,mul_inv_cancel]

theorem six_join [Splice6 T] (hb : Selection.Root T k b) (fr : FracPower b S)
    (long : 6*b.length ≤ S.length) (c1 : L++S++R ∈ T.Can k)
    (c2 : P++S++Q ∈ T.Can k) : L++S++Q ∈ T.Can k := by
  obtain ⟨a,F,Z,ha,cz,hz,rfl⟩ := flip_prefix hb fr long
  have left : joinAt a 6 L (F++R) ∈ T.Can k := by
    simpa only [joinAt,List.append_assoc] using c1
  have right : joinAt a 6 P (F++Q) ∈ T.Can k := by
    simpa only [joinAt,List.append_assoc] using c2
  simpa only [joinAt,List.append_assoc] using
    (Splice6.get ha.prim ha.red ha.fresh cz hz left right)

end Burnside253.Paths.Track
end

-- Burnside253/FlipWord
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A long periodic segment and a reversed square at a triangle.
Use six periods of the longer contact for a canonical join,
then two periods of the other contact for the obstruction. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {L K D₁ D₂ D₃ S R M F G b : Wd m}
local notation "cv" => T.toTower.cls k

theorem reverse_mix [Splice6 T] (mix : Mix T) (hb : Selection.Root T k b)
    (fk : FracPower b K) (fs : FracPower b S) (lk : 2*b.length ≤ K.length)
    (ls : 2*b.length ≤ S.length)
    (large : 6*b.length ≤ K.length ∨ 6*b.length ≤ S.length) (c1 : L++K++D₁++S++R ∈ T.Can k)
    (c2 : L++K++D₃++M ∈ T.Can k) (c3 : F++invRev S++D₂++G ∈ T.Can k)
    (cmp : (K++D₃ <:+ invRev S++D₂) ∨ (invRev S++D₂ <:+ K++D₃))
    (eq : cv D₁ * cv D₂ = cv D₃) : False := by
  rcases cmp with sub|⟨J,hj⟩
  · obtain ⟨J,hj⟩ := sub
    have left : F++J++K++(D₃++G) ∈ T.Can k := by
      rw [List.append_assoc F (invRev S),←hj] at c3
      simpa only [List.append_assoc] using c3
    have right : L++K++(D₁++S++R) ∈ T.Can k := by
      simpa only [List.append_assoc] using c1
    have val := congrArg cv hj
    simp only [T.toTower.cls_append,T.toTower.cls_invRev,←eq] at val
    have rel : cv J * cv K * cv D₁ = (cv S)⁻¹ := by
      apply mul_right_cancel (b:=cv D₂)
      simpa only [mul_assoc] using val
    rcases large with len|len
    swap
    · have inv : invRev G++invRev D₂++S++invRev F ∈ T.Can k := by
        simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
          using T.invRev_mem_can le_rfl c3
      have both := six_join hb fs len c1 inv
      have joined : F++invRev S++invRev D₁++invRev K++invRev L ∈ T.Can k := by
        simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
          using T.invRev_mem_can le_rfl both
      apply reverse_clash mix hb fk lk left joined
      simp only [T.toTower.cls_append,T.toTower.cls_invRev]
      rw [←rel,←mul_assoc,←mul_assoc,mul_inv_cancel_right]
    have both := six_join hb fk len left right
    have joined : F++J++K++D₁++S++R ∈ T.Can k := by
      simpa only [List.append_assoc] using both
    have inv : F++invRev S++(D₂++G) ∈ T.Can k := by
      simpa only [List.append_assoc] using c3
    apply reverse_clash mix hb fs ls joined inv
    simp only [T.toTower.cls_append]
    rw [mul_assoc (cv F) (cv J),mul_assoc (cv F) (cv J*cv K),rel,
      mul_assoc,inv_mul_cancel,mul_one]
  · have inv : L++J++invRev S++(D₂++M) ∈ T.Can k := by
      rw [List.append_assoc L K,←hj] at c2
      simpa only [List.append_assoc] using c2
    apply reverse_clash mix hb fs ls c1 inv
    have val := congrArg cv hj
    simp only [T.toTower.cls_append,T.toTower.cls_invRev,←eq] at val
    simp only [T.toTower.cls_append]
    have rel : cv J * (cv S)⁻¹ = cv K * cv D₁ := by
      apply mul_right_cancel (b:=cv D₂)
      simpa only [mul_assoc] using val
    rw [mul_assoc (cv L) (cv K),←rel,←mul_assoc (cv L),inv_mul_cancel_right]

end Burnside253.Paths.Track
end

-- Burnside253/FlipSource
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Two suffixes of the same periodic source are comparable after
their common tail has been removed. The long occurrence of the root
provides the third canonical word in the reverse-square obstruction. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {L K S P Q u a b d₁ d₂ d₃ A₁ v Y : Wd m}
local notation "cv" => T.toTower.cls k

private theorem flip_suffix {X Z V : Wd m}
    (pre : V++invRev X <+: V++invRev Z) : X <:+ Z := by
  obtain ⟨H,e⟩ := pre
  rw [List.append_assoc] at e
  have eq := congrArg invRev (List.append_cancel_left e)
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev] at eq
  exact ⟨_,eq⟩

theorem reverse_source [Splice6 T] (mix : Mix T) (hn : 150 ≤ n)
    (hb : Selection.Root T k b) (ha : Selection.Root T k a)
    (fk : FracPower b K) (fs : FracPower b S)
    (lk : 2*b.length ≤ K.length) (ls : 2*b.length ≤ S.length)
    (large : 6*b.length ≤ K.length ∨ 6*b.length ≤ S.length)
    (sa : S.length ≤ 11*a.length) (pref : S <+: u) (can : P++u++Q ∈ T.Can k)
    (pe : P=L++K++d₁)
    (tr : (setData T (withRoots T)).TurnP1 k a P A₁ d₁ d₂ d₃ v Y)
    (hu : u <+: (List.replicate N a).flatten)
    (extra : invRev v++invRev (K++d₃) <+: u) : False := by
  have src : invRev v++invRev d₂ = (List.replicate n a).flatten := by
    rw [←FreeGroup.invRev_append,tr.hv₀,S41.invRev_pow,FreeGroup.invRev_invRev]
  have sub : invRev v++invRev (invRev S++d₂) <+: (List.replicate (n+N) a).flatten := by
    obtain ⟨H,e⟩ := pref.trans hu
    rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,←List.append_assoc,src,
      flatten_replicate_add]
    exact ⟨H,by rw [List.append_assoc,e]⟩
  have cmp : (K++d₃ <:+ invRev S++d₂) ∨ (invRev S++d₂ <:+ K++d₃) := by
    rcases le_total (invRev v++invRev (K++d₃)).length
      (invRev v++invRev (invRev S++d₂)).length with e|e
    · exact .inl (flip_suffix (S44b.prefix_pow_comparable (extra.trans hu) sub e))
    · exact .inr (flip_suffix (S44b.prefix_pow_comparable sub (extra.trans hu) e))
  have high : invRev v++invRev (invRev S++d₂) <+: (List.replicate (10*n) a).flatten := by
    apply S44b.prefix_pow_comparable sub (List.prefix_refl _)
    rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,←List.append_assoc,src,
      List.length_append,length_flatten_replicate,length_flatten_replicate]
    have := Nat.mul_le_mul_right a.length hn
    rw [Nat.mul_assoc]
    omega
  obtain ⟨H,e⟩ := high
  have hi := congrArg invRev e
  simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,S41.invRev_pow] at hi
  obtain ⟨Z,cz,F,G,z⟩ := (ha.inverse le_rfl).long
  have c3 : F++invRev H++invRev S++d₂++(v++G) ∈ T.Can k := by
    rw [←z,←hi] at cz
    simpa only [List.append_assoc] using cz
  have c2 := tr.hZ
  have start : A₁=L++K := List.append_cancel_right (tr.hL.symm.trans pe)
  rw [setData_Can_of_le T (withRoots T) le_rfl,start,List.append_assoc (L++K++d₃)] at c2
  obtain ⟨U,eU⟩ := pref
  have c1 : L++K++d₁++S++(U++Q) ∈ T.Can k := by
    rw [pe,←eU] at can
    simpa only [List.append_assoc] using can
  have eq : cv d₁ * cv d₂ = cv d₃ := by
    rw [←T.toTower.cls_append]
    apply (T.toTower.cls_eq_iff le_rfl).mpr
    rw [←setData_can_of_le T (withRoots T) le_rfl]
    apply ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mp
    rw [Tower.cls_append]
    exact (setData T (withRoots T)).toTower.triAt_cls (i:=k) tr.tri
  exact reverse_mix mix hb fk fs lk ls large c1 c2 c3 cmp eq

end Burnside253.Paths.Track
end
