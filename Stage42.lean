module
public import Stage19
public import Stage27
public import Stage28
public import Stage32
public import Stage36
public import Stage40
public import Stage41

@[expose] public section

-- Burnside253/SideGridPrefix
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Bounds on the positions in the two complete indices. Only the
part through the last cell in use has to belong to their common
prefix. Positions of cells always refer to the output grid. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
variable {m n k N M z f c π d i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p q : ℕ → ℕ} {O X Y : Config m} {B U V W F G : Wd m}
    {H : Grid} {D : Roots (Fin m × Bool)}

theorem Index.grid_prefix (ix : Index D N p O) (iy : Index D M q X)
    [Directed ix] [Directed iy]
    (on : On N z) (pre : U <+: X.w) (src : U <+: O.w)
    (old : (O.s z).stop ≤ π) (side : Geometry.Side D.family O.w (O.s z).stop π)
    (fit : π < U.length) :
    On M z ∧ O.s z=X.s z ∧ p z=q z ∧ Geometry.Side D.family X.w (X.s z).stop π := by
  obtain ⟨L,ex⟩ := src
  obtain ⟨R,ey⟩ := pre
  obtain ⟨hz,span,per⟩ := ix.prefix_site iy ex.symm ey.symm on (old.trans_lt fit)
  refine ⟨hz,span,per,?_⟩
  rw [←span]
  intro x cx a t lo hi rd
  apply side _ cx a t lo hi
  intro i il
  have r := rd _ il
  rw [←ey,List.getElem?_append_left (by omega)] at r
  rw [←ex,List.getElem?_append_left (by omega)]
  exact r

namespace LeftFace
variable (h : LeftFace T one O Y z f c π d)
include h

theorem slice : GridSlice O.w Y.w c π d := ⟨h.order,h.bound,h.oldBound,h.copy⟩

theorem pair (cells : Cells Y.w V H) (rigid : Rigid (nextRoots T one) V)
    (num : 2 ≤ H.whole c d) :
    ∃ P a Q b R, O.w = P++ten a++Q++ten b++R ∧ π ≤ P.length ∧
      (P++ten a).length ≤ π+(H.hi (H.starts c)-c) ∧
      (P++ten a++Q++ten b).length ≤ π+(H.hi (H.starts c+1)-c) ∧
      Selection.Root T k a ∧ Selection.Root T k b :=
  h.slice.pair cells rigid num

variable (ix : Index (nextRoots T one) N p O) [fw : Directed ix] (iy : Index (nextRoots T one) M q X)
    (on : On N z) (pre : U <+: X.w) (src : U <+: O.w)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (cells : Cells Y.w V H) (rigid : Rigid (nextRoots T one) V)
include ix fw on stream eq lo hi cells rigid

theorem two_inner (num : 3 ≤ H.whole c d) (after : On N (z+1)) :
    π+(H.hi (H.starts c+1)-c) ≤ (O.s (z+1)).start := by
  obtain ⟨h₃,l₃,r₃⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+2)).mpr
    ⟨by omega,by unfold Grid.whole at num;omega⟩
  have gap := ix.grid_start on after (by omega) h.absorbed h.slice stream eq lo hi
    cells rigid h₃ l₃ r₃
  have adj : H.hi (H.starts c+1) ≤ H.lo (H.starts c+2) := next_cell H (H.starts c+1)
  omega

variable [fy : Directed iy]
include iy pre src fy

theorem grid_outer (hj : j < H.size) (left : c ≤ H.lo j) (right : H.hi j ≤ d)
    (fit : π+(H.hi j-c) ≤ U.length) (after : On M i) (lt : z < i) :
    π+(H.lo j-c) < (X.s i).start := by
  have adv : c < H.hi j := by unfold Grid.hi;have := H.pos;omega
  obtain ⟨hz,_,_,absorb⟩ := ix.grid_prefix iy on pre src h.old h.absorbed (by omega)
  exact iy.grid_start hz after lt absorb (h.slice.of_prefix pre src adv.le right fit)
    stream eq lo (right.trans hi) cells rigid hj left le_rfl


theorem outer_start (num : 1 ≤ H.whole c d)
    (fit : π+(H.hi (H.starts c)-c) ≤ U.length) (after : On M (z+1)) :
    π+(H.lo (H.starts c)-c) < (X.s (z+1)).start := by
  obtain ⟨h₁,l₁,r₁⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c)).mpr
    ⟨le_rfl,by unfold Grid.whole at num;omega⟩
  exact h.grid_outer ix iy on pre src stream eq lo hi cells rigid h₁ l₁ r₁ fit after (by omega)

theorem one_outer (num : 2 ≤ H.whole c d)
    (fit : π+(H.hi (H.starts c+1)-c) ≤ U.length) (after : On M (z+1)) :
    π+(H.hi (H.starts c)-c) ≤ (X.s (z+1)).start := by
  obtain ⟨h₂,l₂,r₂⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+1)).mpr
    ⟨by omega,by unfold Grid.whole at num;omega⟩
  have gap := h.grid_outer ix iy on pre src stream eq lo hi cells rigid h₂ l₂ r₂ fit after (by omega)
  have := next_cell H (H.starts c)
  omega

theorem one_outer_of_no_start (num : 1 ≤ H.whole c d)
    (fit : π+(H.hi (H.starts c)-c) ≤ U.length)
    (avoid : On M (z+1) → π < (X.s (z+1)).start →
      (X.s (z+1)).start < π+(H.hi (H.starts c)-c) → False)
    (after : On M (z+1)) :
    π+(H.hi (H.starts c)-c) ≤ (X.s (z+1)).start := by
  have late := h.outer_start ix iy on pre src stream eq lo hi cells rigid num fit after
  exact Nat.le_of_not_gt (avoid after (by omega))

end LeftFace
end Burnside253.Paths.Track
end

-- Burnside253/SideGridBlock
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A long reading on a fixed extension cannot start inside the visible
left shoulder of a prepared product. At most 32 periods fit on the shoulder,
10 on the absorbed side, and an overlap of 11 with the old maximal
reading is impossible. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N M z f c π d i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p q : ℕ → ℕ} {O X Y : Config m} {U V W F G P Q D x y a E : Wd m}
    {H : Grid} {I : Span}

theorem GridSlice.no_start (s : GridSlice O.w Y.w c π d)
    (pre : U <+: X.w) (src : U <+: O.w)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (full : U.length ≤ π+(d-c))
    (fixed : P++x <+: X.w)
    (gap : P=U++D) (small : Fits (nextRoots T one).set 20 D)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length)
    (mark : Bar (nextRoots T one) X.w j I) (big : Square.Rich (nextRoots T one) X.w j I)
    (start : π ≤ I.start) (early : I.start < U.length) : False := by
  have cut := s.of_prefix (e:=c+(U.length-π)) pre src (by omega) (by omega) (by omega)
  obtain ⟨z,cz,rfl,r,t,loT,hiT,clean⟩ := big
  have rd := r.toReads.restrict (a:=I.start) (b:=min I.stop U.length)
    le_rfl (by unfold Span.stop;omega) (by omega)
  have first := cut.short stream eq lo (by omega) cz rd start (by omega)
  have clip : U.length ≤ t+22*z.p := by
    by_contra! long
    have positive := z.pos
    exact cut.short_clean stream eq lo (by omega) cz rd start (by omega) clean (by omega) (by omega) (by omega)
  obtain ⟨R,e⟩ := fixed
  have rr : Reads (U++D++(x++R)) z I.start I.stop := by
    rw [←List.append_assoc,←gap,e]
    exact r.toReads
  have second := inside small cz rr
  have len : P.length = U.length+D.length := by rw [gap,List.length_append]
  have pos := z.pos
  have beyond : P.length+10*z.p ≤ t+45*z.p := by unfold Span.stop at *; omega
  obtain ⟨u,cu,pu,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) one rfl)
    mx ((at_root (D:=withRoots T) rfl one).mpr root) pw
  have same : SamePrefix X.w (P++(x++E++y)++Q) (P.length+x.length) := by
    intro t lt
    have b : t < (P++x).length := by rwa [List.length_append]
    have e' : P++(x++E++y)++Q = (P++x)++(E++y++Q) := by simp only [List.append_assoc]
    rw [← e,e',List.getElem?_append_left b,List.getElem?_append_left b]
  have p0 := u.pos
  have rd' := (r.toReads.restrict (a:=I.start) (b:=min I.stop (P.length+x.length))
    le_rfl (by omega) (by omega)).copy same (by omega) (by simp only [List.length_append];omega)
  have agree : Match u z P.length (min I.stop (P.length+x.length) - P.length) :=
    run.common rd' le_rfl (by omega) (by simp only [List.length_append];omega) le_rfl
  have uz : u=z := by
    by_contra ne
    have o := Geometry.overlap cu cz ne agree
    have o' := Geometry.overlap cz cu (Ne.symm ne) agree.symm
    have lim : t+45*z.p ≤ min I.stop (P.length+x.length) := by omega
    have cl := (z.clean_mul t 45).mpr clean
    have := agree.symm.clean_right cz cu (Ne.symm ne) (by omega : t+45*z.p ≤ _) cl
    omega
  subst z
  have := run.contains rd' (by simp only [List.length_append];omega) (by omega)
  omega

theorem Index.no_start (iy : Index (nextRoots T one) M q X)
    (s : GridSlice O.w Y.w c π d)
    (pre : U <+: X.w) (src : U <+: O.w)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (full : U.length ≤ π+(d-c))
    (fixed : P++x <+: X.w)
    (gap : P=U++D) (small : Fits (nextRoots T one).set 20 D)
    (mx : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (root : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (wide : 11*a.length ≤ x.length)
    (after : On M i) (start : π ≤ (X.s i).start) (early : (X.s i).start < U.length) :
    False := by
  obtain ⟨u,hit,sp,per⟩ := iy.label after
  have mark : Bar (nextRoots T one) X.w (q i) (X.s i) := by
    rw [sp,per]
    exact Square.marked_bar hit
  exact s.no_start pre src stream eq lo hi full fixed gap small mx root pw wide mark
    (iy.rich45 after) start early

end Burnside253.Paths.Track
end

-- Burnside253/SideGridGuard
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Records for the three possible parts of a prepared seam.
Their lengths need not be positive. Each nonempty outer part provides
a guard on its corresponding operand when the seam is 32-free. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k c π d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {U V W F G P Q D x y a E X Z M A B C : Wd m}

def GridGuard (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X U : Wd m) : Prop :=
  ∃ P x D E y Q a, P++x <+: X ∧ P=U++D ∧ Fits (nextRoots T one).set 20 D ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q ∧
    Selection.Root T k a ∧ FracPower a (x++E++y) ∧ 11*a.length ≤ x.length

theorem GridGuard.avoid (h : GridGuard T one X U) (s : GridSlice O.w Y.w c π d)
    (src : U <+: O.w) (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (full : U.length ≤ π+(d-c)) {e : ℕ} (fit : e ≤ U.length) :
    ∀ i t, Marks.marked (nextRoots T one).family X i t → π < i → i < e → False := by
  obtain ⟨P,x,D,E,y,Q,a,fixed,gap,small,mx,root,pw,wide⟩ := h
  have pre : U <+: X :=
    (show U <+: P from ⟨_,gap.symm⟩).trans ((List.prefix_append _ _).trans fixed)
  rintro _ _ ⟨u,hit,rfl,rfl⟩ start early
  exact s.no_start (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src stream eq lo hi full fixed gap small
    mx root pw wide (Square.marked_bar hit) (ordered_rich hit)
    start.le (early.trans_le fit)

def GridNarrow (T : TowerFull m n 10 0 (k : ℕ∞)) (M : Wd m) : Prop :=
  ∀ a, Selection.Root T k a → ∀ S, S <:+: M → FracPower a S → S.length ≤ 31*a.length

theorem GridSlice.narrow (s : GridSlice O.w Y.w c π d)
    (word : O.w = U++M++V) (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (st : π ≤ U.length) (en : U.length+M.length ≤ π+(d-c)) : GridNarrow T M := by
  rintro a ha R ⟨P,Q,e⟩ read
  have len := congrArg List.length e
  simp only [List.length_append] at len
  obtain ⟨i,rd⟩ := (frac_iff ha.prim (U++P) R (Q++V)).mp read
  have rd' : Reads O.w (lineOf a ha.prim i) (U.length+P.length)
      (U.length+P.length+R.length) := by
    rw [word,←e]
    simpa only [List.append_assoc,List.length_append] using rd
  have l := s.short stream eq lo hi (show (nextRoots T one).family.current (lineOf a ha.prim i)
    from ⟨a,ha,i,rfl⟩) rd' (by omega) (by omega)
  change _ ≤ _+31*a.length at l
  have := ha.prim.length_pos
  omega

def NoRigid (D : Roots (Fin m × Bool)) (A : Wd m) : Prop :=
  ∀ {W}, Rigid D W → ¬ W <:+: A

theorem NoRigid.free {D : Roots (Fin m × Bool)} (h : Sec72.Free D.set 10 A) :
    NoRigid D A := by
  intro W rw' sub
  obtain ⟨b,hb,inside⟩ := rw'.separator
  exact h b hb (inside.trans sub)

theorem NoRigid.periodic {D : Roots (Fin m × Bool)} (ha : a ∈ D.set) (fr : FracPower a A) :
    NoRigid D A :=
  fun rg sub => rg.blocked _ ha (Sec72.fracPower_infix fr sub)

theorem NoRigid.nil {D : Roots (Fin m × Bool)} : NoRigid D [] := by
  apply NoRigid.free
  intro a ha bad
  have := (D.primitive _ ha).length_pos
  have len := bad.length_le
  rw [length_flatten_replicate,List.length_nil] at len
  omega

theorem NoRigid.side
    (h : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Side A) :
    NoRigid (nextRoots T one) A := by
  apply NoRigid.free
  rw [nextRoots_ctx T (withRoots T) one rfl]
  exact (selected_axioms one (D:=withRoots T) rfl).side_runs A h

theorem NoRigid.infix {D : Roots (Fin m × Bool)} (h : NoRigid D A) (sub : B <:+: A) :
    NoRigid D B := fun rg f => h rg (f.trans sub)

def GridShape (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X Z U M V : Wd m) : Prop :=
  ∃ A B C, M=A++B++C ∧ NoRigid (nextRoots T one) A ∧
    NoRigid (nextRoots T one) B ∧ NoRigid (nextRoots T one) C ∧
    (GridNarrow T M → (A ≠ [] → GridGuard T one X U) ∧
      (C ≠ [] → GridGuard T one (invRev Z) (invRev V)))

theorem GridShape.single (h : NoRigid (nextRoots T one) M) : GridShape T one X Z U M V :=
  ⟨[],M,[],by simp,NoRigid.nil,h,NoRigid.nil,fun _ => ⟨fun f => False.elim (f rfl),
    fun f => False.elim (f rfl)⟩⟩

end Burnside253.Paths.Track
end

-- Burnside253/SideFaceSoftGrid
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! The soft grid uses only the maximal cyclic mark in each rotation.
Its cells are not rigid. The intervening gap plus the beginning of the
next cell supply the obstruction to a single current reading. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Windows.Terminal (grid)
open Square (Bar Span)
variable {m n k i j N M z f c d π l b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m} {P Q a F G W X : Wd m}

namespace Hub.CyclicMark
variable (mark : CyclicMark T one W a P Q i)

abbrev sheet (mark : CyclicMark T one W a P Q i) (s : ℕ) : Grid :=
  grid s i W.length P.length mark.mark_pos mark.mark_fit

theorem cells (eq : X = F++ten W++G) : Cells X P (mark.sheet F.length) := by
  refine ⟨rfl,?_⟩
  intro t ht u hu
  change t < 9+Terminal.delta i W.length P.length at ht
  have large := Nat.mul_le_mul_right W.length
    (show t ≤ 8+Terminal.delta i W.length P.length by omega)
  have bound := (Terminal.back_spec mark.phase mark.mark_pos mark.mark_fit).2.1
  have fit := mark.mark_fit
  have room : i+t*W.length+u < 10*W.length := by omega
  change X[F.length+i+t*W.length+u]? = P[u]?
  rw [eq,show F.length+i+t*W.length+u=F.length+(i+t*W.length+u) by omega,
    at_middle _ _ _ (by rw [ten,length_flatten_replicate];omega),ten,Sec72.getElem?_pow room,
    show i+t*W.length+u=u+i+t*W.length by omega,periodic_add_mul (pw_add_length W),
    ← Sec72.pw_rotate,pw_of_lt (show u < (W.rotate i).length by rw [List.length_rotate];omega),mark.word,
    List.getElem?_append_left hu]

theorem no_pair (hw : Primitive W) (eq : X = F++ten W++G)
    {x : Line (Fin m × Bool)} (cx : (nextRoots T one).family.current x)
    (rd : Reads X x l b)
    (early : l ≤ (mark.sheet F.length).lo j) (late : (mark.sheet F.length).hi (j+1) ≤ b)
    (bound : (mark.sheet F.length).hi (j+1) ≤ F.length+10*W.length) : False := by
  have sz : (mark.sheet F.length).hi (j+1) =
      (mark.sheet F.length).lo j + W.length + P.length := by
    simp only [sheet,grid,Grid.lo,Grid.hi,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
  have big := mark.start
  apply mark.front hw eq (s:=(mark.sheet F.length).lo j) (t:=j) rfl (by omega) cx
  exact rd.restrict early (by omega) (by omega)
end Hub.CyclicMark

namespace Track
variable {B : Wd m}

theorem GridSlice.soft_blocked (s : GridSlice B Y.w c π d)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W) (eq : Y.w = F++ten W++G)
    (hi : d ≤ F.length+10*W.length)
    (lo : c ≤ (mark.sheet F.length).lo j) (fin : (mark.sheet F.length).hi (j+1) ≤ d)
    {x : Line (Fin m × Bool)} (cx : (nextRoots T one).family.current x)
    (rd : Reads B x l b) (early : l ≤ π+((mark.sheet F.length).lo j-c))
    (late : π+((mark.sheet F.length).hi (j+1)-c) ≤ b) : False := by
  let H := mark.sheet F.length
  have ord : H.lo j ≤ H.hi (j+1) :=
    (Nat.le_add_right _ _).trans ((next_cell H j).trans (Nat.le_add_right _ _))
  unfold H at ord
  have part := rd.restrict early (show π+((mark.sheet F.length).lo j-c) ≤ π+((mark.sheet F.length).hi (j+1)-c) by omega) late
  obtain ⟨y,cy,_,read⟩ := s.transfer cx part (by omega) (by omega)
  exact mark.no_pair (j:=j) hw eq cy read (by omega) (by omega) (fin.trans hi)

/-- A later input site cannot start before two consecutive copied marks.
The same statement applies to the common prefix of a second word. -/
theorem Index.soft_start (ix : Index (nextRoots T one) N p O) [Directed ix]
    (on : On N z) (after : On N l) (lt : z < l)
    (side : Geometry.Side (nextRoots T one).family O.w (O.s z).stop π)
    (s : GridSlice O.w Y.w c π d) (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W)
    (early : c ≤ (mark.sheet F.length).lo j) (late : (mark.sheet F.length).hi (j+1) ≤ d) :
    π+((mark.sheet F.length).lo j-c) < (O.s l).start := by
  have exit := ix.grid_exit on after lt side s stream eq lo hi
  obtain ⟨u,hit,span,per⟩ := ix.label after
  have bar : Bar (nextRoots T one) O.w (p l) (O.s l) := by
    rw [span,per];exact Square.marked_bar hit
  obtain ⟨_,x,cx,_,run⟩ := bar
  by_contra! bad
  exact s.soft_blocked mark hw eq hi early late cx run.toReads bad (by omega)

end Track
end Burnside253.Paths
end

-- Burnside253/SideGridSpans
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Remember the two possible losses at the shoulders separately.
If the surviving seam has no reading of 32 periods the total price of
the turn is at most 51 periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

def GridParts (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P W Q a U M V : Wd m) : Prop :=
  ∃ A B C, M=A++B++C ∧ NoRigid (nextRoots T one) A ∧
    NoRigid (nextRoots T one) B ∧ NoRigid (nextRoots T one) C ∧
    (A ≠ [] → ∃ D, P=U++D ∧ Fits (nextRoots T one).set 20 D) ∧
    (C ≠ [] → ∃ D, Q=D++V ∧ Fits (nextRoots T one).set 20 D) ∧
    (GridNarrow T M → n*a.length ≤ W.length + 51*a.length) ∧
    (W.length + 49*a.length < n*a.length →
      (∃ D, P=U++D ∧ Fits (nextRoots T one).set 20 D) ∧
      (∃ D, Q=D++V ∧ Fits (nextRoots T one).set 20 D) ∧
      Fits (nextRoots T one).set 20 A ∧ Fits (nextRoots T one).set 20 C ∧
      FracPower (invRev a) B ∧ 29*a.length < B.length)

def GridSpans (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P W Q a X : Wd m) : Prop :=
  ∃ U M V, X = U++M++V ∧ U <+: P ∧ V <:+ Q ∧ Seam (nextRoots T one) U M V ∧
    GridParts T one P W Q a U M V

theorem GridSpans.single (small : n*a.length ≤ W.length + 49*a.length)
    (seam : Seam (nextRoots T one) P M Q) (h : NoRigid (nextRoots T one) M)
    (eq : X = P++M++Q) : GridSpans T one P W Q a X :=
  ⟨P,M,Q,eq,List.prefix_refl _,List.suffix_refl _,seam,[],M,[],by simp,
    NoRigid.nil,h,NoRigid.nil,fun f => False.elim (f rfl),fun f => False.elim (f rfl),fun _ => by omega, fun h => False.elim (by omega)⟩

theorem GridParts.shape (h : GridParts T one P (x++E++y) Q a U M V)
    (lb : 232 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (mid : Fits (roots (withRoots T) n) 62 E)
    (rt : Selection.Root T k a)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (fu : FracPower a (x++E++y)) :
    GridShape T one X Z U M V := by
  obtain ⟨A,B,C,e,da,db,dc,pl,pr,cost,_⟩ := h
  refine ⟨A,B,C,e,da,db,dc,?_⟩
  intro narrow
  have size := cost narrow
  have fl := (TailChart.fixed_strip (by omega) left).2.infix px.isInfix
  have fr := (TailChart.fixed_strip (by omega) right).2.infix yq.isInfix
  have root : a ∈ roots (withRoots T) n := by
    rw [← nextRoots_eq T (withRoots T) one rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := mid a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [List.length_append,List.length_append] at size
  rw [Nat.add_mul] at l r
  have := Nat.mul_le_mul_right a.length lb
  constructor
  · intro ne
    obtain ⟨H,hp,fit⟩ := pl ne
    exact ⟨P,x,H,E,y,Q,a,px,hp,fit,occ,rt,fu,by omega⟩
  intro ne
  obtain ⟨H,hq,fit⟩ := pr ne
  have hf : Fits (nextRoots T one).set 20 (invRev H) := by
    intro b hb R sub f
    have hh := fit _ (hb.inverse le_rfl) _ (infix_invRev sub) (fracPower_invRev f)
    simpa only [FreeGroup.invRev_length,FreeGroup.invRev_invRev] using hh
  have rev := reverse_occ one rfl occ
  have fv := fracPower_invRev fu
  rw [FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc] at rev fv
  refine ⟨invRev Q,invRev y,invRev H,invRev E,invRev x,invRev P,invRev a,?_,?_,hf,
    rev,rt.inverse le_rfl,fv,by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega⟩
  · obtain ⟨J,eq⟩ := yq
    exact ⟨invRev J,by rw [←eq,FreeGroup.invRev_append,FreeGroup.invRev_append]⟩
  · rw [hq,FreeGroup.invRev_append]

end Burnside253.Paths.Track
end

-- Burnside253/SideCapacity
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! A complete left arm cannot hold two whole rigid cells. One
cell is impossible when the fixed operand has no reader starting in it. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open Descending (Chain live entry site flat State SetB)
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Cube (patch)
variable {m n k N N' i j d r t π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {O O' Y : Config m} {P Q U U' X Z b c : Wd m}
    {A B : Chain} {g : Cube T D hn N p O} {f : Cube T D' hn N' p' O'}
local notation "cv" => T.toTower.cls k

variable {u v a e σ z c₀ w : ℕ} {V W F G R : Wd m} {H : Grid}


theorem SingleFace.kept {Z : Config m} (face : SingleFace T hn O Z i π)
    (e : O.w = P++ten b++U) (before : π ≤ P.length) :
    ∃ V, Z.w = V++ten b++U := by
  obtain ⟨K,eq,_⟩ := face.prefix
  refine ⟨K ++ P.drop π,?_⟩
  rw [eq,e,List.drop_append_of_le_length (by rw [List.length_append];omega),
    List.drop_append_of_le_length before]
  simp only [List.append_assoc]

namespace Records
variable (h : Records g A) (ix : Index (nextRoots T hn) N p O) [fw : Directed ix]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (bit : i ∈ active N (Incoming.solve A n))
    (face : LeftFace T hn O Y i σ c₀ π d)
    (stream : Stream32 T hn W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c₀) (hi : d ≤ F.length+10*W.length)
    (cells : Cells Y.w V H) (rigid : Rigid (nextRoots T hn) V)
    (num : 3 ≤ H.whole c₀ d)
include h ix fw tg fixed pre src bit face stream eq lo hi cells rigid num

theorem full_two [Burnside253.Paths.Hub.Stable T] :
    U.length < π+(H.hi (H.starts c₀+1)-c₀) := by
  by_contra! fit
  obtain ⟨N',p',O',B,f,iy,ew,hf,tf,front,test⟩ := front_fixed hn fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  rw [word] at pre
  obtain ⟨on,win⟩ := mem_active.mp bit
  obtain ⟨P,b,Q,c,R,ex,old,one,two,hb,hc⟩ := face.pair cells rigid (by omega)
  have common : P++ten b++Q++ten c <+: O'.w :=
    (List.prefix_of_prefix_length_le (show P++ten b++Q++ten c <+: O.w from ⟨R,ex.symm⟩)
      src (two.trans fit)).trans pre
  obtain ⟨S,ey⟩ := common
  have target : O'.w = P++ten b++(Q++ten c++S) := by simp only [←ey,List.append_assoc]
  have off := h.transfer_last hf ix iy tg tf test on ex target hb hc
    (face.old.trans old)
    (fun alt => two.trans (face.two_inner ix on stream eq lo hi cells rigid num alt))
    (fun alt => one.trans (face.one_outer ix iy on pre src stream eq lo hi cells rigid
      (by omega) fit alt)) (.inl ⟨S,ey⟩)
  exact Bool.noConfusion (off.symm.trans win)

theorem full_one [Burnside253.Paths.Hub.Stable T] (single : SingleFace T hn O (g.v (patch i false true false)) i π)
    (avoid : ∀ s t, Marks.marked (nextRoots T hn).family X s t →
      π < s → s < π+(H.hi (H.starts c₀)-c₀) → False) :
    U.length < π+(H.hi (H.starts c₀)-c₀) := by
  by_contra! fit
  obtain ⟨N',p',O',B,f,iy,ew,hf,tf,front,test⟩ := front_fixed hn fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  rw [word] at pre avoid
  obtain ⟨on,win⟩ := mem_active.mp bit
  obtain ⟨P,b,Q,c,R,ex,old,one,two,hb,hc⟩ := face.pair cells rigid (by omega)
  have ex' : O.w = P++ten b++(Q++ten c++R) := by simp only [ex,List.append_assoc]
  have common : P++ten b <+: O'.w :=
    (List.prefix_of_prefix_length_le (show P++ten b <+: O.w from ⟨_,ex'.symm⟩)
      src (one.trans fit)).trans pre
  obtain ⟨S,ey⟩ := common
  have later (alt : On N' (i+1)) : (P++ten b).length ≤ (O'.s (i+1)).start := by
    apply one.trans
    apply face.one_outer_of_no_start ix iy on pre src stream eq lo hi cells rigid
      (by omega) fit _ alt
    intro on' lt early
    refine avoid _ (O'.s (i+1)).stop ?_ lt early
    obtain ⟨u,hit,span,_⟩ := iy.label on'
    rw [span]
    exact ⟨u,hit,rfl,(Nat.add_sub_of_le (Marks.mem_iff.mp hit).run.order).symm⟩
  have off := h.transfer_last hf ix iy tg tf test on ex ey.symm hb hc
    (face.old.trans old)
    (fun alt => two.trans (face.two_inner ix on stream eq lo hi cells rigid num alt))
    later (.inr (single.kept ex' old))
  exact Bool.noConfusion (off.symm.trans win)

end Records
end Burnside253.Paths.Track
end

-- Burnside253/SideClip
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! Capacity at a face whose copied interval starts before the power. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open Descending (Chain live entry site flat State SetB)
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Cube (patch)
variable {m n k N N' i j d r t π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {O O' Y : Config m} {P Q U U' X Z b c : Wd m}
    {A B : Chain} {g : Cube T (withRoots T) hn N p O} {f : Cube T D' hn N' p' O'}
local notation "cv" => T.toTower.cls k

variable {u v a e σ z c₀ w : ℕ} {V W F G R : Wd m} {H : Grid}
variable {s : ℕ}

theorem GridSlice.crop (sl : GridSlice U V c₀ π d) (lo : c₀ ≤ a) (hi : a ≤ d) :
    GridSlice U V a (π+(a-c₀)) d := by
  have old := sl.oldBound
  refine ⟨hi,sl.bound,by omega,?_⟩
  intro t lt
  have e := sl.copy (a-c₀+t) (by omega)
  rwa [show c₀+(a-c₀+t)=a+t by omega,←Nat.add_assoc] at e

theorem GridSlice.flip (sl : GridSlice U V c₀ π d) :
    GridSlice V U π c₀ (π+(d-c₀)) := by
  have := sl.order
  have := sl.bound
  exact ⟨by omega,sl.oldBound,by omega,fun t lt => (sl.copy t (by omega)).symm⟩

theorem GridSlice.pin (sl : GridSlice U V c₀ π d) (cells : Cells V R H)
    (rigid : Rigid (nextRoots T hn) R) (hj : j < H.size)
    (lo : c₀ ≤ H.lo j) (hi : H.hi j ≤ d) :
    ∃ y a, (nextRoots T hn).family.current y ∧ π+(H.lo j-c₀) ≤ a ∧
      a+10*y.p ≤ π+(H.hi j-c₀) ∧ Reads U y a (a+10*y.p) := by
  obtain ⟨x,t,cx,lt,rt,rd⟩ := cells.pin rigid hj (hi.trans sl.bound)
  obtain ⟨y,cy,py,ry⟩ := sl.flip.transfer cx rd (by omega) (by omega)
  rw [show π+(t+10*x.p-c₀)=π+(t-c₀)+10*y.p by omega] at ry
  exact ⟨y,_,cy,by omega,by omega,ry⟩

theorem GridSlice.three_guard (sl : GridSlice O.w Y.w c₀ π d)
    (pre : U <+: X) (src : U <+: O.w) (guard : GridGuard T hn X U)
    (stream : Stream32 T hn W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c₀) (hi : d ≤ F.length+10*W.length)
    (full : U.length ≤ π+(d-c₀))
    (pair : PairClear (nextRoots T hn) O.w π U.length (eitherMark (nextRoots T hn) O.w X))
    (cells : Cells Y.w V H) (rigid : Rigid (nextRoots T hn) V)
    (first : H.lo 0 = c₀) (last : H.hi 3 ≤ d) (size : 3 < H.size)
    (fit : π+(H.hi 2-c₀) ≤ U.length) : False := by
  have n₁ : H.hi 0 ≤ H.lo 1 := next_cell H 0
  have n₂ : H.hi 1 ≤ H.lo 2 := next_cell H 1
  have n₃ : H.hi 2 ≤ H.lo 3 := next_cell H 2
  have w₀ : H.lo 0 ≤ H.hi 0 := Nat.le_add_right .. 
  have w₁ : H.lo 1 ≤ H.hi 1 := Nat.le_add_right ..
  have w₂ : H.lo 2 ≤ H.hi 2 := Nat.le_add_right ..
  have w₃ : H.lo 3 ≤ H.hi 3 := Nat.le_add_right ..
  obtain ⟨x,a,cx,la,ha,ra⟩ := sl.pin cells rigid (j:=1) (by omega) (by omega) (by omega)
  obtain ⟨y,b,cy,lb,hb,rb⟩ := sl.pin cells rigid (j:=2) (by omega) (by omega) (by omega)
  obtain ⟨u,v,mark,early,late⟩ := pair x y a b cx cy (by omega) (by omega) (by omega) ra rb
  rcases mark with mk|mk
  · obtain ⟨z,hit,rfl,rfl⟩ := mk
    have good := Marks.mem_iff.mp hit
    have rd := good.run.toReads
    by_cases pre₀ : z.start ≤ π
    · exact sl.blocked cells rigid (j:=0) (by omega) (by omega) (by omega)
        good.current rd (by omega) (by omega)
    by_cases full₃ : π+(d-c₀) ≤ z.stop
    · exact sl.blocked cells rigid (j:=3) size (by omega) last
        good.current rd (by omega) (by omega)
    have small := sl.short stream eq lo hi good.current rd (by omega) (by omega)
    have big : 45*z.line.p ≤ z.width := good.bounds.2.2
    have : z.start+z.width = z.stop := Nat.add_sub_of_le good.run.order
    have pos := z.line.pos
    omega
  by_cases lt : π < u
  · exact guard.avoid sl src stream eq lo hi full le_rfl u v mk lt (by omega)
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have good := Marks.mem_iff.mp hit
  have cut := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) (e:=H.hi 2) pre src
    (by omega) (by omega) fit
  exact cut.blocked cells rigid (j:=0) (by omega) (by omega) (by omega)
    good.current good.run.toReads (by omega) (by omega)

end Burnside253.Paths.Track
end

-- Burnside253/SideFaceSoftPair
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Exact initial separators of two complete copied marks and the
position of the next old site relative to them. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
variable {m n k N i z j f c d π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m}
    {P Q a F G W U V A B : Wd m} {H : Grid}

/-- An initial part of a mark occurs at the exact translated start. -/
theorem GridSlice.initial_part (s : GridSlice A B c π d) (cells : Cells B P H)
    (pre : U <+: P) (hj : j < H.size) (lo : c ≤ H.lo j) (hi : H.hi j ≤ d) :
    Transport.part A (π+(H.lo j-c)) (π+(H.lo j-c)+U.length) = U := by
  have width := cells.width
  have len := pre.length_le
  have bound := s.oldBound
  unfold Grid.hi at hi
  obtain ⟨R,eq⟩ := pre
  apply List.ext_getElem?
  intro t
  by_cases ht : t < U.length
  · have occ := cells.at_pos j hj t (by omega)
    rw [←eq,List.getElem?_append_left ht] at occ
    rw [Transport.part,Nat.add_sub_cancel_left,List.getElem?_take_of_lt ht,List.getElem?_drop,
      Nat.add_assoc,s.copy _ (by omega),show c+(H.lo j-c+t)=H.lo j+t by omega,occ]
  rw [List.getElem?_eq_none (by rw [Transport.size (by omega)];omega),
    List.getElem?_eq_none (by omega)]

private theorem take_add (A : Wd m) (i j : ℕ) (le : i ≤ j) (fit : j ≤ A.length) :
    A.take j = A.take i ++ Transport.part A i j := by
  rw [Transport.take_eq A le le_rfl,←Transport.size (s:=i) fit,List.take_length]

theorem GridSlice.initial_two (s : GridSlice A B c π d) (cells : Cells B P H)
    (pre : U <+: P) (num : 2 ≤ H.whole c d) :
    ∃ L M R, A = L++U++M++U++R ∧ L.length = π+(H.lo (H.starts c)-c) ∧
      (L++U++M++U).length ≤ π+(H.hi (H.starts c+1)-c) := by
  unfold Grid.whole at num
  obtain ⟨h₁,l₁,r₁⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c)).mpr
    ⟨le_rfl,by omega⟩
  obtain ⟨h₂,l₂,r₂⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+1)).mpr
    ⟨by omega,by omega⟩
  let a := π+(H.lo (H.starts c)-c)
  let b := π+(H.lo (H.starts c+1)-c)
  have wa := s.initial_part cells pre h₁ l₁ r₁
  have wb := s.initial_part cells pre h₂ l₂ r₂
  have next := next_cell H (H.starts c)
  have fit := s.oldBound
  have width := cells.width
  have size := pre.length_le
  unfold Grid.hi at r₁ r₂ next ⊢
  have ab : a+U.length ≤ b := by unfold a b;omega
  have bd : b+U.length ≤ A.length := by unfold b;omega
  have out := (Transport.join A (Nat.le_add_right b U.length)).symm
  rw [wb,take_add A (a+U.length) b ab (by omega),
    take_add A a (a+U.length) (by omega) (by omega),wa] at out
  refine ⟨_,_,_,out,?_,?_⟩
  · rw [List.length_take,min_eq_left (by omega)]
  simp only [List.length_append,List.length_take,Transport.size (show b ≤ A.length by omega)]
  unfold a b
  omega

namespace LeftFace
variable (h : LeftFace T one O Y z f c π d) (eq : Y.w = F++ten W++G)
    (mark : CyclicMark T one W a P Q i)
include h eq mark

theorem soft_pair (num : 2 ≤ (mark.sheet F.length).whole c d) :
    ∃ L b M R, O.w = L++ten b++M++ten b++R ∧ Selection.Root T k b ∧
      b.length = a.length ∧ L.length = π+((mark.sheet F.length).lo ((mark.sheet F.length).starts c)-c) ∧
      (L++ten b++M++ten b).length ≤ π+((mark.sheet F.length).hi ((mark.sheet F.length).starts c+1)-c) := by
  obtain ⟨b,sel,per,R,_,_,text⟩ := mark.phase_root
  obtain ⟨L,M,Q,e,lo,hi⟩ := h.slice.initial_two (mark.cells eq) (show ten b <+: P from ⟨R,text.symm⟩) num
  exact ⟨L,b,M,Q,e,sel,per,lo,hi⟩

theorem soft_two_inner (ix : Index (nextRoots T one) N p O) [Directed ix] (on : On N z)
    (stream : Stream32 T one W) (hw : Primitive W)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (num : 4 ≤ (mark.sheet F.length).whole c d) (after : On N (z+1)) :
    π+((mark.sheet F.length).hi ((mark.sheet F.length).starts c+1)-c) ≤ (O.s (z+1)).start := by
  let H := mark.sheet F.length
  change 4 ≤ H.whole c d at num
  unfold Grid.whole at num
  have low := ((H.contains_iff (a:=c) (b:=d) (i:=H.starts c+2)).mpr
    ⟨by omega,by omega⟩).2.1
  have high := ((H.contains_iff (a:=c) (b:=d) (i:=H.starts c+2+1)).mpr
    ⟨by omega,by omega⟩).2.2
  have late := ix.soft_start (j:=H.starts c+2) on after (by omega) h.absorbed h.slice
    stream eq lo hi mark hw low high
  have adj : H.hi (H.starts c+1) ≤ H.lo (H.starts c+2) := next_cell H (H.starts c+1)
  exact le_trans (Nat.add_le_add_left (Nat.sub_le_sub_right adj c) π) late.le

end LeftFace
end Burnside253.Paths.Track
end

-- Burnside253/SideFaceSoft
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Capacity of a full soft arm. The next site of the fixed operand
starts before the end of the first tenfold separator. If the whole arm
is displayed, that site continues beyond its inner edge. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live)
open Track.Cube (patch)
variable {m n k N M z i σ c d π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y O' : Config m} {A B : Chain}
    {D D' : RankData m} {g : Cube T D hn N p O} {f : Cube T D' hn M q O'}
    {P Q a F G W X U : Wd m}

namespace Hub.CyclicMark

/-- Input coordinate of the end of the initial separator in the first
complete mark. The output copy starts at c, the input copy at π. -/
def pinEnd (mark : CyclicMark T hn W a P Q i) (s c π : ℕ) : ℕ :=
  let H := mark.sheet s
  π + (H.lo (H.starts c) - c) + 10*a.length

/-- Input coordinate of the end of the complete mark numbered t from zero. -/
def cellEnd (mark : CyclicMark T hn W a P Q i) (s c π t : ℕ) : ℕ :=
  let H := mark.sheet s
  π + (H.hi (H.starts c+t) - c)

theorem pin_before (mark : CyclicMark T hn W a P Q i) {s : ℕ}
    (num : 1 ≤ (mark.sheet s).whole c d) :
    π < mark.pinEnd s c π ∧ mark.pinEnd s c π ≤ mark.cellEnd s c π 0 := by
  let H := mark.sheet s
  change 1 ≤ H.whole c d at num
  unfold Grid.whole at num
  have lo := ((H.contains_iff (a:=c) (b:=d) (i:=H.starts c)).mpr ⟨le_rfl,by omega⟩).2.1
  have len : 10*a.length ≤ H.width := mark.start
  have pos := ((nextRoots T hn).primitive _ mark.root).length_pos
  change π < π+(H.lo (H.starts c)-c)+10*a.length ∧
    π+(H.lo (H.starts c)-c)+10*a.length ≤ π+(H.hi (H.starts c)-c)
  unfold Grid.hi
  omega
end Hub.CyclicMark

namespace Track.Records
variable (h : Records g A) (ix : Index (nextRoots T hn) N p O) [fw : Directed ix]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (src : U <+: O.w) (bit : z ∈ active N (Incoming.solve A n))
    (face : LeftFace T hn O Y z σ c π d)
    (single : SingleFace T hn O (g.v (patch z false true false)) z π)
    (stream : Stream32 T hn W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (mark : CyclicMark T hn W a P Q i) (hw : Primitive W)
    (num : 4 ≤ (mark.sheet F.length).whole c d)
include h ix fw tg src bit face single stream eq lo hi mark hw num

/-- The next site is forced already by the *first separator* in the
common prefix, even if the remaining part of this mark is invisible. -/
theorem soft_reader (hf : Records f B) (iy : Index (nextRoots T hn) M q O') [fy : Directed iy]
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (test : Incoming.ZeroTest B n) (pre : U <+: O'.w)
    (fit : mark.pinEnd F.length c π ≤ U.length) :
    On M (z+1) ∧ (O'.s (z+1)).start < mark.pinEnd F.length c π ∧
      (U.length ≤ π+(d-c) → U.length < (O'.s (z+1)).stop) := by
  obtain ⟨on,win⟩ := mem_active.mp bit
  obtain ⟨L,b,J,R,ex,root,per,old,two⟩ := face.soft_pair eq mark (by omega)
  have first : (L++ten b).length = mark.pinEnd F.length c π := by
    rw [List.length_append,ten,length_flatten_replicate,old,per];rfl
  have start : π ≤ L.length := (Nat.le_add_right _ _).trans old.ge
  have ex' : O.w = L++ten b++(J++ten b++R) := by simp only [ex,List.append_assoc]
  have common : L++ten b <+: O'.w :=
    (List.prefix_of_prefix_length_le (show L++ten b <+: O.w from ⟨_,ex'.symm⟩)
      src (first.le.trans fit)).trans pre
  obtain ⟨S,ey⟩ := common
  have forced : ¬(On M (z+1) → (L++ten b).length ≤ (O'.s (z+1)).start) := by
    intro later
    have off := h.transfer_last hf ix iy tg tf test on ex ey.symm root root
      (face.old.trans start) (fun alt => two.trans
        (face.soft_two_inner eq mark ix on stream hw lo hi num alt))
      later (.inr (single.kept ex' start))
    exact Bool.noConfusion (off.symm.trans win)
  have live' : On M (z+1) := of_not_not (fun no => forced (fun on => (no on).elim))
  have early := lt_of_not_ge (fun bad => forced (fun _ => bad))
  refine ⟨live',early.trans_eq first,?_⟩
  intro endp
  have visible := (mark.pin_before (π:=π) (by omega : 1 ≤ (mark.sheet F.length).whole c d)).1.trans_le fit
  obtain ⟨on',_,_,absorb⟩ := ix.grid_prefix iy on pre src face.old face.absorbed visible
  have sub := face.slice.of_prefix (e:=c+(U.length-π)) pre src (by omega) (by omega) (by omega)
  have exit := iy.grid_exit on' live' (by omega) absorb sub stream eq lo (by omega)
  omega

/-- If three marks entered the fixed operand, the second and the third
would lie in one current reading. -/
theorem soft_full [Burnside253.Paths.Hub.Stable T] (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) :
    U.length < mark.cellEnd F.length c π 2 := by
  by_contra! fit
  obtain ⟨M,q,O',B,f,iy,ew,hf,tf,front,test⟩ := front_fixed hn fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  rw [word] at pre
  let H := mark.sheet F.length
  change 4 ≤ H.whole c d at num
  change π+(H.hi (H.starts c+2)-c) ≤ U.length at fit
  unfold Grid.whole at num
  obtain ⟨_,lc,rc⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+2)).mpr
    ⟨by omega,by omega⟩
  have first := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+1)).mpr
    ⟨by omega,by omega⟩
  have adj : H.hi (H.starts c) ≤ H.lo (H.starts c+1) := next_cell H _
  have nxt : H.hi (H.starts c+1) ≤ H.lo (H.starts c+2) := next_cell H _
  have mid : H.lo (H.starts c+1) ≤ H.hi (H.starts c+1) := Nat.le_add_right _ _
  have last : H.lo (H.starts c+2) ≤ H.hi (H.starts c+2) := Nat.le_add_right _ _
  have pin := mark.pin_before (π:=π) (by change 1 ≤ H.whole c d;unfold Grid.whole;omega :
    1 ≤ (mark.sheet F.length).whole c d)
  have low : mark.pinEnd F.length c π ≤ π+(H.hi (H.starts c)-c) := pin.2
  obtain ⟨live',early,_⟩ := h.soft_reader ix tg src bit face single stream eq lo hi mark hw
    num hf iy tf test pre (by omega)
  obtain ⟨on,_,_,absorb⟩ := ix.grid_prefix iy (mem_active.mp bit).1 pre src face.old
    face.absorbed (by have := pin.1;omega)
  have sub := face.slice.of_prefix pre src (lc.trans last) rc fit
  have late := iy.soft_start (j:=H.starts c+1) on live' (by omega) absorb sub stream eq
    lo (rc.trans hi) mark hw first.2.1 le_rfl
  exact (early.trans_le (low.trans (Nat.add_le_add_left (Nat.sub_le_sub_right adj c) π))).not_ge late.le

end Track.Records
end Burnside253.Paths
end

-- Burnside253/SideFaceClips
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Longest initial and final intersections with either actual marking.
All endpoints of the arm and its clips are in output coordinates.
An old position corresponding to t in [c,d] is s+(t-c). -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k c d s b e i l r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {P Q a F G W X U Z : Wd m}

structure ArmClips (D : Roots (Fin m × Bool)) (O X : Wd m) (c s d b e : ℕ) : Prop where
  out : c ≤ b ∧ b ≤ d
  inn : c ≤ e ∧ e ≤ d
  left : c < b → ∃ i j, eitherMark D O X i j ∧ i ≤ s ∧ s+(b-c) ≤ j
  right : e < d → ∃ i j, eitherMark D O X i j ∧ i ≤ s+(e-c) ∧ s+(d-c) ≤ j
  early : ∀ i j, eitherMark D O X i j → i ≤ s → s+(b-c) < j → b = d
  late : ∀ i j, eitherMark D O X i j → s+(d-c) ≤ j → i < s+(e-c) → e = c
  cover : b < e → ∀ i j, eitherMark D O X i j → j ≤ s+(b-c) ∨ s+(e-c) ≤ i

private theorem source_short {Z : Wd m} (sl : GridSlice Z Y.w c s d)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (mk : Marks.marked (nextRoots T one).family Z l r) :
    l ≤ s ∨ s+(d-c) ≤ r := by
  obtain ⟨x,hit,rfl,rfl⟩ := mk
  have good := Marks.mem_iff.mp hit
  by_contra! inside
  have small := sl.short stream eq lo hi good.current good.run.toReads inside.1.le inside.2.le
  have big := good.long
  have := x.line.pos
  omega

private theorem widest (pred : ℕ → Prop) (n : ℕ) :
    ∃ l, l ≤ n ∧ (0 < l → pred l) ∧ ∀ k, k ≤ n → pred k → k ≤ l := by
  classical
  let l := Nat.findGreatest pred n
  refine ⟨l,Nat.findGreatest_le _,fun pos => Nat.findGreatest_of_ne_zero
    (P:=pred) (n:=n) rfl pos.ne',?_⟩
  intro k le ok
  by_contra! bad
  exact Nat.findGreatest_is_greatest (P:=pred) bad le ok

theorem GridSlice.arm_clips (sl : GridSlice O.w Y.w c s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-c) ≤ U.length)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length) :
    ∃ b e, ArmClips (nextRoots T one) O.w X c s d b e := by
  have cd := sl.order
  let mark := eitherMark (nextRoots T one) O.w X
  have both (i j : ℕ) (hit : mark i j) : i ≤ s ∨ s+(d-c) ≤ j := by
    rcases hit with m|m
    · exact source_short sl stream eq lo hi m
    exact source_short (sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src cd le_rfl fit)
      stream eq lo hi m
  obtain ⟨l,lh,ll,lm⟩ := widest (fun w => ∃ i j, mark i j ∧ i ≤ s ∧ s+w ≤ j) (d-c)
  obtain ⟨r,rh,rr,rm⟩ := widest
    (fun w => ∃ i j, mark i j ∧ i ≤ s+(d-c-w) ∧ s+(d-c) ≤ j) (d-c)
  have left (i j : ℕ) (hit : mark i j) (start : i ≤ s) (endp : s+l < j) :
      c+l = d := by
    by_contra h
    have := lm (l+1) (by clear ll rr;omega) ⟨i,j,hit,start,by clear ll rr;omega⟩
    omega
  have right (i j : ℕ) (hit : mark i j) (endp : s+(d-c) ≤ j)
      (start : i < s+(d-r-c)) : d-r=c := by
    by_contra h
    have := rm (r+1) (by clear ll rr;omega) ⟨i,j,hit,by clear ll rr;omega,endp⟩
    omega
  refine ⟨c+l,d-r,⟨by clear ll rr;omega,by clear ll rr;omega⟩,⟨by clear ll rr;omega,by clear ll rr;omega⟩,?_,?_,?_,right,?_⟩
  · intro pos
    rw [Nat.add_sub_cancel_left]
    exact ll (by omega)
  · intro pos
    rw [show d-r-c=d-c-r by omega]
    exact rr (by omega)
  · rw [Nat.add_sub_cancel_left]
    exact left
  · intro separate i j hit
    by_contra! bad
    rcases both _ _ hit with h|h
    · have := left _ _ hit h (by omega)
      omega
    · have := right _ _ hit h bad.2
      omega

end Burnside253.Paths.Track
end

-- Burnside253/SideGridResidual
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Record the exact endpoints of the type-two seam. The maximal
extension follows the proof of WindowTurn.residual_seam. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {d₁ d₂ d₃ e₁ e₂ e₃ S : Wd m} {D' : RankData m}
theorem grid_residual (hn : 150 ≤ n) (sel : D'.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D').toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : n*a.length ≤ U.length+72*a.length)
    (eq : U++S = (List.replicate n a).flatten)
    (cut : ((setData T D').toTower.ctxS (k+1) 10).Type2 P Q (invRev S) L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (len : 11*a.length ≤ G.length) :
    Seam (nextRoots T (by omega)) L (d₃++G++e₃) R := by
  have pos : 1 ≤ n := by omega
  have ha := (at_root sel pos).mpr rt
  have ax := selected_axioms pos sel
  have hc : ((setData T D').toTower.ctxS (k+1) 10).IsCompl a U (invRev S) :=
    ⟨S,eq,(TowerGlue.winv_linv _).symm⟩
  have size := congrArg List.length eq
  rw [List.length_append,length_flatten_replicate] at size
  have size' := congrArg List.length cut.hv
  rw [FreeGroup.invRev_length,List.length_append,List.length_append] at size'
  have base : d₂++G++(e₁++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  have fv : FracPower (invRev a) G := ⟨n,d₂,_,base⟩
  obtain ⟨X,A,B,Y,hp,hq,hm⟩ := extend_occ ((setData T D').toTower.ctxS (k+1) 10)
    (L++d₃) G (e₃++R) ⟨_,(at_root sel pos).mpr (rt.inverse le_rfl),fv⟩
  obtain ⟨b,hb,fr⟩ := hm.1
  obtain ⟨N,pref,suff,fg,_⟩ := align pos (rt.inverse le_rfl)
    ((at_root sel pos).mp hb) base (by rw [FreeGroup.invRev_length];omega) fr
  have l : 10*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn; omega
  have u : U.length < n*a.length := by have := rt.prim.length_pos;omega
  rw [← TowerGlue.winv_linv a] at pref suff
  rw [← TowerGlue.winv_linv U] at suff
  rw [← setData_Can_of_le T D' le_rfl] at can
  have la := ax.cost_left ha can occ hc l u cut ⟨X,hp.symm⟩ pref
  have lb := ax.cost_right ha can occ hc l u cut ⟨Y,hq.symm⟩ suff
  change A.length < 10*a.length at la
  change B.length < 10*a.length at lb
  obtain ⟨z,cz,per,run⟩ := run_of_maxOcc (nextRoots_ctx T D' pos sel) hm
    ((at_root sel pos).mpr (rt.inverse le_rfl)) fg
  rw [FreeGroup.invRev_length] at per
  have ld := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  rw [← nextRoots_eq T D' pos sel] at ld re
  refine .inr ⟨d₃,G,e₃,rfl,ld,re,
      z,X.length,X.length+(A++G++B).length,cz,?_,?_,?_,by rwa [per],?_⟩
  · have word : L++(d₃++G++e₃)++R = X++(A++G++B)++Y := by
      rw [← List.append_assoc L (d₃++G),List.append_assoc _ e₃ R,hq,← List.append_assoc L d₃,hp]
      simp only [List.append_assoc]
    rw [word];exact run
  · have := congrArg List.length hp
    simp only [List.length_append] at this
    omega
  · have := congrArg List.length hp
    simp only [List.length_append] at this ⊢
    omega
  · simp only [List.length_append]
    omega



theorem grid_fit (h : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Side A) :
    Fits (nextRoots T one).set 20 A := by
  rw [nextRoots_eq T (withRoots T) one rfl]
  exact side_fit one rfl h

theorem grid_type2 (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q V L d₁ d₂ d₃ G e₁ e₂ e₃ R) :
    GridSpans T (by omega) P U Q a (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have ld := grid_fit (one:=pos) (A:=d₃) ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := grid_fit (one:=pos) (A:=e₃) ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  have res := cut.hres
  change (setData T (withRoots T)).can k _ = _ at res
  rw [setData_can_of_le T (withRoots T) le_rfl] at res
  refine ⟨L,d₃++G++e₃,R,by rw [res];simp only [List.append_assoc],
    ⟨_,cut.hL.symm⟩,⟨_,cut.hR.symm⟩,?_,d₃,G,e₃,rfl,
    NoRigid.side ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩,?_,
    NoRigid.side ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩,
    fun _ => ⟨d₁,cut.hL,grid_fit ⟨_,_,_,cut.triD,.inl rfl⟩⟩,
    fun _ => ⟨e₂,cut.hR,grid_fit ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩⟩,?_,?_⟩
  · have sub : G <:+: V := ⟨d₂,e₁,cut.hv.symm⟩
    rcases hv with eq|eq
    · rcases le_total (11*a.length) G.length with len|len
      · have e : V = invRev (invRev V) := FreeGroup.invRev_invRev.symm
        rw [e] at cut
        exact grid_residual hn sel rt can occ long eq cut len
      have pref : V <+: (List.replicate n (invRev a)).flatten :=
        ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
      have mid : Fits (nextRoots T pos).set 22 G := by
        apply fragment_fit (by decide) (show invRev a ∈ (nextRoots T pos).set from rt.inverse le_rfl)
          (show FracPower (invRev a) G from ⟨n,sub.trans pref.isInfix⟩)
        rw [FreeGroup.invRev_length];omega
      exact .of_three ld mid re
    have mid := (remainder pos sel rt pre small eq).infix sub
    rw [← nextRoots_eq T (withRoots T) pos sel] at mid
    exact .of_three ld mid re
  · have sub : G <:+: V := ⟨d₂,e₁,cut.hv.symm⟩
    rcases hv with eq|eq
    · have pref : V <+: (List.replicate n (invRev a)).flatten :=
        ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
      intro Z
      exact NoRigid.periodic (show invRev a ∈ (nextRoots T pos).set from rt.inverse le_rfl)
        ⟨n,sub.trans pref.isInfix⟩
    intro Z
    exact NoRigid.periodic (show a ∈ (nextRoots T pos).set from rt)
      ⟨i,sub.trans ((show V <:+ U from ⟨_,eq.symm⟩).isInfix.trans pre.isInfix)⟩
  swap
  · intro far
    rcases hv with eq|eq
    swap
    · rw [eq,List.length_append,length_flatten_replicate] at far
      omega
    have pref : V <+: (List.replicate n (invRev a)).flatten :=
      ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
    have fr : FracPower (invRev a) V := ⟨n,pref.isInfix⟩
    have l := grid_fit (one:=pos) (A:=d₂) ⟨_,_,_,cut.triD,.inr (.inl rfl)⟩
    have r := grid_fit (one:=pos) (A:=e₁) ⟨_,_,_,cut.triE,.inl rfl⟩
    rw [cut.hv] at fr
    have dl := l _ (rt.inverse le_rfl) _ (List.infix_refl _)
      (Sec72.fracPower_infix fr (List.infix_append_left.trans List.infix_append_left))
    have er := r _ (rt.inverse le_rfl) _ (List.infix_refl _)
      (Sec72.fracPower_infix fr List.infix_append_right)
    have len := congrArg List.length eq
    rw [List.length_append,FreeGroup.invRev_length,length_flatten_replicate,cut.hv,
      List.length_append,List.length_append] at len
    rw [FreeGroup.invRev_length] at dl er
    exact ⟨⟨d₁,cut.hL,grid_fit ⟨_,_,_,cut.triD,.inl rfl⟩⟩,
      ⟨e₂,cut.hR,grid_fit ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩⟩,
      ld,re,Sec72.fracPower_infix fr (List.infix_append_right.trans List.infix_append_left),
      by omega⟩
  intro narrow
  rcases hv with eq|eq
  · have pref : V <+: (List.replicate n (invRev a)).flatten :=
      ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
    have fr : FracPower (invRev a) V := ⟨n,pref.isInfix⟩
    have l := grid_fit (one:=pos) (A:=d₂) ⟨_,_,_,cut.triD,.inr (.inl rfl)⟩
    have r := grid_fit (one:=pos) (A:=e₁) ⟨_,_,_,cut.triE,.inl rfl⟩
    rw [cut.hv] at fr
    have dl := l _ (rt.inverse le_rfl) _ (List.infix_refl _)
      (Sec72.fracPower_infix fr (List.infix_append_left.trans List.infix_append_left))
    have er := r _ (rt.inverse le_rfl) _ (List.infix_refl _)
      (Sec72.fracPower_infix fr List.infix_append_right)
    have mid := narrow _ (rt.inverse le_rfl) G
      (List.infix_append_right.trans List.infix_append_left)
      (Sec72.fracPower_infix fr (List.infix_append_right.trans List.infix_append_left))
    have len := congrArg List.length eq
    rw [List.length_append,FreeGroup.invRev_length,length_flatten_replicate,cut.hv,
      List.length_append,List.length_append] at len
    rw [FreeGroup.invRev_length] at dl er mid
    omega
  rw [eq,List.length_append,length_flatten_replicate]
  omega

end Burnside253.Paths.Track
end

-- Burnside253/SideGridTail
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The absorption and literal cases of product preparation. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {Y : Wd m}

theorem grid_empty {q : ℕ} : Fits (nextRoots T one).set q [] := by
  intro b _ R sub _
  have := sub.length_le
  rw [List.length_nil] at this
  omega

theorem grid_tail (pos : 1 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (small : U.length ≤ n*a.length + 11*a.length)
    (cost : n*a.length ≤ U.length + 49*a.length)
    (res : T.can k (P++V++Q) = L++(A++B)++Y) (tail : TurnTail n 10 a U Q Y)
    (left : L <+: P) (fit : Fits (nextRoots T pos).set 40 (A++B))
    (fa : NoRigid (nextRoots T pos) A) (fb : NoRigid (nextRoots T pos) B)
    (pl : A ≠ [] → ∃ D, P=L++D ∧ Fits (nextRoots T pos).set 20 D) :
    GridSpans T pos P U Q a (T.can k (P++V++Q)) := by
  rcases tail_split249 pos rfl rt can occ pre large hv res tail with (s|⟨W,e,sw,f⟩)|⟨W,e,h⟩
  · exact ⟨L,A++B,Y,res,left,s,.of_fit (fit.mono (by decide)),
      A,B,[],by rw [List.append_nil],fa,fb,NoRigid.nil,pl,fun f => False.elim (f rfl),fun _ => by omega, fun h => False.elim (by omega)⟩
  · rw [← nextRoots_eq T (withRoots T) pos rfl] at f
    have fw : FracPower a W := ⟨i,sw.isInfix.trans pre.isInfix⟩
    have nw : NoRigid (nextRoots T pos) W := by
      intro G;exact NoRigid.periodic (show a ∈ (nextRoots T pos).set from rt) fw
    exact ⟨L,A++B++W,Q,by rw [res,e];simp only [List.append_assoc],left,List.suffix_refl _,
      .of_fit ((fit.append f).mono (by decide)),A,B,W,rfl,fa,fb,nw,pl,
      fun _ => ⟨[],by simp,grid_empty⟩,fun _ => by omega, fun h => False.elim (by omega)⟩
  · have f := remainder (D:=withRoots T) pos rfl rt pre small e
    rw [← nextRoots_eq T (withRoots T) pos rfl] at f
    have fw : FracPower a W := ⟨i,(show W <:+ U from ⟨_,e.symm⟩).isInfix.trans pre.isInfix⟩
    apply GridSpans.single cost (.of_fit (f.mono (by decide))) _ (res.trans h)
    intro G;exact NoRigid.periodic (show a ∈ (nextRoots T pos).set from rt) fw

theorem grid_forms (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V) :
    GridSpans T (by omega) P U Q a (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have high := Nat.mul_le_mul_right a.length hn
  by_cases cost : n*a.length ≤ U.length + 49*a.length
  swap
  · have bad := lt_of_not_ge cost
    have eq : U++invRev V = (List.replicate n a).flatten := by
      rcases hv with eq|eq
      · exact eq
      rw [eq,List.length_append,length_flatten_replicate] at bad;omega
    have ready : Ready T (withRoots T) P U Q a (invRev V) :=
      ⟨can,rt,occ,eq,by omega,by omega⟩
    obtain ⟨X,B,Z,_,L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,_,_,cut,_⟩ := ready.exists_corresponding sel
    rw [FreeGroup.invRev_invRev] at cut
    exact grid_type2 hn rt can occ pre long small hv cut
  have h3 := selected_ih3 T (withRoots T) pos sel
  have ha := (at_root sel pos).mpr rt
  have old : P++U++Q ∈ (setData T (withRoots T)).Can k := by
    rw [setData_Can_of_le T (withRoots T) le_rfl];exact can
  have large : 10*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn;omega
  have cuts := (setData T (withRoots T)).lemma_4_25_i_gen (i:=k) (by simp) h3
    ((setData T (withRoots T)).toTower.sideFree_zero k h3) (by omega) ha old
    (fun L c h f => by
      have := (occ.2 [c] [] L Q h (by simp) ⟨a,ha,by simpa using f⟩).1
      contradiction)
    (fun R c h f => by
      have := (occ.2 [] [c] P R (by simp) h ⟨a,ha,by simpa using f⟩).2
      contradiction) pre large hv
  rcases cuts with ⟨L,D₁,D₂,D₃,W,E₁,E₂,E₃,R,h⟩|⟨L,D₁,H,E₃,Z,h⟩|⟨L,E₃,Z,h⟩
  · exact grid_type2 hn rt can occ pre long small hv
      ⟨h.hL,h.hR,h.hv,h.hres,h.hne,h.triD,h.triE⟩
  · obtain ⟨D₂,D₃,t,td,eq⟩ := h.triD
    obtain ⟨E₁,E₂,te⟩ := h.triE
    have d := grid_fit (one:=pos) (A:=D₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
    have e := grid_fit (one:=pos) (A:=E₃) ⟨_,_,_,te,.inr (.inr rfl)⟩
    have sub : H <:+: D₃ := ⟨[],t,by simp [eq]⟩
    have s := d.infix sub
    have res := h.hres
    change (setData T (withRoots T)).can k _ = _ at res
    rw [setData_can_of_le T (withRoots T) le_rfl,List.append_assoc L H E₃] at res
    exact grid_tail pos rt can occ pre large hv small cost res h.tail ⟨_,h.hL.symm⟩
      (s.append e) (NoRigid.infix (NoRigid.side ⟨_,_,_,td,.inr (.inr rfl)⟩) sub)
      (NoRigid.side ⟨_,_,_,te,.inr (.inr rfl)⟩)
      (fun _ => ⟨D₁,h.hL,grid_fit ⟨_,_,_,td,.inl rfl⟩⟩)
  · obtain ⟨E₁,E₂,te⟩ := h.triE
    have e := grid_fit (one:=pos) (A:=E₃) ⟨_,_,_,te,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T (withRoots T)).can k _ = _ at res
    rw [setData_can_of_le T (withRoots T) le_rfl] at res
    exact grid_tail (A:=[]) (B:=E₃) pos rt can occ pre large hv small cost
      (by rw [List.nil_append]; exact res) h.tail h.hL
      (by rw [List.nil_append]; exact e.mono (by decide)) NoRigid.nil
      (NoRigid.side ⟨_,_,_,te,.inr (.inr rfl)⟩) (fun f => False.elim (f rfl))

theorem grid_turn (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (hv : TurnCompl n a U V) :
    GridSpans T (by omega) P U Q a (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have hp := rt.prim.length_pos
  rcases le_or_gt U.length (n*a.length + 11*a.length) with small|big
  · exact grid_forms hn rt can occ pre long small hv
  rcases hv with eq|eq
  · have := congrArg List.length eq
    rw [List.length_append,length_flatten_replicate] at this
    omega
  rw [eq] at can occ pre big upper
  simp only [List.length_append,length_flatten_replicate] at big upper
  have p : V <+: (List.replicate i a).flatten := by
    obtain ⟨Z,e⟩ := pre.trans (TowerFull.pow_prefix_le (Nat.le_add_left i n))
    rw [flatten_replicate_add,List.append_assoc] at e
    exact ⟨Z,List.append_cancel_left e⟩
  have tenV := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
    p (by rw [length_flatten_replicate];omega)
  have old := (erase_old pos sel rt can tenV).1
  rw [T.ih6 k le_rfl _ old]
  obtain ⟨x,cx,per,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) pos sel)
    occ ((at_root sel pos).mpr rt) (show FracPower a _ from ⟨i,pre.isInfix⟩)
  have short := erase_run (d:=n) run (by rw [length_flatten_replicate,per])
  have seam : Seam (nextRoots T pos) P V Q :=
    .inr ⟨[],V,[],by simp,grid_empty,grid_empty,x,_,_,cx,short,by simp,by simp,by omega,by omega⟩
  apply GridSpans.single (by rw [eq,List.length_append,length_flatten_replicate];omega) seam _ rfl
  intro M;exact NoRigid.periodic (show a ∈ (nextRoots T pos).set from rt) ⟨i,p.isInfix⟩

end Burnside253.Paths.Track
end

-- Burnside253/SideShape
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Five consecutive rigid cells cannot be covered by two short arms
and a prepared seam. First force the entire seam into the copy. Its
narrowness then activates the two guards exactly when required. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
variable {m n k j r s c w : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O Y : Config m} {S : Finset ℕ}
    {U M V W F G X Z A B C P Q : Wd m}

theorem ClearCopy.gridSlice (cp : ClearCopy O Y S j c w s) :
    GridSlice O.w Y.w c s (c+w) := by
  refine ⟨Nat.le_add_right _ _,cp.bound.le,?_,?_⟩
  · rw [Nat.add_sub_cancel_left];exact cp.oldBound.le
  · rw [Nat.add_sub_cancel_left]
    exact fun i hi => (cp.at_pos i hi.le).symm

/-- No one part of the seam can enclose a full copied cell. -/
theorem NoRigid.five (h : NoRigid (nextRoots T hn) A)
    (word : O.w = P++A++Q)
    (cp : ClearCopy O Y S j (F.length+r+2*W.length) (5*W.length) s)
    (eq : Y.w = F++ten W++G) (hp : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (i : ℕ) (lt : i < 5) (lo : P.length ≤ s+i*W.length) :
    P.length+A.length < s+i*W.length+W.length := by
  by_contra! hi
  have cells := nine_shifts F G W hp phase
  unfold ten at eq
  rw [←eq] at cells
  have fit := Nat.mul_le_mul_right W.length (show i ≤ 4 by omega)
  obtain ⟨t,l,u,lit⟩ := cp.gridSlice.literal cells (List.infix_refl _)
    (j:=i+2) (by change i+2<9;omega)
    (by simp only [Grid.lo,shifts,Nat.add_mul];omega)
    (by simp only [Grid.hi,Grid.lo,shifts,Nat.add_mul];omega)
  simp only [Grid.hi,Grid.lo,shifts,Nat.add_mul,List.length_rotate] at l u
  have sub : Transport.part O.w P.length (P.length+A.length) = A := by
    rw [Transport.part,Nat.add_sub_cancel_left,word,List.append_assoc,List.drop_left,List.take_left]
  apply h rigid
  rw [← lit,Transport.part,Nat.add_sub_cancel_left,
    Transport.phase_eq O.w (show P.length ≤ t by omega)
      (show t+(W.rotate r).length ≤ P.length+A.length by rw [List.length_rotate];omega),sub]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem GridShape.impossible (shape : GridShape T hn X Z U M V)
    (word : O.w = U++M++V)
    (cp : ClearCopy O Y S j (F.length+r+2*W.length) (5*W.length) s)
    (eq : Y.w = F++ten W++G) (hp : 0 < W.length) (phase : r ≤ W.length)
    (stream : Stream32 T hn W) (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (left : U.length < s+2*W.length ∧ (GridGuard T hn X U → U.length < s+W.length))
    (right : V.length < O.w.length-(s+5*W.length)+2*W.length ∧
      (GridGuard T hn (invRev Z) (invRev V) → V.length < O.w.length-(s+5*W.length)+W.length)) :
    False := by
  obtain ⟨A,B,C,parts,ha,hb,hc,guard⟩ := shape
  have cutA := ha.five (P:=U) (Q:=B++C++V) (by simp only [word,parts,List.append_assoc])
    cp eq hp phase rigid
  have cutB := hb.five (P:=U++A) (Q:=C++V) (by simp only [word,parts,List.append_assoc])
    cp eq hp phase rigid
  have cutC := hc.five (P:=U++A++B) (Q:=V) (by simp only [word,parts,List.append_assoc])
    cp eq hp phase rigid
  simp only [List.length_append] at cutB cutC
  have width := congrArg List.length parts
  have total := congrArg List.length word
  simp only [List.length_append] at width total
  have old := cp.oldBound
  have l := left.1
  have r' := right.1
  have lo : s < U.length := by
    by_contra! bad
    have ea := cutA 0 (by decide) (by omega)
    have eb := cutB 1 (by decide) (by omega)
    have ec := cutC 2 (by decide) (by omega)
    omega
  have hi : U.length+M.length < s+5*W.length := by
    by_contra! bad
    have ea := cutA 2 (by decide) l.le
    have eb := cutB 3 (by decide) (by omega)
    have ec := cutC 4 (by decide) (by omega)
    omega
  have small := cp.gridSlice.narrow word stream eq (by omega) (by omega) lo.le (by omega)
  obtain ⟨gl,gr⟩ := guard small
  have endA : U.length+A.length < s+2*W.length := by
    by_cases nil : A = []
    · simpa [nil] using l
    have := left.2 (gl nil)
    have ea := cutA 1 (by decide) (by omega)
    omega
  have endB := cutB 2 (by decide) endA.le
  by_cases nil : C = []
  · rw [nil,List.length_nil] at width
    omega
  have := right.2 (gr nil)
  have endC := cutC 3 (by decide) (by omega)
  omega

end Burnside253.Paths.Track
end

-- Burnside253/SoftRawFlat
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Two initial separators give independence of both rows of the
left-hand site from its right neighbour, even when the latter is absent. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Cube (patch)
variable {m n k N i z f c d π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {D : RankData m}
    {P Q a F G W : Wd m}

theorem LeftFace.return_flat (h : LeftFace T one O Y z f c π d)
    (eq : Y.w = F++ten W++G) (mark : CyclicMark T one W a P Q i)
    (g : Cube T D one N p O) (ix : Index (nextRoots T one) N p O) [Directed ix] (on : On N z)
    (stream : Stream32 T one W) (hw : Primitive W)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (num : 4 ≤ (mark.sheet F.length).whole c d) :
    ∀ l s, g.w (patch z l s false) z = g.w (patch z l s true) z := by
  obtain ⟨L,b,M,R,e,root,_,left,right⟩ := h.soft_pair eq mark (by omega)
  exact g.barrier_flat on e root root (h.old.trans (by omega))
    (fun after => right.trans (h.soft_two_inner eq mark ix on stream hw lo hi num after))

end Burnside253.Paths.Track
end

-- Burnside253/GridShort211
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A prepared seam with a long central periodic fragment covers
less than two cells. Translating that fragment by one cell in either
direction leaves at most ten periods in the two free shoulders. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open FreeGroup (invRev)
variable {m n k j r s c w d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O Y : Config m} {S : Finset ℕ}
    {U M V W F G X Z A B C P Q a : Wd m}

theorem GridSlice.long_seam (sl : GridSlice O.w Y.w c s d)
    (word : O.w = U++(A++B++C)++V) (eq : Y.w = F++ten W++G)
    (hw : Primitive W) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (st : s ≤ U.length) (en : U.length+(A++B++C).length ≤ s+(d-c))
    (fa : Fits (nextRoots T hn).set 20 A) (fc : Fits (nextRoots T hn).set 20 C)
    (rt : Selection.Root T k a) (fb : FracPower a B)
    (large : 28*a.length < B.length) :
    (A++B++C).length < 2*W.length := by
  obtain ⟨x,px,whole⟩ := ten_reads hw F G
  have cells := nine_shifts F G W hw.length_pos phase
  unfold ten at eq
  rw [←eq] at whole cells
  have first := sl.order
  simp only [List.length_append] at en ⊢
  have period (i : ℕ) (low : U.length ≤ i)
      (high : i+W.length < U.length+A.length+B.length+C.length) :
      O.w[i]? = O.w[i+W.length]? := by
    have p := sl.copy (i-s) (by omega)
    have q := sl.copy (i-s+W.length) (by omega)
    rw [←Nat.add_assoc,Nat.add_sub_of_le (show s ≤ i by omega)] at q
    rw [Nat.add_sub_of_le (show s ≤ i by omega),whole.at_pos _ (by omega) (by omega)] at p
    rw [←Nat.add_assoc c,whole.at_pos _ (by omega) (by omega),← px,x.periodic,px] at q
    exact p.trans q.symm
  obtain ⟨i,line⟩ := (frac_iff rt.prim (U++A) B (C++V)).mp fb
  have cy : (nextRoots T hn).family.current (lineOf a rt.prim i) := ⟨a,rt,i,rfl⟩
  have rd : Reads O.w (lineOf a rt.prim i) (U.length+A.length)
      (U.length+A.length+B.length) := by
    rw [word]
    simpa only [List.append_assoc,List.length_append] using line
  obtain ⟨y,cy,py,rd⟩ : ∃ y, (nextRoots T hn).family.current y ∧ y.p=a.length ∧
      Reads O.w y (U.length+A.length) (U.length+A.length+B.length) :=
    ⟨_,cy,rfl,rd⟩
  have py0 := y.pos
  have wide : B.length < W.length + y.p := by
    obtain ⟨z,cz,pz,seen⟩ := sl.transfer cy rd (by omega) (by omega)
    have ov := seen.common whole (l:=c+(U.length+A.length-s))
      (r:=c+(U.length+A.length+B.length-s)) le_rfl (by omega) le_rfl (by omega)
    by_contra! bad
    have same : z=x := eq_of_sum ov (by omega)
    subst z
    apply cells.not_line rigid (i:=0) (by change 0 < 9;decide) cz whole
    · simp only [Grid.lo,shifts];omega
    · simp only [Grid.hi,Grid.lo,shifts];omega
  have source := sl.oldBound
  have left : A.length ≤ 10*y.p ∨ A.length+B.length ≤ W.length+10*y.p := by
    by_contra! bad
    let l := max U.length (U.length+A.length-W.length)
    let h := min (U.length+A.length) (U.length+A.length+B.length-W.length)
    have step : l+10*y.p < h := by unfold l h;omega
    obtain ⟨z,cz,pz,same⟩ := (nextRoots T hn).translate cy W.length 0
    have seen : Reads O.w z l h := by
      refine ⟨by omega, by unfold h;omega,?_⟩
      intro t low high
      unfold l at low
      unfold h at high
      have sh := same t
      rw [Nat.zero_add,Nat.add_comm] at sh
      rw [period _ (by omega) (by omega),rd.at_pos _ (by omega) (by omega),sh]
    rw [word] at seen
    have bound := inside fa cz (show Reads (U++A++(B++C++V)) z l h from by
      simpa only [List.append_assoc] using seen)
    unfold l h at *
    omega
  have right : C.length ≤ 10*y.p ∨ B.length+C.length ≤ W.length+10*y.p := by
    by_contra! bad
    let l := max (U.length+A.length+B.length) (U.length+A.length+W.length)
    let h := min (U.length+A.length+B.length+C.length) (U.length+A.length+B.length+W.length)
    have step : l+10*y.p < h := by unfold l h;omega
    obtain ⟨z,cz,pz,same⟩ := (nextRoots T hn).translate cy 0 W.length
    have seen : Reads O.w z l h := by
      refine ⟨by omega, by unfold h;omega,?_⟩
      intro t low high
      unfold l at low
      unfold h at high
      have sh := same (t-W.length)
      rw [Nat.zero_add,Nat.add_sub_of_le (show W.length ≤ t by omega)] at sh
      have f := period (t-W.length) (by omega) (by omega)
      rw [Nat.sub_add_cancel (show W.length ≤ t by omega)] at f
      rw [←f,rd.at_pos _ (by omega) (by omega),sh]
    rw [word] at seen
    have bound := inside fc cz (show Reads (U++A++B++C++V) z l h from by
      simpa only [List.append_assoc] using seen)
    simp only [List.length_append] at bound
    unfold l h at *
    omega
  omega

/-- The ordinary two guards, or a long periodic middle and a guard
on either side. In the second case the other guard is redundant. -/
def GridShape211 (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z U M V : Wd m) : Prop :=
  GridShape T one X Z U M V ∨
    ∃ A B C a, M=A++B++C ∧ NoRigid (nextRoots T one) A ∧
      NoRigid (nextRoots T one) B ∧ NoRigid (nextRoots T one) C ∧
      Fits (nextRoots T one).set 20 A ∧ Fits (nextRoots T one).set 20 C ∧
      Selection.Root T k a ∧ FracPower a B ∧ 28*a.length < B.length ∧
      (GridNarrow T M → GridGuard T one X U ∨ GridGuard T one (invRev Z) (invRev V))

theorem GridShape211.impossible (shape : GridShape211 T hn X Z U M V)
    (word : O.w = U++M++V)
    (cp : ClearCopy O Y S j (F.length+r+2*W.length) (5*W.length) s)
    (eq : Y.w = F++ten W++G) (hw : Primitive W) (phase : r ≤ W.length)
    (stream : Stream32 T hn W) (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (left : U.length < s+2*W.length ∧ (GridGuard T hn X U → U.length < s+W.length))
    (right : V.length < O.w.length-(s+5*W.length)+2*W.length ∧
      (GridGuard T hn (invRev Z) (invRev V) → V.length < O.w.length-(s+5*W.length)+W.length)) :
    False := by
  have hp := hw.length_pos
  rcases shape with old_shape|⟨A,B,C,a,parts,ha,hb,hc,fa,fc,rt,fb,large,guard⟩
  · exact old_shape.impossible word cp eq hp phase stream rigid left right
  have cutA := ha.five (P:=U) (Q:=B++C++V) (by simp only [word,parts,List.append_assoc])
    cp eq hp phase rigid
  have cutB := hb.five (P:=U++A) (Q:=C++V) (by simp only [word,parts,List.append_assoc])
    cp eq hp phase rigid
  have cutC := hc.five (P:=U++A++B) (Q:=V) (by simp only [word,parts,List.append_assoc])
    cp eq hp phase rigid
  simp only [List.length_append] at cutB cutC
  have width := congrArg List.length parts
  have total := congrArg List.length word
  simp only [List.length_append] at width total
  have old := cp.oldBound
  have l := left.1
  have r' := right.1
  have lo : s < U.length := by
    by_contra! bad
    have ea := cutA 0 (by decide) (by omega)
    have eb := cutB 1 (by decide) (by omega)
    have ec := cutC 2 (by decide) (by omega)
    omega
  have hi : U.length+M.length < s+5*W.length := by
    by_contra! bad
    have ea := cutA 2 (by decide) l.le
    have eb := cutB 3 (by decide) (by omega)
    have ec := cutC 4 (by decide) (by omega)
    omega
  have small := cp.gridSlice.narrow word stream eq (by omega) (by omega) lo.le (by omega)
  have short := cp.gridSlice.long_seam (word.trans (by rw [parts])) eq hw phase rigid
    (by omega) (by omega) lo.le (by rw [←parts];omega) fa fc rt fb large
  rw [←parts] at short
  rcases guard small with a|a
  · have := left.2 a;omega
  have := right.2 a;omega

end Burnside253.Paths.Track
end

-- Burnside253/SoftRawReader
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! A request across an equal-period edge averages the two incoming
rows. Keeping both rows saves one period of total loss at a face. -/
namespace Burnside253.Incoming
open Descending Adaptive Paths
variable {A : Chain} {n : ℤ} {i : ℕ}

theorem Valid.accepted_raw (h : Valid A n) (lb : 191 ≤ n)
    (yes : allow A n Paths.zero i true true = true) :
    live A (i+1) ∧ ∃ b,
      if (entry A i).p ≤ (entry A (i+1)).p then
        147*((entry A (i+1)).p : ℤ) <
          (entry A (i+1)).F false false b + (entry A (i+1)).F true false b
      else ∃ l, 170*((entry A (i+1)).p : ℤ) < 2*(entry A (i+1)).F l false b := by
  rw [allow_zero] at yes
  split at yes
  · contradiction
  next active =>
    have live' : live A (i+1) := of_not_not (fun bad => active (.inl bad))
    refine ⟨live',?_⟩
    split at yes
    · contradiction
    change request n (walk A (i+1) true) 0 true = true at yes
    rw [walk_eq live'] at yes
    let c := atSite A (i+1) true
    have ok : c.t.Good n := pay_good h.toGood live' true
    have bound : 191*(c.t.p : ℤ) ≤ c.t.H n :=
      mul_le_mul_of_nonneg_right lb (Int.natCast_nonneg _)
    have ex : ∃ b, c.calc.pass n (phase c 0) true b = true := by
      by_contra! no
      change request n (c::_) 0 true = true at yes
      rw [request,Bool.eq_false_iff.mpr (no false),Bool.eq_false_iff.mpr (no true)] at yes
      simp at yes
    obtain ⟨b,test⟩ := ex
    refine ⟨b,?_⟩
    have raw (l : Bool) :
        c.t.F l false b = (entry A (i+1)).F l false b ∨
        85*(c.t.p : ℤ) < (entry A (i+1)).F l false b := by
      rcases pay_band A (i+1) true l false b with e|e
      · exact .inl e
      · exact .inr e.1
    split
    next small =>
      have le : c.a ≤ c.t.p := small
      obtain ⟨l,t⟩ := (Site.pass_iff _).mp test
      rw [Cell.calc,ite_eq_left le,mixed_R,Site.level,mixed_H] at t
      simp only [phase,le,↓reduceIte,BurnsideOdd.tm_zero,Bool.false_eq_true,
        show (mixed c.t).p = c.t.p+c.t.p from rfl,Nat.cast_add,Site.R,Bool.not_true] at t
      have s₀ := (ok.sum false true b).1
      have s₁ := (ok.sum true true b).1
      simp only [Bool.not_true] at s₀ s₁
      have total : 147*(c.t.p : ℤ) < c.t.F false false b + c.t.F true false b := by omega
      have close (u v : Bool) : (entry A (i+1)).F u false b <
          (entry A (i+1)).F v false b + 12*c.t.p :=
        (h.table _ live' false).small small b false u v
      change 147*(c.t.p : ℤ) < _
      have := close false true
      have := close true false
      rcases raw false with e|e <;> rcases raw true with f|f <;> omega
    next large =>
      have gt : ¬ c.a ≤ c.t.p := large
      obtain ⟨l,t⟩ := calc_to_row test
      refine ⟨l,?_⟩
      change 170*(c.t.p : ℤ) < _
      have sum := (ok.sum l true b).1
      simp only [phase,gt,Site.level,Site.R,↓reduceIte,Bool.not_true] at t sum
      rcases raw l with e|e <;> omega

theorem Valid.allow_far {e : ℕ} (h : Valid A n) (lb : 191 ≤ n)
    (smallGain : ∀ l b, 2*(entry A (i+1)).F l false b + e ≤
      2*(entry A (i+1)).F l false false + 42*((entry A (i+1)).p : ℤ))
    (yes : allow A n Paths.zero i true true = true) :
    live A (i+1) ∧
      if (entry A i).p ≤ (entry A (i+1)).p then
        105*((entry A (i+1)).p : ℤ) + e <
          (entry A (i+1)).F false false false + (entry A (i+1)).F true false false
      else ∃ l, 128*((entry A (i+1)).p : ℤ) + e < 2*(entry A (i+1)).F l false false := by
  obtain ⟨hi,b,wide⟩ := h.accepted_raw lb yes
  refine ⟨hi,?_⟩
  split at wide
  next le =>
    rw [ite_eq_left le]
    have := smallGain false b
    have := smallGain true b
    omega
  next gt =>
    rw [ite_eq_right gt]
    obtain ⟨l,w⟩ := wide
    have := smallGain l b
    exact ⟨l,by omega⟩

end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open Descending (Chain live entry site flat State SetB)
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Cube (patch)
variable {m n k N N' i j d r t π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {O O' Y : Config m} {P Q U U' X Z b c : Wd m}
    {A B : Chain} {g : Cube T D hn N p O} {f : Cube T D' hn N' p' O'}
local notation "cv" => T.toTower.cls k

variable {u v a e σ z c₀ w : ℕ} {V W F G R : Wd m} {H : Grid}

theorem Ordered.cost_side73 (ord : Ordered (nextRoots T hn) N p Y)
    (on : On N i) (after : On N j) (lt : i < j)
    (side : Geometry.Side (nextRoots T hn).family Y.w σ c₀)
    (stop : σ ≤ (Y.s i).stop) (large : 25*p j < (Y.s j).width) :
    c₀ < (Y.s j).start + 21*p j := by
  have gap := ((ord.bar _ on).contact (ord.bar _ after) (ord.lt _ _ on after lt)).2
  unfold Span.contact at gap
  obtain ⟨_,x,cx,px,run⟩ := ord.bar _ after
  by_contra! bad
  apply side x cx ((Y.s j).start+11*p j) ((Y.s j).start+11*p j) (by omega) (by omega)
  intro u hu
  exact run.at_pos _ (by omega) (by unfold Span.stop;omega)

theorem Ordered.equal_contact (ord : Ordered (nextRoots T hn) N p Y)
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

theorem Ordered.cost_equal (same : p i = p j) (ord : Ordered (nextRoots T hn) N p Y)
    (on : On N i) (after : On N j) (lt : i < j)
    (side : Geometry.Side (nextRoots T hn).family Y.w σ c₀)
    (stop : σ ≤ (Y.s i).stop) (large : 25*p j < (Y.s j).width) :
    c₀ < (Y.s j).start + 11*p j := by
  have gap := ord.equal_contact on after lt same
  unfold Span.contact at gap
  obtain ⟨_,x,cx,px,run⟩ := ord.bar _ after
  by_contra! bad
  apply side x cx ((Y.s j).start+p j) ((Y.s j).start+p j) (by omega) (by omega)
  intro u hu
  exact run.at_pos _ (by omega) (by unfold Span.stop;omega)

open Priority (walk walk_inv walk_add walk_pow walk_injective)

private theorem suffix_turn_value (u : FreeGroup (Fin m) ⧸ T.toTower.N k)
    (a : Wd m) (z : ℤ) :
    jump u (cv a ^ n) true * (u * walk T a z) =
      u * walk T a (z - (n:ℤ)*a.length) := by
  have per : Priority.phase a ((n:ℤ)*a.length) = a := by simp [Priority.phase]
  have e := walk_add T a ((n:ℤ)*a.length) (z - (n:ℤ)*a.length)
  rw [add_sub_cancel,per,walk_pow,Tower.cls_pow] at e
  simp only [jump,↓reduceIte]
  rw [e]
  group

private theorem slice_walk {F : Roots (Fin m × Bool)}
    (bar : Bar F Y.w (p i) (Y.s i)) (lo : (Y.s i).start ≤ u)
    (hi : u ≤ (Y.s i).stop) :
    cv (Y.w.take u) = cv (Y.pre i) * walk T (Y.phase p i) ((u - (Y.s i).start:ℕ) : ℤ) := by
  have len : (Y.w.take u).length = u := by
    rw [List.length_take,min_eq_left (hi.trans bar.bound)]
  have e := Config.bar_walk (T:=T) bar (List.take_prefix u Y.w)
    (by rw [len];exact lo) (by rw [len];exact hi)
  rwa [len] at e

/-- Equal suffixes give equal vertices on the signed periodic walk.
Inside the span the old and new words traverse the walk in opposite
directions, so consecutive suffix cuts cannot both be equal. -/
private theorem Cube.opposite_suffix (g : Cube T D hn N p O) (on : On N i)
    (lo : (O.s i).start ≤ u) (hi : u < (O.s i).stop)
    (lo' : ((g.v (patch i false true false)).s i).start ≤ v)
    (hi' : v < ((g.v (patch i false true false)).s i).stop)
    (suffix : (g.v (patch i false true false)).w.drop v = O.w.drop u) : False := by
  let x := patch i false true false
  have atCut (a b : ℕ)
      (left : (O.s i).start ≤ a) (right : a ≤ (O.s i).stop)
      (left' : ((g.v x).s i).start ≤ b) (right' : b ≤ ((g.v x).s i).stop)
      (eq : (g.v x).w.drop b = O.w.drop a) :
      g.coord x i + -((b-((g.v x).s i).start : ℕ) : ℤ) =
        ((a-(O.s i).start : ℕ) : ℤ) - (n:ℤ)*(O.phase p i).length := by
    have prefixEq : cv ((g.v x).w.take b) =
        jump (cv (O.pre i)) (cv (O.phase p i)^n) true * cv (O.w.take a) := by
      apply mul_right_cancel (b:=cv (O.w.drop a))
      conv =>
        rhs
        rw [mul_assoc,←T.toTower.cls_append,List.take_append_drop]
      rw [←eq,←T.toTower.cls_append,List.take_append_drop]
      exact g.single_jump on true
    have old := slice_walk (T:=T) (g.pin_start.bar _ on) left right
    have now := slice_walk (T:=T) ((g.valid x).bar _ on) left' right'
    have bit : x i = true := by simp [x,patch]
    have pr : cv ((g.v x).pre i) = cv (O.pre i) * walk T (O.phase p i) (g.coord x i) :=
      g.single_pre on true
    rw [now,old,pr,g.vertex_phase on x,bit,signedRoot,ite_eq_left rfl,
      mul_assoc,walk_inv,←walk_add,suffix_turn_value] at prefixEq
    exact walk_injective T (g.phase_root on) (mul_left_cancel prefixEq)
  change ((g.v x).s i).start ≤ v at lo'
  change v < ((g.v x).s i).stop at hi'
  have e : (g.v x).w.drop (v+1) = O.w.drop (u+1) := by
    simpa only [List.drop_drop] using congrArg (List.drop 1) suffix
  have first := atCut u v lo hi.le lo' hi'.le suffix
  have second := atCut (u+1) (v+1) (by omega) (by omega) (by omega) (by omega) e
  omega

/-- An aligned suffix of two periodic readings extends backwards
through any common length still covered by both readings. -/
private theorem extend_suffix_reads {F : Roots (Fin m × Bool)}
    {X Y : Wd m} {I J : Span} {q : ℕ}
    (old : Bar F X q I) (now : Bar F Y q J) (suffix : Y.drop v = X.drop u)
    (lo : I.start + 10*q < u) (hi : u + 11*q ≤ I.stop)
    (lo' : J.start + 10*q < v) (hi' : v + 11*q ≤ J.stop) :
    Y.drop (v-(10*q+1)) = X.drop (u-(10*q+1)) := by
  have pos := old.pos
  obtain ⟨_,x,_,px,rx⟩ := old
  obtain ⟨_,y,_,py,ry⟩ := now
  have same (t : ℕ) : Y[v+t]? = X[u+t]? := by
    simpa only [List.getElem?_drop] using congrArg (fun L => L[t]?) suffix
  apply List.ext_getElem?
  intro t
  rw [List.getElem?_drop,List.getElem?_drop]
  by_cases past : 10*q+1 ≤ t
  · rw [show v-(10*q+1)+t = v+(t-(10*q+1)) by omega,
      show u-(10*q+1)+t = u+(t-(10*q+1)) by omega]
    exact same _
  have e := same (t+11*q-(10*q+1))
  rw [ry.at_pos _ (by omega) (by omega),rx.at_pos _ (by omega) (by omega),
    show v+(t+11*q-(10*q+1)) = v-(10*q+1)+t+11*y.p by omega,
    show u+(t+11*q-(10*q+1)) = u-(10*q+1)+t+11*x.p by omega,
    periodic_add_mul y.periodic,periodic_add_mul x.periodic] at e
  rw [ry.at_pos _ (by omega) (by omega),rx.at_pos _ (by omega) (by omega)]
  exact e

private theorem reaches_side {F : Roots (Fin m × Bool)}
    {X : Wd m} {I : Span} {q : ℕ}
    (bar : Bar F X q I) (side : Geometry.Side F.family X σ u)
    (lo : I.start + 10*q < u) (hi : u ≤ I.stop) : u-10*q ≤ σ := by
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  by_contra! bad
  apply side x cx (u-10*x.p) (u-10*x.p) (by omega) (by omega)
  exact fun j hj => read.at_pos _ (by omega) (by omega)

private theorem Cube.one_short_side (g : Cube T D hn N p O)
    (on : On N i) (after : On N j) (lt : i < j)
    (old : Geometry.Side (nextRoots T hn).family O.w (O.s i).stop u)
    (now : Geometry.Side (nextRoots T hn).family (g.v (patch i false true false)).w σ v)
    (stop : σ ≤ ((g.v (patch i false true false)).s i).stop)
    (suffix : (g.v (patch i false true false)).w.drop v = O.w.drop u)
    (hi : u + 11*p j ≤ (O.s j).stop)
    (hi' : v + 11*p j ≤ ((g.v (patch i false true false)).s j).stop) :
    u ≤ (O.s j).start + 10*p j ∨
    v ≤ ((g.v (patch i false true false)).s j).start + 10*p j := by
  by_contra! both
  have ord := g.pin_start
  have ord' := (g.valid (patch i false true false)).toOrdered
  have left := ord.lt _ _ on after lt
  have left' := ord'.lt _ _ on after lt
  have end₀ := reaches_side (ord.bar _ after) old both.1 (by omega)
  have end₁ := reaches_side (ord'.bar _ after) now both.2 (by omega)
  have e := extend_suffix_reads (ord.bar _ after) (ord'.bar _ after)
    suffix both.1 hi both.2 hi'
  exact g.opposite_suffix on (by omega) (by omega) (by omega) (by omega) e

theorem Records.reader_strong (h : Records g A) (lb : 191 ≤ n)
    (on : On N i)
    (old : Geometry.Side (nextRoots T hn).family O.w (O.s i).stop π)
    (face : SingleFace T hn O (g.v (patch i false true false)) i π)
    (smallGain : ∀ l b, 2*(entry A (i+1)).F l false b + e ≤
      2*(entry A (i+1)).F l false false + 42*((entry A (i+1)).p : ℤ))
    (yes : Incoming.allow A n zero i true true = true) :
    On N (i+1) ∧ 2*max π (O.s (i+1)).start + 84*p (i+1) + e < 2*(O.s (i+1)).stop := by
  obtain ⟨live',wide⟩ := h.force_valid.allow_far (by omega) smallGain yes
  have next := h.isOn.mp live'
  have cmp : p (i+1) ≤ p i := by
    rw [←h.period _ (h.isOn.mpr on),←h.period _ live']
    rw [Incoming.allow_zero] at yes
    split at yes
    · contradiction
    split at yes
    · contradiction
    next small => exact le_of_not_gt small
  refine ⟨next,?_⟩
  have one : patch (i+1) true false false = patch i false true false := by
    funext j
    by_cases h : j = i <;> simp [patch,h]
  have st := g.next (x:=zero) on rfl
  have ins : Function.update zero i true = patch i false true false := by
    funext j
    by_cases h : j = i <;> simp [patch,h,zero]
  rw [ins,g.start] at st
  obtain ⟨_,l,r,_,fit,_,bound,_,stop,_,suf,side,_⟩ := face
  have back := st.right (i+1) next (by omega)
  have endp := back.same
  have size := back.gain
  have loss := back.loss
  simp only [Span.reflect,Track.cost,↓reduceIte] at endp size loss
  have oldEnd := (g.pin_start.bar _ next).bound
  have valid := g.valid (patch i false true false)
  have newEnd := (valid.bar _ next).bound
  have length := congrArg List.length suf
  simp only [List.length_drop] at length
  rw [h.period _ live',h.period _ (h.isOn.mpr on)] at wide
  split at wide
  next le =>
    have eq := le_antisymm le cmp
    rw [h.reading _ live',h.reading _ live'] at wide
    unfold Cube.w at wide
    rw [Cube.base_patch,g.start,one] at wide
    have raw : 105*p (i+1) + e < (O.s (i+1)).width +
        ((g.v (patch i false true false)).s (i+1)).width := by exact_mod_cast wide
    have cost := g.pin_start.cost_equal eq on next (by omega) old le_rfl (by omega)
    have cost' := valid.toOrdered.cost_equal eq on next (by omega) side stop (by omega)
    have short := g.one_short_side on next (by omega) old side stop suf
      (by unfold Span.stop;omega) (by unfold Span.stop;omega)
    have inc := st.side.gain_right g.rules.selected (g.pin_start.bar _ next) (valid.bar _ next)
      (g.pin_start.lt _ _ on next (by omega)) endp (by omega)
    have contact := valid.toOrdered.equal_contact on next (by omega) eq
    unfold Span.stop at *
    omega
  next gt =>
    obtain ⟨a,w⟩ := wide
    rw [h.reading _ live'] at w
    have raw : 128*p (i+1) + e <
        2*((g.v (patch (i+1) a false false)).s (i+1)).width := by exact_mod_cast w
    cases a
    · rw [Cube.base_patch,g.start] at raw
      have := g.pin_start.cost_side73 on next (by omega) old le_rfl (by omega)
      unfold Span.stop
      omega
    rw [one] at raw
    have := valid.toOrdered.cost_side73 on next (by omega) side stop (by omega)
    unfold Span.stop at *
    omega

theorem Records.reader216 (h : Records g A) (lb : 191 ≤ n)
    (on : On N i)
    (old : Geometry.Side (nextRoots T hn).family O.w (O.s i).stop π)
    (face : SingleFace T hn O (g.v (patch i false true false)) i π)
    (yes : Incoming.allow A n zero i true true = true) :
    On N (i+1) ∧ 2*max π (O.s (i+1)).start + 84*p (i+1) < 2*(O.s (i+1)).stop := by
  have live' := (h.force_valid.accepted_raw (by omega) yes).1
  refine h.reader_strong (e:=0) lb on old face ?_ yes
  intro l b
  have col := (h.force_valid.table _ live' true).col l false b false
  simp only [site,↓reduceIte] at col
  omega

end Burnside253.Paths.Track
end
