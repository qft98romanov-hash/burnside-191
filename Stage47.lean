module
public import Stage28
public import Stage31
public import Stage40
public import Stage42
public import Stage43
public import Stage44
public import Stage45
public import Stage46

@[expose] public section

-- Burnside253/SoftOneOff
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}

open Cube (patch)
variable {z N' : ℕ}
/-- A clipped return forces every earlier bit off. This includes
the active site selected at the left margin. -/
theorem OneReturn.off [Burnside253.Paths.Hub.Stable T]
    (h : OneReturn T one X U O.w (mark.sheet F.length) F.length c π L d b)
    (sl : GridSlice O.w R c π L) (eq : R=F++ten W++G)
    (ix : Index (nextRoots T one) N p O) [fw : Directed ix] (hg : Records g A)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (clip : c=F.length)
    (pre : U <+: X) (src : U <+: O.w)
    (st : Stream12 T one W) (hi : L ≤ F.length+10*W.length)
    (on : On N z) (prev : (O.s z).start < π) : Incoming.solve A n z = false := by
  obtain ⟨N',p',O',B,f,iy,ew,hf,tf,front,test⟩ := front_fixed one fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  rw [word] at pre h
  obtain ⟨u,K,v,Y,R',C,zu,pair,flat,ready,init,large,gap,_,Q,w,rt,gate,early,le,late⟩ :=
    h.pair (g:=g) (f:=f) sl eq ix iy clip on prev pre src st hi
  exact hg.return_clipped hf ix iy tg tf test pair ready init (by omega) flat rt gate early late
    (gap.mono le le_rfl le_rfl) (by decide) on.1 zu

theorem OneReturn.no_clip [Burnside253.Paths.Hub.Stable T]
    (h : OneReturn T one X U D (mark.sheet F.length) F.length c π L d b)
    (reg : Registered T one D R F.length c π b)
    (sl : GridSlice D R c π L) (eq : R=F++ten W++G)
    (fixed : X ∈ Decided.fixedWords T)
    (pre : U <+: X) (src : U <+: D)
    (st : Stream12 T one W) (hi : L ≤ F.length+10*W.length)
    (clip : c=F.length) : False := by
  obtain ⟨N,p,O,A,g,rfl,rfl,ix,fw,hg,tg,z,active,f,u,s,v,face,_,_,_,shift,_⟩ := reg
  obtain ⟨on,bit⟩ := mem_active.mp active
  have prev : (O.s z).start < π := by
    have endp := face.old
    have size := ix.width_lower on
    have pos := (g.pin_start.bar _ on).pos
    unfold Span.stop at endp
    omega
  have bad := h.off sl eq ix hg tg fixed clip pre src st hi on prev
  exact Bool.noConfusion (bad.symm.trans bit)

theorem OneReturn.full [Burnside253.Paths.Hub.Stable T]
    (h : OneReturn T one X U D (mark.sheet F.length) F.length c π L d b)
    (reg : Registered T one D R F.length c π b)
    (sl : GridSlice D R c π L) (eq : R=F++ten W++G)
    (fixed : X ∈ Decided.fixedWords T)
    (pre : U <+: X) (src : U <+: D)
    (st : Stream12 T one W) (hi : L ≤ F.length+10*W.length) :
    BothSplits (mark.sheet F.length) F.length b c ∧ (mark.sheet F.length).whole c d = 0 := by
  rcases h.receives with full|⟨clip,_⟩
  · exact full
  exact (h.no_clip reg sl eq fixed pre src st hi clip).elim

end Burnside253.Paths.Track
end

-- Burnside253/SoftLast
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! The donor leaves two marks beyond the adjacent pair of cuts.
The remaining obstruction is to construct the returned prefix at
the receiving end, in one of two orientations. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}

theorem Room.extra {A₁ A₂ : Prop} (rm : Room H H' L c c' d e b b' A₁ A₂)
    (nil : H.whole d (L-e)=0) (no : ¬A₁) :
    H.ends d + 3 < H.size ∧ c ≤ H.lo (H.ends d) ∧ H.hi (H.ends d+3) ≤ L-c' ∧
    H.lo (H.ends d) < d ∧ d < H.hi (H.ends d) ∧
    H.ends d + H'.ends e + 2 = H.size := by
  obtain ⟨de,dd,ce,cd,sum,_⟩ := rm.reverse.tight no (rm.same.symm.trans nil)
  have sz := rm.mirror.size
  have adj := rm.inside (t:=0) dd.ge (by omega) cd ce (by omega)
  have totals : H.ends d + H'.ends e + 2 = H.size := by omega
  have := rm.last.base
  have := rm.order
  have := rm.mirror.complement (show c' ≤ L by omega)
  have r := H.ends_spec.mp (show H.ends d+3 < H.ends (L-c') by omega)
  exact ⟨r.1,adj.low,r.2,adj.first.1,adj.first.2,totals⟩

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem positive (zero : LevelZero mark X Z U M V D R F G c π c' π' d e b b') :
    0 < M.length ∧ d+M.length+e=R.length := by
  obtain ⟨nil,_,west,east,inside,_⟩ := zero
  have a₁ := h.west
  have a₂ := h.len
  have ord := h.order
  obtain ⟨lc,rc⟩ := h.cuts
  have edge : d < R.length-e := inside.first.2.trans_le
    ((next_cell (mark.sheet F.length) _).trans inside.last.1.le)
  omega

end Spread
end Burnside253.Paths.Track
end

-- Burnside253/DonorCost
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A current line meeting one full mark with a different period
contains a tenfold separator in every two periods starting at a clean cut. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}
variable {x₀ : Line (Fin m × Bool)} {z z' : ℕ}

theorem unequal_cost (mark : CyclicMark T one W a P Q i)
    (rd : Reads X x₀ l r) (ne : x₀.p ≠ a.length)
    (lo : l ≤ u) (hi : u+P.length ≤ r)
    (cell : ∀ j, j < P.length → X[u+j]? = P[j]?) :
    9*a.length < x₀.p ∧
    (∀ y, (nextRoots T one).family.current y → x₀ ≠ y → ∀ s d, Match x₀ y s d → d < 3*x₀.p) ∧
      ∀ s, l ≤ s → s+2*x₀.p ≤ r → x₀.clean s →
      ¬ Geometry.Side (nextRoots T one).family X s (s+2*x₀.p) := by
  obtain ⟨q,hp⟩ := mark.power.letters
  let y := lineOf a ((nextRoots T one).primitive _ mark.root) q
  have cy : (nextRoots T one).family.current y := ⟨a,mark.root,q,rfl⟩
  obtain ⟨w,cw,per,letter⟩ := (nextRoots T one).translate cy 0 u
  change w.p = a.length at per
  have match₀ : Match x₀ w u P.length := by
    intro b le lt
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [letter,Nat.zero_add]
    apply Option.some.inj
    unfold y
    rw [←rd.at_pos _ (by omega) (by omega),cell _ (by omega),lineOf_pw,hp j (by omega)]
  have start := mark.start
  have large : 9*a.length < x₀.p := by
    by_contra! bad
    have same := eq_of_sum match₀ (by omega)
    exact ne ((congrArg Line.p same).trans per)
  refine ⟨large,?_,?_⟩
  · intro y' cy' diff s d agree
    have ten : Match w x₀ u (10*w.p) := by
      intro i lo' hi'
      exact (match₀ _ lo' (by omega)).symm
    have short := Geometry.special_overlap cw cy' diff ten agree
    omega
  intro s ls tr clean side
  obtain ⟨b,sb,bs,loc⟩ := shift x₀ u s
  have fit : b+10*w.p ≤ s+2*x₀.p := by
    by_contra! bad
    -- An overrun would cover the entire second period with w.
    -- This makes the clean period have a nonempty proper border.
    let c := u+(s+x₀.p-b)
    have cover (j : ℕ) (hj : j < x₀.p) : x₀.letter (s+j) = w.letter (c+j) := by
      have h := match₀ (u+(s+x₀.p-b+j)) (by omega) (by omega)
      rw [← x₀.periodic (s+j),show s+j+x₀.p=b+(s+x₀.p-b+j) by omega,loc,h]
      unfold c
      rw [Nat.add_assoc]
    have pos := w.pos
    apply clean (x₀.p-w.p) (by omega) (by omega)
    intro j hj
    rw [show s+x₀.p+j-(x₀.p-w.p)=s+(j+w.p) by omega,
      cover _ (by omega),cover _ (by omega),←Nat.add_assoc,w.periodic]
  apply side w cw b u sb fit
  intro j hj
  rw [rd.at_pos _ (by omega) (by omega),loc,match₀ _ (by omega) (by omega)]

theorem GridSlice.mark_letters (sl : GridSlice D R c π L)
    (mark : CyclicMark T one W a P Q i) (eq : R=F++ten W++G)
    (src : U <+: D) (pre : U <+: X) (idx : j < (mark.sheet F.length).size)
    (low : c ≤ (mark.sheet F.length).lo j) (high : (mark.sheet F.length).hi j ≤ L)
    (fit : π+((mark.sheet F.length).hi j-c) ≤ U.length) :
    ∀ t, t < P.length → X[π+((mark.sheet F.length).lo j-c)+t]? = P[t]? := by
  intro t lt
  have width := (mark.cells eq).width
  have atcell := (mark.cells eq).at_pos j idx t lt
  obtain ⟨E,h₁⟩ := src
  obtain ⟨B,h₂⟩ := pre
  unfold Grid.hi at fit high
  have copy := sl.copy ((mark.sheet F.length).lo j-c+t) (by omega)
  rw [←h₂,List.getElem?_append_left (by omega),←List.getElem?_append_left
    (l₂:=E) (by omega),h₁,Nat.add_assoc,copy,show c+((mark.sheet F.length).lo j-c+t)=
      (mark.sheet F.length).lo j+t by omega,atcell]
end Burnside253.Paths.Track
end

-- Burnside253/DonorPiece
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Translate a reading in the donor's direction into an initial
piece of the complementary power on the receiving side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}
variable {x₀ : Line (Fin m × Bool)} {z z' : ℕ}

variable {E I B₀ : Wd m}
local notation "cv" => T.toTower.cls k

theorem donor_factor (cur : (nextRoots T one).family.current x₀)
    (rd : Reads Z x₀ l r) (pre : I++E <+: Z)
    (lo : l ≤ I.length) (hi : (I++E).length ≤ r) :
    ∃ b : Wd m, Selection.Root T k b ∧ b.length=x₀.p ∧ FracPower b E := by
  obtain ⟨K,w⟩ := pre
  obtain ⟨b,hb,q,rfl⟩ := cur
  rw [←w] at rd
  rw [List.length_append] at hi
  exact ⟨_,hb,rfl,(frac_iff _ I E K).mpr ⟨q,rd.restrict lo (Nat.le_add_right _ _) hi⟩⟩

theorem TailWitness.extension (tail : TailWitness T one Z X (invRev V) (invRev M) U x₀.p r)
    (lb : 233 ≤ n) (fixed : X ∈ Decided.fixedWords T)
    (cur : (nextRoots T one).family.current x₀) (rd : Reads Z x₀ l r)
    (near : (invRev V).length < l+12*x₀.p)
    (pre : E <+: V) (pos : 0 < E.length) (fit : l+E.length ≤ V.length) :
    ∃ F B C a S I, Sec72.Free (nextRoots T one).set 10 F ∧
      X=U++F++B++C ∧ Ready T (withRoots T) (U++F) B C a S ∧
      21*a.length ≤ B.length ∧ 2*B.length ≤ (n+44)*a.length ∧
      cv (U++M)=cv (U++F++I) ∧ I++E <+: invRev (List.replicate n a).flatten ∧
      I.length+E.length+B.length+10*a.length ≤ n*a.length := by
  obtain ⟨D,F,K,fd,ff,w₁,w₂,red,cls,wide,stop⟩ := tail
  obtain ⟨A,eq⟩ := S71d.invRev_suffix_of_prefix pre
  have len := congrArg List.length eq
  simp only [List.length_append,FreeGroup.invRev_length] at len
  rw [FreeGroup.invRev_length] at near
  have sp : A++(invRev E++D++K) = invRev V++D++K := by
    rw [←eq];simp only [List.append_assoc]
  obtain ⟨b,hb,bp,fr⟩ := donor_factor cur rd (sp.symm ▸ w₁ : A++(invRev E++D++K) <+: Z)
    (by omega) (by rw [sp];exact stop)
  have short : D.length < 10*x₀.p := by
    obtain ⟨C,h⟩ := w₁
    have side : Geometry.Side (nextRoots T one).family Z (invRev V).length
        ((invRev V).length+D.length) := by
      rw [←h]
      simpa only [List.append_assoc] using side_of_free (nextRoots T one) fd (invRev V) (K++C)
    simp only [List.length_append,FreeGroup.invRev_length] at stop
    by_contra! bad
    have sub := rd.restrict (a:=V.length) (b:=V.length+D.length) (by omega)
      (Nat.le_add_right _ _) (by omega)
    have h₁ := side.bound cur sub (by rw [FreeGroup.invRev_length]) (by rw [FreeGroup.invRev_length])
    omega
  have cost : (invRev E++D).length ≤ 22*b.length := by
    rw [List.length_append,FreeGroup.invRev_length];omega
  have endp : invRev E++D <:+ invRev V++D := ⟨A,by rw [←eq,List.append_assoc]⟩
  obtain ⟨B,C,a,S,init,h,large,small,power,per⟩ := Protect.donor_ready (by omega)
    fixed w₂ red hb fr (by omega) cost endp (by rw [List.length_append,FreeGroup.invRev_length];omega)
  refine ⟨F,B,C,a,S,invRev D,ff,init,h,large,small,?_,?_,?_⟩
  · have diff := congrArg (fun x => x⁻¹) cls
    simp only [Tower.cls_append,Tower.cls_invRev,inv_inv,mul_inv_rev] at diff
    simp only [Tower.cls_append,Tower.cls_invRev,diff,mul_assoc]
  · rwa [FreeGroup.invRev_append,FreeGroup.invRev_invRev] at power
  have price := Nat.mul_le_mul_right a.length lb
  rw [Nat.add_mul] at small
  rw [FreeGroup.invRev_length]
  omega
end Burnside253.Paths.Track
end

-- Burnside253/DonorPhaseSlices
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! An arm containing any reader is the donor arm for *every*
choice of phase. In particular there are two whole cells before its
inherited cut and a strict split at that cut, on either side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Windows.Terminal (back)
variable {m n k i j s t c π c' π' d e b b' L : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {a W P Q F G X Z U M V R D : Wd m} {H : Grid}
    {mark : CyclicMark T one W a P Q i}
    {u : Square.Label m}


namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
    (zero : LevelZero mark X Z U M V D R F G c π c' π' d e b b')
include h zero

theorem donor_slice_left (reader : ArmReader T one X U) :
    DonorSlice mark U R F G c π d := by
  obtain ⟨_,_,_,_,inside,_,alt⟩ := zero
  rcases alt with ⟨give,_,_⟩|⟨_,no,_⟩
  · have src : U <+: D := ⟨M++V,by rw [h.word,List.append_assoc]⟩
    have le := h.room.space.le
    have ord : c ≤ d := by rw [h.cuts.1];omega
    exact ⟨h.slice.of_prefix (X:=plain U) (List.prefix_refl _) src ord le give.1.2.1.ge,
      h.eq,h.hw,h.low,le.trans h.endp,give.1.2.1,give.1.1,inside.first⟩
  exact (no reader).elim

theorem donor_slice_right (reader : ArmReader T one (invRev Z) (invRev V)) :
    DonorSlice mark.rev (invRev V) (invRev R) (invRev G) (invRev F) c' π' e := by
  obtain ⟨none,_,_,_,_,_,alt⟩ := zero
  rcases alt with ⟨_,no,_⟩|⟨give,no,_⟩
  · exact (no reader).elim
  have src : V <:+ D := ⟨U++M,h.word.symm⟩
  have le := h.room.reverse.space.le
  have ord : c' ≤ e := by rw [h.cuts.2];omega
  obtain ⟨a₁,a₂,x₁,x₂,total,_⟩ := h.room.reverse.tight no (h.room.same.symm.trans none)
  have inside := h.room.reverse.inside (t:=0) (by omega) a₂.ge x₁ x₂ (by omega)
  exact ⟨h.reverse.of_prefix (X:=plain (invRev V)) (List.prefix_refl _)
      (prefix_invRev_of_suffix src) ord le give.1.2.1.ge,
    h.inv_eq,S41.primitive_invRev h.hw,by rw [FreeGroup.invRev_length];exact h.high,
    le.trans h.endp',give.1.2.1,give.1.1,inside.first⟩
end Spread
end Burnside253.Paths.Track
end

-- Burnside253/DonorBridge
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The cell two positions beyond the receiving cut is exactly
the last whole cell on the donor arm. Recover its physical end
in the old word and carry the actual return across this cut. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}
variable {x₀ : Line (Fin m × Bool)} {z z' : ℕ}

variable {A₁ A₂ : Prop}

theorem Room.bridge (rm : Room H H' L c c' d e b b' A₁ A₂)
    (nil : H.whole d (L-e)=0) (no : ¬A₁)
    (cut : d=c+(U.length-π)) (arm : π < U.length)
    (mid : d+M.length+e=L)
    (donor : Donor T one Z (invRev V) c' π' e H')
    (early : l < π'+(H'.lo (H'.ends e-1)-c')) :
    ∃ E, E <+: V ∧ 0 < E.length ∧ l+E.length ≤ V.length ∧
      c ≤ H.lo (H.ends d) ∧ H.hi (H.ends d+2) ≤ L-c' ∧
      H.ends d+2 < H.size ∧ (U++M).length ≤ π+(H.lo (H.ends d+2)-c) ∧
      π+(H.hi (H.ends d+2)-c) ≤ (U++M).length+E.length := by
  obtain ⟨idx,low,high,_,_,sum⟩ := rm.extra nil no
  obtain ⟨de,dd,ce,cd,tot,_⟩ := rm.reverse.tight no (rm.same.symm.trans nil)
  have sz := rm.mirror.size
  have adj := (rm.inside (t:=0) dd.ge (by omega) cd ce (by omega)).last.2
  have last : L-e < H.lo (H.ends d+2) := adj.trans_le (next_cell H _)
  have fin : H.hi (H.ends d+2) ≤ L-c' :=
    (next_cell H _).trans ((Nat.le_add_right _ H.width).trans high)
  obtain ⟨two,len,_⟩ := donor
  rw [FreeGroup.invRev_length] at len
  unfold Grid.whole at two
  obtain ⟨_,base,stop⟩ := (H'.contains_iff (a:=c') (b:=e)
    (i:=H'.ends e-1)).mpr ⟨by omega,by omega⟩
  have endp := (rm.mirror.at_pair (H.ends d+2) (H'.ends e-1) (by omega)).2
  have wide := H'.pos
  unfold Grid.hi at stop
  let t := e-H'.lo (H'.ends e-1)
  have fit : l+t ≤ V.length := by unfold t;omega
  refine ⟨V.take t,List.take_prefix _ _,?_,?_,low,fin,by omega,?_,?_⟩
  · rw [List.length_take];unfold t at *;omega
  · rw [List.length_take];omega
  · rw [List.length_append];omega
  rw [List.length_append,List.length_take,Nat.min_eq_left (show t ≤ V.length by omega)]
  unfold t;omega

theorem Room.shoulder (rm : Room (mark.sheet F.length) H' L c c' d e b b' A₁ A₂)
    (nil : (mark.sheet F.length).whole d (L-e)=0) (no : ¬A₁)
    (cut : d=c+(U.length-π)) (arm : π < U.length)
    (mid : d+M.length+e=L)
    (donor : Donor T one Z (invRev V) c' π' e H')
    (early : l < π'+(H'.lo (H'.ends e-1)-c'))
    (cur : (nextRoots T one).family.current x₀) (rd : Reads Z x₀ l r)
    (near : (invRev V).length < l+12*x₀.p)
    (tail : TailWitness T one Z X (invRev V) (invRev M) U x₀.p r)
    (lb : 233 ≤ n) (fixed : X ∈ Decided.fixedWords T)
    (word : D=U++M++V) (old : D ∈ T.Can k)
    (sl : GridSlice D R c π (L-c')) (eq : R=F++ten W++G) (hw : Primitive W)
    (hi : L-c' ≤ F.length+10*W.length) :
    AtShoulder T one X U D
      (π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d)-c)) := by
  obtain ⟨E,pre,pos,fit,lo,fin,good,start,stop⟩ := rm.bridge nil no cut arm mid donor early
  obtain ⟨A,B,C,a,S,I,free,wordX,ready,lg,up,cls,pwr,price⟩ :=
    tail.extension lb fixed cur rd near pre pos fit
  obtain ⟨P₀,Q₀,R₀,corr⟩ := ready.exists_corresponding rfl
  have base : U++M++E <+: D := by
    obtain ⟨Y,h⟩ := pre
    exact ⟨Y,by rw [List.append_assoc,h,word]⟩
  exact ⟨A,a,free,B,C,S,P₀,Q₀,R₀,wordX,lg,up,ready,corr,
    Protect.residual (j:=(mark.sheet F.length).ends d) (Y:=plain R)
      ready corr old base cls pwr price sl mark hw eq hi lo fin good start stop⟩

end Burnside253.Paths.Track
end

-- Burnside253/DonorCase
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Extract the line of the last whole donor cell. The length
inequality for unequal periods gives the bound on every free side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}
variable {x₀ : Line (Fin m × Bool)} {z z' : ℕ}

local notation "H₁" => mark.sheet F.length
theorem Donor.locate (donor : Donor T one X U c π d H₁)
    (sl : GridSlice D R c π L) (eq : R=F++ten W++G)
    (st : Stream12 T one W) (lo : F.length ≤ c) (hi : L ≤ F.length+10*W.length)
    (le : d ≤ L) (src : U <+: D) (pre : U <+: X)
    (ne : ∀ {w : Square.Label m}, w ∈ Marks.all (nextRoots T one).family X →
      w.start ≤ π+((H₁).lo ((H₁).ends d-1)-c) → U.length ≤ w.stop →
      w.line.p ≠ a.length) :
    ∃ (x₀ : Line (Fin m × Bool)) (l r : ℕ), (nextRoots T one).family.current x₀ ∧
      Reads X x₀ l r ∧ l < U.length ∧ U.length < l+12*x₀.p ∧ (l+45*x₀.p ≤ r ∧ U.length+34*x₀.p < r) ∧
      (∃ t, x₀.clean t ∧ t+45*x₀.p ≤ r ∧ U.length < t+11*x₀.p) ∧
      l < π+((H₁).lo ((H₁).ends d-1)-c) ∧
      (∀ y, (nextRoots T one).family.current y → x₀ ≠ y → ∀ s d, Match x₀ y s d → d < 3*x₀.p) ∧
      ∀ s, l ≤ s → s+2*x₀.p ≤ r → x₀.clean s →
      ¬ Geometry.Side (nextRoots T one).family X s (s+2*x₀.p) := by
  obtain ⟨w,hit,after,_,before,fit,near,long⟩ := donor.last
  have data := Marks.mem_iff.mp hit
  have two := donor.1
  unfold Grid.whole at two
  obtain ⟨idx,low,high⟩ := ((H₁).contains_iff (a:=c) (b:=d)
    (i:=(H₁).ends d-1)).mpr ⟨by omega,by omega⟩
  obtain ⟨t,start,endp,clean⟩ := data.rich45
  have endU := donor.2.1
  have near_t : U.length < t+11*w.line.p := by
    by_cases small : t ≤ U.length
    · have sub := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src (by omega) le endU.ge
      exact sub.clean_clip st eq lo (le.trans hi) data.current
        (data.run.toReads.restrict start small (by omega)) clean (by omega) endU.le
    omega
  have cell := sl.mark_letters mark eq src pre idx low (high.trans le) fit
  have diff := ne hit before.le (by omega)
  unfold Grid.hi at fit
  have width := (mark.cells eq).width
  exact ⟨w.line,w.start,w.stop,data.current,data.run.toReads,by omega,near,⟨data.long,long⟩,⟨t,clean,by omega,near_t⟩,before,
    (unequal_cost mark data.run.toReads diff before.le (by omega) cell).2⟩
end Burnside253.Paths.Track
end

-- Burnside253/DonorTailShared
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The empty fourth case. Retain K₁ between the first and second
triangles, as well as the two different old seam blockers. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {j p : ℕ} {K H J Y S : Wd m} {z : Line (Fin m × Bool)}

namespace DonorTail

theorem free_inverse (free : Sec72.Free (nextRoots T one).set 10 D) :
    Sec72.Free (nextRoots T one).set 10 (invRev D) :=
  S72.free_invRev (Rt:=(nextRoots T one).set)
    (fun _ hb => (show Selection.Root T k _ from hb).inverse le_rfl) free

theorem unprepared (tri : T.toTower.Tri k D F M)
    (fd : Sec72.Free (nextRoots T one).set 10 D)
    (ff : Sec72.Free (nextRoots T one).set 10 F)
    (lx : X=U++D++K) (rz : Z=invRev K++F++V)
    (red : FreeGroup.reduce (X++Z)=(U++D)++(F++V)) :
    Common T one X (invRev Z) U M (invRev V) D (invRev F) K := by
  have right : invRev Z=invRev V++invRev F++K := by
    simp only [rz,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  refine ⟨fd,free_inverse ff,⟨[],by rw [List.append_nil,lx]⟩,
    ⟨[],by rw [List.append_nil,right]⟩,?_,?_,.inl lx,.inl right⟩
  · rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev]
    refine Eq.trans ?_ red
    apply FreeGroup.reduce.sound
    simp only [lx,rz,←FreeGroup.mul_mk,←FreeGroup.inv_mk]
    group
  rw [FreeGroup.invRev_invRev,T.toTower.cls_append,T.toTower.triAt_cls tri]

theorem bound (px : P++x <+: X)
    (rt : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (wide : 11*a.length ≤ x.length)
    (early : U.length ≤ P.length) (last : P.length ≤ (U++D++K++A).length)
    (fa : Sec72.Free (nextRoots T one).set 10 A) (visible : U++D++K++A <+: X) :
    EndBound T one X U D K := by
  refine .inr ⟨A,fa,visible,?_⟩
  intro z i j cz rd iU t clean late sep
  exact (clean_end cz rd (iU.trans_le early) px occ rt pw wide clean late sep).trans_le last

theorem fourth {d₁ d₂ d₃ e₁ e₂ s : Wd m}
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (rt : Selection.Root T k a)
    (pw : FracPower a (x++E++y))
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (lo : 11*a.length ≤ x.length) (hi : 11*a.length ≤ y.length)
    (small : x.length+E.length+10*a.length ≤ n*a.length)
    (qv : Q=D++V)
    (td : (setData T (withRoots T)).toTower.Tri k d₁ d₂ d₃)
    (te : (setData T (withRoots T)).toTower.Tri k e₁ e₂ M)
    (pe : P=U++e₁++K++d₁)
    (su : s <:+ x++E++y) (sl : s.length+n*a.length < (x++E++y).length+10*a.length)
    (kq : s++Q=invRev (K++d₃)++e₂++V)
    (red : FreeGroup.reduce ((U++e₁++K++d₃)++(s++Q))=(U++e₁)++(e₂++V)) :
    Common T one X (invRev Z) U M (invRev V) e₁ (invRev e₂) K := by
  have size : s.length < y.length := by rw [List.length_append,List.length_append] at sl;omega
  have sy : s <:+ y := List.suffix_of_suffix_length_le su (List.suffix_append _ _) size.le
  have q : invRev Q++invRev y <+: invRev Z := by
    simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix yq
  have part : invRev Q++invRev s <+: invRev Z := by
    obtain ⟨R,eq⟩ := sy
    refine List.IsPrefix.trans ?_ q
    exact ⟨invRev R,by rw [←eq,FreeGroup.invRev_append,List.append_assoc]⟩
  have align : invRev V++invRev e₂++K++d₃ = invRev Q++invRev s := by
    rw [←show invRev (s++Q) = invRev Q++invRev s from FreeGroup.invRev_append,kq]
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  have l : U++e₁++K++d₁ <+: X := by rw [←pe];exact (List.prefix_append _ _).trans px
  have r : invRev V++invRev e₂++K++d₃ <+: invRev Z := by rwa [align]
  refine ⟨soft_side ⟨_,_,_,te,.inl rfl⟩,
    free_inverse (soft_side ⟨_,_,_,te,.inr (.inl rfl)⟩),
    (List.prefix_append _ _).trans l,(List.prefix_append _ _).trans r,?_,?_,?_,?_⟩
  · rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev]
    refine Eq.trans ?_ red
    apply FreeGroup.reduce.sound
    rw [kq]
    simp only [←FreeGroup.mul_mk,←FreeGroup.inv_mk]
    group
  · rw [FreeGroup.invRev_invRev]
    simpa using Protect.type2_cls (L:=e₁) (U:=[]) te (by simp)
  · exact bound px rt pw occ lo (by rw [pe];simp only [List.length_append];omega) (by rw [pe])
      (soft_side ⟨_,_,_,td,.inl rfl⟩) l
  have rev := reverse_occ one rfl occ
  have fv := fracPower_invRev pw
  rw [FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc] at rev fv
  exact bound q (rt.inverse le_rfl) fv rev (by simp only [FreeGroup.invRev_length];omega)
    (by rw [qv,FreeGroup.invRev_length,FreeGroup.invRev_length,List.length_append];omega)
    (by rw [align,List.length_append];omega)
    (soft_side ⟨_,_,_,td,.inr (.inr rfl)⟩) r


theorem classify (loss : SoftLoss T P (x++E++y) Q a U [] M V)
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (rt : Selection.Root T k a)
    (pw : FracPower a (x++E++y))
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (lo : 11*a.length ≤ x.length) (hi : 11*a.length ≤ y.length)
    (small : x.length+E.length+10*a.length ≤ n*a.length)
    (qv : Q=D++V)
    (reader : ArmReader T one X U ∨ ArmReader T one (invRev Z) (invRev V)) :
    ∃ A B K, Common T one X (invRev Z) U M (invRev V) A B K := by
  obtain ⟨d₁,d₂,d₃,e₁,e₂,e,t,td,te,pe,cut,_,node⟩ := loss
  have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,td,.inl rfl⟩
  have a3 := grid_fit (one:=one) (A:=d₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
  have b1 := grid_fit (one:=one) (A:=e₁) ⟨_,_,_,te,.inl rfl⟩
  have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,te,.inr (.inl rfl)⟩
  have easy (part : e <+: e₁) : ¬ArmReader T one X U := fun h =>
    h.blocked px (by rw [pe,List.append_assoc]) (((b1.infix part.isInfix).append a1).mono (by decide))
      occ rt pw lo
  rw [List.nil_append] at cut
  rcases node with ⟨p,eq⟩|⟨s,K',su,sl,j,kq,red,_⟩
  · have right := reader.resolve_left (easy ((List.prefix_append _ _).trans p))
    exact (right.blocked_right yq eq (b2.mono (by decide)) occ rt pw hi).elim
  rcases List.append_eq_append_iff.mp j with ⟨J,ej,pj⟩|⟨K,ek,kt⟩
  · have right := reader.resolve_left (easy ⟨J,ej.symm⟩)
    have sub : K' <:+ d₃ := by
      rw [cut]
      exact ⟨J,pj.symm⟩
    have p : D <:+ invRev K'++e₂ := by
      rw [qv,←List.append_assoc] at kq
      exact ⟨s,List.append_cancel_right kq⟩
    have fit := (((fit_inv20 (a3.infix sub.isInfix)).append b2).infix p.isInfix).mono
      (by decide : 20+20 ≤ 40)
    exact (right.blocked_right yq qv fit occ rt pw hi).elim
  rw [ek,←List.append_assoc] at pe
  rw [kt,←cut] at kq red
  exact ⟨_,_,_,fourth px yq rt pw occ lo hi small qv td te pe su sl kq (by
    simpa only [List.append_nil,List.append_assoc] using red)⟩

end DonorTail
end Burnside253.Paths.Track
end

-- Burnside253/FastProtect
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind
class NarrowBound {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop where
  get : Mix T
  odd : n%2=1
end Burnside253.Paths.Hub
open Burnside253.Paths.Hub
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem SoftParts.cost211 (parts : SoftParts T P W Q a U M V) (rt : Selection.Root T k a)
    (narrow : Fits (nextRoots T one).set 24 M) : n*a.length ≤ W.length+32*a.length := by
  rcases parts with ⟨_,_,eq,_⟩ | ⟨_,_,_,_,G,_,_,_,_,_,eq,head⟩ | ⟨_,_,_,_,_,_,_,_,size,_⟩
  · rw [eq,List.length_append,length_flatten_replicate];omega
  · rcases head with ⟨fr,cost⟩|⟨_,cost⟩
    · have len := narrow _ (rt.inverse le_rfl) G
        (by rw [eq];exact List.infix_append_right.trans List.infix_append_left) fr
      rw [FreeGroup.invRev_length] at len;omega
    · omega
  · omega

theorem GridSlice.narrow211 {c π d : ℕ} {O Y : Config m} (s : GridSlice O.w Y.w c π d)
    (word : O.w = U++M++V) (stream : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (st : π ≤ U.length) (en : U.length+M.length ≤ π+(d-c)) : Fits (nextRoots T one).set 24 M := by
  rintro a ha R ⟨P,Q,e⟩ read
  have len := congrArg List.length e
  simp only [List.length_append] at len
  obtain ⟨i,rd⟩ := (frac_iff ha.prim (U++P) R (Q++V)).mp read
  have rd' : Reads O.w (lineOf a ha.prim i) (U.length+P.length)
      (U.length+P.length+R.length) := by
    rw [word,←e]
    simpa only [List.append_assoc,List.length_append] using rd
  obtain ⟨z,cz,pz,read⟩ := s.transfer (show (nextRoots T one).family.current (lineOf a ha.prim i)
    from ⟨a,ha,i,rfl⟩) rd' (by omega) (by omega)
  have ord := s.order
  have := stream_short (c:=12) stream.short eq cz read (by omega) (by omega)
  change z.p = a.length at pz
  omega

theorem SoftShape.readersFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : SoftShape T one X Z U M V) (lb : 191 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (narrow : Fits (nextRoots T one).set 24 M) : EmptyGuard T one X Z U M V := by
  rcases h with ⟨_,_,_,fm,fa,fb,l,r,red⟩ | ⟨P,x,E,y,Q,a,px,yq,mid,rt,fu,occ,parts⟩
  · exact .inr (.inl ⟨fm,fun ⟨x,z⟩ => x.no_initial z fa fb l r red⟩)
  have size := parts.cost211 rt narrow
  have fl := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) left).2.infix px.isInfix
  have fr := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) right).2.infix yq.isInfix
  have root : a ∈ roots (withRoots T) n := by
    rw [←nextRoots_eq T (withRoots T) one rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := mid a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [List.length_append,List.length_append] at size
  rw [Nat.add_mul] at l r
  have := Nat.mul_le_mul_right a.length lb
  have xl : 11*a.length ≤ x.length := by omega
  have yl : 11*a.length ≤ y.length := by omega
  have small : x.length+E.length+10*a.length ≤ n*a.length := by omega
  have blockL {D : Wd m} (eq : P=U++D) (fit : Fits (nextRoots T one).set 40 D) :
      ¬ArmReader T one X U := fun h => h.blocked px eq fit occ rt fu xl
  have blockR {D : Wd m} (eq : Q=D++V) (fit : Fits (nextRoots T one).set 40 D) :
      ¬ArmReader T one (invRev Z) (invRev V) := fun h => h.blocked_right yq eq fit occ rt fu yl
  rcases parts with ⟨rfl,rfl,_⟩|⟨_,d₁,_,_,_,_,e₂,_,_,cut,_⟩|
    ⟨H,E₃,Y,D,eq,sy,qv,yd,sizeL,loss⟩
  · exact .inl ⟨blockL (D:=[]) (by simp) grid_empty,blockR (D:=[]) (by simp) grid_empty⟩
  · have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,cut.triD,.inl rfl⟩
    have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
    exact .inl ⟨blockL cut.hL (a1.mono (by decide)),blockR cut.hR (b2.mono (by decide))⟩
  rw [List.length_append,List.length_append] at sizeL
  have joint : ¬(ArmReader T one X U ∧ ArmReader T one (invRev Z) (invRev V)) :=
    fun ⟨x,z⟩ => x.absorb_joint z px yq rt fu occ small (by omega) (by omega) qv yd loss
  obtain ⟨d₁,d₂,d₃,e₁,e₂,e,t,td,te,pe,cut,opt,node⟩ := loss
  have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,td,.inl rfl⟩
  have a3 := grid_fit (one:=one) (A:=d₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
  have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,te,.inr (.inl rfl)⟩
  have b3 := soft_side (one:=one) (A:=E₃) ⟨_,_,_,te,.inr (.inr rfl)⟩
  rcases opt with rfl|rfl
  · rw [List.nil_append] at eq
    by_cases nil : Y=[]
    · rw [nil,List.append_nil] at eq
      exact .inr (.inl ⟨eq.symm ▸ b3,joint⟩)
    have clean := yd.resolve_left nil
    exact .inr (.inr ⟨blockR qv (by rw [clean];exact grid_empty),E₃,Y,eq,b3,nil,
      .inr ⟨_,rt,Sec72.fracPower_infix fu sy.isInfix⟩⟩)
  rw [List.append_nil] at pe
  refine .inl ⟨blockL pe (a1.mono (by decide)),?_⟩
  rcases yd with rfl|rfl
  swap
  · exact blockR qv grid_empty
  simp only [List.nil_append] at node
  rcases node with ⟨_,eq'⟩|⟨s,K,_,_,j,kq,_⟩
  · exact blockR eq' (b2.mono (by decide))
  have sub : K <:+ d₃ := by rw [cut,j,←List.append_assoc];exact List.suffix_append _ _
  have p : D <:+ invRev K++e₂ := by
    rw [qv,←List.append_assoc] at kq
    exact ⟨s,List.append_cancel_right kq⟩
  exact blockR qv ((((fit_inv20 (a3.infix sub.isInfix)).append b2).infix p.isInfix).mono (by decide))

theorem SoftShape.no_jointFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : SoftShape T one X Z U M V) (lb : 191 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (narrow : Fits (nextRoots T one).set 24 M) (l : ArmReader T one X U)
    (r : ArmReader T one (invRev Z) (invRev V)) : False := by
  rcases h.readersFast lb left right narrow with p|p|p
  · exact p.1 l
  · exact p.2 ⟨l,r⟩
  · exact p.1 r

end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem SoftShape.protect_withFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] {q : ℕ}
    (h : SoftShape T one X Z U M V) (lb : 191 ≤ n) (bound : 111+2*q ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (cost : ∀ P u Q a, Selection.Root T k a → SoftParts T P u Q a U M V →
      n*a.length ≤ u.length+q*a.length)
    (nonfree : ¬Sec72.Free (nextRoots T one).set 10 M) :
    ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V) := by
  rcases h with ⟨_,_,_,fm,fa,fb,l,r,red⟩ | ⟨P,x,E,y,Q,a,px,yq,mid,rt,fu,occ,parts⟩
  · exact False.elim (nonfree fm)
  have size := cost P _ Q a rt parts
  have fl := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) left).2.infix px.isInfix
  have fr := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) right).2.infix yq.isInfix
  have root : a ∈ roots (withRoots T) n := by
    rw [←nextRoots_eq T (withRoots T) one rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := mid a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [List.length_append,List.length_append] at size
  rw [Nat.add_mul] at l r
  have price := Nat.mul_le_mul_right a.length bound
  rw [Nat.add_mul,mul_assoc] at price
  have xl : 11*a.length ≤ x.length := by omega
  have yl : 11*a.length ≤ y.length := by omega
  refine parts.protected_ends px yq rt fu occ xl yl nonfree ?_
  intro total
  rw [List.length_append,List.length_append] at total
  have := Nat.mul_le_mul_right a.length lb
  omega

theorem SoftShape.protectFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T]
    (h : SoftShape T one X Z U M V) (lb : 191 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (narrow : Fits (nextRoots T one).set 24 M) (nonfree : ¬Sec72.Free (nextRoots T one).set 10 M) :
    ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V) :=
  h.protect_withFast (q:=32) (by omega) (by omega) left right
    (fun _ _ _ _ root parts => parts.cost211 root narrow) nonfree

theorem SoftShape.protect_or_singleFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T]
    (h : SoftShape T one X Z U M V) (lb : 191 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (narrow : Fits (nextRoots T one).set 24 M) :
    (¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V)) ∨
    (Sec72.Free (nextRoots T one).set 10 M ∧
      ¬(ArmReader T one X U ∧ ArmReader T one (invRev Z) (invRev V))) := by
  by_cases free : Sec72.Free (nextRoots T one).set 10 M
  · exact .inr ⟨free, fun ⟨l,r⟩ => h.no_jointFast lb left right narrow l r⟩
  exact .inl (h.protectFast lb left right narrow free)

end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect

/-- Each end inherits its margin from the cut used to select the turn.
The estimate is independent of the upper bound on fixed word lengths. -/
theorem seam_endsFast
    (room : ((x++E).length + 65*a.length ≤ n*a.length ∧
      (E++y).length + 65*a.length ≤ n*a.length))
    (size : n*a.length ≤ (x++E++y).length+32*a.length) :
    21*a.length ≤ x.length ∧ 21*a.length ≤ y.length := by
  simp only [List.length_append] at room size
  constructor <;> omega

end Protect
end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem GridParts207.shapeFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : GridParts207 T one P (x++E++y) Q a U M V)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (mid : Fits (roots (withRoots T) n) 62 E)
    (rt : Selection.Root T k a)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (fu : FracPower a (x++E++y))
    (room : (x++E).length + 65*a.length ≤ n*a.length ∧
      (E++y).length + 65*a.length ≤ n*a.length) :
    GridShape211 T one X Z U M V := by
  obtain ⟨A,B,C,e,da,db,dc,pl,pr,cost,other⟩ := h
  have fl := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) left).2.infix px.isInfix
  have fr := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) right).2.infix yq.isInfix
  have root : a ∈ roots (withRoots T) n := by
    rw [← nextRoots_eq T (withRoots T) one rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := mid a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [Nat.add_mul] at l r
  have := Nat.mul_le_mul_right a.length lb
  have onR (ex : ∃ H, Q=H++V ∧ Fits (nextRoots T one).set 20 H)
      (large : 11*a.length ≤ y.length) : GridGuard T one (invRev Z) (invRev V) := by
    obtain ⟨H,hq,fit⟩ := ex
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
  

  have onL (ex : ∃ H, P=U++H ∧ Fits (nextRoots T one).set 20 H)
      (large : 11*a.length ≤ x.length) : GridGuard T one X U := by
    obtain ⟨H,hp,fit⟩ := ex
    exact ⟨P,x,H,E,y,Q,a,px,hp,fit,occ,rt,fu,large⟩
  obtain ⟨roomL,roomR⟩ := room
  rw [List.length_append] at roomL roomR
  by_cases small : n*a.length ≤ (x++E++y).length + 48*a.length
  · rw [List.length_append,List.length_append] at small
    exact .inl ⟨A,B,C,e,da,db,dc,fun _ =>
      ⟨fun ne => onL (pl ne) (by omega),fun ne => onR (pr ne) (by omega)⟩⟩
  obtain ⟨p,q,fa,fc,fb,hi⟩ := other (lt_of_not_ge small)
  refine .inr ⟨A,B,C,invRev a,e,da,db,dc,fa,fc,rt.inverse le_rfl,fb,
    by rw [FreeGroup.invRev_length];exact hi,?_⟩
  intro narrow
  have size := cost narrow
  rw [List.length_append,List.length_append] at size
  by_cases xl : 11*a.length ≤ x.length
  · exact .inl (onL p xl)
  exact .inr (onR q (by omega))

end Burnside253.Paths.Track
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
open Burnside253.Step (withRoots)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {lb : 191 ≤ n} {L R U V E X Z M C : Wd m}

theorem Prepared.reshape_gridFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (prep : Prepared T one L E R U M V C)
    (hn : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (cap : PreciseOrigin T L E R U M V) (la : L <+: X) (rb : R <:+ Z) (free : FreeMod n T.Rel 10 k E) :
    ∃ U' M' V', U++M++V = U'++M'++V' ∧ Prepared T one L E R U' M' V' C ∧
      GridShape211 T one X Z U' M' V' := by
  rcases cap with ⟨rfl,rfl,rfl⟩ | ⟨P,x,D,y,Q,a,W,l,r,lx,ly,_,_,fd,room,can,rt,mx,
    long,upper,turn,old,cl⟩
  · exact ⟨_,_,_,rfl,prep,.inl (GridShape.single (NoRigid.free (D:=nextRoots T one)
      (fun b h => free.2 b h.prim (fun j _ hj => h.fresh j hj))))⟩
  obtain ⟨i,pre⟩ := turn_phase (by omega) rfl rt mx turn
  have large : n*a.length ≤ (x++D++y).length + 72*a.length := by
    rw [Nat.sub_mul] at long;omega
  obtain ⟨U',M',V',eq,s,t,seam,parts⟩ :=
    grid_turn207 (by omega) rt can mx pre large upper turn
  have same : U++M++V = U'++M'++V' := old.symm.trans eq
  have org : Origin T L E R U' M' V' :=
    .inr ⟨P,x,D,y,Q,a,W,l,r,lx,ly,s,t,fd,can,rt,mx,long,upper,turn,eq,by rw [←same];exact cl⟩
  exact ⟨U',M',V',same,
    ⟨org,s.trans ((List.prefix_append _ _).trans l),t.trans ((List.suffix_append _ _).trans r),
      seam,by rw [← same];exact prep.band,by rw [← same];exact prep.cls,
      by rw [← same];exact prep.output,prep.fixed⟩,
    parts.shapeFast hn left right (l.trans la) (r.trans rb) fd rt mx ⟨i,pre.isInfix⟩ room⟩

theorem Prepared.reshape_productFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (prep :
    Prepared T one (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U M V C)
    (hn : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (cap : PreciseOrigin T (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U M V) :
    ∃ U' M' V', U++M++V = U'++M'++V' ∧ U' <+: X ∧ V' <:+ Z ∧
      Prepared T one (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U' M' V' C ∧
      GridShape211 T one X Z U' M' V' := by
  let d := T.dec k X Z
  have hx := (TailChart.fixed_strip38 (NarrowBound.get (T:=_)) (by omega) left).1
  have hz := (TailChart.fixed_strip38 (NarrowBound.get (T:=_)) (by omega) right).1
  obtain ⟨tri,ea,eb,_,_⟩ := T.ih10 _ le_rfl _ _ hx hz
  have pre : d.A' <+: X := ⟨d.D₁++d.X,by rw [←List.append_assoc];exact ea.symm⟩
  have suf : d.B' <:+ Z := ⟨_,eb.symm⟩
  obtain ⟨U',M',V',eq,h,shapeFast⟩ :=
    prep.reshape_gridFast hn left right cap pre suf tri.2.2.1
  exact ⟨_,_,_,eq,h.left.trans pre,h.right.trans suf,h,shapeFast⟩

end Burnside253.Paths.Hub
end

-- Burnside253/FastMargin
section
-- SPDX-License-Identifier: GPL-3.0-only

open Burnside253.Paths.Hub
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live)
open Track.Cube (patch)
variable {m n k N M z i σ c d π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y O' : Config m} {A B : Chain}
    {D D' : RankData m} {g : Cube T D hn N p O} {f : Cube T D' hn M q O'}
    {P Q a F G W X U : Wd m}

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


theorem soft_reader53Fast [NarrowBound T] (lb : 191 ≤ n) (hf : Records f B) (iy : Index (nextRoots T hn) M q O') [fy : Directed iy]
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (test : Incoming.ZeroTest B n) (pre : U <+: O'.w)
    (fit : mark.pinEnd F.length c π ≤ U.length) :
    On M (z+1) ∧ (O'.s (z+1)).start < mark.pinEnd F.length c π ∧
      2*max π (O'.s (z+1)).start + 84*q (z+1) < 2*(O'.s (z+1)).stop ∧
      ReaderBound (nextRoots T hn) O'.w (max π (O'.s (z+1)).start)
        (O'.s (z+1)).stop (q (z+1)) := by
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
  have yes := h.allowed_next hf ix iy tg tf test on ex ey.symm root root
    (face.old.trans start) (fun alt => two.trans
      (face.soft_two_inner eq mark ix on stream hw lo hi num alt)) (single.kept ex' start) win
  have visible := (mark.pin_before (π:=π) (by omega : 1 ≤ (mark.sheet F.length).whole c d)).1.trans_le fit
  obtain ⟨on',span,per,absorb⟩ := ix.grid_prefix iy on pre src face.old face.absorbed visible
  have hand := g.handover f on on' ex' ey.symm root span per start single
  obtain ⟨live',wide⟩ := hf.reader216 (by omega) on' absorb hand yes
  have early := h.soft_reader ix tg src bit face single stream eq lo hi mark hw num hf iy tf test
    pre fit
  exact ⟨live',early.2.1,wide,hf.reader_guard (by omega) on' absorb hand yes⟩

end Track.Records
end Burnside253.Paths


namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live)
open Track.Cube (patch)
variable {m n k N M z i σ c d π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y O' : Config m} {A B : Chain}
    {D D' : RankData m} {g : Cube T D hn N p O} {f : Cube T D' hn M q O'}
    {P Q a F G W X U : Wd m}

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



theorem soft_armFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (lb : 191 ≤ n) (short : Stream12 T hn W)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X)
    (fit : mark.pinEnd F.length c π ≤ U.length)
    (full : U.length ≤ π+(d-c)) : ArmReader T hn X U := by
  obtain ⟨M,q,O',B,f,iy,ew,hf,tf,front,test⟩ := front_fixed hn fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  rw [word] at pre ⊢
  obtain ⟨after,early,long,shield⟩ := h.soft_reader53Fast ix tg src bit face single stream eq lo hi mark
    hw num lb hf iy tf test pre fit
  obtain ⟨_,_,ex⟩ := h.soft_reader ix tg src bit face single stream eq lo hi mark
    hw num hf iy tf test pre fit
  obtain ⟨u,hit,span,per⟩ := iy.label after
  have bar : Square.Bar (nextRoots T hn) O'.w (q (z+1)) (O'.s (z+1)) := by
    rw [span,per];exact Square.marked_bar hit
  obtain ⟨_,y,cy,py,run⟩ := bar
  let t := max π (O'.s (z+1)).start
  have visible := (mark.pin_before (π:=π) (by omega : 1 ≤ (mark.sheet F.length).whole c d)).1.trans_le fit
  have start : t < U.length := max_lt visible (early.trans_le fit)
  have last := ex full
  have rd := run.toReads.restrict (a:=t) (b:=(O'.s (z+1)).stop) (le_max_right ..)
    (start.trans last).le le_rfl
  refine ⟨y,t,_,cy,rd,start,?_,?_,by unfold t;omega⟩
  swap
  · rw [py]
    exact .inr shield
  have sub := face.slice.of_prefix (e:=c+(U.length-π)) pre src (by omega) (by omega) (by omega)
  have part := rd.restrict (b:=U.length) le_rfl start.le last.le
  obtain ⟨y',cy',py',rd'⟩ := sub.transfer cy part (le_max_left ..) (by omega)
  have ord := face.order
  have le : π ≤ t := le_max_left ..
  have := stream_short (c:=12) short.short eq cy' rd' (by omega) (by omega)
  omega

end Track.Records
end Burnside253.Paths


namespace Burnside253.Incoming
open Descending Adaptive Paths
variable {A B : Chain} {n : ℤ} {i j : ℕ}


end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live site flat)
open Square (Span Bar)
open Cube (patch)
variable {m n k i j N N' K : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {p p' : ℕ → ℕ}
    {O O' : Config m} {L U R a S V P X b : Wd m}
    {A B : Chain} {g : Cube T D hn N p O} {f : Cube T D' hn N' p' O'}
    {code : Wd m → ℕ}

theorem ReturnPair.keepFast [NarrowBound T] (pair : ReturnPair g f i L.length) (hf : Records f B)
    (lb : 191 ≤ n) (h : Ready T D' L U R a S) (init : O'.w=L++U++R)
    (long : 21*a.length ≤ U.length)
    (gap : ReturnGap (nextRoots T hn) O'.w (O'.s i).stop L.length K)
    (cost : K ≤ 32) (l r : Bool) (yes : Incoming.allow B n zero i true r = true) :
    f.w (patch i l false false) i = f.w (patch i l false r) i := by
  cases r
  · rfl
  obtain ⟨_,_,π,cut⟩ := (f.pin_step pair.on').side.face_cut (one:=hn) f.rules.selected
  obtain ⟨on,wide⟩ := hf.reader216 (by omega) pair.on' cut.absorbed (.of_cut cut) yes
  rcases lt_trichotomy (O'.s (i+1)).start L.length with early|hit|late
  · obtain ⟨_,x,cx,per,run⟩ := f.pin_start.bar _ on
    have cost' := hf.reader_guard lb pair.on' cut.absorbed (.of_cut cut) yes
    let c := max π (O'.s (i+1)).start
    have old := cut.old
    change 2*c+84*p' (i+1) < _ at wide
    have top : L.length ≤ c+32*x.p := by
      by_contra! late
      have v := gap x cx c (min L.length (O'.s (i+1)).stop)
        (run.restrict (le_max_right ..) (by omega) (min_le_right ..))
        (old.trans (le_max_left ..)) (min_le_left ..)
      have := Nat.mul_le_mul_right x.p cost
      have := x.pos
      omega
    have bar := ready_bar (hn:=hn) h f.rules.selected init
    have stop : (O'.s (i+1)).stop < L.length+U.length := by
      by_contra! passed
      exact early.ne (bar.1.2 cx run.toReads early.le passed).1
    obtain ⟨_,y,cy,py,back⟩ := bar
    have same : x=y := by
      have rd := run.toReads.restrict (a:=c) (b:=(O'.s (i+1)).stop)
        (le_max_right ..) (by omega) le_rfl
      rw [←per] at cost'
      apply cost'.unique cx rd cy top
      exact run.common back.toReads early.le le_rfl le_rfl stop.le
    subst y
    exfalso
    exact back.left (L.length-1) (by change L.length-1+1=L.length;omega)
      (run.at_pos _ (by omega) (by have := x.pos;omega))
  · exact pair.flat on hit l false
  obtain ⟨Z,hz⟩ := ready_gate h
  apply f.unturned pair.on' (P:=L) (U:=Z++R) (by rw [init,←hz];simp only [List.append_assoc])
    h.root pair.earlier.le _ l
  exact fun _ => ready_after h f.rules.selected init long f.pin_start on late

namespace Records
variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) [fw : Directed ix] (iy : Index (nextRoots T hn) N' p' O') [fy : Directed iy]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority code j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority code j)
    (fixed : Incoming.ZeroTest B n)
    (pair : ReturnPair g f i L.length)
    (ready : Ready T D' L U R a S) (init : O'.w=L++U++R)
    (long : 21*a.length ≤ U.length)
    (flatA : ∀ l s, g.w (patch i l s false) i = g.w (patch i l s true) i)
include h hf ix iy fw fy tg tf fixed pair ready init long flatA

theorem return_fullFast [NarrowBound T] (lb : 191 ≤ n)
    (gap : ReturnGap (nextRoots T hn) O'.w (O'.s i).stop L.length K)
    (cost : K ≤ 32) : Incoming.solve A n i = false := by
  obtain ⟨_,_,_,e,e',stop⟩ := pair.pre
  have pref := h.prefix_match hf ix iy e e' pair.on stop tg tf
  obtain ⟨col,tie,tags⟩ := g.return_tag_column f pair code
  refine h.last_from_columns hf pref fixed col tags ?_ ?_ ?_
  · intro l s
    change (entry A i).F l s false = (entry A i).F l s true
    rw [h.reading _ pref.lastA,h.reading _ pref.lastA,flatA]
  · intro l r yes
    rw [hf.reading _ pref.lastB,hf.reading _ pref.lastB,
      pair.keepFast hf lb ready init long gap cost l r yes]
  · intro left right other
    rw [tg _ pref.lastA,tf _ pref.lastB,tie]
    rfl

end Records
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}


theorem Records.directed_margin [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : Records g A) (ix : Index (nextRoots T one) N p O) [fw : Directed ix]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 191 ≤ n) (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream32 T one W) (short : Stream12 T one W) (hw : Primitive W)
    (miss : ¬ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (hull : MarkFrame g (Incoming.solve A n) mark F G j l r s) :
    ∃ c π, Margin mark F X U O.w (g.v (Incoming.solve A n)).w l r s c π := by
  let S := active N (Incoming.solve A n)
  let D := S.filter (· ≤ j)
  have cp := hull.copy
  have le := hull.order
  have low := hull.low
  by_cases ex : D.Nonempty
  swap
  · have none : ∀ u ∈ S, j < u :=
      fun u hu => lt_of_not_ge (fun le => ex ⟨u,Finset.mem_filter.mpr ⟨hu,le⟩⟩)
    have len := cp.toClearCopy.no_previous none src miss (by omega)
    have := cp.first none
    exact ⟨_,_,le_refl _,low,by omega,GridSlice.grow_head cp.toClearCopy none low le,
      .inl rfl,.inr ⟨rfl,fun h => (h.not_ge len).elim,.inl len⟩⟩
  let z := D.max' ex
  obtain ⟨bit,zj⟩ := Finset.mem_filter.mp (D.max'_mem ex)
  have last : ∀ u ∈ S, u ≤ j → u ≤ z :=
    fun u hu le => Finset.le_max' _ u (Finset.mem_filter.mpr ⟨hu,le⟩)
  obtain ⟨u,v,first,lv,early⟩ := hull.left
  obtain ⟨b,e,second,br,late⟩ := hull.right
  obtain ⟨start,stop⟩ := early z bit zj
  obtain ⟨f,c,π,face,cut,solo,off⟩ :=
    cp.left_face bit first second stop (by omega)
      (fun w hw zw => (late _ hw (lt_of_not_ge (fun le => zw.not_ge (last _ hw le)))).2) zj last
  have on := (mem_active.mp bit).1
  have sl := face.slice.reduce_end (show c ≤ r by omega) (by omega)
  by_cases clip : c < F.length
  · have old : (O.s z).stop ≤ π := face.old
    have early : (O.s z).start ≤ π+(F.length-c) := by unfold Span.stop at old;omega
    exact ⟨_,_,le_refl _,low,by omega,sl.crop clip.le (by omega),.inl rfl,
      .inr ⟨rfl,(fun _ _ => ⟨N,p,O,A,g,rfl,rfl,ix,fw,h,tg,z,bit,_,_,_,_,face,solo,
        stop.trans (first.bounds.1.le.trans (lv.trans (le.trans (br.trans (Nat.le_succ _))))),clip.le,rfl,by intro bad;omega⟩),.inr (h.clear_left ix tg fixed pre src bit early)⟩⟩
  have vc := first.bounds.1
  have hi : r ≤ F.length+10*W.length := hull.high
  have cl : F.length ≤ c := by omega
  refine ⟨c,π,cl,by omega,off,sl,.inr (face.wall (g.pin_start.bar _ on)),.inl ?_⟩
  have sub : LeftFace T one O (g.v (Incoming.solve A n)) z f c π r :=
    ⟨face.old,face.absorbed,face.start,face.stop,face.cut,face.output,
      sl.order,sl.bound,sl.oldBound,sl.copy⟩
  let H := mark.sheet F.length
  have num := hull.count
  have four : 4 ≤ H.whole c r := by
    have := H.starts_mono (show c ≤ l by omega)
    change 4 ≤ H.whole l r at num
    unfold Grid.whole at num ⊢;omega
  have cap := h.soft_full ix tg src bit sub solo.single stream hull.eq cl hi mark hw four fixed pre
  have fc := face.cut
  refine ⟨max F.length f,le_max_left ..,by omega,
    ⟨N,p,O,A,g,rfl,rfl,ix,fw,h,tg,z,bit,_,_,_,_,face,solo,
      stop.trans (first.bounds.1.le.trans (lv.trans (le.trans (br.trans (Nat.le_succ _))))),le_rfl,by omega,
      fun _ => ⟨rfl,rfl,rfl⟩⟩,?_,?_,cap,?_,?_⟩
  · have pos := mark.mark_pos
    by_cases yes : F.length ≤ f
    · obtain ⟨_,y,cy,_,run⟩ := (g.valid _).bar _ on
      rw [max_eq_right yes]
      exact mark.leftOK hw hull.eq _ cy _ (by omega)
        (run.toReads.restrict start yes face.stop)
    intro bad
    omega
  · simpa only [max_eq_right cl] using (face.flank ((g.valid _).bar _ on) start).2
  swap
  · intro d fit sum
    have limit := ((H.contains_iff (a:=c) (b:=r) (i:=H.starts c+2)).mpr
      ⟨by omega,by unfold Grid.whole at four;omega⟩).2.2
    change U.length < π+(H.hi (H.starts c+2)-c) at cap
    apply h.full_donor ix tg fixed pre src bit sub solo.single fit (by omega)
      short hull.eq mark hw cl hi four
    rcases le_total F.length f with a|a
    · rwa [max_eq_right a] at sum
    rw [max_eq_left a] at sum
    have z := H.ends_le_starts F.length
    have z' : H.starts F.length = 0 := sheet_zero mark _
    have w := H.ends_mono a
    change H.ends d = H.ends F.length + 4 at sum
    change H.ends d = H.ends f + 4
    omega
  intro fit
  apply h.soft_armFast ix tg src bit sub solo.single stream hull.eq cl hi mark hw four lb short fixed pre fit
  change U.length < π+(H.hi (H.starts c+2)-c) at cap
  have bound := ((H.contains_iff (a:=c) (b:=r) (i:=H.starts c+2)).mpr
    ⟨by omega,by unfold Grid.whole at four;omega⟩).2.2
  omega

theorem Records.marginFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 191 ≤ n) (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream32 T one W) (short : Stream12 T one W) (hw : Primitive W)
    (miss : ¬ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (hull : MarkFrame g (Incoming.solve A n) mark F G j l r s) :
    ∃ c π, Margin mark F X U O.w (g.v (Incoming.solve A n)).w l r s c π := by
  obtain ⟨M,q,H,B,u,iy,word,hf,tf,front,v,hv,out,copy,pairs⟩ :=
    h.redirect ix tg hull.copy
  have reroute : MarkFrame u (Incoming.solve B n) mark F G v l r s := by
    refine ⟨out.trans hull.eq,hv,hull.order,hull.low,hull.high,copy,hull.count,?_,?_⟩
    · obtain ⟨a,b,gate,fit,early⟩ := hull.left
      refine ⟨a,b,out.symm ▸ gate,fit,?_⟩
      intro x hx le
      obtain ⟨j,hj,order,same⟩ := pairs x hx
      rw [←same]
      exact early _ hj (order.mpr le)
    obtain ⟨a,b,gate,fit,late⟩ := hull.right
    refine ⟨a,b,out.symm ▸ gate,fit,?_⟩
    intro x hx lt
    obtain ⟨j,hj,order,same⟩ := pairs x hx
    rw [←same]
    exact late _ hj (by omega)
  rw [←word] at src ⊢
  rw [←out] at miss ⊢
  exact hf.directed_margin iy tf lb fixed pre src stream short hw miss reroute

#print axioms Records.marginFast
end Burnside253.Paths.Track
end

-- Burnside253/FastThrough
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect

theorem readyFast (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T)
    (px : P++x <+: X) (xu : x <+: U) (rt : Selection.Root T k a)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten) (wide : 21*a.length ≤ x.length) :
    ∃ b R S, X=P++b++R ∧ x <+: b ∧ Ready T (withRoots T) P b R a S ∧
       2*b.length ≤ (n+44)*a.length := by
  have hn : 1 ≤ n := by omega
  have can := TailChart.fixed_strip (by omega) left
  have fit := can.2
  rw [←nextRoots_eq T (withRoots T) hn rfl] at fit
  have hx := (xu.trans pre)
  have fx : FracPower a x := ⟨_,hx.isInfix⟩
  have size := fit a rt x (List.infix_append_right.trans px.isInfix) fx
  have floor := Nat.mul_le_mul_right a.length lb
  have base : x <+: (List.replicate n a).flatten :=
    S44b.prefix_pow_comparable hx (List.prefix_refl _)
      (by rw [length_flatten_replicate];rw [Nat.add_mul] at size;omega)
  obtain ⟨tail,ht⟩ := base
  obtain ⟨R,hx⟩ := px
  have ha := (at_root (D:=withRoots T) rfl hn).mpr rt
  obtain ⟨H,L,K,B,eh,eb,mx⟩ :=
    extend_occ ((setData T (withRoots T)).toTower.ctxS (k+1) 10) P x R ⟨a,ha,fx⟩
  obtain ⟨c,hc,fr⟩ := mx.1
  obtain ⟨N,l,r,reach,_⟩ := Paths.align hn rt ((at_root (D:=withRoots T) rfl hn).mp hc)
    (L:=[]) (by simpa using ht : []++x++tail=(List.replicate n a).flatten)
    (by omega) fr
  rw [List.append_nil] at l
  obtain ⟨F,eq⟩ := l
  obtain ⟨G,pg⟩ := pre
  have fu : FracPower a (L++U++[]) := by
    refine ⟨N+i,F,G,?_⟩
    rw [flatten_replicate_add,←eq,←pg];simp only [List.append_assoc,List.append_nil]
  have nil := (occ.2 L [] H Q eh (by simp) ⟨a,ha,fu⟩).1
  subst L
  rw [List.append_nil] at eh
  subst H
  rw [List.nil_append] at reach mx
  have word : X=P++(x++K)++B := by rw [←hx,eb];simp only [List.append_assoc]
  have len := fit a rt _ (by rw [word];exact List.infix_append_right.trans List.infix_append_left) reach
  obtain ⟨D,hd⟩ := r
  have pw : x++K <+: (List.replicate (n+N) a).flatten :=
    ⟨D,by rw [flatten_replicate_add,←ht,List.append_assoc,List.append_assoc,hd]⟩
  have lim := len
  rw [Nat.add_mul] at lim
  obtain ⟨S,hs⟩ := S44b.prefix_pow_comparable pw
    (List.prefix_refl (List.replicate n a).flatten) (by rw [length_flatten_replicate];omega)
  exact ⟨_,_,_,word,List.prefix_append _ _,⟨by rw [←word];exact can.1,rt,mx,hs,
    by rw [List.length_append];omega,by omega⟩,len⟩


end Protect
end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {b S C' H d₁ d₂ d₃ v₀ Y : Wd m}

namespace Protect
local notation "cv" => T.toTower.cls k

theorem first_productFast (h : Ready T (withRoots T) L U R b S)
    (p1 : (setData T (withRoots T)).TurnP1 k b L H d₁ d₂ d₃ v₀ Y)
    (lb : 191 ≤ n) :
    H++d₃++v₀++invRev L ∈ T.Can k := by
  have fp : FracPower (invRev b) v₀ := ⟨n,d₂,[],by rw [List.append_nil,p1.hv₀]⟩
  have rt := h.root.inverse le_rfl
  have len := p1.len
  have p := p1.hD₂
  have floor := Nat.mul_le_mul_right b.length lb
  have long : 10*(invRev b).length ≤ v₀.length := by rw [FreeGroup.invRev_length];omega
  obtain ⟨j,M,e⟩ := S44.rot_pow_prefix (k:=10) rt.prim.length_pos fp long
  have rb := rt.rotate h.pos le_rfl j
  have left := p1.hZ
  rw [setData_Can_of_le T (withRoots T) le_rfl] at left
  have right := h.back_can
  rw [S41.invRev_pow,←p1.hv₀] at right
  rw [←e] at left right ⊢
  simp only [List.append_assoc] at left right ⊢
  simpa only [List.append_assoc] using T.ih11 k le_rfl _ (H++d₃) (M++invRev Y)
    (invRev R++invRev U++d₂) (M++invRev L) rb.prim rb.red rb.fresh
    (by simpa only [List.append_assoc] using left)
    (by simpa only [List.append_assoc] using right) 10 le_rfl

theorem through_firstFast (h : Ready T (withRoots T) L U R b S)
    (g : Corresponds T (withRoots T) L R S A B C')
    (p1 : (setData T (withRoots T)).TurnP1 k b L H d₁ d₂ d₃ v₀ Y)
    (lb : 191 ≤ n) (high : 2*U.length ≤ (n+44)*b.length) :
    ∃ J, J <+: v₀ ∧ 22*b.length ≤ J.length ∧
      H++d₃++J <+: A++B ∧ A.length ≤ (H++d₃).length := by
  have pow : invRev (List.replicate n b).flatten = d₂++v₀ := by rw [S41.invRev_pow,p1.hv₀]
  have len := p1.len
  have p := p1.hD₂
  have floor := Nat.mul_le_mul_right b.length lb
  rw [Nat.add_mul] at high
  have cls : cv (H++d₃) = cv (L++(invRev (List.replicate n b).flatten).take d₂.length) := by
    rw [pow,List.take_left];exact type2_cls p1.tri p1.hL
  have can : H++d₃++(invRev (List.replicate n b).flatten).drop d₂.length++invRev L ∈ T.Can k := by
    rw [pow,List.drop_left];exact first_productFast h p1 lb
  obtain ⟨t,more,le,pre,early⟩ := h.extension_more rfl g (by omega) cls can
    (m₀:=d₂.length) (by simp [Transport.part]) le_rfl
  rw [pow,Transport.part,List.drop_left] at pre
  exact ⟨_,List.take_prefix _ _,by rw [List.length_take];omega,pre,by simpa using early⟩

end Protect
end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {b S C' H d₁ d₂ d₃ v₀ Y K J : Wd m} {e : ℕ}

namespace Protect

theorem type3Fast {e₁ e₂ Y' Y₀ : Wd m}
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T)
    (px : L++x <+: X) (xu : x <+: U) (rt : Selection.Root T k b)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc L U R)
    (wide : 21*b.length ≤ x.length)
    (pw : U <+: (List.replicate i b).flatten)
    (p1 : (setData T (withRoots T)).TurnP1 k b L H d₁ d₂ d₃ v₀ Y₀)
    (cut : d₃=Q++e₁++K) (src : U=invRev v₀++invRev K++e₂++Y')
    (red : FreeGroup.reduce ((H++Q++e₁)++(e₂++(Y'++R)))=(H++Q++e₁)++(e₂++(Y'++R)))
    (ne : Y' ≠ []) (word : H++Q <+: Z) (bound : e ≤ (H++Q).length) :
    ReturnAt T L b X Z e := by
  obtain ⟨u,r,s,source,xp,h,high⟩ := readyFast lb left px xu rt occ pw wide
  obtain ⟨A,B,C,g⟩ := h.exists_corresponding rfl
  obtain ⟨J,fj,long,pre,early⟩ := through_firstFast h g p1 lb high
  have fp : FracPower (invRev b) (invRev (e₂++Y')++(K++J)) := by
    have fr := fracPower_invRev (show FracPower b U from ⟨_,pw.isInfix⟩)
    rw [src] at fr
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] at fr ⊢
    obtain ⟨D,ed⟩ := fj
    exact Sec72.fracPower_infix fr (show _ <+: _ from ⟨D,by simp only [List.append_assoc,ed]⟩).isInfix
  have pre' : H++Q++e₁++K++J <+: A++B := by simpa only [cut,List.append_assoc] using pre
  have old : FreeGroup.reduce (((H++Q++e₁)++(e₂++Y'))++R)=((H++Q++e₁)++(e₂++Y'))++R := by
    simpa only [List.append_assoc] using red
  have first := first_start h g pre' (by omega) fp old
    (by intro eq;exact ne (List.append_eq_nil_iff.mp eq).2)
  rw [List.length_append] at first
  have low : e ≤ A.length := by omega
  have firstPre : H++Q <+: A++B :=
    ((List.prefix_append _ _).trans ((List.prefix_append _ _).trans (List.prefix_append _ _))).trans pre'
  exact ⟨_,_,_,_,_,_,source,(le_trans (by omega) (wide.trans xp.length_le)),high,h,g,take_base word firstPre bound low,low⟩

end Protect
end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect

theorem Type3Info.return_atFast {H Y : Wd m} {e : ℕ}
    (info : Type3Info T P U Q a L H Y)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (px : P++x <+: X)
    (xu : x <+: U) (rt : Selection.Root T k a)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (wide : 21*a.length ≤ x.length)
    (pw : U <+: (List.replicate i a).flatten)
    (ne : Y ≠ []) (word : L++H <+: Z) (bound : e ≤ (L++H).length) :
    ReturnAt T P a X Z e := by
  obtain ⟨_,_,_,_,_,_,_,_,p1,cut,src,red⟩ := info
  exact type3Fast lb left px xu rt occ wide pw p1 cut src red ne word bound

end Protect
end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {c d π j t : ℕ} {Y : Config m} {b S H d₁ d₂ d₃ e₁ e₂ e₃ Q' K : Wd m}

namespace Protect
local notation "cv" => T.toTower.cls k

theorem type2_rightFast [Burnside253.Paths.Hub.Stable T] (lb : 191 ≤ n) (right : X ∈ Decided.fixedWords T)
    (yq : y++R <:+ X) (yu : y <:+ U) (rt : Selection.Root T k b)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc L U R)
    (wide : 21*b.length ≤ y.length)
    (hv : U++invRev V=(List.replicate n b).flatten)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2
       L R V E d₁ d₂ d₃ H e₁ e₂ e₃ Q')
    (word : Z=E++d₃++H++e₃++Q')
    (pre : K <:+ E++d₃) (reach : invRev K <+: invRev d₂++U)
    (short : H.length+K.length ≤ 22*b.length)
    (sl : GridSlice (invRev Z) Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Y.w = F++ten W++G) (hi : d ≤ F.length+10*W.length)
    (lo : c ≤ (mark.sheet F.length).lo j) (fin : (mark.sheet F.length).hi (j+2) ≤ d)
    (good : j+2 < (mark.sheet F.length).size)
    (start : Q'.length+e₃.length ≤ π+((mark.sheet F.length).lo (j+2)-c))
    (stop : π+((mark.sheet F.length).hi (j+2)-c) ≤ Q'.length+e₃.length+H.length+K.length) :
    ReturnAt T (invRev R) ((invRev b).rotate V.length) (invRev X) (invRev Z)
      (π+((mark.sheet F.length).hi j-c)) := by
  let b' := (invRev b).rotate V.length
  have hit : Selection.Root T k b' := (rt.inverse le_rfl).rotate one le_rfl _
  have per : b'.length=b.length := by simp [b']
  have rev : invRev U++V=(List.replicate n b').flatten := by
    rw [show b'=(invRev b).rotate V.length by rfl,
       ←L515.pow_rotate (rt.inverse le_rfl).prim.length_pos,←S41.invRev_pow,←hv,
       FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.rotate_append_length_eq]
  have back : invRev (List.replicate n b').flatten=invRev e₁++invRev H++(invRev d₂++U) := by
    rw [←rev,cut.hv]
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  have old : invRev Z ∈ T.Can k := by
    apply T.invRev_mem_can le_rfl
    have t := cut.hres
    change (setData T (withRoots T)).can k _ = _ at t
    rw [setData_can_of_le T (withRoots T) le_rfl] at t
    rw [word,←t]
    exact T.toTower.can_mem _ le_rfl _
  have px : invRev R++invRev y <+: invRev X := by
    simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix yq
  obtain ⟨u,r,s,src,xp,h,high⟩ := readyFast lb (fixed_rev227 (by omega) right) px
    (prefix_invRev_of_suffix yu) hit (reverse_occ one rfl occ) (i:=n) ⟨_,rev⟩
    (by rw [FreeGroup.invRev_length,per];exact wide)
  obtain ⟨A,B,C,g⟩ := h.exists_corresponding rfl
  have tri := (setData T (withRoots T)).toTower.tri_invRev (i:=k) (by simp) cut.triE
  have cls := type2_cls tri
    (show invRev R=invRev Q'++invRev e₂ by rw [cut.hR,FreeGroup.invRev_append])
  have pow : invRev e₁++(invRev H++invRev K) <+: invRev (List.replicate n b').flatten := by
    obtain ⟨R₀,pp⟩ := reach
    exact ⟨R₀,by rw [back,←pp];simp only [List.append_assoc]⟩
  have seen : (invRev Q'++invRev e₃)++(invRev H++invRev K) <+: invRev Z := by
    obtain ⟨A,eq⟩ := pre
    exact ⟨invRev A,by rw [word,←eq];simp only [FreeGroup.invRev_append,List.append_assoc]⟩
  have compl : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).IsCompl b U V :=
    ⟨invRev V,hv,by change V = winv TowerGlue.linv (invRev V);rw [TowerGlue.winv_linv,FreeGroup.invRev_invRev]⟩
  have len : e₁.length < 10*b.length :=
    ((selected_axioms one (D:=withRoots T) rfl).cost_sides ((at_root rfl one).mpr rt) compl cut).2.1
  have price := Nat.mul_le_mul_right b.length lb
  refine ⟨_,_,_,_,_,_,src,?_,high,h,g,
    residual (j:=j) h g old seen cls pow ?_ sl mark hw eq hi lo fin good ?_ ?_⟩
  · have := xp.length_le;rw [FreeGroup.invRev_length] at this; rw [per];omega
  · rw [Nat.add_mul,per] at high
    simp only [List.length_append,FreeGroup.invRev_length,per];omega
  · simpa only [List.length_append,FreeGroup.invRev_length] using start
  · simp only [List.length_append,FreeGroup.invRev_length];omega


theorem first_or_fillFast {v₀ Y₀ : Wd m} {e : ℕ}
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T)
    (px : L++x <+: X) (xu : x <+: U) (rt : Selection.Root T k b)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc L U R)
    (wide : 21*b.length ≤ x.length)
    (hv : U++invRev V=(List.replicate n b).flatten)
    (p1 : (setData T (withRoots T)).TurnP1 k b L E d₁ d₂ d₃ v₀ Y₀)
    (base : E++d₃ <+: Z) (suf : K <:+ d₃) (le : e+K.length ≤ (E++d₃).length) :
    ReturnAt T L b X Z e ∨ (invRev K <+: invRev d₂++U ∧ K.length < 10*b.length) := by
  obtain ⟨u,r,s,source,xp,h,high⟩ := readyFast lb left px xu rt occ (i:=n) ⟨_,hv⟩ wide
  obtain ⟨A,B,C,g⟩ := h.exists_corresponding rfl
  obtain ⟨J,fj,long,seen,_⟩ := through_firstFast h g p1 lb high
  by_cases early : e ≤ A.length
  · exact .inl ⟨_,_,_,_,_,_,source,(le_trans (by omega) (wide.trans xp.length_le)),high,h,g,
      take_base base ((List.prefix_append _ _).trans seen) (by omega) early,early⟩
  right
  have fr : FracPower (invRev b) (K++J) := by
    obtain ⟨F,eq⟩ := suf
    obtain ⟨tail,te⟩ := seen
    rw [←eq,←List.append_assoc,List.append_assoc (E++F)] at te
    have ap : A <+: E++F := List.prefix_of_prefix_length_le (List.prefix_append _ B)
      (show E++F <+: A++B from ⟨(K++J)++tail,by rw [←List.append_assoc];exact te⟩)
      (by rw [←eq,← List.append_assoc,List.length_append] at le;omega)
    obtain ⟨H,hh⟩ := ap
    rw [←hh,List.append_assoc A H,List.append_assoc A (H++_)] at te
    exact Sec72.fracPower_infix (h.cost rfl g).2.2.2
      ⟨H,tail, List.append_cancel_left te⟩
  have tiny : K.length < 10*b.length := by
    have free := soft_side (one:=h.pos) (T:=T) (A:=d₃) ⟨_,_,_,p1.tri,.inr (.inr rfl)⟩
    have := Sec72.Free.bnd (nextRoots T h.pos).rotate
      (show invRev b ∈ (nextRoots T h.pos).set from rt.inverse le_rfl) free _ suf.isInfix
      (Sec72.fracPower_infix fr List.infix_append_left)
    rwa [FreeGroup.invRev_length] at this
  obtain ⟨R',rj⟩ := fj
  have whole : d₂++J++R'=(List.replicate n (invRev b)).flatten := by
    rw [List.append_assoc,rj,p1.hv₀]
  have inv := rt.inverse le_rfl
  obtain ⟨N,reach,_⟩ := Paths.align h.pos inv inv whole
    (by rw [FreeGroup.invRev_length];omega) (P:=K) (Q:=[]) (by simpa using fr)
  have rev := prefix_invRev_of_suffix reach
  rw [FreeGroup.invRev_append,S41.invRev_pow,FreeGroup.invRev_invRev] at rev
  have up : invRev d₂++U <+: invRev d₂++(List.replicate n b).flatten :=
    ⟨invRev V,by rw [List.append_assoc,hv]⟩
  refine ⟨?_,tiny⟩
  have small : invRev K <+: invRev d₂++(List.replicate n b).flatten := by
    obtain ⟨tail,ee⟩ := rev
    have sub : invRev K <+: invRev d₂++(List.replicate (N+n) b).flatten :=
      ⟨tail++(List.replicate n b).flatten,by rw [←List.append_assoc,ee,flatten_replicate_add,List.append_assoc]⟩
    apply List.prefix_of_prefix_length_le sub
      (show invRev d₂++(List.replicate n b).flatten <+: invRev d₂++(List.replicate (N+n) b).flatten from
      ⟨(List.replicate N b).flatten,by rw [Nat.add_comm N n,flatten_replicate_add,List.append_assoc]⟩)
    rw [List.length_append,length_flatten_replicate,FreeGroup.invRev_length]
    have := Nat.mul_le_mul_right b.length lb;omega
  exact List.prefix_of_prefix_length_le small up
    (by rw [FreeGroup.invRev_length,List.length_append];have := xu.length_le;omega)



theorem type2_fourFast [Burnside253.Paths.Hub.Stable T] {v₀ Y₀ T' : Wd m} {e : ℕ}
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : T' ∈ Decided.fixedWords T)
    (px : L++x <+: X) (xu : x <+: U) (yq : y++R <:+ T') (yu : y <:+ U)
    (rt : Selection.Root T k b)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc L U R)
    (wide : 21*b.length ≤ x.length) (wide' : 21*b.length ≤ y.length)
    (hv : U++invRev V=(List.replicate n b).flatten)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2
       L R V E d₁ d₂ d₃ H e₁ e₂ e₃ Q')
    (p1 : (setData T (withRoots T)).TurnP1 k b L E d₁ d₂ d₃ v₀ Y₀)
    (short : H.length ≤ 12*b.length) (word : Z=E++d₃++H++e₃++Q')
    (sl : GridSlice (invRev Z) Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Y.w = F++ten W++G) (hi : d ≤ F.length+10*W.length)
    (lo : c ≤ (mark.sheet F.length).lo j) (fin : (mark.sheet F.length).hi (j+2) ≤ d)
    (good : j+2 < (mark.sheet F.length).size)
    (start : Q'.length+e₃.length ≤ π+((mark.sheet F.length).lo (j+2)-c))
    (stop : π+((mark.sheet F.length).hi (j+2)-c) ≤ Q'.length+e₃.length+H.length+d₃.length)
    (disjoint : e + (π+((mark.sheet F.length).hi (j+2)-c)) ≤ Z.length) :
    ReturnAt T L b X Z e ∨
    ReturnAt T (invRev R) ((invRev b).rotate V.length) (invRev T') (invRev Z)
      (π+((mark.sheet F.length).hi j-c)) := by
  let len := π+((mark.sheet F.length).hi (j+2)-c) - (Q'.length+e₃.length+H.length)
  let K := d₃.drop (d₃.length-len)
  have size : K.length=len := by unfold K len;rw [List.length_drop];omega
  have tail : K <:+ d₃ := List.drop_suffix _ _
  have base : E++d₃ <+: Z := ⟨H++e₃++Q',by rw [word];simp only [List.append_assoc]⟩
  by_cases leftMark : e ≤ E.length+d₃.length
  swap
  · right
    apply type2_rightFast (j:=j) (K:=[]) lb right yq yu rt occ wide' hv cut word
      List.nil_suffix (by exact List.nil_prefix) (by simp;omega)
      sl mark hw eq hi lo fin good start
    rw [word] at disjoint
    simp only [List.length_append] at disjoint
    rw [List.length_nil];omega
  have le : e+K.length ≤ (E++d₃).length := by
    rw [size,List.length_append]
    rw [word] at disjoint
    simp only [List.length_append] at disjoint
    unfold len
    omega
  rcases first_or_fillFast lb left px xu rt occ wide hv p1 base tail le with keep|⟨reach,tiny⟩
  · exact .inl keep
  right
  apply type2_rightFast (j:=j) lb right yq yu rt occ wide' hv cut word
    (tail.trans (List.suffix_append E d₃)) reach (by omega)
    sl mark hw eq hi lo fin good start
  rw [size]
  unfold len
  omega

end Protect
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N i j c w s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p q : ℕ → ℕ} {O Y Z H : Config m} {x y : State}

theorem Records.mirror_strongFast {g : Cube T (withRoots T) one N p O} {A : Chain}
    (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 191 ≤ n) (cp : StrongCopy g (Incoming.solve A n) j c w s) (hj : j ≤ N) :
    ∃ (q : ℕ → ℕ) (H : Config m) (C : Chain) (f : Cube T (withRoots T) one N q H),
      Index (nextRoots T one) N q H ∧ Records f C ∧
      (∀ j, live C j → (entry C j).tie = f.priority listCode j) ∧
      Reflected N p q O H ∧
      (∀ i, On N i → Incoming.solve C n (N+1-i) = Incoming.solve A n i) ∧
      (f.v (Incoming.solve C n)).w = invRev (g.v (Incoming.solve A n)).w ∧
      StrongCopy f (Incoming.solve C n) (N-j)
        ((g.v (Incoming.solve A n)).w.length-(c+w)) w (O.w.length-(s+w)) := by
  obtain ⟨q,H,C,f,base,iy,hf,tf⟩ := g.reversed_chart ix (by omega)
  have bits := h.reflect_solve hf (fun _ hj => g.reflected_at f base hj) tg tf
  exact ⟨q,H,C,f,iy,hf,tf,base,bits,(g.reflect_from f base bits).word,cp.mirror f base bits hj⟩

end Burnside253.Paths.Track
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

open FreeGroup (invRev)

theorem Records.side_rightFast [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 191 ≤ n) (fixed : Z ∈ Decided.fixedWords T) (suf : V <:+ Z) (src : V <:+ O.w)
    (stream : Stream32 T hn W) (eq : (g.v (Incoming.solve A n)).w = F++ten W++G)
    (mr : ¬ ReachesRight (g.v (Incoming.solve A n)).w V G)
    (pos : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (cp : StrongCopy g (Incoming.solve A n) j (F.length+r+2*W.length) (5*W.length) s)
    (hj : j ≤ N)
    (early : ∀ i ∈ active N (Incoming.solve A n), i ≤ j →
      ((g.v (Incoming.solve A n)).s i).stop < F.length+r+W.length)
    (late : ∀ i ∈ active N (Incoming.solve A n), j < i →
      F.length+r+8*W.length < ((g.v (Incoming.solve A n)).s i).start) :
    V.length < O.w.length-(s+5*W.length)+2*W.length ∧
      (GridGuard T hn (invRev Z) (invRev V) → V.length < O.w.length-(s+5*W.length)+W.length) := by
  obtain ⟨q,H,C,f,iy,hf,tf,base,bits,word,cp'⟩ := h.mirror_strongFast ix tg lb cp hj
  have out := g.reflect_from f base bits
  have inv : (f.v (Incoming.solve C n)).w = invRev G++ten (invRev W)++invRev F := by
    simp only [word,eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have len : (g.v (Incoming.solve A n)).w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have absent : ¬ReachesLeft (f.v (Incoming.solve C n)).w (invRev V) (invRev G) := by
    rw [word]
    rintro ⟨R,h₁,h₂,h₃⟩
    have a₁ := S71d.invRev_suffix_of_prefix h₁
    have a₂ := S71d.invRev_suffix_of_prefix h₂
    rw [FreeGroup.invRev_invRev] at a₁ a₂
    rw [FreeGroup.invRev_length] at h₃
    exact mr ⟨_,a₁,a₂,by rwa [FreeGroup.invRev_length]⟩
  have active' (i : ℕ) (hi : i ∈ active N (Incoming.solve C n)) :
      N+1-i ∈ active N (Incoming.solve A n) := by
    obtain ⟨on,bit⟩ := mem_active.mp hi
    apply mem_active.mpr
    refine ⟨on.reverse,?_⟩
    rwa [←bits _ on.reverse,show N+1-(N+1-i) = i by have := on.2;omega]
  have start : (g.v (Incoming.solve A n)).w.length-(F.length+r+2*W.length+5*W.length) =
      (invRev G).length+(W.length-r)+2*(invRev W).length := by
    rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega
  rw [start,show 5*W.length = 5*(invRev W).length by rw [FreeGroup.invRev_length]] at cp'
  have pre := prefix_invRev_of_suffix suf
  have sub : invRev V <+: H.w := by rw [base.word];exact prefix_invRev_of_suffix src
  suffices goal : (invRev V).length < O.w.length-(s+5*(invRev W).length)+2*(invRev W).length ∧
      (GridGuard T hn (invRev Z) (invRev V) →
        (invRev V).length < O.w.length-(s+5*(invRev W).length)+(invRev W).length) by
    simpa only [FreeGroup.invRev_length] using goal
  apply hf.side_left iy tf (fixed_rev227 (by omega) fixed) pre sub (reverse_stream stream) inv absent
    (by rwa [FreeGroup.invRev_length]) (by rw [FreeGroup.invRev_length];omega)
    (reverse_rigid phase rigid) cp'
  · intro i hi le
    have on := (mem_active.mp hi).1
    have cmp := late _ (active' _ hi) (by omega)
    have t := out.stop on.reverse ((g.valid _).bar _ on.reverse).bound
    rw [show N+1-(N+1-i) = i by have := on.2;omega] at t
    rw [FreeGroup.invRev_length,FreeGroup.invRev_length]
    omega
  intro i hi lt
  have on := (mem_active.mp hi).1
  have cmp := early _ (active' _ hi) (by have := on.2;omega)
  have t := out.start on.reverse
  rw [show N+1-(N+1-i) = i by have := on.2;omega] at t
  rw [FreeGroup.invRev_length,FreeGroup.invRev_length]
  omega

end Burnside253.Paths.Track
end
