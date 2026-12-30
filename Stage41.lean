module
public import LateBand
public import Stage11
public import Stage13
public import Stage19
public import Stage30
public import Stage31
public import Stage36
public import Stage38
public import Stage39
public import Stage40

@[expose] public section

-- Burnside253/SideFaceLength
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A separator in the interior permits an IH11 splice of the two
half-states. Its old class is that of the initial word. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N j i z c w s a b u v d e : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {A B P Q : Wd m}
local notation "cv" => T.toTower.cls k

theorem ClearGate.literal (gate : ClearGate (nextRoots T one) A a b) :
    ∃ L y R, Selection.Root T k y ∧ A = L ++ ten y ++ R ∧
      L.length = a ∧ (L++ten y).length = b := by
  obtain ⟨x,⟨y,hy,r,rfl⟩,rfl,rd⟩ := gate
  change Selection.Root T k y at hy
  change Reads A _ a (a+10*y.length) at rd
  let M := (A.drop a).take (10*y.length)
  have le := rd.bound
  have size : M.length = 10*y.length := by
    unfold M
    rw [List.length_take,List.length_drop]
    omega
  have fr : FracPower y M := by
    apply fracPower_of_letters hy.prim.length_pos (ρ:=r+a)
    intro i hi
    rw [size] at hi
    unfold M
    rw [List.getElem?_take_of_lt hi,List.getElem?_drop,rd.at_pos _ (by omega) (by omega),
      lineOf_pw,Nat.add_assoc]
  obtain ⟨j,eq⟩ := Sec72.eq_rotate_pow_of_frac fr size
  have cut : M = ten (y.rotate j) := eq
  have ll : (A.take a).length = a := by rw [List.length_take];omega
  refine ⟨A.take a,_,(A.drop a).drop (10*y.length),hy.rotate one le_rfl j,?_,ll,?_⟩
  · rw [←cut,List.append_assoc]
    unfold M
    rw [List.take_append_drop,List.take_append_drop]
  · rw [List.length_append,ll,←cut,size];rfl

namespace Track
variable {O Z Y C : Config m} {p : ℕ → ℕ} {x : State}

private theorem shared (pre : SamePrefix A B d) (eq : A = P++Q)
    (le : P.length ≤ d) : ∃ R, B = P++R := by
  have pref : B.take P.length = P := by
    calc
      _ = A.take P.length := by
        apply List.ext_getElem?
        intro i
        by_cases lo : i < P.length
        · rw [List.getElem?_take_of_lt lo,List.getElem?_take_of_lt lo,pre i (lo.trans_le le)]
        · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
            List.getElem?_eq_none (by rw [List.length_take];omega)]
      _ = _ := by rw [eq,List.take_left]
  exact ⟨B.drop P.length,by simpa only [pref] using (List.take_append_drop P.length B).symm⟩

theorem gate_length (old : O.w ∈ T.Can k) (left : C.w ∈ T.Can k) (right : Z.w ∈ T.Can k)
    (cls : cv O.w = cv Z.w * (cv Y.w)⁻¹ * cv C.w)
    (pre : SamePrefix Y.w C.w c) (post : SamePrefix (invRev Y.w) (invRev Z.w) d)
    (gate : ClearGate (nextRoots T one) Y.w a b) (before : b ≤ c) (after : Y.w.length-a ≤ d) :
    O.w.length+Y.w.length = C.w.length+Z.w.length := by
  obtain ⟨P,y,Q,hy,eq,lo,hi⟩ := gate.literal
  obtain ⟨R,l⟩ := shared pre eq (hi.le.trans before)
  have rev : invRev Y.w = invRev (ten y++Q) ++ invRev P := by
    rw [eq,List.append_assoc,FreeGroup.invRev_append]
  have len : (invRev (ten y++Q)).length ≤ d := by
    rw [FreeGroup.invRev_length]
    rw [eq,List.append_assoc,List.length_append] at after
    omega
  obtain ⟨S,r⟩ := shared post rev len
  have r' := congrArg invRev r
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append,FreeGroup.invRev_invRev,
    ←List.append_assoc] at r'
  rw [l] at left
  rw [r'] at right
  have can : invRev S ++ ten y ++ R ∈ T.Can k :=
    T.ih11 k le_rfl y (invRev S) Q P R hy.prim hy.red hy.fresh right left 10 le_rfl
  have eo : O.w = invRev S ++ ten y ++ R := by
    apply Bridge.can_eq old can
    rw [cls,r',l,eq]
    simp only [T.toTower.cls_append]
    group
  rw [eo,l,r',eq]
  simp only [List.length_append]
  omega

namespace Cube
variable (g : Cube T D one N p O)

theorem face_balance (hj : j ≤ N)
    (first : ClearGate (nextRoots T one) (g.v x).w a b)
    (mid : ClearGate (nextRoots T one) (g.v x).w u v)
    (last : ClearGate (nextRoots T one) (g.v x).w c e)
    (before : b ≤ u) (after : v ≤ c)
    (left : ∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop ≤ a)
    (right : ∀ i ∈ active N x, j < i → e ≤ ((g.v x).s i).start) :
    O.w.length + (g.v x).w.length = (g.v (beforeIndex x j)).w.length +
      (g.v (fromIndex x (j+1))).w.length := by
  have ab := first.bounds.1
  have uv := mid.bounds.1
  obtain ⟨C,reach,_,pre,_⟩ := (g.reach x).clear_right (j:=j) (b:=c) g.rules
    (last.bounds.1.trans_le last.bounds.2)
    (fun i hi le => (left _ hi le).trans (by omega)) (fun i hi lt => ⟨e,last,right i hi lt⟩)
  obtain ⟨Z,reach',_,post⟩ := (g.reach x).clear_back (j:=j) (b:=(g.v x).w.length-b) g.rules
    (by have := first.bounds.2;omega)
    (fun i hi le => ⟨_,first.mirror,Nat.sub_le_sub_left (left _ hi le) _⟩)
  rw [←active_beforeIndex] at reach
  rw [←active_fromIndex] at reach'
  rw [reach.unique g.rules (g.reach _)] at pre
  rw [reach'.unique g.rules (g.reach _)] at post
  have old := (g.valid zero).can
  rw [g.start] at old
  exact gate_length old (g.valid _).can (g.valid _).can (g.class_balance x hj)
    pre post mid (by omega) (by omega)
end Cube
end Track
end Burnside253.Paths
end

-- Burnside253/SideFaceRigid
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A rigid shift blocks both external images already at the first
and last cells. The guards in cells 1 and 7 (numbered from zero) leave
all five cells numbered 2 through 6, with their two outside letters. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (State)
open FreeGroup (invRev)
variable {m n k N a b c d i j r s t u v w q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ} {O Y : Config m} {x : State}
    {S : Finset ℕ} {F G W Z : Wd m}

namespace Cube
variable (g : Cube T D one N p O)


theorem strong_copy (hj : j ≤ N)
    (firstGate : ClearGate (nextRoots T one) (g.v x).w a c)
    (mid : ClearGate (nextRoots T one) (g.v x).w u v)
    (lastGate : ClearGate (nextRoots T one) (g.v x).w (c+w) d)
    (before : c ≤ u) (after : v ≤ c+w)
    (left : ∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop ≤ a)
    (right : ∀ i ∈ active N x, j < i → d ≤ ((g.v x).s i).start) :
    ∃ s, StrongCopy g x j c w s := by
  have sum := g.face_balance hj firstGate mid lastGate before after left right
  have ab := firstGate.bounds.1
  have pos : 0 < c := by omega
  have bound := lastGate.bounds.1.trans_le lastGate.bounds.2
  have h := g.reach x
  obtain ⟨Y,hy,yb,pre,kl,kr,last⟩ := h.clear_right (j:=j) g.rules bound
    (fun i hi l => (left _ hi l).trans (by omega)) (fun i hi l => ⟨d,lastGate,right i hi l⟩)
  have keep : ∀ i ∈ (active N x).filter (· ≤ j),
      ∃ a, ClearGate (nextRoots T one) Y.w a c ∧ (Y.s i).stop ≤ a := by
    intro i hi
    obtain ⟨mem,le⟩ := Finset.mem_filter.mp hi
    exact ⟨a,firstGate.copy pre (by omega) yb,by rw [kl i mem le];exact left i mem le⟩
  obtain ⟨s,sp,sb,align,before,post,nil⟩ := hy.clear_left g.rules pos (by omega) keep
  have shift : s + (g.v (beforeIndex x j)).w.length = c + O.w.length := by
    rw [←active_beforeIndex] at hy
    rw [← hy.unique g.rules (g.reach _)]
    omega
  refine ⟨s,?_,shift,by omega⟩
  have suffix := Reach.clear_drop Y.w O.w pos sp (by omega) sb align post
  have first (front : ∀ i ∈ active N x, j < i) : O = Y ∧ s = c := by
    apply nil
    ext i
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    exact fun hi => (front i hi.1).not_ge hi.2
  refine ⟨pos,sp,bound,by omega,?_,?_,?_,fun e => (first e).2,?_,?_,?_⟩
  · intro u hu
    have e := congrArg (fun W => W[u]?) suffix
    simp only [List.getElem?_drop] at e
    exact (pre _ (by omega)).trans e
  · intro i hi ij
    exact before i (Finset.mem_filter.mpr ⟨hi,ij⟩)
  · intro i hi ji
    have late := kr i hi ji
    have eq := hy.clear_site g.rules h.clear_old (h.on _ hi)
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
    rw [congrArg Config.w (first front).1,(first front).2]
    apply List.ext_getElem?
    intro i
    by_cases small : i < c+w+1
    · rw [List.getElem?_take_of_lt small,List.getElem?_take_of_lt small,pre i small]
    · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
        List.getElem?_eq_none (by rw [List.length_take];omega)]
  · intro back
    rwa [←last back]
theorem rigid_strong (hp : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T one) (W.rotate r))
    (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅) :
    ∃ j a b c d s, j ≤ N ∧
      ClearGate (nextRoots T one) (g.v x).w a b ∧
      ClearGate (nextRoots T one) (g.v x).w c d ∧
      F.length+r+W.length ≤ a ∧ b ≤ F.length+r+2*W.length ∧
      F.length+r+7*W.length ≤ c ∧ d ≤ F.length+r+8*W.length ∧
      (∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop < F.length+r+W.length) ∧
      (∀ i ∈ active N x, j < i → F.length+r+8*W.length < ((g.v x).s i).start) ∧
      StrongCopy g x j b (c-b) s := by
  obtain ⟨j,a,b,c,d,_,hj,first,last,lo,lo',hi,hi',early,late,_⟩ :=
    g.rigid_gates hp phase rigid eq none
  have cells := nine_shifts F G W hp phase
  unfold ten at eq
  rw [←eq] at cells
  have len : (g.v x).w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,length_flatten_replicate]
  obtain ⟨y,u,cy,l,h,rd⟩ := cells.pin rigid (i:=4) (by simp [shifts])
    (by simp only [Grid.hi,Grid.lo,shifts];omega)
  simp only [Grid.hi,Grid.lo,shifts] at l h
  have mid : ClearGate (nextRoots T one) (g.v x).w u (u+10*y.p) := ⟨y,cy,rfl,rd⟩
  obtain ⟨s,cp⟩ := g.strong_copy (d:=d) (w:=c-b) hj first mid
    (by rw [Nat.add_sub_of_le (show b ≤ c by omega)];exact last)
    (by omega) (by omega) (fun i hi le => (early i hi le).le.trans lo)
    (fun i hi gt => hi'.trans (late i hi gt).le)
  exact ⟨j,a,b,c,d,s,hj,first,last,lo,lo',hi,hi',early,late,cp⟩

theorem rigid_strong_five (hp : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T one) (W.rotate r))
    (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅) :
    ∃ j s, j ≤ N ∧ StrongCopy g x j
      (F.length+r+2*W.length) (5*W.length) s := by
  obtain ⟨j,a,b,c,d,s,hj,_,_,_,lo,hi,_,_,_,cp⟩ := g.rigid_strong hp phase rigid eq none
  exact ⟨j,_,hj,cp.trim lo (by omega)⟩

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/SideFaceMirror
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Reflection exchanges the two half-states. Both length equalities
and the outside blocking letters are retained. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N i j c w s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p q : ℕ → ℕ} {O Y Z H : Config m} {x y : State}

private theorem face_rev_take (W : Wd m) (u : ℕ) :
    (invRev W).take (W.length-u) = invRev (W.drop u) := by
  have eq := congrArg invRev (List.take_append_drop u W)
  rw [FreeGroup.invRev_append] at eq
  have len : (invRev (W.drop u)).length = W.length-u := by
    rw [FreeGroup.invRev_length,List.length_drop]
  rw [← eq,← len,List.take_left]

private theorem face_rev_drop (W : Wd m) (u : ℕ) :
    (invRev W).drop (W.length-u) = invRev (W.take u) := by
  have eq := congrArg invRev (List.take_append_drop u W)
  rw [FreeGroup.invRev_append] at eq
  have len : (invRev (W.drop u)).length = W.length-u := by
    rw [FreeGroup.invRev_length,List.length_drop]
  rw [← eq,← len,List.drop_left]

theorem ClearCopy.mirror {F : Roots (Fin m × Bool)}
    (cp : ClearCopy O Y (active N x) j c w s) (ord : Ordered F N p O)
    (base : Reflected N p q O H) (word : Z.w = invRev Y.w)
    (bits : ∀ i, On N i → y (N+1-i) = x i) (hj : j ≤ N) :
    ClearCopy H Z (active N y) (N-j) (Y.w.length-(c+w)) w (O.w.length-(s+w)) := by
  have yp := cp.pos
  have op := cp.oldPos
  have yb := cp.bound
  have ob := cp.oldBound
  have yl : Z.w.length = Y.w.length := by rw [word,FreeGroup.invRev_length]
  have ol : H.w.length = O.w.length := by rw [base.word,FreeGroup.invRev_length]
  have fw (i : ℕ) (hi : i ∈ active N x) : N+1-i ∈ active N y := by
    obtain ⟨on,b⟩ := mem_active.mp hi
    exact mem_active.mpr ⟨on.reverse,(bits _ on).trans b⟩
  have bw (i : ℕ) (hi : i ∈ active N y) : N+1-i ∈ active N x := by
    obtain ⟨on,b⟩ := mem_active.mp hi
    refine mem_active.mpr ⟨on.reverse,?_⟩
    rw [←bits _ on.reverse,show N+1-(N+1-i)=i by have := on.2;omega]
    exact b
  have front (h : ∀ i ∈ active N y, N-j < i) : ∀ i ∈ active N x, i ≤ j := by
    intro i hi
    have := h _ (fw i hi)
    omega
  have back (h : ∀ i ∈ active N y, i ≤ N-j) : ∀ i ∈ active N x, j < i := by
    intro i hi
    have := h _ (fw i hi)
    omega
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have eq := cp.letter (w+1-t) (by omega)
    rw [word,base.word]
    unfold invRev
    rw [List.getElem?_reverse (by rw [List.length_map];omega),
      List.getElem?_reverse (by rw [List.length_map];omega),List.getElem?_map,List.getElem?_map,
      List.length_map,List.length_map,
      show Y.w.length-1-(Y.w.length-(c+w)-1+t)=c-1+(w+1-t) by omega,
      show O.w.length-1-(O.w.length-(s+w)-1+t)=s-1+(w+1-t) by omega,eq]
  · intro i hi le
    have on := (mem_active.mp hi).1
    have e := base.stop on.reverse (ord.bar _ on.reverse).bound
    rw [show N+1-(N+1-i)=i by have := on.2;omega] at e
    have := cp.right _ (bw i hi) (by omega)
    omega
  · intro i hi lt
    have on := (mem_active.mp hi).1
    have e := base.start on.reverse
    rw [show N+1-(N+1-i)=i by have := on.2;omega] at e
    have := cp.left _ (bw i hi) (by omega)
    omega
  · intro h
    have := cp.last (front h)
    omega
  · intro h
    have := cp.first (back h)
    omega
  · intro h
    rw [word,base.word,
      show Y.w.length-(c+w)+w+1 = Y.w.length-(c-1) by omega,
      show O.w.length-(s+w)+w+1 = O.w.length-(s-1) by omega,
      face_rev_take,face_rev_take,cp.suffix_same (front h)]
  · intro h
    rw [word,base.word,
      show Y.w.length-(c+w)-1 = Y.w.length-(c+w+1) by omega,
      show O.w.length-(s+w)-1 = O.w.length-(s+w+1) by omega,
      face_rev_drop,face_rev_drop,cp.prefix_same (back h)]

theorem StrongCopy.mirror {g : Cube T D one N p O}
    (cp : StrongCopy g x j c w s) (f : Cube T D one N q H) (base : Reflected N p q O H)
    (bits : ∀ i, On N i → y (N+1-i) = x i) (hj : j ≤ N) :
    StrongCopy f y (N-j) ((g.v x).w.length-(c+w)) w (O.w.length-(s+w)) := by
  have all := (g.reflect_from f base bits).word
  have l : (f.v (beforeIndex y (N-j))).w = invRev (g.v (fromIndex x (j+1))).w := by
    refine (g.reflect_from f base ?_).word
    intro i hi
    have := hi.2
    simp only [beforeIndex,fromIndex,bits _ hi,show N+1-i ≤ N-j ↔ j+1 ≤ i by omega]
  have r : (f.v (fromIndex y (N-j+1))).w = invRev (g.v (beforeIndex x j)).w := by
    refine (g.reflect_from f base ?_).word
    intro i hi
    have := hi.2
    simp only [beforeIndex,fromIndex,bits _ hi,show N-j+1 ≤ N+1-i ↔ i ≤ j by omega]
  have ob := cp.oldBound
  have yb := cp.bound
  refine ⟨cp.toClearCopy.mirror (g.reach x).clear_old base all bits hj,?_,?_⟩
  · rw [l,base.word,FreeGroup.invRev_length,FreeGroup.invRev_length]
    have := cp.shiftR
    omega
  · rw [all,r,FreeGroup.invRev_length,FreeGroup.invRev_length]
    have := cp.shiftL
    omega

theorem Records.mirror_strong {g : Cube T (withRoots T) one N p O} {A : Chain}
    (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 229 ≤ n) (cp : StrongCopy g (Incoming.solve A n) j c w s) (hj : j ≤ N) :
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
end

-- Burnside253/SideFaceTerminal
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! The terminal marker grid admits the same two-sided alignment as
the rigid grid. A mark strictly between the two outer guards supplies
the old-class splice. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (State)
open Windows.Terminal (grid)
open Square (Bar Span)
variable {m n k N i j r s c d z f π l u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ} {O Y : Config m} {x : State}
    {P Q a F G W Z : Wd m}

/-- If the left image reaches the window, it supplies the entire visible
flank. The first cut of an invisible flank is the window boundary. -/
theorem LeftFace.flank (face : LeftFace T one O Y z f c π d)
    (bar : Bar (nextRoots T one) Y.w u (Y.s z)) (start : (Y.s z).start ≤ l) :
    Outer (nextRoots T one) Y.w l (max l f) ∧
    Geometry.Side (nextRoots T one).family Y.w (max l f) (max l c) := by
  constructor
  · by_cases vis : l ≤ f
    · obtain ⟨_,y,cy,_,rd⟩ := bar
      rw [max_eq_right vis]
      exact .inl ⟨y,cy,rd.restrict start vis face.stop⟩
    rw [max_eq_left (not_le.mp vis).le]
    exact Outer.empty _ _ _
  · intro y cy a b lo hi
    have := y.pos
    exact face.output y cy a b (by omega) (by omega)

namespace Cube
variable (g : Cube T D one N p O) (ha : NewFree T W) (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅) (mark : CyclicMark T one W a P Q i)
include g ha eq none mark

theorem terminal_strong :
    let H := grid F.length i W.length P.length mark.mark_pos mark.mark_fit
    ∃ j r s, j ≤ N ∧ r+5 < H.size ∧
      F.length ≤ H.lo r ∧ H.hi (r+5) ≤ F.length+10*W.length ∧
      H.hi r ≤ H.lo (r+5) ∧
      (∀ t ∈ active N x, t ≤ j → ((g.v x).s t).stop ≤ H.lo r) ∧
      (∀ t ∈ active N x, j < t → H.hi (r+5) ≤ ((g.v x).s t).start) ∧
      StrongCopy g x j (H.hi r) (H.lo (r+5)-H.hi r) s ∧
      4 ≤ H.whole (H.hi r) (H.lo (r+5)) := by
  let H := grid F.length i W.length P.length mark.mark_pos mark.mark_fit
  obtain ⟨j,r,_,hj,fit,lo,hi,ord,left,right,_,num⟩ :=
    g.terminal_indices ha eq none mark (mark.leftOK ha.1 eq) (mark.rightOK ha.1 eq)
  change H.hi (r+5) ≤ F.length+10*W.length at hi
  change H.hi r ≤ H.lo (r+5) at ord
  have first := next_cell H r
  have mid : H.hi (r+1) ≤ H.lo (r+2) := next_cell H (r+1)
  have mid' : H.hi (r+2) ≤ H.lo (r+3) := next_cell H (r+2)
  have mid'' : H.hi (r+3) ≤ H.lo (r+4) := next_cell H (r+3)
  have last : H.hi (r+4) ≤ H.lo (r+5) := next_cell H (r+4)
  have w0 : H.lo r+10*a.length ≤ H.hi r := Nat.add_le_add_left mark.start _
  have w1 : H.lo (r+1) ≤ H.hi (r+1) := Nat.le_add_right _ _
  have w2 : H.lo (r+2)+10*a.length ≤ H.hi (r+2) := Nat.add_le_add_left mark.start _
  have w3 : H.lo (r+3) ≤ H.hi (r+3) := Nat.le_add_right _ _
  have w4 : H.lo (r+4) ≤ H.hi (r+4) := Nat.le_add_right _ _
  have w5 : H.lo (r+5)+10*a.length ≤ H.hi (r+5) := Nat.add_le_add_left mark.start _
  have gate (k : ℕ) (le : H.hi k ≤ F.length+10*W.length) :
      ClearGate (nextRoots T one) (g.v x).w (H.lo k) (H.lo k+10*a.length) :=
    mark.mark_gate (r:=k) eq le
  obtain ⟨s,cp⟩ := g.strong_copy (w:=H.lo (r+5)-(H.lo r+10*a.length))
    (d:=H.lo (r+5)+10*a.length) hj (gate r (by omega)) (gate (r+2) (by omega))
    (by rw [Nat.add_sub_of_le (by omega)];exact gate (r+5) hi) (by omega) (by omega)
    left (fun t ht jt => w5.trans (right _ ht jt))
  exact ⟨j,r,_,hj,fit,lo,hi,ord,left,right,
    cp.trim (a:=H.hi r) (b:=H.lo (r+5)-H.hi r) w0 (by omega),num⟩

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/LineShort
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b C W I Z c U V X Y : Wd m}

private theorem sharp_count (limit : Sec72.Bnd c d a) (gap : ¬FracPower c a)
    (size : 1 < d)
    (strict : ∀ Y, Y <+: a → FracPower c Y → Y.length+1 < d)
    (fr : FracPower a V) (run : FracPower c V) : V.length+2 < 2*d := by
  obtain ⟨j,h⟩ := fr
  induction j generalizing V with
  | zero =>
    have len := h.length_le
    simp at len
    have := limit.pos
    simp [len];omega
  | succ j ih =>
    rw [List.replicate_succ,List.flatten_cons] at h
    rcases List.infix_append_iff.mp h with left|right|⟨X,Y,rfl,hx,hy⟩
    · have := limit _ left run;omega
    · exact ih run right
    have left := limit _ hx.isInfix (Sec72.fracPower_infix run List.infix_append_left)
    have right : Y <+: a := by
      cases j
      · simp at hy
        simp [hy]
      rw [List.replicate_succ,List.flatten_cons] at hy
      rcases le_total Y.length a.length with le|le
      · exact List.prefix_of_prefix_length_le hy (List.prefix_append _ _) le
      have sub := List.prefix_of_prefix_length_le (List.prefix_append _ _) hy le
      exact False.elim (gap (Sec72.fracPower_infix run (sub.isInfix.trans List.infix_append_right)))
    have z := strict _ right (Sec72.fracPower_infix run List.infix_append_right)
    rw [List.length_append];omega



theorem spinning {i : ℕ} (fr : FracPower a X) : FracPower (a.rotate i) X := by
  rw [List.rotate_eq_drop_append_take_mod]
  apply S44b.frac_conj
  rwa [List.take_append_drop]

theorem negative_blocks (hc : Selection.Root T k c)
    (pos : c.length < a.length) (fy : FracPower a Y) (gy : FracPower (invRev c) Y)
    (long : c.length < Y.length)
    (fa : FracPower a X) (gx : FracPower c X) :
    X.length+1 < a.length := by
  by_contra! bad
  obtain ⟨i,b,pre⟩ := S44b.frac_prefix_rot (by omega : 0 < a.length) fa
  have large : 1 ≤ b := by
    by_contra! fail
    have size := pre.length_le
    rw [length_flatten_replicate,List.length_rotate,show b = 0 by omega] at size
    have := hc.prim.length_pos
    omega
  have sub : a.rotate i <+: (List.replicate b (a.rotate i)).flatten := by
    simpa using (TowerFull.pow_prefix_le (a:=a.rotate i) large)
  let D := a.rotate i
  have e : D.length=a.length := List.length_rotate _ _
  have near : FracPower c (D.take X.length) := by
    rcases le_total X.length D.length with le|le
    · have x : X <+: D := List.prefix_of_prefix_length_le pre sub le
      obtain ⟨R,h⟩ := x
      rwa [←h,List.take_left]
    have y : D <+: X := List.prefix_of_prefix_length_le sub pre le
    exact Sec72.fracPower_infix gx ((List.take_prefix _ _).trans y).isInfix
  let d := (c.length+1)/2
  have lo : c.length ≤ 2*d := by unfold d;omega
  have hi : 2*d ≤ c.length+1 := by unfold d;omega
  have limit : Sec72.Bnd (invRev c) (d+1) D := by
    rintro V ⟨L,R,h⟩ inv
    by_contra! big
    have size := congrArg List.length h
    rw [List.length_append,List.length_append] at size
    have p : L++V.take d <+: D := by
      rw [← h]
      exact ⟨V.drop d++R,by simp only [List.append_assoc,← List.append_assoc (List.take _ _),List.take_append_drop]⟩
    have q : L++V.take d <+: D.take X.length := by
      apply List.prefix_of_prefix_length_le p (List.take_prefix _ _)
      rw [List.length_take,List.length_append,List.length_take];omega
    have fg := Sec72.fracPower_infix near (List.infix_append_right.trans q.isInfix)
    have f' := Sec72.fracPower_infix inv (List.take_prefix d V).isInfix
    have cap := inverse_intersection hc fg f'
    rw [List.length_take] at cap
    omega
  have strict : ∀ V, V <+: D → FracPower (invRev c) V → V.length+1 < d+1 := by
    intro V pre' inv
    by_contra! large'
    have q : V.take d <+: D.take X.length := by
      apply List.prefix_of_prefix_length_le ((List.take_prefix _ _).trans pre') (List.take_prefix _ _)
      rw [List.length_take,List.length_take];omega
    have fg := Sec72.fracPower_infix near q.isInfix
    have cap := inverse_intersection hc fg (Sec72.fracPower_infix inv (List.take_prefix d V).isInfix)
    rw [List.length_take] at cap
    omega
  have count := sharp_count limit (fun fail => by have := limit _ (List.infix_refl _) fail;omega)
    (by have := hc.prim.length_pos;omega) strict (spinning (i:=i) fy) gy
  omega

theorem Opposed.lane (opp : Opposed T a) :
    ∃ c X Y, Selection.Root T k c ∧ FracPower c X ∧ FracPower (invRev c) Y ∧
      FracPower a X ∧ FracPower a Y ∧ 54*c.length < X.length ∧ c.length < Y.length := by
  obtain ⟨c,X,Y,hc,gx,gy,fx,fy,l,r,total⟩ := opp
  by_cases long : 54*c.length < X.length
  · exact ⟨c,X,invRev Y,hc,gx,fracPower_invRev gy,fx,fy,long,by rw [FreeGroup.invRev_length];omega⟩
  exact ⟨invRev c,invRev Y,X,hc.inverse le_rfl,fracPower_invRev gy,
    by rwa [FreeGroup.invRev_invRev],fy,fx,by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega,
    by rw [FreeGroup.invRev_length];omega⟩
#print axioms negative_blocks
end Burnside253.Paths.WindowTurn
end

-- Burnside253/LineClip
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

private theorem middle_frame (eq : P++M++Q = F++X++G)
    (lp : P.length ≤ F.length) (lq : Q.length ≤ G.length) : X <:+: M := by
  have l : P <+: F++X++G := ⟨M++Q,by rw [← List.append_assoc];exact eq⟩
  have r : Q <:+ F++X++G := ⟨P++M,eq⟩
  obtain ⟨J,rfl⟩ := List.prefix_of_prefix_length_le l
    (show F <+: F++X++G from ⟨X++G,by simp⟩) lp
  obtain ⟨K,rfl⟩ := List.suffix_of_suffix_length_le r (List.suffix_append _ _) lq
  refine ⟨J,K,?_⟩
  apply List.append_cancel_right (bs:=Q)
  apply List.append_cancel_left (as:=P)
  simpa only [List.append_assoc] using eq.symm

theorem word_frame (word : D=P++M++Q) (l : P.length ≤ i) (r : i≤j)
    (stop : j≤P.length+M.length) :
    ∃ L X R, D=L++X++R ∧ L.length=i ∧ X.length=j-i ∧ X <:+: M := by
  let L := D.take i
  let X := (D.drop i).take (j-i)
  let R := (D.drop i).drop (j-i)
  have len : D.length=P.length+M.length+Q.length := by rw [word,List.length_append,List.length_append]
  have e : D=L++X++R := by
    simp only [L,X,R,List.append_assoc,List.take_append_drop]
  refine ⟨L,X,R,e,by unfold L;rw [List.length_take];omega,
    by unfold X;rw [List.length_take,List.length_drop];omega,
    middle_frame (word.symm.trans e) (by unfold L;rw [List.length_take];omega) ?_⟩
  unfold R
  rw [List.length_drop,List.length_drop];omega

theorem power_frame (one : 1 ≤ n) (ha : NewFree T a) (word : D=P++M++Q)
    (fa : FracPower a M) (l : P.length ≤ i) (stop : i+10*a.length≤P.length+M.length) :
    ∃ L W R, D=L++ten W++R ∧ L.length=i ∧ W.length=a.length ∧ NewFree T W := by
  obtain ⟨L,X,R,e,len,sx,sub⟩ := word_frame word l (by omega) stop
  have fr := Sec72.fracPower_infix fa sub
  obtain ⟨j,h⟩ := S44.rot_pow_prefix (k:=10) ha.1.length_pos fr (by omega)
  have eq : ten (a.rotate j) = X := h.eq_of_length (by rw [length_flatten_replicate,List.length_rotate];omega)
  exact ⟨L,a.rotate j,R,by rw [eq,e],len,List.length_rotate _ _,ha.rotate one j⟩

theorem clip_line (hc : Selection.Root T k c)
    (pos : c.length < a.length) (fy : FracPower a Y) (gy : FracPower (invRev c) Y)
    (long : c.length < Y.length)
    (word : D=P++M++Q) (fa : FracPower a M)
    (read : Reads D (lineOf c hc.prim q) i j)
    (meet : max i P.length ≤ min j (P.length+M.length)) :
    min j (P.length+M.length) - max i P.length + 1 < a.length := by
  obtain ⟨L,X,R,e,len,sx,sub⟩ := word_frame word (le_max_right ..) meet (min_le_right ..)
  rw [←sx]
  apply negative_blocks hc pos fy gy long (Sec72.fracPower_infix fa sub)
  apply (frac_iff hc.prim L X R).mpr
  refine ⟨q,?_⟩
  rw [←e]
  refine ⟨by omega,by have := read.bound;omega,?_⟩
  intro x lx ux
  exact read.at_pos x (by omega) (by omega)

theorem pair_occurs (ha : 0<a.length) (fa : FracPower a X) (len : X.length≤a.length) :
    X <:+: (List.replicate 2 a).flatten := by
  obtain ⟨i,b,pre⟩ := S44b.frac_prefix_rot ha fa
  by_cases z : b=0
  · subst b
    simp at pre
    simp [pre]
  have sub : a.rotate i <+: (List.replicate b (a.rotate i)).flatten := by
    simpa using (TowerFull.pow_prefix_le (a:=a.rotate i) (show 1≤b by omega))
  have sx := List.prefix_of_prefix_length_le pre sub (by rw [List.length_rotate];omega)
  have inside : a.rotate i <:+: (List.replicate 2 a).flatten := by
    simpa using (rotation_infix a i 1)
  exact sx.isInfix.trans inside
#print axioms clip_line
end Burnside253.Paths.WindowTurn
end

-- Burnside253/LineAnchor
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

theorem first_bar (hc : Selection.Root T k c) (pos : c.length < a.length)
    (fy : FracPower a Y) (gy : FracPower (invRev c) Y) (long : c.length < Y.length)
    (fx : FracPower a X) (gx : FracPower c X) (wide : 54*c.length < X.length)
    (word : D=P++(List.replicate 112 a).flatten++Q) :
    ∃ I, Bar (nextRoots T hn) D c.length I ∧ 51*c.length ≤ I.width ∧
      I.width+1 < a.length ∧ P.length+85*a.length < I.start ∧
      I.stop < P.length+90*a.length := by
  have short := negative_blocks hc pos fy gy long fx gx
  obtain ⟨L,R,s⟩ := pair_occurs (by omega) fx (by omega)
  let A := P++(List.replicate 87 a).flatten++L
  let B := R++(List.replicate 23 a).flatten++Q
  have e : D=A++X++B := by
    rw [word,show 112=87+(2+23) by decide,flatten_replicate_add,flatten_replicate_add,←s]
    simp only [A,B,List.append_assoc]
  have sizes := congrArg List.length s
  rw [List.length_append,List.length_append,length_flatten_replicate] at sizes
  have place : A.length=P.length+87*a.length+L.length := by
    rw [show A=P++(List.replicate 87 a).flatten++L from rfl,List.length_append,
      List.length_append,length_flatten_replicate]
  obtain ⟨q,read⟩ := (frac_iff hc.prim A X B).mp gx
  rw [←e] at read
  obtain ⟨l,r,hl,hr,run⟩ := Windows.maximal read
  have small := clip_line hc pos fy gy long word
    (show FracPower a (List.replicate 112 a).flatten from ⟨112,List.infix_refl _⟩)
    run.toReads (by rw [length_flatten_replicate];omega)
  rw [length_flatten_replicate] at small
  let I : Span := ⟨l,r-l⟩
  have length : 51*c.length ≤ I.width := by change _ ≤ r-l;omega
  have current : (nextRoots T hn).family.current (lineOf c hc.prim q) := ⟨_,hc,q,rfl⟩
  have bar : Bar (nextRoots T hn) D c.length I := by
    apply Square.Bar.of_long (p:=c.length) (by omega) current rfl
    change Run D _ l (l+(r-l))
    rw [Nat.add_sub_of_le (by omega : l≤r)]
    exact run
  refine ⟨I,bar,length,?_,?_,?_⟩
  · change r-l+1 < _;omega
  · change _ < l;omega
  · change l+(r-l) < _;omega

theorem align_bar (word : D=P++(List.replicate 112 a).flatten++Q)
    (late : P.length+92*a.length ≤ F.length) (early : F.length ≤ P.length+94*a.length)
    (bar : Bar (nextRoots T hn) D q I) (wide : 51*q ≤ I.width)
    (short : I.width+1 < a.length) (l : P.length+85*a.length < I.start)
    (under : I.start+21*q ≤ F.length) :
    ∃ J, Bar (nextRoots T hn) D q J ∧ 51*q ≤ J.width ∧ J.width+1 < a.length ∧
      P.length+85*a.length < J.start ∧ J.start+21*q ≤ F.length ∧
      F.length+21*q ≤ J.stop+a.length := by
  suffices aux : ∀ d : ℕ, F.length-I.start ≤ d →
      ∃ J, Bar (nextRoots T hn) D q J ∧ 51*q ≤ J.width ∧ J.width+1 < a.length ∧
        P.length+85*a.length < J.start ∧ J.start+21*q ≤ F.length ∧
        F.length+21*q ≤ J.stop+a.length by exact aux _ le_rfl
  intro d sz
  induction d generalizing I with
  | zero =>
    have := bar.pos
    omega
  | succ d ih =>
    by_cases yes : F.length+21*q ≤ I.stop+a.length
    · exact ⟨I,bar,wide,short,l,under,yes⟩
    obtain ⟨J,h,s,w⟩ := bar.next_power word (by omega) (by unfold Span.stop;omega)
    unfold Span.stop at yes
    exact ih h (by omega) (by omega) (by omega) (by omega) (by omega)
#print axioms first_bar
#print axioms align_bar
end Burnside253.Paths.WindowTurn
end

-- Burnside253/UnitDoor
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Opposite orientations in a cyclic interval. Each intersection of
the two orientations has length less than half a period. This leaves
forty periods of the opposite orientation between successive copies
of the long reading. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q s t N d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q R X Y H D a b c : Wd m} {I : Span}

private theorem opposed_trim (hc : Selection.Root T k c) (gx : FracPower c H)
    (gy : FracPower (invRev c) Y) (sub : Y <:+: H++R)
    (long : 32*c.length ≤ Y.length) :
    ∃ Z, Z <:+: R ∧ FracPower (invRev c) Z ∧ 31*c.length ≤ Z.length := by
  rcases List.infix_append_iff.mp sub with l|r|⟨A,B,rfl,l,r⟩
  · have := inverse_intersection hc (Sec72.fracPower_infix gx l) gy
    omega
  · exact ⟨_,r,gy,by omega⟩
  have cut := inverse_intersection hc (Sec72.fracPower_infix gx l.isInfix)
    (Sec72.fracPower_infix gy List.infix_append_left)
  rw [List.length_append] at long
  exact ⟨_,r.isInfix,Sec72.fracPower_infix gy List.infix_append_right,by omega⟩

theorem opposed_thirty_one (one : 1 ≤ n) (hc : Selection.Root T k c) (h : c.length < a.length)
    (fy : FracPower a Y) (gy : FracPower (invRev c) Y) (long : 33*c.length < Y.length)
    (fx : FracPower a (H++R)) (gx : FracPower c H) (wide : 51*c.length ≤ H.length)
    (size : (H++R).length=a.length) :
    ∃ b, Selection.Root T k b ∧ b.length=c.length ∧ (List.replicate 31 b).flatten <:+: R := by
  have pos := hc.prim.length_pos
  have cap : Y.length+1 < a.length := negative_blocks (hc.inverse le_rfl)
    (by rw [FreeGroup.invRev_length];exact h) (Sec72.fracPower_infix fx List.infix_append_left)
    (by rw [FreeGroup.invRev_invRev];exact gx) (by rw [FreeGroup.invRev_length];omega) fy gy
  obtain ⟨r,e⟩ := Sec72.eq_rotate_pow_of_frac (k:=1) fx (by omega)
  rw [S41.pow_one] at e
  have spun : FracPower (H++R) Y := by rw [e];exact spinning fy
  have sub := pair_occurs (by omega : 0 < (H++R).length) spun (by omega)
  rw [show 2=1+1 by decide,flatten_replicate_add,S41.pow_one] at sub
  have inside : ∃ Z, Z <:+: R ∧ FracPower (invRev c) Z ∧ 31*c.length ≤ Z.length := by
    rcases List.infix_append_iff.mp sub with l|l|⟨A,B,rfl,l,r⟩
    · exact opposed_trim hc gx gy l (by omega)
    · exact opposed_trim hc gx gy l (by omega)
    have small : B.length ≤ H.length := by
      by_contra! big
      have pre := List.prefix_of_prefix_length_le (List.prefix_append H R) r big.le
      have := inverse_intersection hc gx
        (Sec72.fracPower_infix gy (pre.isInfix.trans List.infix_append_right))
      omega
    have pre := List.prefix_of_prefix_length_le r (List.prefix_append H R) small
    have cut := inverse_intersection hc (Sec72.fracPower_infix gx pre.isInfix)
      (Sec72.fracPower_infix gy List.infix_append_right)
    rw [List.length_append] at long
    exact opposed_trim hc gx (Sec72.fracPower_infix gy List.infix_append_left) l.isInfix (by omega)
  obtain ⟨Z,z,hz,w⟩ := inside
  have root := hc.inverse le_rfl
  obtain ⟨j,pre⟩ := S44.rot_pow_prefix (k:=31) root.prim.length_pos hz
    (by rw [FreeGroup.invRev_length];exact w)
  exact ⟨_,root.rotate one le_rfl j,by rw [List.length_rotate,FreeGroup.invRev_length],pre.isInfix.trans z⟩

def OpposedDoor (T : TowerFull m n 10 0 (k : ℕ∞)) (D : Wd m) (s t q : ℕ) : Prop :=
  ∃ b, Selection.Root T k b ∧ b.length=q ∧ (List.replicate 31 b).flatten <:+: (D.drop s).take (t-s)

theorem OpposedDoor.shift (door : OpposedDoor T D s t q)
    (word : D=P++(List.replicate d a).flatten++Q)
    (lo : P.length ≤ s) (mid : s ≤ t) (hi : t+a.length ≤ P.length+d*a.length) :
    OpposedDoor T D (s+a.length) (t+a.length) q := by
  have step := block_window (z:=s-P.length) (d:=t-s) word (by omega)
  rw [←Nat.add_assoc,Nat.add_sub_of_le lo] at step
  unfold OpposedDoor at *
  rw [show t+a.length-(s+a.length)=t-s by omega,←step]
  exact door

theorem OpposedDoor.from_read (one : 1 ≤ n) (hc : Selection.Root T k c) (h : c.length < a.length)
    (fy : FracPower a Y) (gy : FracPower (invRev c) Y) (long : 33*c.length < Y.length)
    (word : D=P++(List.replicate d a).flatten++Q)
    (read : Reads D (lineOf c hc.prim q) s t)
    (wide : s+51*c.length ≤ t) (short : t ≤ s+a.length)
    (lo : P.length ≤ s) (hi : s+a.length ≤ P.length+d*a.length) :
    OpposedDoor T D t (s+a.length) c.length := by
  obtain ⟨L,V,B,e,l,v,sub⟩ := word_frame (i:=s) (j:=s+a.length) word lo
    (by omega) (by rw [length_flatten_replicate];omega)
  let H := V.take (t-s)
  let R := V.drop (t-s)
  have size : H.length=t-s := by unfold H;rw [List.length_take];omega
  have decomp : H++R=V := List.take_append_drop _ _
  have split : D=L++H++R++B := by rw [List.append_assoc L H R,decomp,e]
  have fx : FracPower a (H++R) := by rw [decomp];exact ⟨d,sub⟩
  have gx : FracPower c H := by
    apply (frac_iff hc.prim L H (R++B)).mpr
    refine ⟨q,?_⟩
    rw [←List.append_assoc (L++H),←split, l, size,Nat.add_sub_of_le (by omega : s ≤ t)]
    exact read
  obtain ⟨b,hb,sb,rep⟩ := opposed_thirty_one one hc h fy gy long fx gx (by omega)
    (by rw [decomp];omega)
  refine ⟨_,hb,sb,?_⟩
  have sl : (L++H).length=t := by rw [List.length_append];omega
  have sr : R.length=s+a.length-t := by unfold R;rw [List.length_drop];omega
  rw [split,List.append_assoc (L++H),←sr,←sl,List.drop_left,List.take_left]
  exact rep

theorem OpposedDoor.place (door : OpposedDoor T D s t q) :
    ∃ L b R, Selection.Root T k b ∧ b.length=q ∧ D=L++(List.replicate 31 b).flatten++R ∧
      s ≤ L.length ∧ L.length+31*q ≤ t := by
  obtain ⟨b,hb,pb,A,B,sub⟩ := door
  let L := D.take s ++ A
  let R := B ++ (D.drop s).drop (t-s)
  have pos := hb.prim.length_pos
  have len := congrArg List.length sub
  simp only [List.length_append,List.length_take,List.length_drop,length_flatten_replicate] at len
  refine ⟨L,b,R,hb,pb,?_,?_,?_⟩
  · unfold L R
    rw [←List.append_assoc _ B,List.append_assoc (D.take s) A,
      List.append_assoc (D.take s),sub,List.append_assoc,List.take_append_drop,List.take_append_drop]
  · unfold L;rw [List.length_append,List.length_take];omega
  · unfold L;rw [List.length_append,List.length_take];omega

variable {O : Config m} {v : ℕ → ℕ} {C : Descending.Chain}
    {l : Cube T (withRoots T) hn N v O}

theorem OpposedDoor.silent (door : OpposedDoor T O.w s t q)
    (hl : Records l C) (left : On N j) (right : On N (j+1))
    (before : (O.s j).stop ≤ s) (after : t ≤ (O.s (j+1)).start) :
    Descending.silent C j true := by
  obtain ⟨L,b,R,hb,pb,word,lo,hi⟩ := door.place
  have pair : O.w=L++ten b++[]++ten b++((List.replicate 11 b).flatten++R) := by
    rw [word,show 31=10+10+11 by decide,flatten_replicate_add,flatten_replicate_add]
    simp only [ten,List.append_nil,List.append_assoc]
  exact (hl.silent_pair left right pair hb hb (by omega) (by
    simp only [List.length_append,List.length_nil,ten,length_flatten_replicate]
    omega)).1


/-- A different period overlaps this interval in fewer than eleven copies
and cannot be contained in it. Thus either the first twenty or the last
twenty copies are free, even though these two intervals overlap. -/
theorem OpposedDoor.dual_silent (door : OpposedDoor T O.w s t q)
    (hl : Records l C) (il : Index (nextRoots T hn) N v O)
    (left : On N j) (mid : On N (j+1)) (right : On N (j+2))
    (before : (O.s j).stop ≤ s) (after : t ≤ (O.s (j+2)).start)
    (diff : v (j+1) ≠ q) :
    Descending.silent C j true ∨ Descending.silent C (j+1) true := by
  obtain ⟨L,b,R,hb,pb,word,lo,hi⟩ := door.place
  have cut : L.length+20*q ≤ (O.s (j+1)).start ∨ (O.s (j+1)).stop ≤ L.length+11*q := by
    have fp : FracPower b (List.replicate 31 b).flatten := ⟨31,List.infix_refl _⟩
    obtain ⟨r,read⟩ := (frac_iff hb.prim L _ R).mp fp
    rw [←word,length_flatten_replicate,pb] at read
    let y := lineOf b hb.prim r
    have cur : (nextRoots T hn).family.current y := ⟨b,hb,r,rfl⟩
    have py : y.p=q := pb
    obtain ⟨_,x,cx,px,run⟩ := l.pin_start.bar _ mid
    have ne : x ≠ y := by
      intro eq
      exact diff (px.symm.trans ((congrArg Line.p eq).trans py))
    have a := run.common read (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
    have c₁ := (Geometry.overlap cx cur ne a).1
    have c₂ := (Geometry.overlap cur cx ne.symm
      (read.common run.toReads (le_max_right ..) (le_max_left ..) (min_le_right ..) (min_le_left ..))).1
    rw [px] at c₁
    rw [py] at c₂
    have p := hb.prim.length_pos
    have w := il.width_lower mid
    unfold Span.stop at *
    omega
  rcases cut with early|late
  · have pair : O.w=L++ten b++[]++ten b++((List.replicate 11 b).flatten++R) := by
      rw [word,show 31=10+10+11 by decide,flatten_replicate_add,flatten_replicate_add]
      simp only [ten,List.append_nil,List.append_assoc]
    exact .inl (hl.silent_pair left mid pair hb hb (by omega) (by
      simp only [List.length_append,List.length_nil,ten,length_flatten_replicate]
      omega)).1
  have pair : O.w=(L++(List.replicate 11 b).flatten)++ten b++[]++ten b++R := by
    rw [word,show 31=11+(10+10) by decide,flatten_replicate_add,flatten_replicate_add]
    simp only [ten,List.append_nil,List.append_assoc]
  change t ≤ (O.s (j+1+1)).start at after
  exact .inr (hl.silent_pair mid right pair hb hb (by
    rw [List.length_append,length_flatten_replicate];omega) (by
    simp only [List.length_append,List.length_nil,ten,length_flatten_replicate]
    omega)).1

#print axioms OpposedDoor.dual_silent
end Burnside253.Paths.WindowTurn
end

-- Burnside253/LineReject
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

theorem opposed_impossible [Stable T] (mix : Mix T)
    (prep : Prepared T hn L E R U M V D)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (structured : SplitCenter (nextRoots T hn) M)
    (opp : Opposed T a) (ha : NewFree T a)
    (word : D=P++(List.replicate 112 a).flatten++Q)
    (late : P.length+92*a.length ≤ F.length) (early : F.length ≤ P.length+94*a.length)
    (room : F.length+8*a.length+G.length ≤ D.length) : False := by
  obtain ⟨c,W,Y,hc,gx,gy,fx,fy,wide,long⟩ := opp.lane
  have can := (TailChart.fixed_strip (by omega)
    (show D ∈ Decided.fixedWords T from prep.fixed)).1
  have hit : ten a <:+: D :=
    (TowerFull.pow_prefix_le (a:=a) (show 10≤112 by decide)).isInfix.trans
      (by rw [word];exact List.infix_append _ _ _)
  have short := splice_overlap hn (D:=withRoots T) rfl ha.1 ha.2.2 can hit
      ((Selection.root_iff hn).mpr hc) fx gx
  obtain ⟨I,bar,len,w,st,en⟩ := first_bar (hn:=hn) hc (by omega) fy gy long fx gx wide word
  obtain ⟨J,b,thick,size,after,under,above⟩ := align_bar word late early bar len w st
    (by unfold Span.stop at en;omega)
  obtain ⟨L₁,V₁,R₁,e,l,v,good⟩ := power_frame (i:=J.start-1) hn ha word
    ⟨112,List.infix_refl _⟩ (by omega) (by rw [length_flatten_replicate];omega)
  exact Prepared.reject_anchored (.inl mix) prep lb left right pre suf ml mr
    (by rw [v];exact room) e good structured b thick (by omega) under (by rw [v];exact above)
    (by unfold Span.stop;omega)

#print axioms opposed_impossible
end Burnside253.Paths.WindowTurn
end

-- Burnside253/LineMiss
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

theorem recover_old (fixed : D ∈ T.Can k) (eq : T.can k (D++Q)=A) :
    T.can k (A++invRev Q)=D := by
  rw [←eq,T.toTower.can_append_left le_rfl]
  have yes : T.can k (D++Q++invRev Q) = T.can k D := by
    apply (T.toTower.cls_eq_iff le_rfl).mp
    rw [Tower.cls_append,Tower.cls_append,Tower.cls_invRev,mul_inv_cancel_right]
  exact yes.trans (T.ih6 k le_rfl _ fixed)

theorem missed_left (r : Ready T (withRoots T) F H R a S)
    (sub : H++B++W <+: (List.replicate n a).flatten) (wide : 0<W.length)
    (word : D=F++(H++B)++W++invRev K) : ¬ ReachesLeft D (F++H++R) (F++H) := by
  rintro ⟨L,low,high,late⟩
  let V := (B++W).take 1
  have size : V.length=1 := by unfold V;rw [List.length_take,List.length_append];omega
  have pre : F++H++V <+: D := by
    refine ⟨(B++W).drop 1++invRev K,?_⟩
    rw [←List.append_assoc,List.append_assoc (F++H),List.take_append_drop,word]
    simp only [List.append_assoc]
  have l : (F++H++V).length≤L.length := by rw [List.length_append,size];omega
  obtain ⟨Z,z⟩ := (List.prefix_of_prefix_length_le pre low l).trans high
  have rv : V++Z = R := by rw [List.append_assoc] at z;exact List.append_cancel_left z
  have sub' : H++V <+: H++B++W := by
    exact ⟨(B++W).drop 1,by rw [List.append_assoc,List.take_append_drop,List.append_assoc]⟩
  have yes : FracPower a (H++V) := ⟨n,(sub'.trans sub).isInfix⟩
  have vanish := (r.maximal.2 [] V F Z (by simp) rv.symm
    ⟨a,(at_root (D:=withRoots T) rfl r.pos).mpr r.root,by simpa using yes⟩).2
  have bad := congrArg List.length vanish
  rw [List.length_nil] at bad
  omega

theorem missed_right (one : 1≤n)
    (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (lt : a.length < b.length)
    (sub : H++B++W <+: (List.replicate n a).flatten)
    (long : H.length+19*a.length < H.length+B.length+W.length)
    (line : FracPower b (invRev J++W)) (enough : 12*b.length ≤ J.length)
    (word : D=F++(H++B)++W++invRev K)
    (right : Z=invRev (K++invRev W++(J++U))) :
    ∃ G, (F++H).length+8*a.length+G.length ≤ D.length ∧ ¬ ReachesRight D Z G := by
  let V := (B++W).drop (8*a.length)
  have lv : V.length=B.length+W.length-8*a.length := by
    unfold V;rw [List.length_drop,List.length_append]
  let L := (B++W).take (8*a.length)
  have e : L++V = B++W := List.take_append_drop _ _
  have lv' : 11*a.length < V.length := by omega
  have le : D=F++H++L++(V++invRev K) := by
    rw [word,←List.append_assoc (F++H++L),List.append_assoc (F++H) L,e]
    simp only [List.append_assoc]
  refine ⟨V++invRev K,?_,?_⟩
  · rw [word];simp only [List.length_append];omega
  rintro ⟨P,d,h,after⟩
  have yes := (List.suffix_of_suffix_length_le (show V++invRev K <:+ D from ⟨_,le.symm⟩) d after.le).trans h
  have positive : 11*a.length ≤ (invRev J++W).length := by
    rw [List.length_append,FreeGroup.invRev_length];omega
  have suf : invRev J++W++invRev K <:+ Z := by
    refine ⟨invRev U,?_⟩
    simp only [right,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  have both : FracPower a V := by
    apply Exists.intro n
    have piece : H++B++W = H++L++V := by rw [List.append_assoc H L,e,List.append_assoc]
    rw [piece] at sub
    exact List.infix_append_right.trans sub.isInfix
  rcases le_total V.length (invRev J++W).length with less|more
  · obtain ⟨M,q⟩ := List.suffix_of_suffix_length_le yes suf (by simpa only [List.length_append] using Nat.add_le_add_right less (invRev K).length)
    rw [← List.append_assoc] at q
    have r : V <:+ invRev J++W := ⟨_,List.append_cancel_right q⟩
    exact lv'.not_ge (near_limit one ha hb lt both (Sec72.fracPower_infix line r.isInfix)).le
  obtain ⟨M,q⟩ := List.suffix_of_suffix_length_le suf yes (by simpa only [List.length_append] using Nat.add_le_add_right more (invRev K).length)
  rw [← List.append_assoc] at q
  have r : invRev J++W <:+ V := ⟨_,List.append_cancel_right q⟩
  exact positive.not_gt (near_limit one ha hb lt (Sec72.fracPower_infix both r.isInfix) line)

#print axioms missed_right
end Burnside253.Paths.WindowTurn
end

-- Burnside253/CapShift
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Periodicity in either of two independently chosen complete
charts of the final word and its inverse. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
variable {m n k N t u i j e r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {L R a : Wd m} {X : Config m} {p : ℕ → ℕ} {A : Chain}
    {g : Cube T (withRoots T) hn N p X} {F : Roots (Fin m × Bool)}

open FreeGroup (invRev)

def InsideLong (X : Config m) (N l v i : ℕ) : Prop :=
  On N i ∧ l < (X.s i).start ∧ (X.s i).stop < l+111*v

structure LongShift (X : Config m) (p : ℕ → ℕ) (N l v t u r : ℕ) : Prop where
  first : InsideLong X N l v t
  last : InsideLong X N l v u
  range : ∀ j, t ≤ j ∧ j ≤ u → InsideLong X N l v j
  pos : 0 < r
  move : ∀ j, t ≤ j → j+r ≤ u → (X.s (j+r)).start = (X.s j).start+v ∧
    (X.s (j+r)).width = (X.s j).width ∧ p (j+r) = p j

theorem Records.period_long_range (h : Records g A) (ex : X.w = L++(List.replicate 111 a).flatten++R)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ht : 0 < t) (hr : 0 < r)
    (inside : ∀ j, t ≤ j → j ≤ u → InsideLong X N L.length a.length j)
    (move : ∀ j, t ≤ j → j+r ≤ u →
      (X.s (j+r)).start = (X.s j).start+a.length ∧ p (j+r) = p j) :
    Incoming.Repeated A t u r := by
  refine ⟨ht,hr,?_,?_⟩
  · intro j lo hi
    rw [h.period _ (h.isOn.mpr (inside _ (by omega) hi).1),
      h.period _ (h.isOn.mpr (inside j lo (by omega)).1),(move j lo hi).2]
  · intro j lo hi
    have eq : j-1+1 = j := by omega
    symm
    rw [← eq]
    apply h.three_entry (q:=111) ex _ tg
    intro b hb
    have m := inside (j-1+b) (by omega) (by omega)
    have v := inside (j-1+b+r) (by omega) (by omega)
    have mov := move (j-1+b) (by omega) (by omega)
    exact ⟨m.1,v.1,m.2.1,v.2.2,mov.1,mov.2.symm⟩

namespace LongShift
variable (s : LongShift X p N L.length a.length t u r)
    (ex : X.w = L++(List.replicate 111 a).flatten++R)
include s ex

theorem block (h : Records g A)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j) :
    Incoming.Repeated A t u r :=
  h.period_long_range ex tg s.first.1.1 s.pos (fun j l d => (s.range j) ⟨l,d⟩)
    (fun j l d => ⟨(s.move j l d).1,(s.move j l d).2.2⟩)

variable {Y : Config m} {q : ℕ → ℕ} {f : Cube T (withRoots T) hn N q Y}


theorem mirror_inside (base : Reflected N p q X Y)
    (lo : N+1-u ≤ j) (hi : j ≤ N+1-t) :
    InsideLong Y N (invRev R).length (invRev a).length j := by
  have st := s.first.1.1
  have en := s.last.1.2
  have v := (s.range (N+1-j)) ⟨by omega,by omega⟩
  have len : X.w.length = L.length+111*a.length+R.length := by
    rw [ex,List.length_append,List.length_append,length_flatten_replicate]
  have l := v.2.1
  have d := v.2.2
  have b := base.start v.1
  have c := base.stop v.1 (by omega)
  rw [show N+1-(N+1-j)=j by omega] at b c
  unfold InsideLong On
  rw [b,c,FreeGroup.invRev_length,FreeGroup.invRev_length]
  unfold Span.stop at d ⊢
  omega

theorem mirror_block (base : Reflected N p q X Y) (hf : Records f A)
    (tf : ∀ j, live A j → (entry A j).tie = f.priority listCode j) :
    Incoming.Repeated A (N+1-u) (N+1-t) r := by
  have eq : Y.w = invRev R++(List.replicate 111 (invRev a)).flatten++invRev L := by
    simp only [base.word,ex,FreeGroup.invRev_append,S41.invRev_pow,List.append_assoc]
  have st := s.first.1.1
  have en := s.last.1.2
  apply hf.period_long_range eq tf (by omega) s.pos (fun _ => s.mirror_inside ex base)
  intro j lo hi
  let b := N+1-(j+r)
  have l : t ≤ b := by unfold b;omega
  have d : b+r ≤ u := by unfold b;omega
  obtain ⟨start,width,per⟩ := s.move b l d
  have v := (s.range b) ⟨l,by omega⟩
  have w := (s.range (b+r)) ⟨by omega,d⟩
  have right := v.2.2
  have bound := w.2.2
  have len : X.w.length = L.length+111*a.length+R.length := by
    rw [ex,List.length_append,List.length_append,length_flatten_replicate]
  have br : N+1-b = j+r := by unfold b;omega
  have bj : N+1-(b+r) = j := by unfold b;omega
  have l₁ := base.start v.1
  have l₂ := base.start w.1
  have p₁ := base.period _ v.1
  have p₂ := base.period _ w.1
  rw [br] at l₁ p₁
  rw [bj] at l₂ p₂
  rw [l₁,l₂,p₁,p₂,FreeGroup.invRev_length,per]
  unfold Span.stop at right bound ⊢
  exact ⟨by omega,rfl⟩

end LongShift
end Burnside253.Paths.Track
end

-- Burnside253/CapSpan
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

theorem fresh_overlap (hn : 1 ≤ n) (hc : Selection.Root T k c) (ha : NewFree T a)
    (gx : FracPower c X) (fx : FracPower a X) : X.length < a.length+c.length := by
  by_contra! big
  obtain ⟨u,hit⟩ := fx
  obtain ⟨t,d,eq⟩ := S72.fw_power hc.prim (List.length_pos_iff.mp ha.1.length_pos) gx hit (by omega)
  have one := ha.1 _ _ eq
  rw [one,S41.pow_one] at eq
  apply ha.2.2 (k+1) le_rfl
  rw [setData_rel_succ]
  exact (Selection.root_iff hn).mpr (eq.symm ▸ hc.rotate hn le_rfl t)

theorem fresh_clip (hn : 1 ≤ n) (hc : Selection.Root T k c) (ha : NewFree T a)
    (word : D=P++M++Q) (fa : FracPower a M)
    (read : Reads D (lineOf c hc.prim q) i j)
    (meet : max i P.length ≤ min j (P.length+M.length)) :
    min j (P.length+M.length) - max i P.length < a.length+c.length := by
  obtain ⟨L,X,R,e,len,sx,sub⟩ := word_frame word (le_max_right ..) meet (min_le_right ..)
  rw [←sx]
  apply fresh_overlap hn hc ha _ (Sec72.fracPower_infix fa sub)
  apply (frac_iff hc.prim L X R).mpr
  refine ⟨q,?_⟩
  rw [←e]
  refine ⟨by omega,by have := read.bound;omega,?_⟩
  intro x lx ux
  exact read.at_pos x (by omega) (by omega)


#print axioms fresh_clip
end Burnside253.Paths.WindowTurn
end

-- Burnside253/CapBest
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

variable {N t : ℕ} {O : Config m} {v : ℕ → ℕ}

def HeavyCap (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n)
    (W : Wd m) (l p u : ℕ) : Prop :=
  ∀ q I, Square.Rich (nextRoots T hn) W q I → l < I.start → I.stop < l+111*p → q ≤ u

theorem heavy_cap (ri : Square.Rich (nextRoots T hn) D q I) (l : P.length < I.start)
    (h : I.stop < P.length+111*a.length) :
    ∃ u J, Square.Rich (nextRoots T hn) D u J ∧ P.length < J.start ∧
      J.stop < P.length+111*a.length ∧ HeavyCap T hn D P.length a.length u := by
  classical
  let S (r : ℕ) := ∃ J, Square.Rich (nextRoots T hn) D r J ∧ P.length < J.start ∧
    J.stop < P.length+111*a.length
  let d := Nat.findGreatest S D.length
  have upper : HeavyCap T hn D P.length a.length d := by
    intro r J rj lo hi
    have b := (LetterBlock.bar rj).bound
    have m := rj.width
    unfold Span.stop at b
    by_contra! lt
    exact Nat.findGreatest_is_greatest (P:=S) lt (by omega) ⟨J,rj,lo,hi⟩
  have pos := (LetterBlock.bar ri).pos.trans_le (upper _ _ ri l h)
  obtain ⟨J,rj,lo,hi⟩ : S d := Nat.findGreatest_of_ne_zero (P:=S) (n:=D.length) rfl pos.ne'
  exact ⟨_,_,rj,lo,hi,upper⟩

theorem cap_short (ha : NewFree T a)
    (word : D=P++(List.replicate 111 a).flatten++Q)
    (ri : Square.Rich (nextRoots T hn) D q I)
    (low : P.length < I.start)
    (high : I.stop < P.length+111*a.length) : I.width < a.length+q := by
  obtain ⟨x,⟨c,hc,j,rfl⟩,rfl,r,_⟩ := ri
  have short := fresh_clip hn hc ha word
    (show FracPower a (List.replicate 111 a).flatten from ⟨111,List.infix_refl _⟩)
    r.toReads (by rw [length_flatten_replicate];unfold Span.stop at high ⊢;omega)
  rw [length_flatten_replicate] at short
  change I.width < a.length+c.length
  unfold Span.stop at short high
  omega

#print axioms cap_short
end Burnside253.Paths.WindowTurn
end

-- Burnside253/CapOldLine
section
-- SPDX-License-Identifier: GPL-3.0-only





namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)} {hn : 1 ≤ n}
    {P Q D a c : Wd m} {I : Span}

theorem OpposedStrong.phase (opp : OpposedStrong T a) (j : ℕ) : OpposedStrong T (a.rotate j) := by
  obtain ⟨c,X,Y,hc,gx,gy,fx,fy,rest⟩ := opp
  obtain ⟨t,e⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩)
  exact ⟨c,X,Y,hc,gx,gy,S44b.frac_of_rotate t (by rw [e];exact fx),
    S44b.frac_of_rotate t (by rw [e];exact fy),rest⟩

theorem rich_gate (ha : NewFree T a)
    (word : D=P++(List.replicate 111 a).flatten++Q)
    (ri : Square.Rich (nextRoots T hn) D q I) (lo : P.length < I.start)
    (hi : I.stop < P.length+111*a.length) :
    ∃ b, Selection.Root T k b ∧ ten b <:+: a := by
  have short := cap_short ha word ri lo hi
  have width := ri.width
  obtain ⟨x,⟨c,hc,j,rfl⟩,rfl,r,_⟩ := ri
  change Selection.Root T k c at hc
  change 45*c.length ≤ I.width at width
  change I.width < a.length+c.length at short
  obtain ⟨L,W,R,e,st,len,sub⟩ := word_frame (i:=I.start) (j:=I.stop) word lo.le
    (by unfold Span.stop;omega) (by rw [length_flatten_replicate];omega)
  have fa := Sec72.fracPower_infix
    (show FracPower a (List.replicate 111 a).flatten from ⟨111,List.infix_refl _⟩) sub
  have fc : FracPower c W := by
    apply (frac_iff hc.prim L W R).mpr
    refine ⟨j,?_⟩
    rw [←e,st,len,Nat.add_sub_of_le (by unfold Span.stop;omega : I.start ≤ I.stop)]
    exact r.toReads
  have pos := hc.prim.length_pos
  unfold Span.stop at len
  obtain ⟨V,lit,run,long⟩ := long_inside (r:=10*c.length) (by omega) fa fc (by omega) (by omega)
  obtain ⟨t,hit⟩ := S44.rot_pow_prefix (k:=10) pos run long
  exact ⟨_,hc.rotate hn le_rfl t,hit.isInfix.trans lit⟩

private theorem no_crossing_line [Stable T] (lb : 191 ≤ n) (sel : Selection.UpTo T k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (ha : Selection.Root T' (k+1) a)
    (gate : ∃ c, Selection.Root T k c ∧ ten c <:+: a)
    {B : Wd m} (root : a <+: B)
    (none : ¬∃ c, Selection.Root T k c ∧ FracPower c B)
    {L R F G : Wd m} (x : L++B++R ∈ T'.Can (k+1)) (y : F++B++G ∈ T'.Can (k+1)) :
    FreeGroup.mk (L++B++G) ∉ relN T'.Rel (k+1) := by
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  obtain ⟨c,hc,inside⟩ := gate
  have one : 1 ≤ n := by omega
  have lit := inside.trans root.isInfix
  rw [can] at x y
  have x0 := TailChart.fixed_strip (by omega) x
  have y0 := TailChart.fixed_strip (by omega) y
  have oldcan : L++B++G ∈ T.Can k := by
    obtain ⟨A,M,w⟩ := lit
    have x1 : L++A++ten c++(M++R) ∈ T.Can k := by
      have src := x0.1
      rw [←w] at src
      simpa only [List.append_assoc] using src
    have y1 : F++A++ten c++(M++G) ∈ T.Can k := by
      have src := y0.1
      rw [←w] at src
      simpa only [List.append_assoc] using src
    rw [←w]
    simpa only [ten,List.append_assoc] using T.ih11 k le_rfl c _ _ _ _ hc.prim hc.red hc.fresh x1 y1 10 le_rfl
  have fit : Fits (roots (withRoots T) n) (n+44) (L++B++G) := by
    intro z hz V occ fv
    rcases List.infix_append_iff.mp occ with fst | snd | ⟨Y,U,rfl,hy,hu⟩
    · exact x0.2 _ hz _ (fst.trans List.infix_append_left) fv
    · exact y0.2 _ hz _ (snd.trans List.infix_append_right) fv
    have tail := List.suffix_append L B
    have le : Y.length ≤ B.length := by
      by_contra! large
      have cross := List.suffix_of_suffix_length_le tail hy large.le
      have fi := Sec72.fracPower_infix fv (cross.isInfix.trans List.infix_append_left)
      exact none ⟨z,(Selection.root_iff one).mp hz,fi⟩
    have part := List.suffix_of_suffix_length_le hy tail le
    have vu : Y++U <:+: B++G :=
      List.infix_append_iff.mpr (.inr (.inr ⟨Y,U,rfl,part,hu⟩))
    apply y0.2 _ hz _ _ fv
    rw [List.append_assoc]
    exact vu.trans List.infix_append_right
  rw [same_kernel rels]
  apply Bridge.subword (by omega) rfl sel (widen (p:=44) ⟨oldcan,fit⟩ (by decide)) (List.infix_refl _)
  intro e
  have sz := congrArg List.length e
  rw [List.length_append,List.length_append,List.length_nil] at sz
  have width := root.length_le
  have := ha.prim.length_pos;omega

theorem one_cap_of_not_line [Stable T] (lb : 191 ≤ n) (sel : Selection.UpTo T k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (ha : Selection.Root T' (k+1) a)
    (word : D=P++(List.replicate 111 a).flatten++Q)
    (ri : Square.Rich (nextRoots T hn) D q I) (lo : P.length < I.start)
    (hi : I.stop < P.length+111*a.length)
    (none : ¬∃ c, Selection.Root T k c ∧ FracPower c a) : OneCap T' a := by
  intro B L R F G root x y
  have gate := rich_gate (T:=T) (a:=a) (by
    refine ⟨ha.prim,ha.red,?_⟩
    intro j hj
    rw [←rels j hj]
    exact ha.fresh j hj) word ri lo hi
  apply no_crossing_line lb sel can rels ha gate root _ x y
  rintro ⟨c,hc,read⟩
  exact none ⟨c,hc,Sec72.fracPower_infix read root.isInfix⟩

theorem rich_on_line (ha : NewFree T a)
    (word : D=P++(List.replicate 111 a).flatten++Q)
    (ri : Square.Rich (nextRoots T hn) D q I) (lo : P.length < I.start)
    (hi : I.stop < P.length+111*a.length) (hc : Selection.Root T k c)
    (read : FracPower c a) :
    a.length ≤ I.width ∧ q = c.length ∧ ∃ j : ℕ, I.start ≤ P.length+j*a.length ∧
      P.length+j*a.length+a.length ≤ I.stop := by
  have short := cap_short ha word ri lo hi
  have wide := ri.width
  have pa := ha.1.length_pos
  let d := (I.start-P.length)/a.length
  have at_d : P.length+d*a.length ≤ I.start ∧ I.start < P.length+d*a.length+a.length := by
    have rem := Nat.mod_lt (I.start-P.length) pa
    have div := Nat.mod_add_div (I.start-P.length) a.length
    rw [Nat.mul_comm a.length] at div
    unfold d
    omega
  obtain ⟨j,cover⟩ : ∃ j : ℕ, max I.start (P.length+j*a.length) + 11*q ≤
      min I.stop (P.length+j*a.length+a.length) := by
    unfold Span.stop
    by_cases enough : I.start+11*q ≤ P.length+d*a.length+a.length
    · exact ⟨d,by omega⟩
    exact ⟨d+1,by rw [Nat.succ_mul];omega⟩
  have pq := (LetterBlock.bar ri).pos
  have lt : j < 111 := by
    by_contra! bad
    have := Nat.mul_le_mul_right a.length bad
    omega
  let A := P++(List.replicate j a).flatten
  let B := (List.replicate (111-(j+1)) a).flatten++Q
  have e : D=A++a++B := by
    unfold A B
    conv =>
      lhs
      rw [word,show 111=j+1+(111-(j+1)) by omega,flatten_replicate_add,
        flatten_replicate_add,S41.pow_one]
    simp only [List.append_assoc]
  obtain ⟨t,rt⟩ := (frac_iff hc.prim A a B).mp read
  rw [←e,show A.length=P.length+j*a.length by unfold A;rw [List.length_append,length_flatten_replicate]] at rt
  have cur : (nextRoots T hn).family.current (lineOf c hc.prim t) := ⟨c,hc,t,rfl⟩
  obtain ⟨x,cx,px,r,_⟩ := ri
  have same : x = lineOf c hc.prim t := by
    by_contra ne
    have m := r.toReads.common rt (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
    have := (overlap cx cur ne m).1
    omega
  subst x
  have := r.contains rt (by omega) (by omega)
  exact ⟨by unfold Span.stop at this;omega,px.symm,j,this⟩

private theorem single_mark_line {I F H R S X Y : Wd m}
    (r : Ready T (withRoots T) F H R a S)
    (ip : I <+: H) (old : X++invRev I++Y ∈ T.Can k)
    (no : ∀ {L R P Q : Wd m}, L++I++R ∈ T.Can k → P++I++Q ∈ T.Can k →
      FreeGroup.mk (L++I++Q) ∉ relN T.Rel k)
    (cls : (setData T (withRoots T)).toTower.cls k F =
      (setData T (withRoots T)).toTower.cls k (X++invRev I)) : False := by
  obtain ⟨J,hJ⟩ := ip
  have left : F++I++(J++R) ∈ T.Can k := by
    have a := r.can
    rw [←hJ] at a
    simpa only [List.append_assoc] using a
  have right : invRev Y++I++invRev X ∈ T.Can k := by
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using T.invRev_mem_can le_rfl old
  have nz := no left right
  rw [same_kernel (S:=(setData T (withRoots T)).Rel) (fun j hj => (setData_rel_of_le T _ hj).symm)] at nz
  apply nz
  apply (Tower.cls_eq_one_iff (setData T (withRoots T)).toTower _ _).mp
  simp only [Tower.cls_append,cls,Tower.cls_invRev]
  group

set_option maxHeartbeats 1600000 in
theorem old_mark_excess [Stable T] (lb : 191 ≤ n) (sel : Selection.UpTo T k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (mix : Mix T')
    {F H R S X Y V L' d₁ d₂ d₃ e₁ e₂ e₃ R' : Wd m}
    (r : Ready T' (withRoots T') F H R a S)
    (cut : ((setData T' (withRoots T')).toTower.ctxS (k+1+1) 10).Type2 F R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R')
    (hp : L'++d₃=X++P) (hq : e₃++R'=Q++Y)
    (hm : ((setData T' (withRoots T')).toTower.ctxS (k+1+1) 10).MaxOcc X (P++V++Q) Y)
    (bad : d₂.length+a.length ≤ P.length)
    (gate : ∃ c, Selection.Root T k c ∧ ten c <:+: a) :
    ∃ c, Selection.Root T k c ∧ FracPower c a ∧ P.length < d₂.length+a.length+c.length := by
  have bound := (r.margins8 mix (by omega) rfl cut hp hq hm).1
  obtain ⟨a₀,h₀,fr₀⟩ := hm.1
  have big := (r.margins rfl cut hp hq hm).2.2.2.2.1
  have eq : d₂++V++(e₁++invRev H) = (List.replicate n (invRev a)).flatten := by
    rw [← List.append_assoc,←cut.hv,← FreeGroup.invRev_append,r.eq,S41.invRev_pow]
  obtain ⟨N,pre,_,_,_⟩ := align r.pos (r.root.inverse le_rfl) ((at_root rfl r.pos).mp h₀)
    eq (by rw [FreeGroup.invRev_length];omega) fr₀
  obtain ⟨Z,hZ⟩ := List.suffix_of_suffix_length_le (List.suffix_append _ _) pre (by omega : d₂.length ≤ P.length)
  obtain ⟨U,hU⟩ := pre
  rw [←hZ,←List.append_assoc] at hU
  let B := invRev Z
  have i0 : B <+: (List.replicate N a).flatten := by
    have e := congrArg invRev (List.append_cancel_right hU)
    rw [FreeGroup.invRev_append,←S41.invRev_pow,FreeGroup.invRev_invRev] at e
    exact ⟨invRev U,e⟩
  have pd := congrArg List.length hZ
  rw [List.length_append] at pd
  have len : B.length=Z.length := FreeGroup.invRev_length
  have ih : B <+: H := S44b.prefix_pow_comparable i0 ⟨S,r.eq⟩
    (by have a := r.large;omega)
  have ip : B <+: (List.replicate n a).flatten := ih.trans ⟨S,r.eq⟩
  have root : a <+: B := List.prefix_of_prefix_length_le (by
    have := S41.pow_prefix_pow a r.pos
    rwa [S41.pow_one] at this) ip (by omega)
  have corr : Corresponds T' (withRoots T') F R S X (P++V++Q) Y :=
    ⟨hm,_,_,_,_,_,_,_,_,_,_,_,cut,hp,hq,rfl⟩
  have old : X++(P++V++Q)++Y ∈ T'.Can (k+1) := by
    rw [←corr.result];exact T'.toTower.can_mem _ le_rfl _
  have eqz : invRev B=Z := FreeGroup.invRev_invRev
  have mark : X++invRev B++(d₂++V++Q++Y) ∈ T'.Can (k+1) := by
    rw [←hZ] at old
    simpa only [eqz,List.append_assoc] using old
  have read : ∃ c, Selection.Root T k c ∧ FracPower c B := by
    by_contra none
    refine single_mark_line r ih mark (no_crossing_line lb sel can rels r.root gate root none) ?_
    have ass : (setData T' (withRoots T')).toTower.cls (k+1) F *
        (setData T' (withRoots T')).toTower.cls (k+1) d₂ =
        (setData T' (withRoots T')).toTower.cls (k+1) (X++P) := by
      have et := (setData T' (withRoots T')).toTower.triAt_cls (i:=(k+1)) cut.triD
      rw [←hp,cut.hL,Tower.cls_append,Tower.cls_append,←et,mul_assoc]
    rw [←hZ,←List.append_assoc,Tower.cls_append] at ass
    rw [eqz]
    exact mul_right_cancel ass
  obtain ⟨c,hc,read⟩ := read
  have ha := r.root
  have na : NewFree T a := ⟨ha.prim,ha.red,fun j hj => by rw [←rels j hj];exact ha.fresh j hj⟩
  have short := fresh_overlap (by omega) hc na read ⟨n,ip.isInfix⟩
  exact ⟨c,hc,Sec72.fracPower_infix read root.isInfix,by omega⟩

theorem old_line_excess [Stable T] (lb : 191 ≤ n) (sel : Selection.UpTo T k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (mix : Mix T')
    {F H R S X Y V L' d₁ d₂ d₃ e₁ e₂ e₃ R' P₀ Q₀ : Wd m}
    (r : Ready T' (withRoots T') F H R a S)
    (cut : ((setData T' (withRoots T')).toTower.ctxS (k+1+1) 10).Type2 F R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R')
    (hp : L'++d₃=X++P) (hq : e₃++R'=Q++Y)
    (hm : ((setData T' (withRoots T')).toTower.ctxS (k+1+1) 10).MaxOcc X (P++V++Q) Y)
    (bad : d₂.length+a.length ≤ P.length)
    (word : D=P₀++(List.replicate 111 a).flatten++Q₀)
    (ri : Square.Rich (nextRoots T hn) D q I) (lo : P₀.length < I.start)
    (hi : I.stop < P₀.length+111*a.length) :
    ∃ c, Selection.Root T k c ∧ FracPower c a ∧ P.length < d₂.length+a.length+c.length := by
  have ha : NewFree T a := ⟨r.root.prim,r.root.red,fun j hj => by
    rw [←rels j hj];exact r.root.fresh j hj⟩
  exact old_mark_excess lb sel can rels mix r cut hp hq hm bad (rich_gate ha word ri lo hi)

set_option maxHeartbeats 900000 in
theorem OpposedStrong.short {W b : Wd m} (opp : OpposedStrong T a) (one : 1 ≤ n)
    (ha : NewFree T a) (hb : Selection.Root T k b)
    (fw : FracPower a W) (gw : FracPower b W) : W.length+1 < a.length := by
  obtain ⟨c,X,Y,hc,gx,gy,fx,fy,sx,sy,_⟩ := opp
  have pos := hc.prim.length_pos
  have wide := fresh_overlap one hc ha gx fx
  by_contra! bad
  let W' := W.take a.length
  have front : W' <+: W := List.take_prefix _ _
  have len : W'.length = min a.length W.length := List.length_take
  obtain ⟨i,pre⟩ := S41.fracPower_cycle (Sec72.fracPower_infix fw front.isInfix) (by omega)
  obtain ⟨Z,⟨L,R,e⟩,fc,long⟩ := long_inside (r:=12*c.length) (by omega)
    (spinning (i:=i) fx) gx (by omega) (by rw [List.length_rotate];omega)
  have size := congrArg List.length e
  rw [List.length_append,List.length_append,List.length_rotate] at size
  let D := Z.take (11*c.length)
  have hit : L++D <+: W' := by
    refine List.prefix_of_prefix_length_le ?_ pre ?_
    · rw [← e]
      exact ⟨Z.drop (11*c.length)++R,by simp only [D,List.append_assoc,
        ← List.append_assoc (List.take _ _),List.take_append_drop]⟩
    unfold D
    rw [List.length_append,List.length_take];omega
  have fc' : FracPower c D := Sec72.fracPower_infix fc (List.take_prefix _ _).isInfix
  have fb' : FracPower b D := Sec72.fracPower_infix gw (List.infix_append_right.trans (hit.trans front).isInfix)
  have dl : D.length = 11*c.length := by unfold D;rw [List.length_take];omega
  have small : b.length < 10*c.length := by
    by_contra! big
    obtain ⟨j,pre⟩ := S44.rot_pow_prefix (k:=10) pos fc' (by omega)
    have sub := Sec72.fracPower_infix fb' pre.isInfix
    obtain ⟨u,p⟩ := S41.fracPower_cycle sub (by rw [length_flatten_replicate,List.length_rotate];omega)
    exact (hc.rotate one le_rfl j).excludes hb ⟨u,p.isInfix⟩
  obtain ⟨j,rfl⟩ := common_frac_power hc.prim hb.prim fc' fb' (by omega)
  exact (negative_blocks hc (by omega) fy (fracPower_invRev gy)
    (by rw [FreeGroup.invRev_length];omega) fw (S44b.frac_of_rotate j gw)).not_ge bad

theorem short_on_opposed (ha : NewFree T a)
    (word : D=P++(List.replicate 111 a).flatten++Q)
    (ri : Square.Rich (nextRoots T hn) D q I) (lo : P.length < I.start)
    (hi : I.stop < P.length+111*a.length)
    (opp : OpposedStrong T a) : I.width+1 < a.length := by
  obtain ⟨x,⟨c,hc,j,rfl⟩,rfl,r,_⟩ := ri
  change Selection.Root T k c at hc
  obtain ⟨L,W,R,e,st,len,sub⟩ := word_frame (i:=I.start) (j:=I.stop) word lo.le
    (by unfold Span.stop;omega) (by rw [length_flatten_replicate];omega)
  have fa := Sec72.fracPower_infix
    (show FracPower a (List.replicate 111 a).flatten from ⟨111,List.infix_refl _⟩) sub
  have fc : FracPower c W := by
    apply (frac_iff hc.prim L W R).mpr
    refine ⟨j,?_⟩
    rw [←e,st,len,Nat.add_sub_of_le (by unfold Span.stop;omega : I.start ≤ I.stop)]
    exact r.toReads
  have := opp.short hn ha hc fa fc
  unfold Span.stop at len
  omega

theorem power_phase (ha : NewFree T a)
    (word : D=P++(List.replicate 111 a).flatten++Q)
    (i : ℕ) (l : P.length ≤ i) (stop : i+10*a.length≤P.length+111*a.length) :
    ∃ L R j, D=L++ten (a.rotate j)++R ∧ L.length=i := by
  obtain ⟨L,X,R,e,len,sx,sub⟩ := word_frame (j:=i+10*a.length) word l (by omega)
    (by rw [length_flatten_replicate];omega)
  have fr := Sec72.fracPower_infix
    (show FracPower a (List.replicate 111 a).flatten from ⟨111,List.infix_refl _⟩) sub
  obtain ⟨j,h⟩ := S44.rot_pow_prefix (k:=10) ha.1.length_pos fr (by omega)
  have eq : ten (a.rotate j) = X := h.eq_of_length (by rw [length_flatten_replicate,List.length_rotate];omega)
  exact ⟨L,R,j,by rw [eq,e],len⟩

#print axioms short_on_opposed

#print axioms one_cap_of_not_line
#print axioms rich_on_line
#print axioms old_line_excess
end Burnside253.Paths.WindowTurn
end

-- Burnside253/CushDoor
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! An opposite run spanning forty periods has room for two
successive tenth powers on one side of an intervening bar of a
different period. In a two-site orbit that edge is silent. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain silent)
variable {m n k N i j p s t u q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {v : ℕ → ℕ} {O : Config m} {C : Chain}
    {l : Cube T (withRoots T) one N v O}
    {L R P Q X Y W D a b c : Wd m} {I : Span}

private theorem dual_lane (opp : OpposedStrong T a) :
    ∃ c X Y, Selection.Root T k c ∧ FracPower c X ∧ FracPower (invRev c) Y ∧
      FracPower a X ∧ FracPower a Y ∧ 75*c.length < X.length ∧ 40*c.length < Y.length := by
  obtain ⟨c,X,Y,hc,gx,gy,fx,fy,l,r,total⟩ := opp
  by_cases long : 75*c.length < X.length
  · exact ⟨c,X,invRev Y,hc,gx,fracPower_invRev gy,fx,fy,long,by rw [FreeGroup.invRev_length];omega⟩
  exact ⟨invRev c,invRev Y,X,hc.inverse le_rfl,fracPower_invRev gy,
    by rwa [FreeGroup.invRev_invRev],fy,fx,by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega,
    by rw [FreeGroup.invRev_length];omega⟩

set_option maxHeartbeats 900000 in
private theorem dual_place (word : D=P++ten a++Q)
    (opp : OpposedStrong T a) (one : 1 ≤ n) (ha : NewFree T a) (old : D ∈ T.Can k)
    (low : P.length < s) (high : s+6*a.length < P.length+10*a.length) :
    ∃ q I, Bar (nextRoots T one) D q I ∧ 51*q ≤ I.width ∧
      s+a.length < I.start ∧ I.start < s+4*a.length ∧
      OpposedDoor T D I.stop (I.start+a.length) q := by
  obtain ⟨c,X,Y,hc,gx,gy,fx,fy,wide,long⟩ := dual_lane opp
  have hit : ten a <:+: D := by rw [word];exact List.infix_append _ _ _
  have short := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit
      ((Selection.root_iff one).mpr hc) fx gx
  have pos : c.length < a.length := by omega
  have small := negative_blocks hc pos fy gy (by omega) fx gx
  obtain ⟨L,B,R,h,hl,hb,inside⟩ := word_frame (i:=s+2*a.length) (j:=s+4*a.length)
    word (by omega) (by omega) (by unfold ten;rw [length_flatten_replicate];omega)
  obtain ⟨d,e⟩ := Sec72.eq_rotate_pow_of_frac (k:=2)
    (show FracPower a B from ⟨10,inside⟩) (by omega)
  obtain ⟨A,G,sub⟩ := pair_occurs (by rw [List.length_rotate];omega)
    (spinning (i:=d) fx) (by rw [List.length_rotate];omega)
  have len := congrArg List.length sub
  simp only [List.length_append,length_flatten_replicate,List.length_rotate] at len
  have dec : D=(L++A)++X++(G++R) := by
    rw [h,e,←sub]
    simp only [List.append_assoc]
  obtain ⟨q,read⟩ := (frac_iff hc.prim (L++A) X (G++R)).mp gx
  rw [←dec,List.length_append] at read
  obtain ⟨l,r,ll,ur,run⟩ := Windows.maximal read
  have cut := clip_line hc pos fy gy (by omega) word
    (show FracPower a (ten a) from ⟨10,List.infix_refl _⟩)
    run.toReads (by unfold ten;rw [length_flatten_replicate];omega)
  unfold ten at cut
  rw [length_flatten_replicate] at cut
  let I : Span := ⟨l,r-l⟩
  have length : 51*c.length ≤ I.width := by change _ ≤ r-l;omega
  have current : (nextRoots T one).family.current (lineOf c hc.prim q) := ⟨_,hc,q,rfl⟩
  have bar : Bar (nextRoots T one) D c.length I := by
    apply Square.Bar.of_long (p:=c.length) (by omega) current rfl
    change Run D _ l (l+(r-l))
    rw [Nat.add_sub_of_le (by omega : l≤r)]
    exact run
  refine ⟨_,I,bar,length,by change _ < l;omega,by change l < _;omega,?_⟩
  change OpposedDoor T D (l+(r-l)) (l+a.length) c.length
  rw [Nat.add_sub_of_le (by omega : l≤r)]
  exact OpposedDoor.from_read one hc pos fy gy (by omega) word run.toReads
    (by omega) (by omega) (by omega) (by omega)

theorem dual_silent (word : O.w=P++ten a++Q)
    (opp : OpposedStrong T a) (ha : NewFree T a)
    (il : Index (nextRoots T one) N v O) (hl : Records l C)
    {l₀ u₀ : ℕ} (shift : StrictShift O v N P.length a.length l₀ u₀ 2)
    (h₁ : l₀ < t) (h₂ : u < u₀) (len : t+13 ≤ u)
    (ne : v t ≠ v (t+1)) : ∃ j, t < j ∧ j+1 < u ∧ silent C j true := by
  have old := (l.valid zero).can
  rw [l.start] at old
  have on (j : ℕ) (lo : t ≤ j) (hi : j ≤ u) := (shift.range j ⟨by omega,by omega⟩).1
  have lo := (shift.range t ⟨by omega,by omega⟩).2.1
  have hi := (shift.range (t+12) ⟨by omega,by omega⟩).2.2
  have adv (d : ℕ) (h : t+d*2 ≤ u) :=
    shift.advance_cushion (j:=t) h₁.le d (by omega)
  have first := adv 1 (by omega)
  have last := adv 4 (by omega)
  have stop := adv 6 (by omega)
  rw [show 1*2 = 2 by decide] at first
  rw [show 4*2 = 8 by decide] at last
  rw [show 6*2 = 12 by decide] at stop
  unfold Span.stop at hi
  obtain ⟨q,I,bar,wide,low,high,door⟩ := dual_place word opp one ha old lo (by omega)
  obtain ⟨j,oj,sj,pj⟩ := il.essential
    (rich_iff_mark.mpr (Marked.of_long bar (by omega))) (.inl (Marked.of_long bar (by omega)))
  have lj : t+2 < j := by
    by_contra! le
    have := (il.le_start oj (on (t+2) (by omega) (by omega))).mp le
    rw [sj] at this
    omega
  have uj : j < t+8 := by
    by_contra! le
    have := (il.le_start (on (t+8) (by omega) (by omega)) oj).mp le
    rw [sj] at this
    omega
  have diff (b : ℕ) (bl : t ≤ b) (bu : b+1 ≤ u) : v b ≠ v (b+1) := by
    induction b,bl using Nat.le_induction with
    | base => exact ne
    | succ b lb ih =>
      rw [(shift.move b (by omega) (by omega)).2.2]
      exact Ne.symm (ih (by omega))
  rw [←sj,←(shift.move j (by omega) (by omega)).1] at door
  rcases door.dual_silent hl il oj (on _ (by omega) (by omega)) (on _ (by omega) (by omega)) le_rfl le_rfl
      (by rw [←pj];exact Ne.symm (diff j (by omega) (by omega))) with e|e
  · exact ⟨_,by omega,by omega,e⟩
  exact ⟨_,by omega,by omega,e⟩

#print axioms dual_silent

end Burnside253.Paths.WindowTurn
end

-- Burnside253/CapUnit
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

namespace Records
variable (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 191 ≤ n)
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (ss : UnitSlice T Y v K F.length G.length C t u)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

theorem no_long_unit [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    {l₀ u₀ : ℕ}
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (eq : Y.w = P++(List.replicate 111 W).flatten++Q) (shift : LongShift Y v K P.length W.length l₀ u₀ 1)
    (first : l₀ < t) (last : u < u₀) (len : t+7 ≤ u) (structured : SplitCenter (nextRoots T one) M) : False := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := shift.block eq hl tl
  have back := shift.mirror_block eq base hl' tl'
  have low := shift.first.1.1
  have high := shift.last.1.2
  have pos := ss.block.pos
  have pA : Incoming.Repeated C (t-1) (t+3*1) 1 :=
    ⟨by omega,pos,fun _ l q => per.per _ (by omega) (by omega),
      fun _ l q => per.eq _ (by omega) (by omega)⟩
  have pB : Incoming.Repeated C' (K+1-u-1) (K+1-u+3*1) 1 :=
    ⟨by omega,pos,fun _ l q => back.per _ (by omega) (by omega),
      fun _ l q => back.eq _ (by omega) (by omega)⟩
  have full := h.cush_full ix tg ct il hl tl lb prep word left right pre suf ml mr ss core mix len
  obtain ⟨b,lt,gt,peak,loud⟩ := h.unit_one_peak232 ix tg ct il hl tl (by omega) prep word left right pre suf ml mr ss full len
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  let j := t+3
  have lj : t+3 ≤ j := by unfold j;omega
  have uj : j+1+3 ≤ u := by unfold j;omega
  obtain ⟨i,first⟩ := full j (by omega) (by omega)
  obtain ⟨i',last⟩ := full (j+1) (by omega) (by omega)
  have data {i a : ℕ} := h.unit_one_strength (i:=i) (j:=a) ct hl tl (by omega) ss full peak lt gt loud
  obtain ⟨w,pl,_⟩ := data first (by omega) (by omega)
  obtain ⟨w',_,pr⟩ := data last (by omega) (by omega)
  have low : U.length < (O.s i).start+32*p i := by
    by_contra! room
    have cut := h.pair_unit_tight ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2 pA first pl room
    omega
  have high : (O.s i').stop < U.length+M.length+32*p i' := by
    by_contra! room
    have lim := (g.pin_start.bar _ last.1).bound
    rw [word,List.length_append,List.length_append] at lim
    have nxt := (h.unit_one_neighbors232 ct hl tl ss full loud last
      (by omega) (by omega)).2.1
    have cut := h.pair_unit_right_tight ix tg ct il il' hl' base lb
      (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩ mr'
      ss.last.1.reverse (ss.before base) pB last nxt pr (by rw [word,List.length_append,List.length_append];omega)
    omega
  have per : p i' = p i := by
    rw [first.period (g.valid _).toOrdered l.pin_start ct.word,
      last.period (g.valid _).toOrdered l.pin_start ct.word,
      (ss.move j (by omega) (by omega)).2.2]
  have bar := g.pin_start.bar _ first.1
  have bar' := g.pin_start.bar _ last.1
  rw [word] at bar bar'
  rw [per] at bar' high w'
  obtain ⟨f₁,f₂⟩ := ix.strict first.1 last.1 ((ct.order _ _ _ _ first last).mpr (by omega))
  exact structured.not_pair32 bar bar' f₁ f₂ (by have := w.1;omega) (by have := w'.1;omega) low high
#print axioms no_long_unit

end Records
end Burnside253.Paths.Track
end

-- Burnside253/CushDualSeven
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

namespace Records
variable (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 191 ≤ n)
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (ss : CushBand T Y v K F.length G.length C t u r)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

set_option maxHeartbeats 1200000 in
theorem no_dual7 [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    {l₀ u₀ : ℕ}
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (eq : Y.w = P++ten W++Q) (shift : StrictShift Y v K P.length W.length l₀ u₀ r)
    (first : l₀ < t) (last : u < u₀) (len : t+13 ≤ u) (two : r=2)
    (ha : NewFree T W) (alt : v t = v (t+1) ∨ OpposedStrong T W) : False := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  subst r
  have per := shift.block eq hl tl
  have back := shift.mirror_block eq base hl' tl'
  have low := shift.first.1.1
  have high := shift.last.1.2
  have pA : Incoming.Repeated C (t-1) (t+3*2) 2 :=
    ⟨by omega,by decide,fun _ l q => per.per _ (by omega) (by omega),
      fun _ l q => per.eq _ (by omega) (by omega)⟩
  have pB : Incoming.Repeated C' (K+1-u-1) (K+1-u+3*2) 2 :=
    ⟨by omega,by decide,fun _ l q => back.per _ (by omega) (by omega),
      fun _ l q => back.eq _ (by omega) (by omega)⟩
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := ss.on j lo hi
  have done : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+5) (u-5) → False := by
    intro near
    obtain ⟨c,lo,hi,miss⟩ := ct.miss_four il ix word prep.seam
      (valid (t+5) (by omega) (by omega)) (valid (u-5) (by omega) (by omega)) near (by omega)
    exact h.all_two7 ix tg ct il hl tl lb prep word left right pre suf ml mr ss rfl len
      core mix miss ⟨by omega,by omega⟩
  apply done
  by_cases same : v t = v (t+1)
  · have eqv (j : ℕ) (lj : t ≤ j) (hj : j ≤ u) : v j = v t := by
      induction j using Nat.strong_induction_on with
      | h j ih =>
        by_cases small : j ≤ t+1
        · rcases (show j=t ∨ j=t+1 by omega) with h|h
          · rw [h]
          rw [h,same]
        have step := (shift.move (j-2) (by omega) (by omega)).2.2
        rw [Nat.sub_add_cancel (by omega : 2 ≤ j)] at step
        exact step.trans (ih _ (by omega) (by omega) (by omega))
    have start : (entry C (t+1)).p = (entry C t).p := by
      rw [hl.period _ (hl.isOn.mpr (valid _ (by omega) (by omega))),
        hl.period _ (hl.isOn.mpr (valid _ (by omega) (by omega))),same]
    have end' : (entry C' (K+1-u+1)).p = (entry C' (K+1-u)).p := by
      have ou := ss.last.1
      have prev := valid (u-1) (by omega) (by omega)
      rw [show K+1-u+1=K+1-(u-1) by omega,hl'.period _ (hl'.isOn.mpr prev.reverse),
        hl'.period _ (hl'.isOn.mpr ou.reverse),base.period _ prev,base.period _ ou,
        eqv (u-1) (by omega) (by omega),eqv u (by omega) (by omega)]
    have peak {D : Chain} {b : ℕ} (p : Incoming.Repeated D (b-1) (b+3*2) 2)
        (same : (entry D (b+1)).p = (entry D b).p) : Incoming.PeakAt D b 2 0 := by
      have := p.start
      have z := p.per (b-1) le_rfl (by omega)
      rw [show b-1+2=b+1 by omega] at z
      exact ⟨by decide,(z.symm.trans same).le,same.le⟩
    intro i j q lo hi
    exact (h.cush_inner_peaks ix tg ct il hl il' hl' base lb prep word left
      (fixed_rev146 (by omega) right) pre suf ml mr ss.first.1 ss.first.2
      ss.last.1.reverse (ss.before base) pA pB (peak pA start) (peak pB end') q
      (by omega) (by omega)).2.2.1
  obtain ⟨j,lj,uj,quiet⟩ := dual_silent eq (alt.resolve_left same) ha il hl shift first last len same
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  intro i c m lc hc
  have nearL : U.length < (O.s i).start+42*p i := by
    by_contra! room
    have peaks := h.cush_high ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2 m room
    exact ss.block.fill_loud (fun z l h => hl.isOn.mpr (valid z l h))
      (fun w l h => (peaks w l h).2) (by omega) lj uj quiet
  have nearR : V.length < O.w.length-(O.s i).stop+42*p i := by
    by_contra! room
    have peaks := h.cush_high_right ix tg ct il il' hl' base lb
      (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩
      mr' ss.last.1.reverse (ss.before base) m room
    apply (hl.reflect_loud hl' base (valid j (by omega) (by omega))
      (valid _ (by omega) (by omega))).mp _ quiet
    exact (ss.back base hl' tl').fill_loud
      (fun z l h => hl'.isOn.mpr ⟨by omega,by omega⟩)
      (fun w l h => (peaks w l h).2) (by omega) (by omega) (by omega)
  have bound := (g.pin_start.bar _ m.1).bound
  rw [word,List.length_append,List.length_append] at bound nearR
  have width := ix.width_lower m.1
  unfold Meets Square.Span.stop
  unfold Square.Span.stop at nearR bound
  omega

#print axioms no_dual7
end Records
end Burnside253.Paths.Track
end
