module
public import EarlyCredit
public import Stage28
public import Stage31
public import Stage43
public import Stage46
public import Stage47

@[expose] public section

-- Burnside253/FastOne
section
-- SPDX-License-Identifier: GPL-3.0-only



open Burnside253.Paths.Hub
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i j c s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C b J K : Wd m}
    {O Y : Config m} {mark : CyclicMark T one W a P Q i}

namespace TwoSeam
variable (r : TwoSeam T X Z U M V)
theorem wideFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : ThreeMiddle mark O Y F G U M V c s d)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T) :
    21*r.b.length < r.x.length ∧ 21*r.b.length < r.y.length := by
  have size := r.cost h
  have room := r.room
  simp only [List.length_append] at size room
  constructor <;> omega

end TwoSeam
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i j c s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C b J K : Wd m}
    {O Y : Config m} {mark : CyclicMark T one W a P Q i}

namespace TwoSeam
variable (r : TwoSeam T X Z U M V)

theorem returningFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : ThreeMiddle mark O Y F G U M V c s d)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T) :
    let H := mark.sheet F.length
    let t := H.starts (c+(U.length-s))
    ∀ z, z ≤ s+(H.lo t-c) → Protect.ReturnAt T r.P r.b X O.w z := by
  let H := mark.sheet F.length
  let t := H.starts (c+(U.length-s))
  obtain ⟨idx,front,back,_⟩ := h.where_three
  have ord : H.lo (t+2) ≤ H.hi (t+2) := Nat.le_add_right ..
  have next : H.hi (t+1) ≤ H.lo (t+2) := next_cell H (t+1)
  have first : H.lo t ≤ H.hi t := Nat.le_add_right ..
  have adj : H.hi t ≤ H.lo (t+1) := next_cell H t
  change c ≤ H.lo t at front
  change H.hi (t+2) ≤ d at back
  have fin := next.trans (ord.trans back)
  obtain ⟨split,bound⟩ := r.splits h
  obtain ⟨l,u⟩ := split.middle
  change (U++r.d₃).length < s+(H.lo (t+1)-c) at l
  change s+(H.hi (t+1)-c) < (U++r.d₃++r.J).length at u
  rw [List.length_append] at u
  obtain ⟨B,R,S,eq,sub,ready,high⟩ := Protect.readyFast lb left r.px
    ((List.prefix_append _ _).trans (List.prefix_append _ _)) r.root r.occ (i:=n) ⟨_,r.axis⟩
      (r.wideFast h lb left right).1.le
  have wideFast := (r.wideFast h lb left right).1.trans_le sub.length_le
  obtain ⟨L',A,R',corr⟩ := ready.exists_corresponding rfl
  have cls := Protect.type2_cls r.cut.triD r.cut.hL
  have pow : r.d₂++r.J <+: invRev (List.replicate n r.b).flatten :=
    ⟨r.e₁++invRev (r.x++r.E++r.y),by rw [r.power,List.append_assoc _ r.e₁]⟩
  have old : O.w ∈ T.Can k := by
    have v := r.cut.hres
    change (setData T (withRoots T)).can k _ = _ at v
    rw [setData_can_of_le T (withRoots T) le_rfl] at v
    have word : O.w = U++r.d₃++r.J++r.e₃++V := by
      simp only [h.word,r.parts,List.append_assoc]
    rw [word,←v]
    exact T.toTower.can_mem _ le_rfl _
  have pre : U++r.d₃++r.J <+: O.w :=
    ⟨r.e₃++V,by simp only [h.word,r.parts,List.append_assoc]⟩
  have short : r.d₂.length+r.J.length+B.length+10*r.b.length ≤ n*r.b.length := by
    have := (r.lengths one).1
    have := Nat.mul_le_mul_right r.b.length lb
    rw [Nat.add_mul] at high
    omega
  obtain ⟨I,mi,suf⟩ := Protect.end_marker mark
  have late := Protect.end_gate (j:=t+1) h.sl mark h.eq (Nat.lt_trans (Nat.lt_succ_self _) idx)
    (front.trans (first.trans adj)) fin
  have reach : O.w.take (s+(H.hi (t+1)-c)) <+: L'++A := by
    apply Protect.through ready corr old pre cls pow short mi (suf.trans late) _ u.le
    have width : H.width=P.length := (mark.cells h.eq).width
    have := suf.length_le
    change (U++r.d₃).length+I.length ≤ s+(H.hi (t+1)-c)
    unfold Grid.hi
    omega
  have stop := Protect.image_late (j:=t) ready corr h.sl mark h.hw h.eq h.hi front fin reach
  change s+(H.lo t-c) < L'.length at stop
  intro _ _ z hz
  change z ≤ s+(H.lo t-c) at hz
  have le := hz.trans stop.le
  refine ⟨_,_,_,_,_,_,eq,(le_trans (by omega) wideFast.le),high,ready,corr,?_,le⟩
  have ord' : H.lo (t+1) ≤ H.hi (t+1) := Nat.le_add_right ..
  have fit := h.sl.oldBound
  have slim : z ≤ (O.w.take (s+(H.hi (t+1)-c))).length := by
    rw [List.length_take];omega
  obtain ⟨D,de⟩ := reach
  rw [←List.take_append_of_le_length (l₂:=A) le,←de,List.take_append_of_le_length slim,
    List.take_take,Nat.min_eq_left (by omega)]

end TwoSeam


theorem ThreeMiddle.beforeFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : ThreeMiddle mark O Y F G U M V c s d)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (shape : ExactShape T one X Z U M V) :
    let H := mark.sheet F.length
    let t := H.starts (c+(U.length-s))
    ∃ D b, Sec72.Free (nextRoots T one).set 10 D ∧
      ∀ z, z ≤ s+(H.lo t-c) → Protect.ReturnAt T (U++D) b X O.w z := by
  obtain ⟨r⟩ := h.type2 shape
  refine ⟨r.d₁,r.b,soft_side ⟨_,_,_,r.cut.triD,.inl rfl⟩,?_⟩
  rw [←r.cut.hL]
  exact r.returningFast h lb left right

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
variable {b' : ℕ}


theorem Room.chosenFast [NarrowBound T] {A₁ A₂ : Prop} (h : Room H H' L c c' d e b b' A₁ A₂)
    (num : H.whole d (L-e)=3) :
    H.ends b+3 ≤ H.starts d ∨ H'.ends b'+3 ≤ H'.starts e := by
  have := h.total
  have := h.reverse.space
  rw [h.mirror.middle (by omega)] at num
  omega

theorem ThreeMiddle.chosenFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T]
    (h : ThreeMiddle mark (plain D) (plain R) F G U M V c π L)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (shape : ExactShape T one X Z U M V)
    (account : Tally mark F X U D R c π l d b)
    (early : d < l) (no : ¬ArmReader T one X U)
    (cut : d=c+(U.length-π)) (chosenFast : (mark.sheet F.length).ends b+3 ≤ (mark.sheet F.length).starts d) :
    OneReturn T one X U D (mark.sheet F.length) F.length c π L d b := by
  let H := mark.sheet F.length
  have base : H.starts c ≤ H.ends b+2 := account.result.base
  have small : H.ends d ≤ H.ends b+2 := account.result.small ⟨early,no⟩
  change H.ends b+3 ≤ H.starts d at chosenFast
  have adj := H.starts_le_ends_add_one d
  have pos : π < U.length := by
    by_contra! bad
    have eq : d = c := by omega
    rw [eq] at chosenFast
    omega
  have full : H.ends d = H.ends b+2 := by omega
  have jump : H.starts d = H.ends d+1 := by omega
  have num := h.count
  rw [←cut] at num
  change 3 ≤ H.whole d L at num
  unfold Grid.whole at num
  obtain ⟨idx,last⟩ := H.ends_spec.mp (show H.ends d+3 < H.ends L by omega)
  obtain ⟨lo,first,_⟩ := (H.contains_iff (a:=c) (b:=L) (i:=H.ends d)).mpr ⟨by omega,by omega⟩
  have start := (H.starts_spec.mp (show H.ends d < H.starts d by omega)).2
  have stop : d < H.hi (H.ends d) := lt_of_not_ge fun bad =>
    Nat.lt_irrefl _ (H.ends_spec.mpr ⟨lo,bad⟩)
  have within : c ≤ L := h.sl.order
  refine ⟨cut,pos,no,⟨start,stop⟩,idx,first,last,
    account.receive h.eq (within.trans h.hi) early no full,?_,?_⟩
  · intro u v mk past
    have late := GridSlice.raw_exit (O:=plain D) (Y:=plain R) h.sl h.st h.eq h.lo h.hi mk past
    obtain ⟨z,hit,rfl,rfl⟩ := mk
    have data := Marks.mem_iff.mp hit
    apply lt_of_not_ge
    intro bad
    have more : H.lo (H.ends d) ≤ H.lo (H.ends d+2) :=
      (Nat.le_add_right _ _).trans ((next_cell H _).trans
        ((Nat.le_add_right _ _).trans (next_cell H _)))
    exact h.sl.soft_blocked (j:=H.ends d+2) mark h.hw h.eq h.hi (first.trans more)
      last data.current data.run.toReads bad
      ((Nat.add_le_add_left (Nat.sub_le_sub_right last _) _).trans late.le)
  obtain ⟨K,a,free,back⟩ := h.beforeFast lb left right shape
  refine ⟨K,a,free,back _ ?_⟩
  rw [←cut]
  change π+(H.hi (H.ends d)-c) ≤ π+(H.lo (H.starts d)-c)
  rw [jump]
  exact Nat.add_le_add_left (Nat.sub_le_sub_right (next_cell H _) _) _


theorem Spread.return_threeFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (shape : ExactShape T one X Z U M V)
    (lv : LevelThree mark X Z U M V D R F G c π c' π' d e) :
    OneReturn T one X U D (mark.sheet F.length) F.length c π (R.length-e) d b ∨
    OneReturn T one (invRev Z) (invRev V) (invRev D) (mark.rev.sheet (invRev G).length)
      (invRev G).length c' π' (R.length-d) e b' := by
  obtain ⟨num,no,no',_,l,r,_⟩ := lv
  rcases h.room.chosen num with a|a
  · have pos : π < U.length := by
      by_contra! bad
      have eq : d = c := by have := h.cuts.1;omega
      rw [eq] at a
      have := h.room.first.base
      omega
    exact .inl ((l pos).chosenFast lb left right shape h.left h.room.space no h.cuts.1 a)
  have pos : π' < V.length := by
    by_contra! bad
    have eq : e = c' := by have := h.cuts.2;omega
    rw [eq] at a
    have := h.room.last.base
    omega
  exact .inr ((r pos).chosenFast lb (fixed_rev227 (by omega) right) (fixed_rev227 (by omega) left)
    shape.mirror h.right h.room.reverse.space no' (by rw [FreeGroup.invRev_length];exact h.cuts.2) a)

end Burnside253.Paths.Track
end

-- Burnside253/FastOnly
section
-- SPDX-License-Identifier: GPL-3.0-only


open Burnside253.Paths.Hub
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

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))


theorem alternativesFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (shape : SoftShape T one X Z U M V) (lb : 191 ≤ n) (guard : OneSafe T one X Z U M V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T) :
    (¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V)) ∨
    (π < U.length ∧ π' < V.length ∧ Sec72.Free (nextRoots T one).set 10 M ∧
      ¬(ArmReader T one X U ∧ ArmReader T one (invRev Z) (invRev V))) := by
  have vis := h.at_least_one shape
  by_cases l : π < U.length
  · by_cases r : π' < V.length
    · have narrow := GridSlice.narrow211 (O:=plain D) (Y:=plain R) h.slice
        h.word h.st h.eq h.low h.endp l.le (by have := h.len;rw [h.west];omega)
      exact (shape.protect_or_singleFast (by omega) left right narrow).imp_right (fun u => ⟨l,r,u⟩)
    exact .inl (guard (.inl (h.singleR (by omega) l.le)))
  exact .inl (guard (.inr (h.singleL (by omega) (by omega))))

end Spread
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
variable {b' : ℕ}

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem casesFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (shape : SoftShape T one X Z U M V) (lb : 191 ≤ n) (guard : OneSafe T one X Z U M V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T) :
    LevelZero mark X Z U M V D R F G c π c' π' d e b b' ∨
    LevelTwo mark X Z U M V D R F G c π c' π' d e b b' ∨
    LevelThree mark X Z U M V D R F G c π c' π' d e := by
  have rm := h.room
  have ord := h.order
  have lcap := le_trans (show c ≤ R.length-c' by omega) h.endp
  have rcap := le_trans (show c' ≤ R.length-c by omega) h.endp'
  rcases h.alternativesFast shape lb guard left right with no|⟨l,r,free,single⟩
  · have high := h.upper shape
    obtain ⟨min₂,l₃,r₃⟩ := rm.two no
    by_cases count : (H₁).whole d (R.length-e) = 2
    · obtain ⟨dl,dr,cl,cr,sum,term⟩ := rm.balanced no count
      have lc := h.cuts.1
      have rc := h.cuts.2
      have a₁ : c ≠ d := fun eq => by have := l₃ eq;omega
      have a₂ : c' ≠ e := fun eq => by have := r₃ eq;omega
      exact .inr (.inl ⟨count,fun free => by have := h.empty free;omega,by omega,by omega,
        no.1,no.2,rm.inside dl.ge dr.ge cl cr sum,term,
        h.left.receive h.eq lcap rm.space no.1 dl,
        h.right.receive h.inv_eq rcap rm.reverse.space no.2 dr⟩)
    exact .inr (.inr (h.three shape no (by omega)))
  have nil := h.empty free
  by_cases yes : ArmReader T one X U
  · have no : ¬ArmReader T one (invRev Z) (invRev V) := fun a => single ⟨yes,a⟩
    obtain ⟨dl,dr,cl,cr,sum,term⟩ := rm.tight no nil
    exact .inl ⟨nil,free,l,r,rm.inside (t:=0) (by omega) dr.ge cl cr sum,term,
      .inl ⟨h.left.source h.eq lcap rm.space dl,no,
      h.right.receive h.inv_eq rcap rm.reverse.space no dr⟩⟩
  obtain ⟨dr,dl,cr,cl,sum,term⟩ := rm.reverse.tight yes (rm.same.symm.trans nil)
  have := rm.mirror.size
  exact .inl ⟨nil,free,l,r,rm.inside (t:=0) dl.ge (by omega) cl cr (by omega),by omega,
    .inr ⟨h.right.source h.inv_eq rcap rm.reverse.space dr,yes,
      h.left.receive h.eq lcap rm.space yes dl⟩⟩
end Spread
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
variable {b' : ℕ}

open Cube (patch)

theorem Registered.no_fullFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] {J₀ a₀ : Wd m}
    (reg : Registered T one D R F.length c π b)
    (recp : Receiving T one X D (mark.sheet F.length) F.length c π d b)
    (fixed : X ∈ Decided.fixedWords T) (sl : GridSlice D R c π L)
    (eq : R=F++ten W++G) (bound : L ≤ F.length+10*W.length)
    (lb : 191 ≤ n) (hw : Primitive W) (stream : Stream32 T one W) (st : Stream12 T one W)
    (pre : U <+: X) (src : U <+: D) (arm : π < U.length) (fit : U.length=π+(d-c))
    (full : F.length < c)
    (idx₃ : (mark.sheet F.length).ends d+3 < (mark.sheet F.length).size)
    (lo : c ≤ (mark.sheet F.length).lo ((mark.sheet F.length).ends d))
    (hi₃ : (mark.sheet F.length).hi ((mark.sheet F.length).ends d+3) ≤ L)
    (early : d < (mark.sheet F.length).hi ((mark.sheet F.length).ends d))
    (free : Sec72.Free (nextRoots T one).set 10 J₀)
    (ret : Protect.ReturnAt T (U++J₀) a₀ X D
      (π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d)-c))) : False := by
  let H := mark.sheet F.length
  let j := H.ends d
  change j+3 < H.size at idx₃
  change H.hi (j+3) ≤ L at hi₃
  have idx : (mark.sheet F.length).ends d < (mark.sheet F.length).size :=
    show j < H.size by omega
  have step (r : ℕ) : H.hi r ≤ H.hi (r+1) := (next_cell H r).trans (Nat.le_add_right _ _)
  have hi : H.hi j ≤ L := (step j).trans ((step (j+1)).trans ((step (j+2)).trans hi₃))
  have num : 4 ≤ H.whole c L := by
    have cells := H.ends_spec.mpr ⟨idx₃,hi₃⟩
    have low : H.starts c ≤ j := le_of_not_gt (fun bad => (H.starts_spec.mp bad).2.not_ge lo)
    unfold Grid.whole;omega
  obtain ⟨N,p,O,A,g,rfl,rfl,ix,fw,h,tg,z,bit,f,u,s,v,face,solo,stop,uc,align,reg⟩ := reg
  obtain ⟨pos,near⟩ := recp.previous lo idx (face.cut.trans uc) (fun lt => (reg lt).2.2)
  change 0 < j at pos
  change c ≤ H.lo j at lo
  change H.hi j ≤ L at hi
  have adj := next_cell H (j-1)
  rw [Nat.sub_add_cancel pos] at adj
  have width : 10*a.length ≤ H.width := mark.start
  have below : H.lo (j-1)+10*a.length ≤ H.lo j := (Nat.add_le_add_left width _).trans adj
  have gate := mark.mark_gate (r:=j-1) eq
    (adj.trans ((Nat.le_add_right _ H.width).trans (hi.trans bound)))
  obtain ⟨C,E,K,rt,old,len,endp⟩ := sl.initial_separator mark eq idx lo hi
  change E.length=π+(H.lo j-c) at len
  obtain ⟨B,init,small⟩ := solo.before (q:=E.length) stop gate near
    (show H.lo (j-1)+10*a.length ≤ _ by omega)
  have past : s ≤ E.length := by omega
  have kept : (g.v (patch z false true false)).w = (B++E.drop s)++ten C++K := by
    rw [init,old,List.drop_append_of_le_length (by rw [List.length_append];omega),
      List.drop_append_of_le_length past]
    simp only [List.append_assoc]
  have beforeFast : (O.s z).stop ≤ π := by have := face.old;omega
  obtain ⟨U₀,J,S,W',G',Y',init₀,large,_,ready,corr,take,high⟩ := ret
  have prefixE : E++ten C <+: W' := by
    have prefix₀ : E++ten C <+: O.w := ⟨K,old.symm⟩
    have prefix₁ := List.prefix_of_prefix_length_le prefix₀
      (List.take_prefix (π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d)-c)) O.w)
      (by rw [List.length_take];exact le_min endp prefix₀.length_le)
    rw [take] at prefix₁
    exact prefix₁.trans (List.take_prefix _ _)
  obtain ⟨N',p',O',B',g',iy,ew,h',tg',front,test⟩ := front_fixed one fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  have pair := g.return_pair g' ix iy (mem_active.mp bit).1 old kept
    (beforeFast.trans (by omega)) (by rw [List.length_append,List.length_drop];exact small.le)
    rt ready corr (word.symm.trans init₀) prefixE
  obtain ⟨rfl,rfl,_⟩ := reg full
  have on := (mem_active.mp bit).1
  have live : LeftFace T one O (g.v (Incoming.solve A n)) z f u s L :=
    ⟨face.old,face.absorbed,face.start,face.stop,face.cut,face.output,
      sl.order,sl.bound,sl.oldBound,sl.copy⟩
  have flat := live.return_flat eq mark g ix on stream hw full.le bound num
  have prefix₀ := pre.trans (show X <+: O'.w from by rw [word])
  have gap := GridSlice.return_gap (O:=O) (Y:=plain (g.v (Incoming.solve A n)).w)
    (d:=d) sl prefix₀ src fit (early.le.trans hi) st eq full.le bound
  have init₁ := word.symm.trans init₀
  have tail : Geometry.Side (nextRoots T one).family O'.w U.length (U++J₀).length := by
    rw [init₁,List.length_append]
    simpa only [List.append_assoc] using side_of_free (nextRoots T one) free U (U₀++J)
  obtain ⟨_,_,_,absorb⟩ := ix.grid_prefix iy on prefix₀ src face.old face.absorbed arm
  have cost := ((ReturnGap.side absorb).append gap).append (ReturnGap.side tail)
  have off := h.return_fullFast h' ix iy tg tg' test pair ready init₁ (by omega) flat lb cost (by decide)
  exact Bool.noConfusion (off.symm.trans (mem_active.mp bit).2)

end Burnside253.Paths.Track
end

-- Burnside253/FastReturns
section
-- SPDX-License-Identifier: GPL-3.0-only



open Burnside253.Paths.Hub
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
open Protect
variable {c π c' π' d e l r j t b b' : ℕ} {S H J K : Wd m}
    {mark : CyclicMark T one W a P Q i}

namespace FourData

theorem thirdFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] {Y : Wd m} {z : ℕ} {p : Wd m}
    (h : FourData T one D U M V e l r)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (word : D=U++M++V) (px : L++x <+: X) (yq : y++S <:+ Z)
    (margins : ((x++E).length + 65*p.length ≤ n*p.length ∧
      (E++y).length + 65*p.length ≤ n*p.length)) (rt : Selection.Root T k p)
    (pw : x++E++y <+: (List.replicate z p).flatten)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc L (x++E++y) S)
    (mid : M=H++J++Y)
    (fh : Sec72.Free (nextRoots T one).set 10 H)
    (fj : Sec72.Free (nextRoots T one).set 10 J)
    (fy : Sec72.Free (nextRoots T one).set 10 Y)
    (info : H≠[] → Y≠[] → V=S ∧ Type3Info T L (x++E++y) S p U H Y) :
    AtShoulder T one X U D e := by
  have first := h.first U H (J++Y++V) (by simp only [word,mid,List.append_assoc]) fh h.start
  have last := h.last (U++H++J) Y (by simp only [word,mid,List.append_assoc]) fy
  have edge := h.edge
  have room : l < (U++H).length := by
    by_contra! bad
    have lim := h.first (U++H) J (Y++V) (by simp only [word,mid,List.append_assoc]) fj bad
    rw [List.length_append] at last;omega
  have nh : H ≠ [] := by
    intro nil
    rw [nil,List.append_nil] at room
    exact room.not_ge h.start
  have ny : Y ≠ [] := by
    intro nil
    rw [nil,List.append_nil] at mid
    have lim := h.last (U++H) J (by simp only [word,mid,List.append_assoc]) fj
    rw [List.length_append] at lim;omega
  have pr := (info nh ny).2
  obtain ⟨d₁,d₂,d₃,e₁,e₂,v₀,Y₀,K,p1,_,src,_⟩ := pr
  have size : n*p.length ≤ (x++E++y).length+32*p.length := by
    have a := p1.len
    have b := p1.hD₂
    rw [src]
    simp only [List.length_append,FreeGroup.invRev_length]
    omega
  have big := (seam_endsFast margins size).1
  refine ⟨d₁,p,soft_side ⟨_,_,_,p1.tri,.inl rfl⟩,?_⟩
  rw [←p1.hL]
  exact (info nh ny).2.return_atFast (by omega) left px ⟨E++y,by rw [List.append_assoc]⟩ rt occ big pw
    ny ⟨J++Y++V,by simp only [word,mid,List.append_assoc]⟩ (by omega)
end FourData

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem two_returnFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (lv : LevelTwo mark X Z U M V D R F G c π c' π' d e b b')
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (typed : DetailedShape T one X Z U M V) :
    AtShoulder T one X U D (π+((H₁).hi ((H₁).ends d)-c)) ∨
    AtShoulder T one (invRev Z) (invRev V) (invRev D) (π'+((H₂).hi ((H₂).ends e)-c')) := by
  obtain ⟨frame,lo,hi,good,lpos,rpos⟩ := h.two_frame lv
  rcases typed with free|⟨L,x,E,y,S,p,z,px,yq,fit,rt,pw,old,occ,_,det⟩
  · exact False.elim (lv.2.1 free)
  rcases det with ⟨_,_,fr⟩|⟨N,d₁,d₂,d₃,B,e₁,e₂,e₃,v₀,Y₀,mid,hv,cut,p1⟩|
    ⟨H,J,Y,mid,_,fh,fj,fy,info⟩
  · exact False.elim (frame.prohibit (.inr ⟨_,rt,fr⟩))
  swap
  · exact .inl (frame.thirdFast lb left right h.word px yq fit.2 rt pw occ mid fh fj fy info)
  have words : D=U++d₃++B++e₃++V := by simp only [h.word,mid,List.append_assoc]
  have fp : FracPower (invRev p) N := by
    refine ⟨n,[],invRev (x++E++y),?_⟩
    rw [←S41.invRev_pow,←hv];simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.nil_append]
  have fr : FracPower (invRev p) B := Sec72.fracPower_infix fp ⟨d₂,e₁,cut.hv.symm⟩
  have short := frame.width _ _ _ _ mid (rt.inverse le_rfl) fr
  rw [FreeGroup.invRev_length] at short
  have len : n*p.length ≤ (x++E++y).length+32*p.length := by
    have compl : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).IsCompl p (x++E++y) N :=
      ⟨invRev N,hv,by change N=winv TowerGlue.linv (invRev N);rw [TowerGlue.winv_linv,FreeGroup.invRev_invRev]⟩
    obtain ⟨small₁,small₂,sz⟩ := (selected_axioms one (D:=withRoots T) rfl).cost_sides
      ((at_root rfl one).mpr rt) compl cut
    change d₂.length < 10*p.length at small₁
    change e₁.length < 10*p.length at small₂
    have len := congrArg List.length hv
    rw [List.length_append,FreeGroup.invRev_length,length_flatten_replicate] at len
    omega
  obtain ⟨wideFast,wideFast'⟩ := seam_endsFast fit.2 len

  have last := frame.last (U++d₃++B) e₃ words (soft_side ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩)
  have leftEdge := frame.start
  have ord := frame.edge
  have size := congrArg List.length words
  simp only [List.length_append] at size last
  have start : V.length+e₃.length ≤ π'+((H₂).lo ((H₂).ends e+2)-c') := by omega
  have stop : π'+((H₂).hi ((H₂).ends e+2)-c') ≤ V.length+e₃.length+B.length+d₃.length := by omega
  have disjoint : π+((H₁).hi ((H₁).ends d)-c)+(π'+((H₂).hi ((H₂).ends e+2)-c')) ≤ D.length := by omega
  have xu : x <+: x++E++y := ⟨E++y,by rw [List.append_assoc]⟩
  rcases type2_fourFast (j:=(H₂).ends e) (Y:=plain (invRev R)) (by omega) left right px xu
    yq (List.suffix_append _ _) rt occ wideFast wideFast' hv cut p1 short.le words h.reverse mark.rev
    (S41.primitive_invRev h.hw) h.inv_eq h.endp' lo hi good start stop disjoint with ans|ans
  · exact .inl ⟨d₁,p,soft_side ⟨_,_,_,cut.triD,.inl rfl⟩,by rwa [←cut.hL]⟩
  right
  have free : Sec72.Free (nextRoots T one).set 10 e₂ :=
    soft_side ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
  have inv : Sec72.Free (nextRoots T one).set 10 (invRev e₂) :=
    S72.free_invRev (Rt:=(nextRoots T one).set)
      (fun _ hr => (show Selection.Root T k _ from hr).inverse le_rfl) free
  rw [cut.hR,FreeGroup.invRev_append] at ans
  exact ⟨_,_,inv,ans⟩

end Spread
end Burnside253.Paths.Track
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

end Burnside253.Paths.Hub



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


theorem Spread.return_twoFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (shape : Protect.DetailedShape T one X Z U M V)
    (lv : LevelTwo mark X Z U M V D R F G c π c' π' d e b b') :
    OneReturn T one X U D (mark.sheet F.length) F.length c π (R.length-c') d b ∨
    OneReturn T one (invRev Z) (invRev V) (invRev D) (mark.rev.sheet (invRev G).length)
      (invRev G).length c' π' (R.length-c) e b' := by
  have back := h.two_returnFast lv lb left right shape
  obtain ⟨count,_,arm,arm',n₁,n₂,inside,_,west,east⟩ := lv
  rcases back with forward|backward
  · exact .inl (forward.complete inside h.cuts.1 arm n₁ west h.slice h.st h.hw h.eq h.low h.endp)
  obtain ⟨da,db,ca,cb,idx,_⟩ := h.room.balanced ⟨n₁,n₂⟩ count
  have rev := h.room.reverse.inside db.ge da.ge cb ca
    (t:=2) (by rw [←h.room.mirror.size,Nat.add_comm ((mark.rev.sheet (invRev G).length).starts e)];exact idx)
  exact .inr (backward.complete rev (by rw [FreeGroup.invRev_length];exact h.cuts.2)
    (by rw [FreeGroup.invRev_length];exact arm') n₂ east h.reverse
    (stream12_back h.st) (S41.primitive_invRev h.hw) h.inv_eq
    (by rw [FreeGroup.invRev_length];exact h.high) h.endp')

theorem Spread.return_allFast [Burnside253.Paths.Hub.Stable T] [FlipGuard T] [NarrowBound T] (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (shape : SoftShape T one X Z U M V) (typed : Protect.DetailedShape T one X Z U M V)
    (guard : OneSafe T one X Z U M V) :
    LevelZero mark X Z U M V D R F G c π c' π' d e b b' ∨
    OneReturn T one X U D (mark.sheet F.length) F.length c π (R.length-c') d b ∨
    OneReturn T one (invRev Z) (invRev V) (invRev D) (mark.rev.sheet (invRev G).length)
      (invRev G).length c' π' (R.length-c) e b' := by
  rcases h.casesFast shape lb guard left right with zero|two|three
  · exact .inl zero
  · exact .inr (h.return_twoFast lb left right typed two)
  obtain ⟨le,le',_⟩ := h.zone
  exact .inr ((h.return_threeFast lb left right typed.exact_shape three).imp
    (fun hr => hr.extend (Nat.sub_le_sub_left le' _))
    (fun hr => hr.extend (Nat.sub_le_sub_left le _)))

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
variable {b' : ℕ}

theorem OneReturn.impossibleFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T]
    (h : OneReturn T one X U D (mark.sheet F.length) F.length c π L d b)
    (reg : Registered T one D R F.length c π b)
    (sl : GridSlice D R c π L) (eq : R=F++ten W++G)
    (lb : 191 ≤ n) (hw : Primitive W) (stream : Stream32 T one W)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: D)
    (st : Stream12 T one W) (hi : L ≤ F.length+10*W.length) : False := by
  obtain ⟨split,_⟩ := h.full reg sl eq fixed pre src st hi
  obtain ⟨K,a',free,ret⟩ := h.result
  have fit : U.length=π+(d-c) := by have := h.cut;have := h.arm;omega
  exact reg.no_fullFast (mark:=mark) h.receives fixed sl eq hi lb hw stream st pre src h.arm fit
    (split.1.trans split.2.1) h.idx h.first h.last h.edge.2 free ret

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem only_zeroFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T)
    (right : Z ∈ Decided.fixedWords T) (pre : U <+: X) (suf : V <:+ Z)
    (shape : SoftShape T one X Z U M V)
    (typed : Protect.DetailedShape T one X Z U M V)
    (guard : OneSafe T one X Z U M V) :
    LevelZero mark X Z U M V D R F G c π c' π' d e b b' := by
  rcases h.return_allFast lb left right shape typed guard with zero|west|east
  · exact zero
  · have src : U <+: D := ⟨M++V,by rw [h.word,List.append_assoc]⟩
    exact (west.impossibleFast (mark:=mark) (h.left.registered west.arm)
      h.slice h.eq lb h.hw h.stream left pre src h.st h.endp).elim
  have src : V <:+ D := ⟨U++M,h.word.symm⟩
  exact (east.impossibleFast (mark:=mark.rev) (h.right.registered east.arm)
    h.reverse h.inv_eq lb (S41.primitive_invRev h.hw) (reverse_stream h.stream)
    (fixed_rev227 (by omega) right) (prefix_invRev_of_suffix suf) (prefix_invRev_of_suffix src)
    (stream12_back h.st) h.endp').elim

end Spread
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
variable {b' : ℕ}

theorem Room.no_returnFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] {A₂ : Prop}
    (rm : Room (mark.sheet F.length) H' L c c' d e b b' (ArmReader T one X U) A₂)
    (lb : 191 ≤ n) (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: D)
    (nil : (mark.sheet F.length).whole d (L-e)=0) (arm : π < U.length)
    (cut : d=c+(U.length-π)) (no : ¬ArmReader T one X U)
    (recp : Receiving T one X D (mark.sheet F.length) F.length c π d b)
    (sl : GridSlice D R c π (L-c')) (eq : R=F++ten W++G) (hw : Primitive W)
    (st : Stream12 T one W) (stream : Stream32 T one W)
    (lo : F.length ≤ c) (hi : L-c' ≤ F.length+10*W.length)
    (reg : Registered T one D R F.length c π b) :
    ¬AtShoulder T one X U D
      (π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d)-c)) := by
  intro back
  let H := mark.sheet F.length
  obtain ⟨idx,low,high,strict₁,strict₂,_⟩ := rm.extra nil no
  have data : OneReturn T one X U D H F.length c π (L-c') d b := by
    refine ⟨cut,arm,no,⟨strict₁,strict₂⟩,idx,low,high,recp,?_,back⟩
    intro u v mk past
    have late := GridSlice.raw_exit (O:=plain D) (Y:=plain R) sl st eq lo hi mk past
    obtain ⟨z,hit,rfl,rfl⟩ := mk
    have data := Marks.mem_iff.mp hit
    apply lt_of_not_ge
    intro bad
    have more : H.lo (H.ends d) ≤ H.lo (H.ends d+2) :=
      (Nat.le_add_right _ _).trans ((next_cell H _).trans
        ((Nat.le_add_right _ _).trans (next_cell H _)))
    exact sl.soft_blocked (Y:=plain R) (j:=H.ends d+2) mark hw eq hi (low.trans more)
      high data.current data.run.toReads bad
      ((Nat.add_le_add_left (Nat.sub_le_sub_right high _) _).trans late.le)
  exact data.impossibleFast (mark:=mark) reg sl eq lb hw stream fixed pre src st hi

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem no_returnFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T)
    (right : Z ∈ Decided.fixedWords T) (pre : U <+: X) (suf : V <:+ Z)
    (zero : LevelZero mark X Z U M V D R F G c π c' π' d e b b') :
    (Donor T one X U c π d H₁ ∧ ¬AtShoulder T one (invRev Z) (invRev V) (invRev D)
      (π'+((H₂).hi ((H₂).ends e)-c'))) ∨
    (Donor T one (invRev Z) (invRev V) c' π' e H₂ ∧ ¬AtShoulder T one X U D
      (π+((H₁).hi ((H₁).ends d)-c))) := by
  obtain ⟨nil,_,west,east,_,_,choice⟩ := zero
  rcases choice with ⟨give,no,recp⟩|⟨give,no,recp⟩
  · have src : V <:+ D := ⟨U++M,h.word.symm⟩
    have ar : π' < (invRev V).length := by rwa [FreeGroup.invRev_length]
    exact .inl ⟨give.1,h.room.reverse.no_returnFast (mark:=mark.rev) lb
      (fixed_rev227 (by omega) right) (prefix_invRev_of_suffix suf) (prefix_invRev_of_suffix src)
      (h.room.same.symm.trans nil) ar (by rw [FreeGroup.invRev_length];exact h.cuts.2)
      no recp h.reverse h.inv_eq (S41.primitive_invRev h.hw) (stream12_back h.st) (reverse_stream h.stream)
      (by rw [FreeGroup.invRev_length];exact h.high) h.endp' (h.right.registered ar)⟩
  have src : U <+: D := ⟨M++V,by rw [h.word,List.append_assoc]⟩
  exact .inr ⟨give.1,h.room.no_returnFast (mark:=mark) lb left pre src nil west h.cuts.1 no recp
    h.slice h.eq h.hw h.st h.stream h.low h.endp (h.left.registered west)⟩
end Spread
end Burnside253.Paths.Track
end

-- Burnside253/FastDonor
section
-- SPDX-License-Identifier: GPL-3.0-only


open Burnside253.Paths.Hub
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {j p : ℕ} {K H J Y S : Wd m} {z : Line (Fin m × Bool)}


theorem DonorShape.commonFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (h : DonorShape T one X Z U M V)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (free : Sec72.Free (nextRoots T one).set 10 M)
    (reader : ArmReader T one X U ∨ ArmReader T one (invRev Z) (invRev V)) :
    ∃ A B K, DonorTail.Common T one X (invRev Z) U M (invRev V) A B K := by
  rcases h with ⟨D,F,K,tri,fd,ff,l,r,red⟩ | ⟨P,x,E,y,Q,a,px,yq,mid,rt,fu,occ,parts⟩
  · exact ⟨_,_,_,DonorTail.unprepared tri fd ff l r red⟩
  have narrow : Fits (nextRoots T one).set 24 M := by
    intro b hb S sub fr
    have := Sec72.Free.bnd (nextRoots T one).rotate
      (show b ∈ (nextRoots T one).set from hb) free S sub fr
    omega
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
    ⟨H,E₃,Y,D,eq,_,qv,yd,total,loss⟩
  · exact False.elim (reader.elim (blockL (D:=[]) (by simp) grid_empty)
      (blockR (D:=[]) (by simp) grid_empty))
  · have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,cut.triD,.inl rfl⟩
    have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
    exact False.elim (reader.elim (blockL cut.hL (a1.mono (by decide)))
      (blockR cut.hR (b2.mono (by decide))))
  have nil : H=[] ∧ Y=[] := by
    by_contra! bad
    have ne : H ≠ [] ∨ Y ≠ [] := by
      by_cases u : H=[]
      · exact .inr (bad u)
      exact .inl u
    rw [List.length_append,List.length_append] at total
    obtain ⟨l,r⟩ := loss.protected_ends (one:=one) px yq rt fu occ xl yl qv yd ne (by omega)
    exact reader.elim l r
  rw [nil.1,nil.2,List.nil_append,List.append_nil] at eq
  rw [nil.1,nil.2,List.nil_append] at loss
  subst M
  exact DonorTail.classify loss px yq rt fu occ xl yl small qv reader

theorem DonorShape.leftFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (h : DonorShape T one X Z U M V)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (free : Sec72.Free (nextRoots T one).set 10 M)
    (cz : (nextRoots T one).family.current z) (rd : Reads X z i j)
    (early : i < U.length) (near : U.length < i+12*z.p) (long : i+45*z.p ≤ j ∧ U.length+34*z.p < j)
    (clean : ∃ t, z.clean t ∧ t+45*z.p ≤ j ∧ U.length < t+11*z.p)
    (cost : (∀ y, (nextRoots T one).family.current y → z ≠ y → ∀ s d, Match z y s d → d < 3*z.p) ∧
      ∀ s, i ≤ s → s+2*z.p ≤ j → z.clean s →
      ¬ Geometry.Side (nextRoots T one).family X s (s+2*z.p)) : TailWitness T one X (invRev Z) U M (invRev V) z.p j := by
  obtain ⟨_,_,_,w⟩ := h.commonFast lb left right free (.inl ⟨z,i,j,cz,rd,early,near,.inl (by omega),by omega⟩)
  exact w.witness cz rd early near clean cost

theorem DonorShape.rightFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (h : DonorShape T one X Z U M V)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (free : Sec72.Free (nextRoots T one).set 10 M)
    (cz : (nextRoots T one).family.current z) (rd : Reads (invRev Z) z i j)
    (early : i < (invRev V).length) (near : (invRev V).length < i+12*z.p)
    (long : i+45*z.p ≤ j ∧ (invRev V).length+34*z.p < j)
    (clean : ∃ t, z.clean t ∧ t+45*z.p ≤ j ∧ (invRev V).length < t+11*z.p)
    (cost : (∀ y, (nextRoots T one).family.current y → z ≠ y → ∀ s d, Match z y s d → d < 3*z.p) ∧
      ∀ s, i ≤ s → s+2*z.p ≤ j → z.clean s →
      ¬ Geometry.Side (nextRoots T one).family (invRev Z) s (s+2*z.p)) : TailWitness T one (invRev Z) X (invRev V) (invRev M) U z.p j := by
  obtain ⟨_,_,_,w⟩ := h.commonFast lb left right free (.inr ⟨z,i,j,cz,rd,early,near,.inl (by omega),by omega⟩)
  exact w.mirror.witness cz rd early near clean cost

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
variable {b' : ℕ}
variable {x₀ : Line (Fin m × Bool)} {z z' : ℕ}

variable {E I B₀ : Wd m}
local notation "cv" => T.toTower.cls k

theorem TailWitness.extensionFast [NarrowBound T] (tail : TailWitness T one Z X (invRev V) (invRev M) U x₀.p r)
    (lb : 191 ≤ n) (fixed : X ∈ Decided.fixedWords T)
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

theorem Room.shoulderFast [NarrowBound T] (rm : Room (mark.sheet F.length) H' L c c' d e b b' A₁ A₂)
    (nil : (mark.sheet F.length).whole d (L-e)=0) (no : ¬A₁)
    (cut : d=c+(U.length-π)) (arm : π < U.length)
    (mid : d+M.length+e=L)
    (donor : Donor T one Z (invRev V) c' π' e H')
    (early : l < π'+(H'.lo (H'.ends e-1)-c'))
    (cur : (nextRoots T one).family.current x₀) (rd : Reads Z x₀ l r)
    (near : (invRev V).length < l+12*x₀.p)
    (tail : TailWitness T one Z X (invRev V) (invRev M) U x₀.p r)
    (lb : 191 ≤ n) (fixed : X ∈ Decided.fixedWords T)
    (word : D=U++M++V) (old : D ∈ T.Can k)
    (sl : GridSlice D R c π (L-c')) (eq : R=F++ten W++G) (hw : Primitive W)
    (hi : L-c' ≤ F.length+10*W.length) :
    AtShoulder T one X U D
      (π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d)-c)) := by
  obtain ⟨E,pre,pos,fit,lo,fin,good,start,stop⟩ := rm.bridge nil no cut arm mid donor early
  obtain ⟨A,B,C,a,S,I,free,wordX,ready,lg,up,cls,pwr,price⟩ :=
    tail.extensionFast lb fixed cur rd near pre pos fit
  obtain ⟨P₀,Q₀,R₀,corr⟩ := ready.exists_corresponding rfl
  have base : U++M++E <+: D := by
    obtain ⟨Y,h⟩ := pre
    exact ⟨Y,by rw [List.append_assoc,h,word]⟩
  exact ⟨A,a,free,B,C,S,P₀,Q₀,R₀,wordX,lg,up,ready,corr,
    Protect.residual (j:=(mark.sheet F.length).ends d) (Y:=plain R)
      ready corr old base cls pwr price sl mark hw eq hi lo fin good start stop⟩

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
variable {b' : ℕ}
variable {x₀ : Line (Fin m × Bool)} {z z' : ℕ}

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))


theorem receive_leftFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T)
    (right : Z ∈ Decided.fixedWords T) (suf : V <:+ Z)
    (old : D ∈ T.Can k) (extra : DonorShape T one X Z U M V)
    (zero : LevelZero mark X Z U M V D R F G c π c' π' d e b b')
    (donor : Donor T one (invRev Z) (invRev V) c' π' e H₂)
    (ne : ∀ {w : Square.Label m}, w ∈ Marks.all (nextRoots T one).family (invRev Z) →
      w.start ≤ π'+((H₂).lo ((H₂).ends e-1)-c') → (invRev V).length ≤ w.stop →
      w.line.p ≠ a.length) :
    AtShoulder T one X U D (π+((H₁).hi ((H₁).ends d)-c)) := by
  have mid := (h.positive zero).2
  obtain ⟨nil,free,west,_,_,_,choice⟩ := zero
  have no : ¬ArmReader T one X U := by
    rcases choice with ⟨_,n,_⟩|⟨_,n,_⟩
    · exact (n donor.reader).elim
    exact n
  have src : V <:+ D := ⟨U++M,h.word.symm⟩
  obtain ⟨w,l,r,cur,rd,early,near,long,clean,before,cost⟩ := donor.locate (mark:=mark.rev)
    h.reverse h.inv_eq (stream12_back h.st) (by rw [FreeGroup.invRev_length];exact h.high) h.endp' h.room.reverse.space.le (prefix_invRev_of_suffix src)
    (prefix_invRev_of_suffix suf) (fun hit lo hi => by rw [FreeGroup.invRev_length];exact ne hit lo hi)
  have tail := extra.rightFast lb left right free cur rd early near long clean cost
  exact h.room.shoulderFast (mark:=mark) nil no h.cuts.1 west mid donor before cur rd near
    tail lb left h.word old h.slice h.eq h.hw h.endp

theorem receive_rightFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T)
    (right : Z ∈ Decided.fixedWords T) (pre : U <+: X)
    (old : D ∈ T.Can k) (extra : DonorShape T one X Z U M V)
    (zero : LevelZero mark X Z U M V D R F G c π c' π' d e b b')
    (donor : Donor T one X U c π d H₁)
    (ne : ∀ {w : Square.Label m}, w ∈ Marks.all (nextRoots T one).family X →
      w.start ≤ π+((H₁).lo ((H₁).ends d-1)-c) → U.length ≤ w.stop →
      w.line.p ≠ a.length) :
    AtShoulder T one (invRev Z) (invRev V) (invRev D) (π'+((H₂).hi ((H₂).ends e)-c')) := by
  have mid := (h.positive zero).2
  obtain ⟨nil,free,_,east,_,_,choice⟩ := zero
  have no : ¬ArmReader T one (invRev Z) (invRev V) := by
    rcases choice with ⟨_,n,_⟩|⟨_,n,_⟩
    · exact n
    exact (n donor.reader).elim
  have src : U <+: D := ⟨M++V,by rw [h.word,List.append_assoc]⟩
  obtain ⟨w,l,r,cur,rd,early,near,long,clean,before,cost⟩ := donor.locate (mark:=mark)
    h.slice h.eq h.st h.low h.endp h.room.space.le src pre ne
  have tail := extra.leftFast lb left right free cur rd early near long clean cost
  have word : invRev D=invRev V++invRev M++invRev U := by
    simp only [h.word,FreeGroup.invRev_append,List.append_assoc]
  exact h.room.reverse.shoulderFast (mark:=mark.rev) (U:=invRev V) (M:=invRev M)
    (V:=invRev U) (Z:=X) (π:=π') (π':=π)
    (h.room.same.symm.trans nil) no (by rw [FreeGroup.invRev_length];exact h.cuts.2)
    (by rw [FreeGroup.invRev_length];exact east) (by rw [FreeGroup.invRev_length];omega)
    (by rw [FreeGroup.invRev_invRev];exact donor) before cur rd
    (by rw [FreeGroup.invRev_invRev];exact near)
    (by rw [FreeGroup.invRev_invRev,FreeGroup.invRev_invRev];exact tail) lb
    (fixed_rev227 (by omega) right) word (T.invRev_mem_can le_rfl old) h.reverse h.inv_eq
    (S41.primitive_invRev h.hw) h.endp'
end Spread
end Burnside253.Paths.Track
end

-- Burnside253/FastFault
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Decided (fixedWords rule227)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

structure FastFault (T : TowerFull m n 10 0 (k : ℕ∞)) (lb : 191 ≤ n) where
  X : Wd m
  Z : Wd m
  left : X ∈ fixedWords T
  right : Z ∈ fixedWords T
  change : T.can k (X++Z) ∉ fixedWords T
  W : Wd m
  hw : NewFree T W
  minimal : MinimalTen T W
  short : Stream32 T (by omega) W
  F : Wd m
  G : Wd m
  U : Wd m
  M : Wd m
  V : Wd m
  pre : U <+: X
  suf : V <:+ Z
  N : ℕ
  p : ℕ → ℕ
  O : Config m
  A : Chain
  g : Cube T (withRoots T) (by omega) N p O
  ix : Index (nextRoots T (by omega)) N p O
  h : Records g A
  tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j
  word : O.w = U++M++V
  out : rule227 (by omega) T (X++Z) = (g.v (Incoming.solve A n)).w
  prep : Prepared T (by omega) (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B'
    U M V (g.v (Incoming.solve A n)).w
  eq : (g.v (Incoming.solve A n)).w = F++ten W++G
  missL : ¬ReachesLeft (g.v (Incoming.solve A n)).w ((T.dec k X Z).A'++(T.dec k X Z).D₁) F
  missR : ¬ReachesRight (g.v (Incoming.solve A n)).w ((T.dec k X Z).D₂++(T.dec k X Z).B') G

  cleared : innerTurns N (g.v (Incoming.solve A n)) (Incoming.solve A n)
      F.length W.length = ∅
end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Decided (fixedWords rule227)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {lb : 191 ≤ n}


namespace FastFault
variable (z : FastFault T lb)

theorem ml [NarrowBound T] : ¬ReachesLeft (z.g.v (Incoming.solve z.A n)).w z.U z.F :=
  fun ⟨P,h,q,e⟩ => z.missL ⟨P,h,q.trans (z.prep.left.trans (List.prefix_append _ _)),e⟩

theorem mr [NarrowBound T] : ¬ReachesRight (z.g.v (Incoming.solve z.A n)).w z.V z.G :=
  fun ⟨P,h,q,e⟩ => z.missR ⟨P,h,q.trans (z.prep.right.trans (List.suffix_append _ _)),e⟩

def Four {a P Q : Wd m} {i : ℕ} (mark : CyclicMark T (by omega) z.W a P Q i) : Prop :=
  ∃ j c d s, j ≤ z.N ∧ z.F.length ≤ c ∧ d ≤ z.F.length+10*z.W.length ∧ c ≤ d ∧
    ClearCopy z.O (z.g.v (Incoming.solve z.A n)) (active z.N (Incoming.solve z.A n)) j
      c (d-c) s ∧
    4 ≤ (Terminal.grid z.F.length i z.W.length P.length mark.mark_pos mark.mark_fit).whole c d

theorem soft_mark [NarrowBound T] (soft : Soft T (by omega) z.W) :
    Stream12 T (by omega) z.W ∧ ∃ a P Q i, CyclicMark T (by omega) z.W a P Q i := by
  have old := (z.g.valid (Incoming.solve z.A n)).can
  have sub : ten z.W <:+: (z.g.v (Incoming.solve z.A n)).w := ⟨_,_,z.eq.symm⟩
  exact ⟨soft.stream12 z.hw old sub,soft.mark z.hw old sub⟩

end FastFault
end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Decided (fixedWords rule227)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}


namespace FastFault
variable {lb : 191 ≤ n} (z : FastFault T lb)

theorem four [NarrowBound T] {a P Q : Wd m} {i : ℕ}
    (mark : CyclicMark T (by omega) z.W a P Q i) : z.Four mark :=
  z.g.clear_mark z.hw z.eq z.cleared mark

end FastFault

end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
open Burnside253.Step (withRoots)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {lb : 191 ≤ n} {L R U V E X Z M C : Wd m}

theorem FastFault.reshape_grid [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : FastFault T lb)
    (cap : PreciseOrigin T (T.dec k h.X h.Z).A' (T.dec k h.X h.Z).D₃
      (T.dec k h.X h.Z).B' h.U h.M h.V) :
    ∃ b : FastFault T lb, b.W = h.W ∧ b.F = h.F ∧ b.G = h.G ∧
      b.X = h.X ∧ b.Z = h.Z ∧ b.O = h.O ∧ GridShape211 T (by omega) b.X b.Z b.U b.M b.V := by
  obtain ⟨U,M,V,eq,pre,suf,prep,shape⟩ := h.prep.reshape_productFast (by omega) h.left h.right cap
  exact ⟨{h with U := U, M := M, V := V, pre := pre, suf := suf, word := h.word.trans eq, prep := prep},rfl,rfl,rfl,rfl,rfl,rfl,shape⟩

end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
variable {m n k r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {lb : 191 ≤ n}

theorem FastFault.grid_impossible [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (z : FastFault T lb)
    (shape : GridShape211 T (by omega) z.X z.Z z.U z.M z.V)
    (phase : r ≤ z.W.length) (rigid : Rigid (nextRoots T (by omega)) (z.W.rotate r)) :
    False := by
  obtain ⟨j,a,b,c,d,s,hj,_,_,_,lo,hi,_,early,late,copy⟩ :=
    z.g.rigid_strong z.hw.1.length_pos phase rigid z.eq z.cleared
  have cp := copy.trim (b:=5*z.W.length) lo (by omega)
  have src : z.U <+: z.O.w := by rw [z.word,List.append_assoc];exact List.prefix_append _ _
  have endp : z.V <:+ z.O.w := by rw [z.word];exact List.suffix_append _ _
  have left := z.h.side_left z.ix z.tg z.left z.pre src z.short z.eq z.ml z.hw.1.length_pos
    phase rigid cp early late
  have right := z.h.side_rightFast z.ix z.tg (by omega) z.right z.suf endp z.short z.eq z.mr
    z.hw.1.length_pos phase rigid cp hj early late
  exact shape.impossible z.word cp.toClearCopy z.eq z.hw.1 phase z.short rigid left right

theorem FastFault.soft [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (z : FastFault T lb)
    (cap : PreciseOrigin T (T.dec k z.X z.Z).A' (T.dec k z.X z.Z).D₃
      (T.dec k z.X z.Z).B' z.U z.M z.V) : Soft T (by omega) z.W := by
  intro r phase rigid
  obtain ⟨y,w,_,_,_,_,_,shape⟩ := z.reshape_grid cap
  rw [←w] at phase rigid
  exact y.grid_impossible shape phase.le rigid

end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
variable {m n k i j s t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {a P Q : Wd m}

namespace FastFault
variable {lb : 191 ≤ n} (z : FastFault T lb)

def Exposed (mark : CyclicMark T (by omega) z.W a P Q i) (j t s : ℕ) : Prop :=
  let H := mark.sheet z.F.length
  let E := active z.N (Incoming.solve z.A n)
  let C := z.g.v (Incoming.solve z.A n)
  j ≤ z.N ∧ t+5 < H.size ∧ z.F.length ≤ H.lo t ∧
    H.hi (t+5) ≤ z.F.length+10*z.W.length ∧ H.hi t ≤ H.lo (t+5) ∧
    (∀ u ∈ E, u ≤ j → (C.s u).stop ≤ H.lo t) ∧
    (∀ u ∈ E, j < u → H.hi (t+5) ≤ (C.s u).start) ∧
    StrongCopy z.g (Incoming.solve z.A n) j (H.hi t) (H.lo (t+5)-H.hi t) s ∧
    4 ≤ H.whole (H.hi t) (H.lo (t+5)) ∧
    ((s+(H.lo (t+1)-H.hi t) < z.U.length ∧ ∃ u ∈ E, u ≤ j) ∨
      (z.U.length+z.M.length < s+(H.hi (t+4)-H.hi t) ∧ ∃ u ∈ E, j < u))

theorem exposed [NarrowBound T] (shape : SoftShape T (by omega) z.X z.Z z.U z.M z.V)
    (mark : CyclicMark T (by omega) z.W a P Q i) :
    ∃ j t s, z.Exposed mark j t s := by
  let H := mark.sheet z.F.length
  let C := z.g.v (Incoming.solve z.A n)
  obtain ⟨j,t,s,hj,fit,lo,hi,ord,left,right,cp,num⟩ :=
    z.g.terminal_strong z.hw z.eq z.cleared mark
  refine ⟨j,t,s,hj,fit,lo,hi,ord,left,right,cp,num,?_⟩
  have slice := cp.toClearCopy.gridSlice
  rw [Nat.add_sub_of_le ord] at slice
  change t+5 < H.size at fit
  change H.hi (t+5) ≤ z.F.length+10*z.W.length at hi
  change z.F.length ≤ H.lo t at lo
  have mid : H.hi (t+4) ≤ H.lo (t+5) := next_cell H (t+4)
  have start : z.F.length ≤ H.hi t := lo.trans (Nat.le_add_right ..)
  have endp : H.lo (t+5) ≤ z.F.length+10*z.W.length :=
    (Nat.le_add_right ..).trans hi
  have alt := shape.layout.arm (j:=t+1) slice mark z.eq z.word z.hw.1 endp
    (show t+1+3 < H.size by omega) (next_cell H t) mid
  change H.hi t ≤ H.lo (t+5) at ord
  rcases alt with l|r
  · refine .inl ⟨l,?_⟩
    by_contra! none
    have src : z.U <+: z.O.w := by rw [z.word,List.append_assoc];exact List.prefix_append _ _
    have short := cp.toClearCopy.no_previous none src z.ml
      (show z.F.length ≤ H.hi t+(H.lo (t+5)-H.hi t) by omega)
    have first : s = H.hi t := cp.first none
    change s+(H.lo (t+1)-H.hi t) < z.U.length at l
    omega
  refine .inr ⟨r,?_⟩
  by_contra! none
  have src : z.V <:+ z.O.w := by rw [z.word];exact List.suffix_append _ _
  have len : C.w.length = z.F.length+10*z.W.length+z.G.length := by
    unfold C;rw [z.eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have short := cp.toClearCopy.no_next none src z.mr
    (show H.hi t + z.G.length ≤ C.w.length by omega)
  have last : z.O.w.length-s = C.w.length-H.hi t := cp.last none
  have bound : s+(H.lo (t+5)-H.hi t) < z.O.w.length := cp.oldBound
  have size := congrArg List.length z.word
  simp only [List.length_append] at size
  change z.U.length+z.M.length < s+(H.hi (t+4)-H.hi t) at r
  omega

end FastFault

end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub.FastFault
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
open FreeGroup (invRev)
variable {m n k i j s t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {lb : 191 ≤ n}
    {a P Q : Wd m} {z : FastFault T lb} {mark : CyclicMark T (by omega) z.W a P Q i}

theorem Exposed.frame [NarrowBound T] (h : z.Exposed mark j t s) :
    MarkFrame z.g (Incoming.solve z.A n) mark z.F z.G j
      ((mark.sheet z.F.length).hi t) ((mark.sheet z.F.length).lo (t+5)) s := by
  let H := mark.sheet z.F.length
  obtain ⟨idx,_,lo,hi,ord,early,late,cp,num,_⟩ := h
  change z.F.length ≤ H.lo t at lo
  change H.hi (t+5) ≤ z.F.length+10*z.W.length at hi
  change H.hi t ≤ H.lo (t+5) at ord
  have w0 : H.lo t+10*a.length ≤ H.hi t := Nat.add_le_add_left mark.start _
  have w5 : H.lo (t+5)+10*a.length ≤ H.hi (t+5) := Nat.add_le_add_left mark.start _
  have pos := ((nextRoots T (by omega)).primitive _ mark.root).length_pos
  have gate (b : ℕ) (le : H.hi b ≤ z.F.length+10*z.W.length) :
      ClearGate (nextRoots T (by omega)) (z.g.v (Incoming.solve z.A n)).w
        (H.lo b) (H.lo b+10*a.length) := mark.mark_gate (r:=b) z.eq le
  refine ⟨z.eq,idx,ord,show z.F.length ≤ H.hi t by omega,
    show H.lo (t+5) ≤ z.F.length+10*z.W.length by omega,cp,num,
    ⟨_,_,gate t (by omega),w0,?_⟩,⟨_,_,gate (t+5) hi,le_rfl,?_⟩⟩
  · intro u hu uj
    have stop := early u hu uj
    refine ⟨?_,stop⟩
    by_contra! bad
    obtain ⟨on,bit⟩ := mem_active.mp hu
    have no := Finset.notMem_empty u
    rw [← z.cleared] at no
    exact no (mem_innerTurns.mpr ⟨⟨on,bad,stop.trans_lt (show H.lo t < _ by omega)⟩,bit⟩)
  intro u hu uj
  have start := late u hu uj
  refine ⟨?_,w5.trans start⟩
  by_contra! bad
  obtain ⟨on,bit⟩ := mem_active.mp hu
  have no := Finset.notMem_empty u
  rw [← z.cleared] at no
  exact no (mem_innerTurns.mpr ⟨⟨on,lt_of_lt_of_le (show _ < H.hi (t+5) by omega) start,bad⟩,bit⟩)

theorem Exposed.spread [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : z.Exposed mark j t s) (st : Stream12 T (by omega) z.W) :
    ∃ c π c' π' d e b b', Spread mark z.X z.Z z.U z.M z.V z.O.w
      (z.g.v (Incoming.solve z.A n)).w z.F z.G c π c' π' d e b b' := by
  have hull := h.frame
  have src : z.U <+: z.O.w := by rw [z.word,List.append_assoc];exact List.prefix_append _ _
  have src' : z.V <:+ z.O.w := by rw [z.word];exact List.suffix_append _ _
  obtain ⟨c,π,lhs⟩ := z.h.marginFast z.ix z.tg lb z.left z.pre src z.short st z.hw.1 z.ml hull
  obtain ⟨q,H,C,f,iy,hf,tf,base,bits,word,_⟩ :=
    z.h.mirror_strongFast z.ix z.tg (by omega) hull.copy hull.index
  have rev := hull.mirror f base bits
  have sub : invRev z.V <+: H.w := by rw [base.word];exact prefix_invRev_of_suffix src'
  have absent : ¬ReachesLeft (f.v (Incoming.solve C n)).w (invRev z.V) (invRev z.G) := by
    rw [word]
    rintro ⟨R,h₁,h₂,h₃⟩
    have a₁ := S71d.invRev_suffix_of_prefix h₁
    have a₂ := S71d.invRev_suffix_of_prefix h₂
    rw [FreeGroup.invRev_invRev] at a₁ a₂
    rw [FreeGroup.invRev_length] at h₃
    exact z.mr ⟨_,a₁,a₂,by rwa [FreeGroup.invRev_length]⟩
  obtain ⟨c',π',rhs⟩ := hf.marginFast iy tf lb (fixed_rev227 (by omega) z.right)
    (prefix_invRev_of_suffix z.suf) sub (reverse_stream z.short)
    (stream12_back st) (S41.primitive_invRev z.hw.1) absent rev
  rw [base.word,word] at rhs
  exact ⟨c,π,c',π',lhs.join rhs hull.order z.word z.eq z.hw.1 st z.short z.pre z.suf⟩

end Burnside253.Paths.Hub.FastFault

namespace Burnside253.Paths.Hub.FastFault
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
open FreeGroup (invRev)
variable {m n k i c π c' π' d e b b' : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {lb : 191 ≤ n} {a P Q : Wd m}
    (z : FastFault T lb)
    (shape : SoftShape T (by omega) z.X z.Z z.U z.M z.V)
    (typed : Protect.DetailedShape T (by omega) z.X z.Z z.U z.M z.V)
    (guard : OneSafe T (by omega) z.X z.Z z.U z.M z.V)
    (st : Stream12 T (by omega) z.W)
include shape typed guard st


theorem not_suffix_left [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (reader : ArmReader T (by omega) z.X z.U)
    (mark : CyclicMark T (by omega) z.W a P [] i) : ¬P <:+ z.U := by
  obtain ⟨j,t,s,h⟩ := z.exposed shape mark
  obtain ⟨c,π,c',π',d,e,b,b',spread⟩ := h.spread st
  have zero := spread.only_zeroFast lb z.left z.right z.pre z.suf shape typed guard
  exact (spread.donor_slice_left zero reader).not_last rfl

theorem not_suffix_right [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (reader : ArmReader T (by omega) (invRev z.Z) (invRev z.V))
    (mark : CyclicMark T (by omega) (invRev z.W) a P [] i) : ¬P <:+ invRev z.V := by
  have mirror := mark.rev
  rw [FreeGroup.invRev_invRev] at mirror
  obtain ⟨j,t,s,h⟩ := z.exposed shape mirror
  obtain ⟨c,π,c',π',d,e,b,b',spread⟩ := h.spread st
  have zero := spread.only_zeroFast lb z.left z.right z.pre z.suf shape typed guard
  have fail := (spread.donor_slice_right zero reader).not_last rfl
  rwa [FreeGroup.invRev_invRev] at fail

variable {mark : CyclicMark T (by omega) z.W a P Q i}
    (spread : Spread mark z.X z.Z z.U z.M z.V z.O.w (z.g.v (Incoming.solve z.A n)).w
      z.F z.G c π c' π' d e b b')
    (zero : LevelZero mark z.X z.Z z.U z.M z.V z.O.w (z.g.v (Incoming.solve z.A n)).w
      z.F z.G c π c' π' d e b b')
    {u : Square.Label m}
include spread zero

theorem donor_left_ne [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T]
    (donor : Donor T (by omega) z.X z.U c π d (mark.sheet z.F.length))
    (hit : u ∈ Marks.all (nextRoots T (by omega)).family z.X)
    (early : u.start ≤ π+((mark.sheet z.F.length).lo ((mark.sheet z.F.length).ends d-1)-c))
    (late : z.U.length ≤ u.stop) : u.line.p ≠ a.length := by
  intro per
  have arm := spread.donor_slice_left zero donor.reader
  obtain ⟨v,B,j,shift,edge,_⟩ := arm.resample z.pre hit early late per
  exact z.not_suffix_left shape typed guard st donor.reader shift edge

theorem donor_right_ne [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T]
    (donor : Donor T (by omega) (invRev z.Z) (invRev z.V) c' π' e
      (mark.rev.sheet (invRev z.G).length))
    (hit : u ∈ Marks.all (nextRoots T (by omega)).family (invRev z.Z))
    (early : u.start ≤ π'+((mark.rev.sheet (invRev z.G).length).lo
      ((mark.rev.sheet (invRev z.G).length).ends e-1)-c'))
    (late : (invRev z.V).length ≤ u.stop) : u.line.p ≠ a.length := by
  intro per
  have arm := spread.donor_slice_right zero donor.reader
  obtain ⟨v,B,j,shift,edge,_⟩ := arm.resample (prefix_invRev_of_suffix z.suf) hit early late
    (by rw [FreeGroup.invRev_length];exact per)
  exact z.not_suffix_right shape typed guard st donor.reader shift edge

end Burnside253.Paths.Hub.FastFault
end

-- Burnside253/FastOrigin
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

end Burnside253.Paths.Track

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
open Burnside253.Step (withRoots)
open Track.Protect
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {lb : 191 ≤ n} {L R U V E X Z M C : Wd m}

theorem Prepared.reshape_precise [Burnside253.Paths.Track.FlipGuard T] (prep : Prepared T one L E R U M V C)
    (he : 191 ≤ n)
    (cap : PreciseOrigin T L E R U M V) (la : L <+: X) (rb : R <:+ Z) (initial : DonorShape T one X Z L E R)
    (free : Sec72.Free (nextRoots T one).set 10 E) :
    ∃ U' M' V', U++M++V = U'++M'++V' ∧ Prepared T one L E R U' M' V' C ∧
      PreciseOrigin T L E R U' M' V' ∧
      DonorShape T one X Z U' M' V' ∧ OneSafe T one X Z U' M' V' ∧ DetailedShape T one X Z U' M' V' := by
  rcases cap with ⟨rfl,rfl,rfl⟩ | ⟨P,x,D,y,Q,a,W,l,r,lx,ly,_,_,fd,room,can,rt,mx,
    long,upper,turn,old,cl⟩
  · refine ⟨_,_,_,rfl,prep,.inl ⟨rfl,rfl,rfl⟩,initial,fun h => (h.elim OneWindow.nonfree OneWindow.other_nonfree free).elim,?_⟩
    exact .inl free
  obtain ⟨i,pre⟩ := turn_phase (by omega) rfl rt mx turn
  have large : n*a.length ≤ (x++D++y).length + 72*a.length := by
    rw [Nat.sub_mul] at long;omega
  obtain ⟨U',M',V',eq,s,t,seam,parts,det⟩ :=
    detail_turn (by omega) rt can mx pre large upper turn
  have same : U++M++V = U'++M'++V' := old.symm.trans eq
  have precise : PreciseOrigin T L E R U' M' V' :=
    .inr ⟨P,x,D,y,Q,a,W,l,r,lx,ly,s,t,fd,room,can,rt,mx,long,upper,turn,eq,by rw [←same];exact cl⟩
  refine ⟨U',M',V',same,
    ⟨precise.origin,s.trans ((List.prefix_append _ _).trans l),t.trans ((List.suffix_append _ _).trans r),
      seam,by rw [← same];exact prep.band,by rw [← same];exact prep.cls,
      by rw [← same];exact prep.output,prep.fixed⟩,precise,
    .inr ⟨P,x,D,y,Q,a,l.trans la,r.trans rb,fd,rt,⟨i,pre.isInfix⟩,mx,parts⟩,?_,
    .inr ⟨P,x,D,y,Q,a,i,l.trans la,r.trans rb,⟨fd,room⟩,rt,pre,can,mx,parts,det⟩⟩
  intro display
  have price := parts.cost_one rt display
  obtain ⟨lower,upper⟩ := room
  rw [List.length_append,List.length_append] at price
  rw [List.length_append] at lower upper
  refine parts.protected_ends (l.trans la) (r.trans rb) rt ⟨i,pre.isInfix⟩ mx
    (by omega) (by omega) (display.elim OneWindow.nonfree OneWindow.other_nonfree) ?_
  intro total
  rw [List.length_append,List.length_append] at total
  omega

theorem Prepared.reshape_precise_product [Burnside253.Paths.Track.FlipGuard T] (prep :
    Prepared T one (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U M V C)
    (he : 191 ≤ n)
    (cap : PreciseOrigin T (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U M V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T) :
    ∃ U' M' V', U++M++V = U'++M'++V' ∧ U' <+: X ∧ V' <:+ Z ∧
      Prepared T one (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U' M' V' C ∧
      PreciseOrigin T (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B' U' M' V' ∧
      DonorShape T one X Z U' M' V' ∧ OneSafe T one X Z U' M' V' ∧ DetailedShape T one X Z U' M' V' := by
  let d := T.dec k X Z
  have hx := (TailChart.fixed_strip (by omega) left).1
  have hz := (TailChart.fixed_strip (by omega) right).1
  obtain ⟨tri,ea,eb,red,_⟩ := T.ih10 _ le_rfl _ _ hx hz
  have pre : d.A' <+: X := ⟨d.D₁++d.X,by rw [←List.append_assoc];exact ea.symm⟩
  have suf : d.B' <:+ Z := ⟨_,eb.symm⟩
  have free (A : Wd m) (f : FreeMod n T.Rel 10 k A) :
      Sec72.Free (nextRoots T one).set 10 A :=
    fun b h => f.2 b h.prim (fun j _ hj => h.fresh j hj)
  obtain ⟨U',M',V',eq,h,precise,shape,guard,det⟩ :=
    prep.reshape_precise he cap pre suf (.inl ⟨d.D₁,d.D₂,d.X,tri,
      free _ tri.1,free _ tri.2.1,ea,eb,red⟩) (free _ tri.2.2.1)
  exact ⟨_,_,_,eq,h.left.trans pre,h.right.trans suf,h,precise,shape,guard,det⟩

theorem FastFault.reshape_precise [Burnside253.Paths.Track.FlipGuard T] (h : FastFault T lb) (he : 191 ≤ n)
    (cap : PreciseOrigin T (T.dec k h.X h.Z).A' (T.dec k h.X h.Z).D₃
      (T.dec k h.X h.Z).B' h.U h.M h.V) :
    ∃ b : FastFault T lb, b.W = h.W ∧ b.F = h.F ∧ b.G = h.G ∧
      b.X = h.X ∧ b.Z = h.Z ∧ b.O = h.O ∧ DonorShape T (by omega) b.X b.Z b.U b.M b.V ∧
      OneSafe T (by omega) b.X b.Z b.U b.M b.V ∧ DetailedShape T (by omega) b.X b.Z b.U b.M b.V := by
  obtain ⟨U,M,V,eq,pre,suf,prep,_,shape,guard,det⟩ := h.prep.reshape_precise_product he cap h.left h.right
  exact ⟨{h with U := U, M := M, V := V, pre := pre, suf := suf, word := h.word.trans eq, prep := prep},rfl,rfl,rfl,rfl,rfl,rfl,shape,guard,det⟩

end Burnside253.Paths.Hub




namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

end Burnside253.Paths.Hub
end

-- Burnside253/FastProduct
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! Closing the rank induction and the free Burnside group theorem.
The possible failure of the product axiom supplies a donor. Either
orientation forces exactly the prefix ruled out by the preceding rank. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}


open Burnside253.Step (withRoots)
open Decided (fixedWords rule227)
theorem FastFault.impossible [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] {hn : 191 ≤ n} (z : FastFault T hn)
    (cap : PreciseOrigin T (T.dec k z.X z.Z).A' (T.dec k z.X z.Z).D₃
      (T.dec k z.X z.Z).B' z.U z.M z.V)
    (extra : DonorShape T (by omega) z.X z.Z z.U z.M z.V)
    (guard : OneSafe T (by omega) z.X z.Z z.U z.M z.V)
    (typed : Protect.DetailedShape T (by omega) z.X z.Z z.U z.M z.V) : False := by
  have shape := extra.soft
  obtain ⟨st,a,P,Q,i,mark⟩ := z.soft_mark (z.soft cap)
  obtain ⟨j,t,s,h⟩ := z.exposed shape mark
  have old : z.O.w ∈ T.Can k := by rw [z.word];exact z.prep.band.1
  obtain ⟨c,π,c',π',d,e,b,b',spread⟩ := h.spread st
  have zero := spread.only_zeroFast hn z.left z.right z.pre z.suf shape typed guard
  rcases spread.no_returnFast hn z.left z.right z.pre z.suf zero with ⟨donor,fail⟩|⟨donor,fail⟩
  · exact fail (spread.receive_rightFast hn z.left z.right z.pre old extra zero donor
      (fun hit early late => z.donor_left_ne shape typed guard st spread zero donor hit early late))
  exact fail (spread.receive_leftFast hn z.left z.right z.suf old extra zero donor
    (fun hit early late => z.donor_right_ne shape typed guard st spread zero donor hit early late))


theorem product_fast {T : TowerFull 2 n 10 0 (k : ℕ∞)} (hn : 191 ≤ n) (ho : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k) (mix : Mix T) (six : Splice6 T) (fork : NearPay T) :
    IH10At (by omega) T := by
  letI : ForkActive T := ⟨fork⟩
  letI : Stable T := ⟨mix,hn,ho,hs,hk⟩
  letI : Splice6 T := six
  letI : NarrowBound T := ⟨mix,ho⟩
  letI : FlipGuard T := ⟨six,mix⟩
  have lb : 191 ≤ n := by omega
  have old := (Decided.fixed_spec227 lb ho hs hk).1
  apply (products_iff_ih10 (by omega) ho hs hk).mp
  intro X Z ha hb change
  apply (product_iff_inherited (by omega)
    (T.toTower.mem_can_isReduced le_rfl ((Decided.spec227 lb T (X++Z)).result227 lb).1.1)).mpr
  intro W hw hm F G eq
  by_contra! miss
  let d := T.dec k X Z
  obtain ⟨tri,ea,eb,_,_⟩ := T.ih10 _ le_rfl _ _ (old.ih2 ha) (old.ih2 hb)
  have pre : d.A' <+: X := ⟨d.D₁++d.X,by rw [← List.append_assoc];exact ea.symm⟩
  have suf : d.B' <:+ Z := ⟨_,eb.symm⟩
  obtain ⟨I,J,K,p,cap⟩ := prepare_product229_strong mix hn ho hs hk ha hb
  obtain ⟨U,M,V,_,px,yq,prep,precise,extra,guard,typed⟩ := p.reshape_precise_product hn cap ha hb
  have ml : ¬ ReachesLeft (rule227 lb T (X++Z)) d.A' F :=
    fun ⟨P,h,q,e⟩ => miss.1 ⟨P,h,q.trans (List.prefix_append _ _),e⟩
  have mr : ¬ ReachesRight (rule227 lb T (X++Z)) d.B' G :=
    fun ⟨P,h,q,e⟩ => miss.2 ⟨P,h,q.trans (List.suffix_append _ _),e⟩
  have window := prep.origin.clear201 (one:=by omega) mix (by omega) pre suf tri.2.2.1
  have short : Stream32 T (by omega) W := prep.stream32_233 (.inl mix) (by omega) ha hb pre suf ml mr eq hw window typed.splitCenter
  have ml' : ¬ ReachesLeft (rule227 lb T (X++Z)) U F := fun ⟨P,h,q,e⟩ => ml ⟨P,h,q.trans prep.left,e⟩
  have mr' : ¬ ReachesRight (rule227 lb T (X++Z)) V G := fun ⟨P,h,q,e⟩ => mr ⟨P,h,q.trans prep.right,e⟩
  have comp := prep.output
  generalize word : U++M++V = B at comp
  generalize out : rule227 lb T (X++Z) = D at comp
  obtain @⟨N,p,O,_,A,g,ix,h,tg⟩ := comp
  rw [out] at prep ml' mr'
  rw [show Decided.normalize227 lb T (X++Z) = _ from out] at eq miss
  have none := h.inner_empty_233 ix tg (by omega) ha hb px yq word.symm prep.seam
    (Stream32.to53 short) eq ml' mr' ((Stream32.to53 short).2 eq) (.inl mix) hw.1 (by rwa [word.symm])
  let z : FastFault T hn := ⟨X,Z,ha,hb,change,W,hw,hm,short,F,G,U,M,V,px,yq,N,p,O,A,g,ix,h,tg,
    word.symm,out,prep,eq,miss.1,miss.2,none⟩
  exact z.impossible precise extra guard typed
end Burnside253.Paths.Hub

namespace Burnside253
open BurnsideOdd
def Local191 : Prop := ∀ (j : ℕ) (T : TowerFull 2 191 10 0 ((j+1 : ℕ) : ℕ∞)),
    Selection.UpTo T (j+1) → Paths.Hub.Mix T → Paths.Hub.Splice6 T → Paths.WindowTurn.NearPay T

theorem at191_of_local (h : Local191) : Infinite (BurnsideOdd.Burnside 2 191) :=
  Paths.Hub.via_six (by decide) (by decide) (fun j T hs mix six =>
    Paths.Hub.product_fast (by decide) (by decide) hs (Nat.succ_pos j) mix six (h j T hs mix six))

#print axioms at191_of_local
end Burnside253
end

-- Burnside253/LineProduct
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
variable {n k : ℕ} {T : TowerFull 2 n 10 0 (k : ℕ∞)}

theorem previous_product (hn : 191≤n) (ho : n%2=1)
    (hs : Selection.UpTo T k) (hk : 0<k) (mix : Mix T) (six : Splice6 T) (fork : NearPay T) :
    PreviousProduct T hn := by
  letI : ForkActive T := ⟨fork⟩
  letI : Stable T := ⟨mix,hn,ho,hs,hk⟩
  letI : Splice6 T := six
  letI : NarrowBound T := ⟨mix,ho⟩
  letI : FlipGuard T := ⟨six,mix⟩
  have old := (Decided.fixed_spec227 hn ho hs hk).1
  intro X Z ha hb
  let d := T.dec k X Z
  obtain ⟨_,ea,eb,_,_⟩ := T.ih10 _ le_rfl _ _ (old.ih2 ha) (old.ih2 hb)
  have pre : d.A' <+: X := ⟨d.D₁++d.X,by rw [← List.append_assoc];exact ea.symm⟩
  have suf : d.B' <:+ Z := ⟨_,eb.symm⟩
  obtain ⟨_,_,_,p,cap⟩ := prepare_product229_strong mix hn ho hs hk ha hb
  obtain ⟨U,M,V,_,_,_,prep,_,_,_,typed⟩ := p.reshape_precise_product hn cap ha hb
  exact ⟨d.A',d.D₃,d.B',U,M,V,pre,suf,prep,typed.splitCenter⟩

#print axioms previous_product
end Burnside253.Paths.Hub
end

-- Burnside253/QuietProduct
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
variable {n k : ℕ} {T : TowerFull 2 n 10 0 (k : ℕ∞)}

theorem quiet_product (hn : 191≤n) (ho : n%2=1)
    (hs : Selection.UpTo T k) (hk : 0<k) (mix : Mix T) (six : Splice6 T) (fork : NearPay T) :
    QuietPrevious T hn := by
  letI : ForkActive T := ⟨fork⟩
  letI : Stable T := ⟨mix,hn,ho,hs,hk⟩
  letI : Splice6 T := six
  letI : NarrowBound T := ⟨mix,ho⟩
  letI : FlipGuard T := ⟨six,mix⟩
  have old := (Decided.fixed_spec227 hn ho hs hk).1
  intro X Z ha hb
  let d := T.dec k X Z
  obtain ⟨_,ea,eb,_,_⟩ := T.ih10 _ le_rfl _ _ (old.ih2 ha) (old.ih2 hb)
  have pre : d.A' <+: X := ⟨d.D₁++d.X,by rw [← List.append_assoc];exact ea.symm⟩
  have suf : d.B' <:+ Z := ⟨_,eb.symm⟩
  obtain ⟨_,_,_,p,cap⟩ := prepare_product229_strong mix hn ho hs hk ha hb
  obtain ⟨U,M,V,_,_,_,prep,_,_,_,typed⟩ := p.reshape_precise_product hn cap ha hb
  exact ⟨d.A',d.D₃,d.B',U,M,V,pre,suf,prep,typed.quietCenter⟩

#print axioms quiet_product

theorem quiet_clear (hn : 191≤n) (ho : n%2=1)
    (hs : Selection.UpTo T k) (hk : 0<k) (mix : Mix T) (six : Splice6 T) (fork : NearPay T) :
    QuietClear T hn := by
  letI : ForkActive T := ⟨fork⟩
  letI : Stable T := ⟨mix,hn,ho,hs,hk⟩
  letI : Splice6 T := six
  letI : NarrowBound T := ⟨mix,ho⟩
  letI : FlipGuard T := ⟨six,mix⟩
  have old := (Decided.fixed_spec227 hn ho hs hk).1
  intro X Z ha hb
  let d := T.dec k X Z
  obtain ⟨tri,ea,eb,_,_⟩ := T.ih10 _ le_rfl _ _ (old.ih2 ha) (old.ih2 hb)
  have pre : d.A' <+: X := ⟨d.D₁++d.X,by rw [← List.append_assoc];exact ea.symm⟩
  have suf : d.B' <:+ Z := ⟨_,eb.symm⟩
  obtain ⟨_,_,_,p,cap⟩ := prepare_product229_strong mix hn ho hs hk ha hb
  obtain ⟨U,M,V,_,_,_,prep,_,_,_,typed⟩ := p.reshape_precise_product hn cap ha hb
  exact ⟨d.A',d.D₃,d.B',U,M,V,pre,suf,prep,typed.quietCenter,
    prep.origin.clear201 (one:=by omega) mix (by omega) pre suf tri.2.2.1⟩

#print axioms quiet_clear
end Burnside253.Paths.Hub
end

-- Burnside253/ResidueProduct
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253
open BurnsideOdd Paths.Hub

/-- Conditional reduction only. No proof of ReducedStep 191 is assumed or exported. -/
theorem at191_of_step (remaining : ReducedStep 191) :
    Infinite (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin 2) | ∃ x, g = x ^ 191}) :=
  via_residue (by decide) (by decide) rfl remaining
    (fun j _ hs => product_fast (by decide) (by decide) hs (Nat.succ_pos j))

#print axioms at191_of_step
end Burnside253
end
