module
public import Cyclic
public import Stage07
public import Stage09
public import Stage14
public import Stage17
public import Stage18
public import Stage19
public import Stage20
public import Stage21
public import Stage22

@[expose] public section

-- Burnside253/HubEquality
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

namespace Computed

theorem reflection [st : Stable T] (c : Computed T X Z) (d : Computed T Y W) (eq : Y = invRev X) :
    W = invRev Z := by
  obtain ⟨g,ix,h,tg⟩ := c
  obtain ⟨_,_,_,f,base,iy,hf,tf⟩ := g.reversed_chart ix (by have := st.lb;omega)
  exact (d.functional (.make f iy hf tf) (eq.trans base.word.symm)).trans
    (h.reflect_output hf base tg tf).word

#print axioms reflection
end Computed
end Burnside253.Paths.Hub
end

-- Burnside253/HubDecided
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Normalize any class using a core word. The core word, its full
list, and its cube are arbitrary. The output does not depend on them. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

/-- A class is represented by a word in strip 41 and the local
priority rule is applied exactly once to that word. -/
def Decided (T : TowerFull m n 10 0 (k : ℕ∞)) (X Z : Wd m) : Prop :=
  ∃ U, Core T (withRoots T) U ∧ nextClass T U = nextClass T X ∧ Computed T U Z

end Burnside253.Paths.Hub
end

-- Burnside253/Lower227Class
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! # Comparison by class through the core at exponent 227

The projection of each vertex of a path of offset 83 lies in offset 41.
A move is a long turn in at least one orientation. Thus two successive
projections have long paths from one source, and the meeting lemma applies. -/

namespace Burnside253.Paths.Hub.Computed
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

/-- The endpoints of a single panel receive the same ordinary priority
value. The arbitrary-tie solution of the panel gives the intermediate
computation, and both endpoints see all bits needed to reach it. -/
theorem on_panel [Burnside253.Paths.Hub.Stable T] (lb : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (p : Paths.Bridge.Together T (withRoots T) X Y)
    (c : Computed T X Z) (d : Computed T Y W) : Z = W := by
  obtain ⟨P,u,v,rfl,rfl⟩ := p
  obtain ⟨C,a⟩ := exists_of_band (q:=44) (by omega)
    (P.sheet.fit _ 44 (by decide) (Sweep.output_width P.sheet.good))
  exact (via_lift lb ho hs hk P.h P.sheet.valid c rfl a rfl).trans
    (via_lift lb ho hs hk P.h P.sheet.valid d rfl a rfl).symm

theorem linked_same [Burnside253.Paths.Hub.Stable T] (lb : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    {U V : Paths.Bridge.CoreWord T (withRoots T)}
    (path : Paths.Bridge.Linked T (withRoots T) U V)
    (c : Computed T U.val Z) (d : Computed T V.val W) : Z = W := by
  induction path generalizing Z W with
  | rel _ _ e => exact on_panel lb ho hs hk e c d
  | refl => exact c.functional d rfl
  | symm _ _ _ ih => exact (ih d c).symm
  | trans _ y _ _ _ ih ih' =>
    obtain ⟨_,b⟩ := exists_of_band (q:=41) (by omega) y.property
    exact (ih c b).trans (ih' b d)

theorem on_core227 [Burnside253.Paths.Hub.Stable T] (c : Computed T X Z) (d : Computed T Y W)
    (hn : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (hx : Core T (withRoots T) X) (hy : Core T (withRoots T) Y)
    (e : nextClass T X = nextClass T Y) : Z = W :=
  linked_same hn ho hs hk
    ((Paths.Bridge.project (T:=T) (D:=withRoots T) (by omega) rfl).linked hs hx hy e) c d

theorem small227 (c : Computed T X Z) (hn : 191 ≤ n) (_hx : Strip T (withRoots T) 83 X)
    (fit : Fits (roots (withRoots T) n) (n-44) X) : Z = X := by
  obtain @⟨N,p,O,one,A,g,ix,h,tg⟩ := c
  have h' : Records227 g.corner A := ⟨h.length,h.period,h.reading,h.tags,h.boost⟩
  have sh := h'.sheet205 (by omega) (by rw [← g.start]; exact (g.valid zero).can) ix.coverage
  have model : Models (roots (withRoots T) n) n (g.corner.v zero).w
      (g.corner.v (Incoming.solve A n)).w := by
    refine ⟨A,sh.valid,?_,fun _ ha _ sub fr lg => sh.covered _ ha sub fr lg,?_⟩
    · intro j hj
      obtain ⟨L,U,R,a,b,_,p,u,ra,_,fr,_⟩ := sh.locate zero hj
      exact ⟨a,by rw [← rt_eq T (withRoots T)];exact (at_root sh.selected (by omega)).mpr ra,
        U,⟨L,R,b.symm⟩,fr,p,u⟩
    · intro eq; exact sh.same _ _ (fun j _ => eq j)
  rw [g.corner.start] at model
  exact model.small (by omega) fit

end Burnside253.Paths.Hub.Computed
end

-- Burnside253/Lower227
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # Priority normalization at 227

Every class admits a unique result. The ordinary computation is defined
exactly on strip n−144, which at n=227 is strip 81. Normalization on
a general word uses any core representative. -/

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

namespace Decided

theorem exists_word227 (hn : 191 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) (X : Wd m) :
    ∃ Z, Decided T X Z := by
  obtain ⟨U,hu,e⟩ := (Paths.Bridge.project (T:=T) (D:=withRoots T) (by omega) rfl).representative X
  obtain ⟨Z,h⟩ := Computed.exists_of_band (q:=41) (by omega) hu
  exact ⟨Z,U,hu,e,h⟩

theorem equal227 [Burnside253.Paths.Hub.Stable T] (c : Decided T X Z) (d : Decided T Y W)
    (hn : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (e : nextClass T X = nextClass T Y) : Z = W := by
  obtain ⟨U,hu,u,a⟩ := c
  obtain ⟨V,hv,v,b⟩ := d
  exact a.on_core227 b hn ho hs hk hu hv (u.trans (e.trans v.symm))

theorem inverse227 [Burnside253.Paths.Hub.Stable T] (c : Decided T X Z) (hn : 191 ≤ n) : Decided T (invRev X) (invRev Z) := by
  obtain ⟨U,hu,u,a⟩ := c
  have h := strip_inv T (withRoots T) (by omega) rfl (q:=41) hu
  obtain ⟨W,b⟩ := Computed.exists_of_band (q:=41) (by omega) h
  refine ⟨invRev U,h,?_,by rw [← a.reflection b rfl];exact b⟩
  unfold nextClass at *
  rw [Tower.cls_invRev,Tower.cls_invRev,u]

theorem result227 (c : Decided T X Z) (hn : 191 ≤ n) :
    Strip T (withRoots T) 44 Z ∧ nextClass T Z = nextClass T X := by
  obtain ⟨U,hu,u,a⟩ := c
  obtain ⟨g,ix,h,tg⟩ := a
  exact ⟨h.solve_strip ix (by omega),((g.reach _).value g.rules.selected).trans u⟩

theorem of_core227 [Burnside253.Paths.Hub.Stable T] (hn : 191 ≤ n) (hx : Core T (withRoots T) X) (c : Decided T X Z)
    (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k) : Computed T X Z := by
  obtain ⟨U,hu,u,a⟩ := c
  obtain ⟨_,b⟩ := Computed.exists_of_band (q:=41) (by omega) hx
  rw [a.on_core227 b hn ho hs hk hu hx u]
  exact b

/-- This definition uses choice only to extract the unique output.
An implementation would additionally need an effective old tower. -/
noncomputable def normalize227 (hn : 191 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞))
    (X : Wd m) : Wd m := (exists_word227 hn T X).choose

theorem spec227 (hn : 191 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) (X : Wd m) :
    Decided T X (normalize227 hn T X) := (exists_word227 hn T X).choose_spec


theorem graph227 [Burnside253.Paths.Hub.Stable T] (hn : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k) :
    Decided T X Z ↔ normalize227 hn T X = Z :=
  ⟨fun c => (spec227 hn T X).equal227 c hn ho hs hk rfl,fun e => e ▸ spec227 hn T X⟩

theorem core_graph227 [Burnside253.Paths.Hub.Stable T] (hn : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (hx : Core T (withRoots T) X) : Computed T X Z ↔ normalize227 hn T X = Z :=
  ⟨fun c => (graph227 hn ho hs hk).mp ⟨X,hx,rfl,c⟩,
    fun e => of_core227 hn hx ((graph227 hn ho hs hk).mpr e) ho hs hk⟩

theorem short227 [Burnside253.Paths.Hub.Stable T] (hn : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (hx : Short T (withRoots T) X) : normalize227 hn T X = X :=
  (of_core227 hn hx.core (spec227 hn T X) ho hs hk).small227 hn
    (widen (p:=41) hx.core (by decide)) hx.2

theorem invert227 [Burnside253.Paths.Hub.Stable T] (hn : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
    (X : Wd m) : normalize227 hn T (invRev X) = invRev (normalize227 hn T X) :=
  (graph227 hn ho hs hk).mp ((spec227 hn T X).inverse227 hn)

theorem basic227 [Burnside253.Paths.Hub.Stable T] (hn : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k) :
    Basic T {carrier T (Set.range (normalize227 hn T)) with can := normalize227 hn T} := by
  refine ⟨Paths.Bridge.forms_for (by decide : 44 ≤ 104) (by omega) rfl (normalize227 hn T) (fun X => widen ((spec227 hn T X).result227 hn).1 (by decide))
    (fun X => ((spec227 hn T X).result227 hn).2)
    (fun X Y => (spec227 hn T X).equal227 (spec227 hn T Y) hn ho hs hk)
    (invert227 hn ho hs hk) (fun _ => short227 hn ho hs hk) hs,?_⟩
  exact fun X h => ⟨X,short227 hn ho hs hk h⟩

theorem range_iff227 [Burnside253.Paths.Hub.Stable T] (hn : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k) :
    Z ∈ Set.range (normalize227 hn T) ↔ ∃ U, Core T (withRoots T) U ∧ Computed T U Z := by
  constructor
  · rintro ⟨X,rfl⟩
    obtain ⟨U,u,_,c⟩ := spec227 hn T X
    exact ⟨U,u,c⟩
  · rintro ⟨U,u,c⟩
    exact ⟨U,(core_graph227 hn ho hs hk u).mp c⟩

end Decided

theorem Computed.decided225 [Burnside253.Paths.Hub.Stable T] (c : Computed T X Z) (hn : 191 ≤ n) (ho : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k) : Decided T X Z := by
  obtain @⟨N,p,O,one,A,g,ix,h,tg⟩ := c
  let x := Sweep.keepTarget A n zero
  have hx : Core T (withRoots T) (g.v x).w := h.keep_core ix (by omega) zero
  have cls := (g.reach x).value g.rules.selected
  refine ⟨_,hx,cls,?_⟩
  have aux (U W : Wd m) (d : Computed T U W) (eq : (g.v x).w = U) :
      Computed T (g.v x).w (g.v (Incoming.solve A n)).w := by
    obtain ⟨f,iy,hf,tf⟩ := d
    rw [h.independent208 Stable.mix hf hn ix iy eq listCode_injective ho hs hk tg tf,eq]
    exact .make f iy hf tf
  obtain ⟨W,d⟩ := Computed.exists_of_band (q:=41) (by omega) hx
  exact aux _ W d rfl

namespace Decided
variable (hn : 191 ≤ n)
    (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)

noncomputable abbrev rule227 (hn : 191 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) :=
  normalize227 hn T

noncomputable abbrev language227 (hn : 191 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) :=
  Set.range (rule227 hn T)

include hn ho hs hk

theorem band227 [Burnside253.Paths.Hub.Stable T] :
    Computed T X Z ↔ Track.Flexible T (by omega) X ∧ rule227 hn T X = Z := by
  constructor
  · intro c
    exact ⟨c.input (by omega),(graph227 (by omega) ho hs hk).mp (c.decided225 (by omega) ho hs hk)⟩
  · rintro ⟨s,rfl⟩
    obtain ⟨W,c⟩ := (Computed.domain (by omega)).mpr s
    have e := (graph227 (by omega) ho hs hk).mp (c.decided225 (by omega) ho hs hk)
    suffices rule227 hn T X = W by rw [this];exact c
    exact e

theorem compare227 [Burnside253.Paths.Hub.Stable T] (c : Computed T X Z) (d : Computed T Y W) :
    nextClass T X = nextClass T Y ↔ Z = W := by
  have a := c.decided225 (by omega) ho hs hk
  have b := d.decided225 (by omega) ho hs hk
  refine ⟨a.equal227 b (by omega) ho hs hk,?_⟩
  rintro rfl
  exact ((a.result227 (by omega)).2.symm.trans (b.result227 (by omega)).2)

theorem fixed227 [Burnside253.Paths.Hub.Stable T] : X ∈ language227 hn T ↔ Computed T X X := by
  rw [band227 hn ho hs hk]
  constructor
  · rintro ⟨Y,rfl⟩
    have a := spec227 (by omega : 191 ≤ n) T Y
    obtain ⟨s,e⟩ := a.result227 (by omega)
    exact ⟨Track.Flexible.of_strip (by omega) (widen s (by omega)),(spec227 (by omega) T _).equal227 a (by omega) ho hs hk e⟩
  · exact fun h => ⟨X,h.2⟩

end Decided
end Burnside253.Paths.Hub
end

-- Burnside253/Lower227Direct
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # Direct two-stage normalization on strip 83

The first run on a corner cube may use any ties and in particular the
constant false function. Its output is in strip 44, so the second run
uses ordinary geometric priorities. Neither run needs a core input. -/

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W : Wd m}

namespace Decided
variable (hn : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)

include hn ho hs hk

theorem class227 [Burnside253.Paths.Hub.Stable T] (e : nextClass T X = nextClass T Y) :
    rule227 hn T X = rule227 hn T Y :=
  (spec227 hn T X).equal227 (spec227 hn T Y) hn ho hs hk e

end Decided
end Burnside253.Paths.Hub
end

-- Burnside253/Lower227Powers
section
-- SPDX-License-Identifier: GPL-3.0-only






/-! Power samples for the improved cyclic descent. The sample
size n−72 is exactly the half-width of the full ordinary domain. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {a : Wd m}

/-- The same two ends work for every length. No canonical forms or
product decompositions at k+1 are assumed. -/
theorem Demand.strip_family73 (hn : 144 ≤ n) (h : Demand T (n-72) a) :
    ∃ L U, ∀ q, 10 ≤ q → T.can k (List.replicate (q+20) a).flatten =
      L ++ (List.replicate q a).flatten ++ U ∧
      Strip T (Step.withRoots T) (n-144) (L ++ (List.replicate q a).flatten ++ U) := by
  let D := Step.withRoots T
  let V := setData T D
  have h3 := selected_ih3 T D (by omega) rfl
  have h5 : RootOverlap V.toTower k :=
    RootOverlap.ofSelection (T:=T) V.toTower (by omega) (setData_rel_succ T D)
  obtain ⟨L,U,f⟩ := Pair.Sample.old_family (T:=V.toTower) (i:=k) (w:=n-72)
    (K:=(n-44)/2) (a:=a) (by omega) V.ih7 V.ih11 V.ih12 le_rfl h3 h5
    (V.ih9 k le_rfl) (by omega) (by omega) h
  refine ⟨L,U,?_⟩
  intro q hq
  obtain ⟨eq,bd⟩ := f q hq
  rw [setData_can_of_le T D le_rfl] at eq
  refine ⟨eq,by rw [← eq];exact T.toTower.can_mem k le_rfl _,?_⟩
  intro a ha u hu fu
  rw [← rt_eq T D] at ha
  have b := bd a u ha fu hu
  have l := Nat.mul_le_mul_right a.length (show 2*(n-72) ≤ n+(n-144) by omega)
  rw [Nat.mul_assoc] at l
  omega

open Track
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
namespace Decided
variable (hn : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k)
include hn ho hs hk

theorem all_powers227 [Burnside253.Paths.Hub.Stable T] (h : Demand T (n-72) a) {M : ℕ} (hm : 43 ≤ M) :
    let X := rule227 hn T (List.replicate M a).flatten
    Realizes T a X ∨ Realizes T a (invRev X) := by
  let D := Step.withRoots T
  have eqR : (nextRoots T (by omega)).set = Rt (setData T D).toTower (k+1) :=
    (nextRoots_eq T D (by omega) rfl).trans (rt_eq T D).symm
  obtain ⟨L,U,fixEnds⟩ := h.strip_family73 (by omega)
  obtain ⟨eq,s⟩ := fixEnds (M-20) (by omega)
  rw [Nat.sub_add_cancel (by omega : 20 ≤ M)] at eq
  suffices aux : ∀ {P Z}, Computed T P Z → P = L++(List.replicate (M-20) a).flatten++U →
      Realizes T a Z ∨ Realizes T a (invRev Z) by
    have q : nextClass T (List.replicate M a).flatten =
        nextClass T (L++(List.replicate (M-20) a).flatten++U) := by
      rw [← eq]
      exact QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _))
    dsimp only
    rw [class227 hn ho hs hk q]
    exact aux ((band227 hn ho hs hk).mpr ⟨Track.Flexible.of_strip (by omega) s,rfl⟩) rfl
  intro P Z c e
  obtain ⟨N,p,O,rfl,v,ix,core⟩ := initial_core (by omega) (c.input (by omega))
  let g := Cube.make (Track.rules (D:=withRoots T) rfl) v
  obtain ⟨A,rec,ties⟩ := g.frames ix (g.priority listCode)
  have eqZ := c.functional (.make g ix rec ties) rfl
  rw [eqZ]
  obtain ⟨i,r,t⟩ := ix.long_frame (u:=19) (K:=(n-44)/2) core e eqR
    (by omega) (by omega) h.prim h.mark
  have gap := t.gap
  have rep := t.solved_at (b:=i+r) e rec.force_valid rec.length (by omega) (by omega)
    (by
      intro j lo hi
      apply (t.five_iff rec e (by omega : i < j) (by omega)).mpr
      have last := t.last
      have first := t.first
      exact ⟨t.compares g e (by omega) (by omega),
        (ties j (rec.isOn.mpr (by unfold On;omega))).trans
        ((t.tie (j:=j) g e (by omega) (by omega) listCode).trans
          (ties (j+r) (rec.isOn.mpr (by unfold On;omega))).symm)⟩)
  obtain ⟨Y,cy,occ⟩ := rep.recover g
  exact occ.imp (fun h => ⟨Y,cy,h⟩) (fun h => ⟨Y,cy,h⟩)

theorem powers227 [Burnside253.Paths.Hub.Stable T] : Powers T (language227 hn T) (n-72) := by
  intro a h
  rcases all_powers227 hn ho hs hk h (M:=43) le_rfl with y|y
  · exact ⟨_,⟨_,rfl⟩,y⟩
  · exact ⟨_,⟨_,invert227 hn ho hs hk _⟩,y⟩

end Decided
end Burnside253.Paths.Hub
end

-- Burnside253/Lower227Step
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The ordinary sample parameter n−72
suffices for the original rank-step interface with parameter n+83.
Only product, prefix and splicing tests remain for the fixed rule. -/

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open LocalGeometry Action
variable {m n i w d : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}

theorem Basic.step_samples227 (ho : n%2 = 1) (lower : 191 ≤ n) (c : Basic T D) (through : Step.Through12 T D)
    (test : Pair.Samples (setData T D).toTower i (n-72) ((n-44)/2)) : Inside.Input T D ((n+83)/2) := by
  have hn : 188 ≤ n := by omega
  let V := Step.partialTower (le_trans (by decide) hn) T D through
  have h5 : RootOverlap V.toTower i :=
    RootOverlap.ofSelection V.toTower (by omega) (Step.new_rel T D through)
  let K := (n-44)/2
  have fix : ∀ X, X ∈ V.Can i → Bounded V.toTower (i+1) K X → X ∈ V.Can (i+1) := by
    intro X hx hb
    rw [show V.Can (i+1) = D.Can from setData_Can_succ T D]
    rw [show V.Can i = T.Can i from setData_Can_of_le T D le_rfl] at hx
    have fit : Fits (roots D n) (n-44) X := by
      intro a ha u hu fu
      rw [← rt_eq T D] at ha
      have b := hb a u ha fu hu
      have t := Nat.mul_le_mul_right a.length (show 2*K ≤ n-44 by unfold K;omega)
      rw [Nat.mul_assoc] at t
      omega
    exact c.small _ ⟨hx,fit⟩
  have ready : Pair.Samples V.toTower i (n-72) K := by
    intro a s
    exact test a ⟨s.prim,s.live,s.old,s.size,s.mark⟩
  have occ := Pair.Samples.occurs_at hn V.h7 V.h11 V.h12 le_rfl h5
    ((setData T D).ih9 i le_rfl) (by unfold K;omega) fix ready
  have desc := Repeat.descent73 T D through.selected (by omega)
  have p : Step.Parameters n ((n+83)/2) ((n-83)/2) := by constructor <;> omega
  refine ⟨through,(Inside.iff_period p T D through).mpr ?_⟩
  apply Inside.ih13_of_rows V.toTower (by omega) V.h7 V.h11 V.h12 le_rfl h5
    ((setData T D).ih9 i le_rfl) (by omega : 52 ≤ n-72) desc
  intro a L Z ha hne f
  obtain ⟨Y,r,A,B,hY,h⟩ := Inside.stabilize V.toTower V.h7 V.h11 V.h12 le_rfl hne
    (occ a L Z ha hne f)
  obtain ⟨t,P,Q,out⟩ := Inside.context_shape V.toTower V.h7 V.h11 V.h12 le_rfl h hY L Z
  refine ⟨P,P++Y,fun M => (List.replicate (M-t) Y).flatten ++ Q,
    max 10 t, Nat.le_max_left _ _, ?_⟩
  intro M hM
  constructor
  · exact (out _ (by omega)).trans (List.append_assoc _ _ _)
  · have e := out (M+1) (by omega)
    conv at e => rhs; rw [show M+1-t=(M-t)+1 by omega,List.replicate_succ,List.flatten_cons]
    exact e.trans (by simp only [List.append_assoc])

namespace Decided

noncomputable abbrev data227 (hn : 191 ≤ n) (T : TowerFull m n 10 0 (i : ℕ∞)) :=
  {carrier T (language227 hn T) with can := rule227 hn T}

theorem full_iff227 [Burnside253.Paths.Hub.Stable T] (hn : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T i) (hk : 0 < i) :
    Local T (data227 hn T) ↔
      ∃ dec, Inside.Input T {data227 hn T with dec := dec} ((n+83)/2) := by
  constructor
  · intro loc
    have c := basic227 hn ho hs hk
    obtain ⟨dec,h⟩ := c.local_through loc
    exact ⟨dec,(c.with_dec dec).step_samples227 ho (by omega) h (powers227 hn ho hs hk).samples⟩
  · rintro ⟨dec,h⟩
    exact Local.of_through_dec h.toThrough12

end Decided
end Burnside253.Paths.Hub
end

-- Burnside253/JoinBase49
section
-- SPDX-License-Identifier: GPL-3.0-only






/-! # Splicing and the two cut tests at exponent 227

The splice takes place in strip 44. When seven-period splicing
is available at the previous rank, a solved word lies in strip 38.
Old normalization of a prefix then needs only strip 58. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X a : Wd m} {A : Chain}

theorem fixed_rev227 [Burnside253.Paths.Hub.Stable T] (hn : 191 ≤ n) (hx : X ∈ Decided.fixedWords T) :
    invRev X ∈ Decided.fixedWords T := by
  have c : Computed T X X := hx
  have strip := (c.input (by omega)).inv
  obtain ⟨Y,b⟩ := (Computed.domain (by omega)).mpr strip
  have eq := c.reflection b rfl
  rw [eq] at b
  exact b

theorem ChartOf.rev_exists227 (c : ChartOf T X A) (hn : 191 ≤ n) :
    ∃ B, ChartOf T (invRev X) B := by
  obtain ⟨g,ix,h,tg⟩ := c
  have strip := (Computed.make g ix h tg).input (by omega)
  exact ChartOf.of_flexible (by omega) (strip.inv)


namespace Decided

theorem fixed_eq227 [Burnside253.Paths.Hub.Stable T] (hn : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k) :
    fixedWords T = language227 hn T :=
  Set.ext (fun _ => (fixed227 hn ho hs hk).symm)

theorem fixed_spec227 [Burnside253.Paths.Hub.Stable T] (hn : 191 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T k) (hk : 0 < k) :
    Basic T {carrier T (fixedWords T) with can := rule227 hn T} ∧
    (∀ X ∈ fixedWords T, Strip T (withRoots T) 44 X) ∧
    Powers T (fixedWords T) (n-72) := by
  refine ⟨?_,fun _ x => TailChart.fixed_strip (by omega) x,?_⟩
  · rw [fixed_eq227 hn ho hs hk]
    exact basic227 hn ho hs hk
  · rw [fixed_eq227 hn ho hs hk]
    exact powers227 hn ho hs hk

end Decided
end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z W U V : Wd m}

open Descending (Chain live)
open Incoming (EqualHead)
open Decided (fixedWords)
variable {A B C : Chain} {a L P Q R : Wd m} {u : ℕ}

theorem ChartOf.join_exists227
    (ha : NewFree T a) (h : 191 ≤ n)
    (hx : joinAt a 10 L R ∈ fixedWords T) (hy : joinAt a 10 P Q ∈ fixedWords T)
    (hu : 10 ≤ u) : ∃ C, ChartOf T (joinAt a u L Q) C := by
  have x := TailChart.fixed_strip (by omega) hx
  have y := TailChart.fixed_strip (by omega) hy
  have test (L R : Wd m) := splice_fit_iff (T:=T) (D:=withRoots T) (L:=L) (R:=R)
    (by omega : 1 ≤ n) rfl ha.1 ha.2.2 x.1 (List.infix_append _ _ _)
    (M:=3) (N:=10) le_rfl (by decide) (q:=n+44)
  apply ChartOf.of_band (by omega)
  exact widen (p:=44) (splice_fit_ends (T:=T) (D:=withRoots T) (by omega)
    rfl ha.1 ha.2.1 ha.2.2 x.1 y.1 ((test L R).mp x.2).1 ((test P Q).mp y.2).2 u hu) (by omega)

end Burnside253.Paths.Hub
end

-- Burnside253/ExtraSixTrim
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The final request at a trimmed table is enough to contradict a
periodic sequence of continuing requests. -/
namespace Burnside253.Incoming
open Adaptive Descending
open Paths.Track.Records (Trimmed)
variable {A B : Chain} {n : ℤ} {i j t r u a k m : ℕ} {s : Bool}

private theorem trim_visit (trim : Trimmed A B u) (lo : 0 < i) (stop : i+m ≤ u+1)
    (diff : request n (walk A i true) k s ≠ request n (walk B i true) k s) :
    let T := fun j => atSite A (i+j) true
    ∀ j, j < m → ∃ z, (T j).calc.Continues n (phase (T j) (idx T k j)) z := by
  let T := fun j => atSite A (i+j) true
  have visit (j : ℕ) (hj : j < m) : ∃ z,
      request n (walk A (i+j) true) (idx T k j) z ≠
      request n (walk B (i+j) true) (idx T k j) z := by
    induction j with
    | zero => exact ⟨s,diff⟩
    | succ j ih =>
      obtain ⟨v,ne⟩ := ih (by omega)
      have lt : i+j < u := by omega
      have liveA := trim.pref.liveA (by omega : 0 < i+j) lt.le
      rw [walk_eq liveA,walk_eq (trim.pref.liveB (by omega) lt.le),←trim.pref.cell lt] at ne
      rw [request,request] at ne
      split at ne
      · exact (ne rfl).elim
      · rw [idx,← Nat.add_assoc]
        exact ⟨_,ne⟩
  intro _ j hj
  obtain ⟨v,ne⟩ := visit j hj
  refine ⟨v,?_⟩
  change (atSite A (i+j) true).calc.Continues n (phase (atSite A (i+j) true) (idx T k j)) v
  have le : i+j ≤ u := by omega
  rcases le.eq_or_lt with eq|lt
  · rw [eq] at ne ⊢
    exact trim.continues_at ne
  rw [walk_eq (trim.pref.liveA (by omega) lt.le),walk_eq (trim.pref.liveB (by omega) lt.le),←trim.pref.cell lt] at ne
  intro same
  change (atSite A (i+j) true).calc.pass _ _ _ false =
    (atSite A (i+j) true).calc.pass _ _ _ true at same
  rw [request,request,ite_eq_left same,ite_eq_left same] at ne
  exact ne rfl

theorem Repeated.interior_trim (rep : Repeated A i a r) (v : Valid A n)
    (last : i+2*r < a) (space : i+2*r = u)
    (test : PrefixMatch A B (u+1) ∨ Trimmed A B u) :
    EqualHead A B n i i := by
  rcases test with pref|trim
  · refine pref.interior v (r:=r) (t:=i) ⟨rep.start,rep.pos,?_,?_⟩ (by omega)
    · intro j lo hi
      exact rep.per j lo (by omega)
    · intro j lo hi
      exact rep.eq j lo (by omega)
  have pos := rep.pos
  have start := rep.start
  apply trim.pref.head start (by omega)
  intro s
  by_contra diff
  let T := fun j => atSite A (i+1+j) true
  have linked : Linked T r := by
    intro j _
    change (entry A (next ((i+1)+j) true)).p =
      (entry A ((i+1)+(j+1))).p ∧
      (entry A (next ((i+1)+(j+1)) false)).p = (entry A ((i+1)+j)).p
    simp [next,← Nat.add_assoc]
  apply no_two (T:=T) (n:=n) pos _ linked _
    (trim_visit trim (by omega) (by omega) diff)
  · intro j hj
    unfold T
    rw [← Nat.add_assoc]
    exact rep.cell (by omega) (by omega)
  · intro j hj
    exact pay_good v.toGood (trim.pref.liveA (by omega : 0 < i+1+j) (by omega)) true

theorem Repeated.before_trim (rep : Repeated A t a r) (v : Valid A n)
    (last : t+3*r < a) (space : t+3*r = u)
    (test : PrefixMatch A B (u+1) ∨ Trimmed A B u) (lo : 0 < i) (hi : i ≤ t) :
    EqualHead A B n i i := by
  rcases test with pref|trim
  · refine pref.before v (r:=r) (t:=t) ⟨rep.start,rep.pos,?_,?_⟩ (by omega) lo hi
    · intro j lo hi
      exact rep.per j lo (by omega)
    · intro j lo hi
      exact rep.eq j lo (by omega)
  have pos := rep.pos
  have start := rep.start
  apply trim.pref.head lo (by omega)
  intro s
  apply trim.pref.back hi (by omega) _ 0 s
  intro k z
  by_contra diff
  let T := fun j => atSite A (t+1+j) true
  have linked : Linked T r := by
    intro j _
    change (entry A (next ((t+1)+j) true)).p =
      (entry A ((t+1)+(j+1))).p ∧
      (entry A (next ((t+1)+(j+1)) false)).p = (entry A ((t+1)+j)).p
    simp [next,← Nat.add_assoc]
  apply no_three (T:=T) (J:=idx T k) (n:=n) pos _ linked (fun _ _ => rfl) _
    (trim_visit trim (by omega) (by omega) diff)
  · intro j hj
    unfold T
    rw [← Nat.add_assoc]
    exact rep.cell (by omega) (by omega)
  · intro j hj
    exact pay_good v.toGood (trim.pref.liveA (by omega : 0 < t+1+j) (by omega)) true

end Burnside253.Incoming
end

-- Burnside253/ExtraOneCost
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A one-mark period causes a clock tick. The following request then
stops in both words, even when the right neighbours have different periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Incoming (PrefixMatch Repeated EqualHead)
open Cube (patch)
variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D : RankData m} {X Y : Config m}
    {p q : ℕ → ℕ} {A B : Chain} {g : Cube T D hn N p X} {f : Cube T D hn M q Y}

theorem Records.fineRow (h : Records g A) (hi : live A i)
    (eq : (entry A i).p = (entry A (i-1)).p) : Incoming.FineRow A i := by
  intro z
  have ed := (h.edit hi false z false).edit g.rules.selected
  have pos := (h.force_valid.toGood.table _ hi true).pos
  have cap : OverlapCap (nextRoots T hn).family (entry A i).p
      (entry A (i-1)).p (entry A i).p := by
    intro x y s u hx hy px py ne mt
    have := (Geometry.overlap hx hy ne mt).2.2 (by omega)
    omega
  have cost := (Edit.exact_cost pos cap ed).2
  change (entry A i).F true false z <
    (entry A i).F false false z + 10*(entry A i).p + (entry A i).p at cost
  omega

theorem Records.short_one (h : Records g A) (hf : Records f B)
    (hi : On N i) (ht : On N (i+1)) (hu : On N (i+2))
    (lb : 191 ≤ n) (a : p i = p (i+1)) (b : p (i+2) = p (i+1))
    (small : Incoming.NarrowCol A (i+2)) (small' : Incoming.NarrowCol B (i+2))
    (pref : PrefixMatch A B (i+2)) :
    EqualHead A B n i i := by
  have mid := h.isOn.mpr ht
  have last := h.isOn.mpr hu
  have left : (entry A i).p = (entry A (i+1)).p := by
    rw [h.period _ (h.isOn.mpr hi),h.period _ mid,a]
  have right : (entry A (i+2)).p = (entry A (i+1)).p := by
    rw [h.period _ last,h.period _ mid,b]
  have next : (entry B (i+2)).p = (entry B (i+1)).p := by
    rw [←pref.period le_rfl,←pref.period (i:=i+1) (by omega),right]
  apply pref.head hi.1 (by omega)
  apply h.force_valid.two_equal hf.force_valid (by omega) mid
    (pref.liveB (by omega) (by omega)) last pref.lastB (pref.cell (by omega) true) left right next
  · exact small
  · exact small'
  · exact h.fineRow last right
  · exact hf.fineRow pref.lastB next

end Burnside253.Paths.Track
end

-- Burnside253/ExtraSixBarrier
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! No internal marks on the six-copy window. The pair of separators
is chosen jointly for both words. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Incoming (PrefixMatch Repeated EqualHead)
variable {m n k N M t j i u r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m} {A B : Chain}
    {g : Cube T D hn N p X} {f : Cube T D' hn M q Y} {code : Wd m → ℕ}

theorem Index.first_mark {v d} {I : Square.Span}
    (ix : Index (nextRoots T hn) N p X)
    (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 6 a).flatten++U)
    (start : d ≤ L.length)
    (band : ix.ReadyBand d (L.length+7*a.length))
    (rich45 : Square.Rich (nextRoots T hn) X.w v I)
    (later : L.length < I.start) (early : I.stop < L.length+6*a.length) :
    ∃ j, On N j ∧ L.length < (X.s j).start ∧ (X.s j).start ≤ L.length+a.length ∧
      (X.s j).stop < L.length+3*a.length := by
  rcases le_or_gt I.start (L.length+a.length) with left|right
  · have b := raw_stop ha old sub ex rich45 left (by omega)
    obtain ⟨j,on,s,_⟩ := band v I rich45 (by omega) (by omega)
    exact ⟨j,on,by rw [s];omega,by rw [s];omega,by rw [s];omega⟩
  have pa := ha.1.length_pos
  let J : Square.Span := ⟨I.start-a.length,I.width⟩
  have js : J.start+a.length = I.start := by simp only [J];omega
  have jw : J.width = I.width := rfl
  have je : J.stop+a.length = I.stop := by unfold Square.Span.stop;omega
  have bl := Index.block_shift ex (by decide)
  have hit : Square.Rich (nextRoots T hn) X.w v J :=
    bl.symm.rich45 rich45 (by omega) (by omega) (by omega) jw.symm
  exact ix.first_mark ha old sub ex start band hit (by omega) (by omega)
termination_by I.start
decreasing_by omega

theorem Records.six_gap (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 6 a).flatten++U)
    (ey : Y.w = L++(List.replicate 6 a).flatten++W)
    [Forward ix (L++(List.replicate 6 a).flatten).length]
    [Forward iy (L++(List.replicate 6 a).flatten).length]
    (reg : ix.ReadyBand (X.s i).start (L.length+7*a.length))
    (head : On N i) (start : (X.s i).start ≤ L.length)
    (no : ¬∃ j, On N j ∧ L.length < (X.s j).start ∧
      (X.s j).start ≤ L.length+a.length ∧ (X.s j).stop < L.length+3*a.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority code j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority code j) :
    Incoming.step A n zero i = Incoming.step B n zero i := by
  obtain ⟨t,it,ot,front,back⟩ := Index.final_before X head start
  have pa := ha.1.length_pos
  have en := ix.stop_in_power (z:=0) ha old sub ex ot (by simpa using front) (by omega)
  have last : (X.s t).stop < (L++(List.replicate 6 a).flatten).length := by
    rw [List.length_append,length_flatten_replicate];omega
  obtain ⟨ot',st,_⟩ := ix.prefix_site iy ex ey ot last
  have matchAB := h.prefix_match hf ix iy ex ey ot last tg tf
  have mks (j : ℕ) (lo : 0 < j) (hi : j ≤ t) :=
    (ix.prefix_sites iy ex ey ot last j ⟨lo,hi.trans ot.2⟩ hi).2
  have ends (u : On N (t+1)) : L.length+6*a.length ≤ (X.s (t+1)).stop := by
    by_contra! bad
    exact no (ix.first_mark ha old sub ex start reg (ix.rich45 u) (back u) bad)
  have ends' (u : On M (t+1)) : L.length+6*a.length ≤ (Y.s (t+1)).stop := by
    by_contra! bad
    obtain ⟨v,s,_⟩ := iy.prefix_site ix ey ex u (by
      rw [List.length_append,length_flatten_replicate];omega)
    rw [s] at bad
    exact (ends v).not_gt bad
  obtain ⟨b,hb,hit,_⟩ := ha.hidden_root hn old sub
  obtain ⟨P,Q,V,e,lo,len,tail⟩ := double_cyclic pa hit
  have le := congrArg List.length e
  simp only [List.length_append,length_flatten_replicate] at le
  have size := len
  rw [List.length_append] at size
  have off : ∃ z : ℕ, (z=1 ∨ z=2) ∧ (X.s t).stop ≤ L.length+z*a.length+P.length ∧
      (On N (t+1) → L.length+z*a.length+P.length+a.length+(ten b).length ≤ (X.s (t+1)).start) ∧
      (On M (t+1) → L.length+z*a.length+P.length+a.length+(ten b).length ≤ (Y.s (t+1)).start) := by
    by_cases small : (X.s t).stop ≤ L.length+a.length+P.length
    · refine ⟨1,.inl rfl,by omega,?_,?_⟩
      · intro u
        by_contra! bad
        have := ix.stop_in_power (z:=4*a.length) ha old sub ex u (by omega) (by omega)
        have := ends u
        omega
      · intro u
        by_contra! bad
        have := iy.stop_in_power (z:=4*a.length) ha old sub ey u (by omega) (by omega)
        have := ends' u
        omega
    refine ⟨2,.inr rfl,by omega,?_,?_⟩
    · intro u
      have := ix.split_six ha.1 ex hb e len ot u front (ends u) (by omega)
      omega
    · intro u
      have := iy.split_six ha.1 ey hb e len ot' u (by rw [←st];exact front) (ends' u)
        (by rw [←st];omega)
      omega
  obtain ⟨z,early,before,after,after'⟩ := off
  let H := L++(List.replicate z a).flatten++P
  have cut : L++(List.replicate 6 a).flatten =
      H++ten b++Q++ten b++(V++(List.replicate (6-(z+3)) a).flatten) := by
    conv => lhs;arg 2;rw [show 6=z+3+(6-(z+3)) by omega,flatten_replicate_add,flatten_replicate_add,e]
    simp only [H,List.append_assoc]
  have hl : H.length = L.length+z*a.length+P.length := by
    simp only [H,List.length_append,length_flatten_replicate]
  rw [cut,List.append_assoc (H++ten b++Q++ten b)] at ex ey
  obtain ⟨same,flat,tie⟩ := h.barrier_entry hf ot ot' ex ey hb hb
    (by omega) (fun j => by simp only [List.length_append];have := after j;omega)
    (fun j => by simp only [List.length_append];have := after' j;omega) mks tg tf
  exact matchAB.flat_step h.force_valid hf.force_valid (by rw [same]) (matchAB.paid_flat same flat) flat
    (fun l r v _ _ _ => tie l r v) head.1 it

end Burnside253.Paths.Track
end

-- Burnside253/ExtraSixBlocks
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! The long comparison chart supplies the complete third or fourth
block. Its visible part is copied to the chart under test. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Incoming (PrefixMatch Repeated EqualHead)
variable {m n k N M t j i u r s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m} {A B : Chain}
    {g : Cube T D hn N p X} {f : Cube T D' hn M q Y} {code : Wd m → ℕ}
namespace Records

theorem repeat_positions (h : Records g A) (ix : Index F N p X)
    (ex : X.w = L++(List.replicate d a).flatten++U)
    (head : On N t) (left : L.length < (X.s t).start)
    (room : (X.s t).stop+s*a.length < L.length+d*a.length)
    (reg : ix.ReadyBand (X.s t).start ((X.s t).stop+s*a.length+1))
    (pos : 0 < s) (pa : 0 < a.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority code j) :
    ∃ r, 0 < r ∧ On N (t+s*r) ∧
      (∀ j, j ≤ s → (X.s (t+j*r)).start = (X.s t).start+j*a.length ∧
        (X.s (t+j*r)).width = (X.s t).width ∧ p (t+j*r) = p t) ∧
      Repeated A t (t+s*r) r := by
  obtain ⟨r,hr,on,stop,geom⟩ := ix.shift_sites ex head left room reg pos pa
  have last := stop.trans_lt room
  have active (j : ℕ) (lo : t ≤ j) (hi : j ≤ t+s*r) : On N j :=
    ⟨head.1.trans_le lo,hi.trans on.2⟩
  refine ⟨r,hr,on,?_,head.1,hr,?_,?_⟩
  · intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨e,w,y⟩ := ih (by omega)
      have b := Nat.mul_le_mul_right r hj
      rw [Nat.succ_mul] at b
      obtain ⟨st,wi,pe⟩ := geom (t+j*r) (by omega) (by omega)
      rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,st,wi,pe,e,w,y,Nat.add_assoc]
      exact ⟨rfl,rfl,rfl⟩
  · intro j lo hi
    rw [h.period _ (h.isOn.mpr (active (j+r) (by omega) hi)),
      h.period _ (h.isOn.mpr (active j lo (by omega))),(geom j lo hi).2.2]
  · intro j lo hi
    have eq : j-1+1 = j := by omega
    symm
    rw [← eq]
    apply h.three_entry ex _ tg
    intro b hb
    have m := active (j-1+b) (by omega) (by omega)
    have v := active (j-1+b+r) (by omega) (by omega)
    have mov := geom (j-1+b) (by omega) (by omega)
    exact ⟨m,v,left.trans_le ((ix.le_start head m).mp (by omega)),
      (ix.le_stop v on (by omega)).trans_lt last,mov.1,mov.2.2.symm⟩


end Records
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {go : Cube T (withRoots T) hn N p X} {fo : Cube T (withRoots T) hn M q Y}
namespace Records

theorem six_visible (h : Records go A) (hf : Records fo B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    [Forward ix P.length] [Forward iy P.length]
    (ex : X.w = P++U) (ey : Y.w = P++W)
    (last : On N (u+r)) (pos : 0 < u) (hr : 0 < r)
    (room : (X.s (u+r)).start + p (u+r) ≤ P.length)
    (one : r = 1 → p u = p (u+1) ∧ (X.s (u+1)).start+32*p (u+1) ≤ P.length)
    (tg : ∀ j, live A j → (entry A j).tie = go.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = fo.priority listCode j) :
    PrefixMatch A B (u+1) ∨ Trimmed A B u := by
  have next : On N (u+1) := ⟨by omega,le_trans (by omega) last.2⟩
  by_cases single : r=1
  · exact h.viewer_tables32 hf ix iy ex ey tg tf next pos
      (by rw [Nat.add_sub_cancel];exact (one single).1) (one single).2
  have lt := (ix.strict next last (by omega)).1
  have ov := (go.pin_start.bar _ next).smaller_contact (go.pin_start.bar _ last) lt
  have := ix.width_lower next
  unfold Span.contact Span.stop at ov
  exact h.viewer_tables hf ix iy ex ey tg tf next pos (by omega)

private theorem equal_full {X Y : Wd m} {q r : ℕ} {I : Span} {J J' K : Span}
    (ed : Square.Side T (withRoots T) r X Y J J')
    (old : Bar (nextRoots T hn) X q K) (size : 11*q ≤ K.width) (bar : Bar (nextRoots T hn) X q I)
    (lt : K.start < I.start) (ord : I.start < J.start)
    (wide : 23*q ≤ I.width) :
    Bar (nextRoots T hn) Y q K := by
  have first := old.smaller_contact bar lt
  have second := (bar.contact (ed.bars rfl hn).1 ord).1
  unfold Span.contact Span.stop at first second
  obtain ⟨U,V,W,a,S,X',G,Y',ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change rfl corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  rw [st] at ord second
  have bound : K.stop < l := by
    by_contra! bad
    unfold Span.stop at bad
    let f := max l I.start
    let t := min I.stop U.length
    have lo : l ≤ f := le_max_left _ _
    have hi : t ≤ U.length := min_le_right _ _
    have sub := read.toReads.restrict (a:=f) (b:=t) (le_max_right ..)
      (by unfold f t Span.stop;omega) (min_le_left ..)
    have := change.oldSide.bound cx sub lo hi
    unfold t f Span.stop at this
    omega
  obtain ⟨_,u,cu,pu,run⟩ := old
  refine Bar.of_long size cu pu (run.copy change.same bound ?_)
  exact change.newCut.trans (change.newRead.order.trans change.newRead.bound)

/-- If a repeated site is at least 59 periods wide, its following
copy is visible for 29 periods in the other word. Either that copy
is the next indexed site, or it shields this site from the next turn. -/
theorem narrow_visible (_h : Records go A) (hf : Records fo B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    [Forward ix P.length] [Forward iy P.length]
    (ex : X.w = P++U) (ey : Y.w = P++W)
    (mid : On N i) (after : On N (i+1)) (copy : On M i)
    (same : X.s i = Y.s i) (per : p i = q i) (eq : p (i+1) = p i)
    (small : (X.s i).width < 64*p i)
    (room : 59*p i ≤ (X.s i).width → (X.s (i+1)).start+29*p (i+1) ≤ P.length) :
    Incoming.NarrowCol B i := by
  have liveB := hf.isOn.mpr copy
  have base : (entry B i).F false false false < 64*(entry B i).p := by
    rw [hf.reading _ liveB,hf.period _ liveB,Cube.base_patch,Cube.w,fo.start,←same,←per]
    exact_mod_cast small
  by_cases short : (X.s i).width < 59*p i
  · apply hf.force_valid.narrow_of_short liveB
    rw [hf.reading _ liveB,hf.period _ liveB,Cube.base_patch,Cube.w,fo.start,←same,←per]
    exact_mod_cast short
  have visible := room (le_of_not_gt short)
  rcases ix.viewer_view32 iy ex ey after visible with ⟨on,_,t⟩|⟨I,bar,start,endp,_,sep⟩
  · apply hf.force_valid.narrow_of_small liveB base
    rw [hf.period _ liveB,hf.period _ (hf.isOn.mpr on),←t,eq,per]
  have col : fo.w (Cube.patch i false false true) i = fo.w (Cube.patch i false false false) i := by
    by_cases active : On M (i+1)
    swap
    · unfold Cube.w
      rw [fo.flatR active]
    have lt := (ix.strict mid after (Nat.lt_succ_self i)).1
    have late := sep active
    have turn := fo.next (x:=zero) active rfl
    rw [fo.start] at turn
    have old := fo.pin_start.bar _ copy
    have width := iy.width_lower copy
    have samep : p (i+1) = q i := eq.trans per
    rw [samep] at bar visible
    have other := equal_full turn.side old (by omega) bar (by rw [←same];omega)
      (by omega) (by unfold Span.stop at endp;omega)
    rw [←Cube.updR i false false false true,Cube.base_patch]
    unfold Cube.w
    rw [fo.start]
    exact congrArg Span.width (other.inject ((fo.valid (Function.update zero (i+1) true)).bar _ copy)
      (turn.left i copy (by omega)).same).1.symm
  intro z
  cases z
  · have := (hf.force_valid.table i liveB true).pos
    change 0 < (entry B i).p at this
    omega
  have eqc : (entry B i).F false false true = (entry B i).F false false false := by
    rw [hf.reading _ liveB,hf.reading _ liveB,col]
  rw [eqc]
  omega

theorem central_six (h : Records go A) (hf : Records fo B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    (ex : X.w = L++(List.replicate 10 a).flatten++U)
    (ey : Y.w = L++(List.replicate 6 a).flatten++W)
    [Forward ix (L++(List.replicate 6 a).flatten).length]
    [Forward iy (L++(List.replicate 6 a).flatten).length]
    (reg : ix.ReadyBand (X.s i).start (L.length+7*a.length))
    (head : On N i) (left : L.length < (X.s i).start)
    (room : (X.s i).start+(X.s i).stop ≤ 2*L.length+6*a.length)
    (cap : (X.s i).stop < L.length+4*a.length)
    (lb : 191 ≤ n) (pa : 0 < a.length)
    (tg : ∀ j, live A j → (entry A j).tie = go.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = fo.priority listCode j) :
    EqualHead A B n i i := by
  have ex' : X.w = L++(List.replicate 6 a).flatten++((List.replicate 4 a).flatten++U) := by
    rw [ex,show 10=6+4 by decide,flatten_replicate_add]
    simp only [List.append_assoc]
  have lt : (X.s i).stop+3*a.length < L.length+10*a.length := by omega
  obtain ⟨r,hr,on,mov,rep⟩ := h.repeat_positions ix ex head left lt (reg.mono (by omega) (by omega)) (by decide) pa tg
  have next : On N (i+2*r+r) := by rwa [show i+2*r+r=i+3*r by omega]
  have endpos := (mov 3 (by decide)).1
  have size := ix.width_lower head
  unfold Span.stop at room
  by_cases tiny : r=1 ∧ (X.s i).width < 64*p i
  · obtain ⟨rfl,small⟩ := tiny
    obtain ⟨s₁,w₁,p₁⟩ := mov 1 (by decide)
    obtain ⟨s₂,w₂,p₂⟩ := mov 2 (by decide)
    have h₁ : On N (i+1) := ⟨by omega,le_trans (by omega) on.2⟩
    have h₂ : On N (i+2) := ⟨by omega,le_trans (by omega) on.2⟩
    have ov := ((go.pin_start.bar _ head).contact (go.pin_start.bar _ h₁)
      (ix.strict head h₁ (by omega)).1).1
    simp only [Nat.mul_one,one_mul,Span.contact,Span.stop] at s₁ s₂ w₁ w₂ p₁ p₂ ov
    have early : (X.s (i+2)).stop < (L++(List.replicate 6 a).flatten).length := by
      rw [List.length_append,length_flatten_replicate]
      unfold Span.stop
      omega
    have pref := h.prefix_match hf ix iy ex' ey h₂ early tg tf
    have same := (ix.prefix_site iy ex' ey h₂ early).2.1
    have h₃ : On N (i+2+1) := by simpa using on
    have s₃ := (mov 3 (by decide)).1
    have p₃ := (mov 3 (by decide)).2.2
    simp only [Nat.mul_one] at s₃ p₃
    rw [show i+3=i+2+1 by rfl] at s₃ p₃
    have last := h.isOn.mpr h₂
    apply h.short_one hf head h₁ h₂ lb p₁.symm (by omega) _ _ pref
    · apply h.force_valid.narrow_of_small last
      · rw [h.reading _ last,h.period _ last,Cube.base_patch,Cube.w,go.start]
        exact_mod_cast (by omega : (X.s (i+2)).width < 64*p (i+2))
      rw [h.period _ last,h.period _ (h.isOn.mpr h₃)]
      omega
    have per := (ix.prefix_site iy ex' ey h₂ early).2.2
    apply h.narrow_visible hf ix iy ex' ey h₂ h₃ (hf.isOn.mp pref.lastB) same per (by omega) (by omega)
    intro big
    rw [List.length_append,length_flatten_replicate]
    omega
  apply rep.interior_trim h.force_valid (by omega) (u:=i+2*r) rfl
  apply h.six_visible hf ix iy ex' ey next (by omega) hr _ _ tg tf
  · rw [List.length_append,length_flatten_replicate,show i+2*r+r=i+3*r by omega,endpos]
    have := ix.width_lower on
    have := (mov 3 (by decide)).2.2
    omega
  · intro single
    subst r
    have big : 64*p i ≤ (X.s i).width := by omega
    have p₂ := (mov 2 (by decide)).2.2
    have p₃ := (mov 3 (by decide)).2.2
    rw [List.length_append,length_flatten_replicate]
    simp only [Nat.mul_one] at p₂ p₃ endpos ⊢
    rw [show i+2+1=i+3 by omega]
    constructor <;> omega

theorem early_six (h : Records go A) (hf : Records fo B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    (ex : X.w = L++(List.replicate 10 a).flatten++U)
    (ey : Y.w = L++(List.replicate 6 a).flatten++W)
    [Forward ix (L++(List.replicate 6 a).flatten).length]
    [Forward iy (L++(List.replicate 6 a).flatten).length]
    (reg : ix.ReadyBand (X.s i).start (L.length+7*a.length))
    (head : On N i) (start : (X.s i).start ≤ L.length)
    (later : On N t) (left : L.length < (X.s t).start)
    (first : (X.s t).start ≤ L.length+a.length)
    (room : (X.s t).stop < L.length+3*a.length) (pa : 0 < a.length)
    (tg : ∀ j, live A j → (entry A j).tie = go.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = fo.priority listCode j) :
    EqualHead A B n i i := by
  have ex' : X.w = L++(List.replicate 6 a).flatten++((List.replicate 4 a).flatten++U) := by
    rw [ex,show 10=6+4 by decide,flatten_replicate_add]
    simp only [List.append_assoc]
  have lt : (X.s t).stop+4*a.length < L.length+10*a.length := by omega
  obtain ⟨r,hr,on,mov,rep⟩ := h.repeat_positions ix ex later left lt (reg.mono (by omega) (by omega)) (by decide) pa tg
  have next : On N (t+3*r+r) := by rwa [show t+3*r+r=t+4*r by omega]
  have endpos := (mov 4 (by decide)).1
  have pos := later.1
  apply rep.before_trim h.force_valid (by omega) (u:=t+3*r) rfl _ head.1
    ((ix.le_start head later).mpr (start.trans left.le))
  apply h.six_visible hf ix iy ex' ey next (by omega) hr _ _ tg tf
  · rw [List.length_append,length_flatten_replicate,show t+3*r+r=t+4*r by omega,endpos]
    have := ix.width_lower later
    have := (mov 4 (by decide)).2.2
    unfold Span.stop at room
    omega
  · intro single
    subst r
    have p₃ := (mov 3 (by decide)).2.2
    have p₄ := (mov 4 (by decide)).2.2
    have s₁ := (mov 1 (by decide)).1
    have h₁ : On N (t+1) := ⟨by omega,le_trans (by omega) on.2⟩
    have ov := ((go.pin_start.bar _ later).contact (go.pin_start.bar _ h₁)
      (ix.strict later h₁ (by omega)).1).1
    have size := ix.width_lower later
    rw [List.length_append,length_flatten_replicate]
    simp only [Nat.mul_one,one_mul,Span.contact,Span.stop] at p₃ p₄ endpos s₁ ov ⊢
    rw [show t+3+1=t+4 by omega]
    constructor <;> omega

end Records
end Burnside253.Paths.Track
end

-- Burnside253/ExtraSixCompare
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Square (Span)
variable {m n k i N M H : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {X Y J : Config m}
    {p q w : ℕ → ℕ} {L U W V Z a : Wd m} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p X} {f : Cube T (withRoots T) hn M q Y}
    {e : Cube T (withRoots T) hn H w J}

theorem Records.extended_six (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    (front : ∀ d, Forward ix d) (dest : ∀ d, Forward iy d)
    (ex : X.w = L++(List.replicate 10 a).flatten++U)
    (ey : Y.w = L++(List.replicate 6 a).flatten++W)
    (head : On N i) (room : (X.s i).start+(X.s i).stop ≤ 2*L.length+6*a.length)
    (lb : 191 ≤ n) (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j) :
    Incoming.step A n zero i = Incoming.step B n zero i := by
  letI := front (L++(List.replicate 6 a).flatten).length
  letI := dest (L++(List.replicate 6 a).flatten).length
  rcases h.complete_or_hidden hf ix iy front dest ha old sub ex ey head room tg tf with done|reg
  · exact done
  by_cases edge : (X.s i).start ≤ L.length
  swap
  · have cap : (X.s i).stop < L.length+4*a.length := by
      have : (X.s i).start ≤ L.length+3*a.length := by unfold Span.stop at room;omega
      have := ix.stop_in_power (z:=(X.s i).start-L.length) ha old sub ex head (by omega) (by omega)
      omega
    exact (h.central_six hf ix iy ex ey reg head (by omega) room cap lb ha.1.length_pos tg tf).same
  by_cases early : ∃ j, On N j ∧ L.length < (X.s j).start ∧
      (X.s j).start ≤ L.length+a.length ∧ (X.s j).stop < L.length+3*a.length
  · obtain ⟨j,hj,lo,first,stop⟩ := early
    exact (h.early_six hf ix iy ex ey reg head edge hj lo first stop ha.1.length_pos tg tf).same
  have ex' : X.w = L++(List.replicate 6 a).flatten++((List.replicate 4 a).flatten++U) := by
    rw [ex,show 10=6+4 by decide,flatten_replicate_add]
    simp only [List.append_assoc]
  exact h.six_gap hf ix iy ha old sub ex' ey reg head edge early tg tf

theorem Records.compare_six (h : Records g A) (hf : Records f B) (he : Records e C)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    (iz : Index (nextRoots T hn) H w J) (aux : ∀ d, Forward iz d)
    (front : ∀ d, Forward ix d) (dest : ∀ d, Forward iy d)
    (ex : X.w = L++(List.replicate 6 a).flatten++U)
    (ey : Y.w = L++(List.replicate 6 a).flatten++W)
    (ez : J.w = L++(List.replicate 10 a).flatten++V)
    (head : On N i) (room : (X.s i).start+(X.s i).stop ≤ 2*L.length+6*a.length)
    (lb : 191 ≤ n) (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (te : ∀ j, live C j → (entry C j).tie = e.priority listCode j) :
    Incoming.step A n zero i = Incoming.step B n zero i ∧ live B i := by
  letI := front (L++(List.replicate 6 a).flatten).length
  letI := dest (L++(List.replicate 6 a).flatten).length
  letI := aux (L++(List.replicate 6 a).flatten).length
  have short : (X.s i).stop < (L++(List.replicate 6 a).flatten).length := by
    rw [List.length_append,length_flatten_replicate]
    by_cases edge : (X.s i).start ≤ L.length
    · have := ha.1.length_pos
      have := ix.stop_in_power (z:=0) ha old sub ex head (by omega) (by omega)
      omega
    omega
  have ez' : J.w = L++(List.replicate 6 a).flatten++((List.replicate 4 a).flatten++V) := by
    rw [ez,show 10=6+4 by decide,flatten_replicate_add]
    simp only [List.append_assoc]
  obtain ⟨on,same,_⟩ := ix.prefix_site iz ex ez' head short
  rw [same] at room
  exact ⟨(he.extended_six h iz ix aux front ez ex on room lb ha old sub te tg).symm.trans
    (he.extended_six hf iz iy aux dest ez ey on room lb ha old sub te tf),
    hf.isOn.mpr (ix.prefix_site iy ex ey head short).1⟩

end Burnside253.Paths.Track
end

-- Burnside253/FastMix
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! An auxiliary invariant for the top level only. A witness for ten copies
allows splicing on six copies, without changing the rank definition. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain live entry)
open Decided (fixedWords)
variable {m n k N M i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}
    {X Y Z L R P Q a U : Wd m} {A B : Chain}
    {g : Cube T (withRoots T) hn N p O}

theorem ChartOf.input (c : ChartOf T X A) (one : 1 ≤ n) (lb : 144 ≤ n) :
    Flexible T one X := by
  obtain ⟨g,ix,h,tg⟩ := c
  exact (Computed.make g ix h tg).input lb

theorem Splice6.chart (mix : Splice6 T) (ha : NewFree T a) (h : 191 ≤ n)
    (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (hx : joinAt a 6 L R ∈ fixedWords T) (hy : joinAt a 6 P Q ∈ fixedWords T) :
    ∃ C, ChartOf T (joinAt a 6 L Q) C := by
  have x := TailChart.fixed_strip (by omega) hx
  have y := TailChart.fixed_strip (by omega) hy
  have test (L R : Wd m) := splice_fit_iff (T:=T) (D:=withRoots T) (L:=L) (R:=R)
    (by omega : 1 ≤ n) rfl ha.1 ha.2.2 old sub (M:=3) (N:=6) le_rfl (by decide) (q:=n+44)
  apply ChartOf.of_band (by omega)
  have fresh : Selection.Fresh T k a := by
    intro j hj
    rw [← setData_rel_of_le T (withRoots T) hj]
    exact ha.2.2 j (by omega)
  apply widen (p:=44) _ (by omega)
  exact ⟨mix.get ha.1 ha.2.1 fresh old sub x.1 y.1,(test L Q).mpr
    ⟨((test L R).mp x.2).1,((test P Q).mp y.2).2⟩⟩


theorem mix_left [Burnside253.Paths.Hub.Stable T] (mix : Splice6 T) (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (front : ∀ d, Forward ix d) (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (bound : 191 ≤ n) (ha : NewFree T a) (old : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (hx : joinAt a 6 L R ∈ fixedWords T)
    (ex : O.w = joinAt a 6 L Q) (hi : On N i)
    (short : (O.s i).start+(O.s i).stop ≤ 2*L.length+6*a.length) :
    Incoming.step A n zero i = false := by
  have can := (TailChart.fixed_strip (by omega) old).1
  obtain ⟨P,U,eq⟩ := sub
  have sub' : ten a <:+: Z := ⟨P,U,eq⟩
  have ext : joinAt a 6 P ((List.replicate 4 a).flatten++U) ∈ fixedWords T := by
    rw [joinAt,← List.append_assoc,List.append_assoc P,← flatten_replicate_add]
    simpa only [ten,List.append_assoc,show 6+4=10 by decide,← eq] using old
  obtain ⟨C,c⟩ := mix.chart ha bound can sub' hx ext
  have full : ChartOf T (joinAt a 10 L U) C := by
    rw [joinAt,show 10=6+4 by decide,flatten_replicate_add]
    simpa only [joinAt,List.append_assoc] using c
  obtain ⟨_,_,_,B,_,iy,ey,hf,tf,dest,ok⟩ := front_fixed hn hx
  obtain ⟨_,_,_,_,_,iz,ez,he,te,aux⟩ := flex_front (by omega) (full.input hn (by omega))
  obtain ⟨same,hb⟩ := h.compare_six hf he ix iy iz aux front dest ex ey ez hi short
    (by omega) ha can sub' tg tf te
  exact same.trans (ok i hb)

theorem Splice6.fixed [Burnside253.Paths.Hub.Stable T] (mix : Splice6 T) (bound : 191 ≤ n) (ha : NewFree T a)
    (old : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (hx : joinAt a 6 L R ∈ fixedWords T) (hy : joinAt a 6 P Q ∈ fixedWords T) :
    joinAt a 6 L Q ∈ fixedWords T := by
  obtain ⟨C,c⟩ := mix.chart ha bound (TailChart.fixed_strip (by omega) old).1 sub hx hy
  have inp := c.input (by omega : 1 ≤ n) (by omega)
  obtain ⟨N,p,O,A,g,ix,ex,h,tg,front⟩ := flex_front (by omega) inp
  obtain ⟨M,q,Y,B,f,iy,ey,hf,tf,dest⟩ := flex_front (by omega) inp.inv
  obtain ⟨r,J,H,e,base,iz,he,te⟩ := f.reversed_chart iy (by omega)
  have word : O.w = J.w := by rw [base.word,ey,FreeGroup.invRev_invRev,ex]
  rw [←ex]
  apply h.shared_decision he ix iz word tg te
  intro i j hi hj same
  rcases le_or_gt ((O.s i).start+(O.s i).stop) (2*L.length+6*a.length) with short|late
  · exact .inl (mix_left mix h ix front tg bound ha old sub hx ex hi short)
  right
  have rev := ha.rev (by omega)
  have ok := fixed_rev227 bound hy
  rw [rev_join] at ok
  have old' := fixed_rev227 bound old
  have sub' : ten (invRev a) <:+: invRev Z := by
    obtain ⟨P',Q',v⟩ := sub
    refine ⟨invRev Q', invRev P', ?_⟩
    rw [← v]
    simp only [ten, FreeGroup.invRev_append,S41.invRev_pow,List.append_assoc]
  have ez := ey.trans (rev_join a L Q 6)
  have eq : M+1-(M+1-j) = j := by have := hj.2;omega
  have step := hf.reflect_step he base tf te hj.reverse
  rw [eq] at step
  rw [step]
  apply mix_left mix hf iy dest tf bound rev old' sub' ok ez hj.reverse
  have bd := (iy.bar hj.reverse).bound
  have st := base.start hj.reverse
  have en := base.stop hj.reverse bd
  rw [eq] at st en
  rw [same,st,en] at late
  simp only [ey,FreeGroup.invRev_length,joinAt,List.length_append,length_flatten_replicate] at bd late ⊢
  have order : (Y.s (M+1-j)).start ≤ (Y.s (M+1-j)).stop := by unfold Square.Span.stop;omega
  omega

#print axioms Splice6.fixed
end Burnside253.Paths.Hub
end

-- Burnside253/Lower227Join
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain live entry)
open Decided (fixedWords)
variable {m n k N M i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}
    {X Y Z L R P Q a U : Wd m} {A B : Chain}
    {g : Cube T (withRoots T) hn N p O}

theorem prefix_ten (hd : 10 ≤ d) (ex : X = joinAt a d L Q) :
    ∃ U, X = L++(List.replicate 10 a).flatten++U := by
  refine ⟨(List.replicate (d-10) a).flatten++Q,?_⟩
  rw [ex,joinAt]
  conv => lhs;arg 1;arg 2;rw [show d = 10+(d-10) by omega,flatten_replicate_add]
  simp only [List.append_assoc]

theorem fixed_short_join227 [Stable T] [mix : Splice6 T] (bound : 191 ≤ n) (ha : NewFree T a)
    (hx : joinAt a 10 L R ∈ fixedWords T) (hy : joinAt a 10 P Q ∈ fixedWords T)
    (hd : 10 ≤ d) (le : d ≤ 11) : joinAt a d L Q ∈ fixedWords T := by
  have x : joinAt a 6 (L++(List.replicate 2 a).flatten) ((List.replicate 2 a).flatten++R) ∈ fixedWords T := by
    have e : 10 = 2+6+2 := by decide
    simp only [joinAt,e,flatten_replicate_add,List.append_assoc] at hx ⊢
    exact hx
  have y : joinAt a 6 (P++(List.replicate (12-d) a).flatten) ((List.replicate (d-8) a).flatten++Q) ∈ fixedWords T := by
    have e : 10 = (12-d)+6+(d-8) := by omega
    simp only [joinAt,e,flatten_replicate_add,List.append_assoc] at hy ⊢
    exact hy
  have splice := mix.fixed bound ha hx (show ten a <:+: joinAt a 10 L R from List.infix_append _ _ _) x y
  rw [joinAt,show d=2+6+(d-8) by omega,flatten_replicate_add,flatten_replicate_add]
  simpa only [joinAt,List.append_assoc] using splice

theorem fixed_join227 [Stable T] [mix : Splice6 T] (bound : 191 ≤ n) (ha : NewFree T a)
    (hx : joinAt a 10 L R ∈ fixedWords T) (hy : joinAt a 10 P Q ∈ fixedWords T)
    (hd : 10 ≤ d) : joinAt a d L Q ∈ fixedWords T := by
  induction d,hd using Nat.le_induction with
  | base => exact fixed_short_join227 bound ha hx hy le_rfl (by decide)
  | succ d hd ih =>
    obtain ⟨V,pref⟩ := prefix_ten hd (rfl : joinAt a d L Q = _)
    have add : joinAt a (d+1) L Q = joinAt a 11 L V := by
      have rest : (List.replicate d a).flatten++Q = (List.replicate 10 a).flatten++V := by
        rw [joinAt,List.append_assoc,List.append_assoc] at pref
        exact List.append_cancel_left pref
      simp only [joinAt,List.replicate_succ,List.flatten_cons,List.append_assoc]
      simpa only [List.replicate_succ,List.flatten_cons,List.append_assoc] using
        congrArg (fun t => L++(a++t)) rest
    rw [pref] at ih
    have ok := fixed_short_join227 (d:=11) (L:=L) (R:=V) (P:=L) (Q:=V) bound ha ih ih
      (by decide) le_rfl
    rw [add]
    exact ok

variable {F G V : Wd m}

namespace TailChart
theorem mixed_band [Stable T] (t : TailChart T P L U V) (lb : 191 ≤ n) (odd : n%2=1)
    (mem : P++Q ∈ fixedWords T) (gate : Mix T ∨ 210 ≤ n) :
    Strip T (withRoots T) (n-144) (T.can k P) := by
  rcases gate with mix|large
  · have hx := fixed_strip35 mix (by omega) odd mem
    refine ⟨t.strip.1,?_⟩
    rw [t.target]
    have sub := t.source_prefix.trans (List.prefix_append P Q)
    exact ((hx.2.infix sub.isInfix).append t.short_right).mono (by omega)
  exact t.band large

theorem output227 [Stable T] (t : TailChart T P L U V) (lb : 191 ≤ n)
    (odd : n%2=1) (sel : Selection.UpTo T k) (pos : 0 < k)
    (mem : P++Q ∈ fixedWords T) (gate : Mix T ∨ 210 ≤ n) :
    Computed T (T.can k P) (Decided.rule227 lb T P) := by
  apply (Decided.band227 lb odd sel pos).mpr
  refine ⟨Track.Flexible.of_strip (by omega) (t.mixed_band (by omega) odd mem gate),?_⟩
  have can := (Decided.fixed_spec227 lb odd sel pos).1.can_ext P
  exact can.symm

end TailChart

#print axioms fixed_join227
end Burnside253.Paths.Hub
end

-- Burnside253/OrbitCore
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Mandatory membership transports through the interior. -/
namespace Burnside253.Paths.Track.Orbit
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich Label span)
variable {m n k N l v d q r i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {F : Roots (Fin m × Bool)} {L R a Z W : Wd m} {X : Config m} {p : ℕ → ℕ}
    {I J K : Span}

theorem mod_gap {s t : ℕ} (eq : s % v = t % v) (lt : s < t) : s+v ≤ t := by
  have a := Nat.mod_add_div s v
  have b := Nat.mod_add_div t v
  have le : s/v < t/v := by
    by_contra! bad
    have := Nat.mul_le_mul_left v bad
    omega
  have e := Nat.mul_le_mul_left v (show s/v+1 ≤ t/v from le)
  rw [Nat.mul_succ] at e
  omega

theorem merge (left : LightL F W q I) (right : LightR F W q I) :
    Essential F W q I := by
  rcases left with e|a
  · exact .inl e
  rcases right with e|b
  · exact .inl e
  exact .inr (fun r J bar rich45 => ⟨a _ _ bar rich45,b _ _ bar rich45⟩)

namespace Slide
variable (h : Slide W l v)
include h

theorem ascend (ri : Rich F W q I) (rj : Rich F W q J)
    (it : inner l v I) (jt : inner l v J)
    (st : J.start = I.start+v) (wd : J.width = I.width)
    (core : Essential F W q I) (pre : before F W l I)
    (post : after F W (l+10*v) J) : Essential F W q J := by
  apply merge _ (h.right ri rj it jt st wd core post)
  have cap : I.stop < l+(10*v-v) := by unfold inner Span.stop at *;omega
  have s : I.start+(l+v)=J.start+l := by omega
  rcases core with full|low
  · exact .inl (h.block.marked full it.1 cap s wd.symm)
  right
  refine h.block.low_left it.1 cap s wd.symm ri (fun _ _ b r => (low _ _ b r).1) ?_
  obtain ⟨q,B,rb,lB,lt⟩ := pre
  have e := (LetterBlock.bar rb).order (LetterBlock.bar ri) lt
  let C : Span := ⟨B.start+v,B.width⟩
  exact ⟨_,C,h.block.rich45 rb lB (by omega) (by simp only [C];omega) rfl,
    by simp only [C];omega,by simp only [C];omega⟩

theorem descend (ri : Rich F W q I) (rj : Rich F W q J)
    (it : inner l v I) (jt : inner l v J)
    (st : J.start = I.start+v) (wd : J.width = I.width)
    (core : Essential F W q J) (pre : before F W l I)
    (post : after F W (l+10*v) J) : Essential F W q I := by
  apply merge (h.left ri rj it jt st wd core pre)
  have cap : J.stop < l+v+(10*v-v) := by unfold inner at jt;omega
  have high : l+v < J.start := by have := it.1;omega
  have s : J.start+l=I.start+(l+v) := by omega
  rcases core with full|low
  · exact .inl (h.block.symm.marked full high cap s wd)
  right
  refine h.block.symm.low_right high cap s wd rj (fun _ _ b r => (low _ _ b r).2) ?_
  obtain ⟨q,B,rb,lt,rB⟩ := post
  let C : Span := ⟨B.start-v,B.width⟩
  exact ⟨_,C,h.block.symm.rich45 rb (by omega) (by omega) (by simp only [C];omega) rfl,
    by simp only [C];omega,by simp only [C,Span.stop] at *;omega⟩

theorem up {I J : Span} (ri : Rich F W q I) (rj : Rich F W q J)
    (it : inner l v I) (jt : inner l v J)
    (st : J.start % v = I.start % v) (wd : J.width = I.width) (le : I.start ≤ J.start)
    (core : Essential F W q I) (pre : before F W l I)
    (post : after F W (l+10*v) J) : Essential F W q J := by
  rcases le.eq_or_lt with eq|lt
  · rwa [Span.eq eq.symm wd]
  have g := mod_gap st.symm lt
  have amount : I.stop+v ≤ J.stop := by unfold Span.stop;omega
  obtain ⟨K,rk,kt,ks,kw⟩ := h.next ri it (amount.trans_lt jt.2)
  have kpost : after F W (l+10*v) K := by
    rcases (show K.start ≤ J.start by omega).eq_or_lt with e|l
    · rwa [Span.eq e (kw.trans wd.symm)]
    exact ⟨_,_,rj,l,jt.2⟩
  have kcore := h.ascend ri rk it kt ks kw core pre kpost
  have pos := h.pos
  exact up rk rj kt jt (by rw [ks,Nat.add_mod_right,st]) (wd.trans kw.symm)
    (by omega) kcore ⟨_,_,ri,it.1,by omega⟩ post
termination_by J.start-I.start
decreasing_by omega

theorem down {I J : Span} (ri : Rich F W q I) (rj : Rich F W q J)
    (it : inner l v I) (jt : inner l v J)
    (st : J.start % v = I.start % v) (wd : J.width = I.width) (le : I.start ≤ J.start)
    (core : Essential F W q J) (pre : before F W l I)
    (post : after F W (l+10*v) J) : Essential F W q I := by
  rcases le.eq_or_lt with eq|lt
  · rwa [Span.eq eq wd.symm]
  have g := mod_gap st.symm lt
  have low := it.1
  obtain ⟨K,rk,kt,ks,kw⟩ := h.prev rj jt (by omega)
  have kpre : before F W l K := by
    rcases (show I.start ≤ K.start by omega).eq_or_lt with e|l
    · rwa [Span.eq e.symm (kw.symm.trans wd)]
    exact ⟨_,_,ri,it.1,l⟩
  have kcore := h.descend rk rj kt jt ks kw core kpre post
  have pos := h.pos
  rw [ks,Nat.add_mod_right] at st
  exact down ri rk it kt st (kw.symm.trans wd) (by omega) kcore pre ⟨_,_,rj,by omega,jt.2⟩
termination_by J.start-I.start
decreasing_by omega

theorem spread (ri : Rich F W q I) (it : inner l v I)
    (core : Essential F W q I) (pad : OpenAt F W l v I) : Phase F W l v q I := by
  intro J st wd rj jt guard
  rcases le_total I.start J.start with le|le
  · exact h.up ri rj it jt st wd le core pad.1 guard.2
  exact h.down rj ri jt it st.symm wd.symm le core guard.1 pad.2

end Slide

#print axioms Slide.spread
end Burnside253.Paths.Track.Orbit
end

-- Burnside253/OrbitMax
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A mark of largest period among all strict marks yields a phase. -/
namespace Burnside253.Paths.Track.Orbit
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich Label span)
variable {m n k N l v d q r i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {F : Roots (Fin m × Bool)} {L R a Z W : Wd m} {X : Config m} {p : ℕ → ℕ}
    {I J K : Span}

theorem skip {s : ℕ} (a : Bar F W r I) (b : Rich F W q J) (c : Bar F W s K)
    (left : I.start < J.start) (right : J.start < K.start) : I.stop < K.start := by
  have u := (a.contact (LetterBlock.bar b) left).2
  have v := ((LetterBlock.bar b).contact c right).1
  have w := b.width
  have p := (LetterBlock.bar b).pos
  unfold Span.contact Span.stop at u v
  unfold Span.stop
  omega

theorem top (ri : Rich F W q I) (it : inner l v I)
    (maximal : ∀ r J, Rich F W r J → inner l v J → r ≤ q) : Phase F W l v q I := by
  intro J _ _ rj jt pad
  have b := LetterBlock.bar rj
  have pos := b.pos
  right
  intro s K c rk
  constructor
  · intro lt
    rcases le_or_gt K.start l with e|e
    · obtain ⟨z,S,rs,first,second⟩ := pad.1
      have := skip c rs b (by omega) second
      unfold Span.contact
      omega
    have m := maximal _ _ rk ⟨e,(c.order b lt).trans jt.2⟩
    have := c.smaller_contact b lt
    omega
  intro lt
  rcases le_or_gt (l+10*v) K.stop with e|e
  · obtain ⟨z,S,rs,first,second⟩ := pad.2
    have last : S.start < K.start := by
      rcases lt_trichotomy S.start K.start with p|p|p
      · exact p
      · have := ((LetterBlock.bar rs).inject c p).1
        subst S
        omega
      have := c.order (LetterBlock.bar rs) p
      omega
    have := skip b rs c first last
    unfold Span.contact
    omega
  have m := maximal _ _ rk ⟨jt.1.trans lt,e⟩
  have := b.smaller_contact c lt
  omega

theorem has_phase (ri : Rich F W q I) (it : inner l v I) :
    ∃ r J, Rich F W r J ∧ inner l v J ∧ Phase F W l v r J := by
  classical
  let P (r : ℕ) := ∃ J, Rich F W r J ∧ inner l v J
  let d := Nat.findGreatest P W.length
  have upper (r J) (rj : Rich F W r J) (jt : inner l v J) : r ≤ d := by
    have b := (LetterBlock.bar rj).bound
    have m := rj.width
    unfold Span.stop at b
    by_contra! lt
    exact Nat.findGreatest_is_greatest (P:=P) lt (by omega) ⟨J,rj,jt⟩
  have pos := (LetterBlock.bar ri).pos.trans_le (upper _ _ ri it)
  obtain ⟨J,rj,jt⟩ : P d := Nat.findGreatest_of_ne_zero (P:=P) (n:=W.length) rfl pos.ne'
  exact ⟨_,_,rj,jt,top rj jt upper⟩

end Burnside253.Paths.Track.Orbit
end

-- Burnside253/OrbitIndex
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Choosing the optional endpoints of a periodic block. -/
namespace Burnside253.Paths.Track.Orbit
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich Label span)
variable {m n k N l v d q r i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {F : Roots (Fin m × Bool)} {L R a Z W : Wd m} {X : Config m} {p : ℕ → ℕ}
    {I J K : Span}

structure Loop (F : Roots (Fin m × Bool)) (W : Wd m) (l v : ℕ) : Prop extends Slide W l v where
  short : ∀ q I, Rich F W q I → I.start ≤ l+2*v → I.stop < l+4*v

theorem loop (ha : NewFree T a) (old : X.w ∈ T.Can k)
    (ex : X.w = L++ten a++R) : Loop (nextRoots T hn) X.w L.length a.length := by
  refine ⟨slide ha ex,?_⟩
  intro q I ri early
  have := raw_stop (d:=10) ha old ⟨L,R,ex.symm⟩ ex ri early (by omega)
  omega

namespace Loop
variable (w : Loop F W l v)
include w

theorem admit (ri : Rich F W q I) (it : inner l v I) (phase : Phase F W l v q I) :
    LightL F W q I ∨ LightR F W q I := by
  have pos := w.pos
  rcases le_or_gt I.start (l+2*v) with le|gt
  · have cap := w.short q I ri le
    obtain ⟨J,rj,jt,st,wd⟩ := w.next ri it (by omega)
    have size : J.stop = I.stop+v := by unfold Span.stop;omega
    obtain ⟨K,rk,kt,sk,wk⟩ := w.next rj jt (by omega)
    have ej := (phase.same st wd).core rj jt
      ⟨⟨_,_,ri,it.1,by omega⟩,⟨_,_,rk,by omega,kt.2⟩⟩
    have high : l+v < J.start := by have := it.1;omega
    have s : J.start+l = I.start+(l+v) := by omega
    right
    rcases ej with full|low
    · exact .inl (w.block.symm.marked full high (by omega) s wd)
    right
    exact w.block.symm.low_right high (by omega) s wd rj
      (fun _ _ b r => (low _ _ b r).2) ⟨_,_,rj,by omega,by omega⟩
  obtain ⟨J,rj,jt,st,wd⟩ := w.prev ri it (by omega)
  obtain ⟨K,rk,kt,sk,wk⟩ := w.prev rj jt (by omega)
  have ej := (phase.prev st wd).core rj jt
    ⟨⟨_,_,rk,kt.1,by omega⟩,⟨_,_,ri,by omega,it.2⟩⟩
  have cap : J.stop < l+(10*v-v) := by unfold inner Span.stop at *;omega
  have s : J.start+(l+v) = I.start+l := by omega
  left
  rcases ej with full|low
  · exact .inl (w.block.marked full jt.1 cap s wd.symm)
  right
  exact w.block.low_left jt.1 cap s wd.symm rj (fun _ _ b r => (low _ _ b r).1)
    ⟨_,_,rj,by omega,by omega⟩

end Loop

def Site (F : Roots (Fin m × Bool)) (p : ℕ → ℕ) (X : Config m) (N l v i : ℕ) : Prop :=
  On N i ∧ inner l v (X.s i) ∧ Phase F X.w l v (p i) (X.s i)

structure Atlas (ix : Index F N p X) (l v : ℕ) : Prop where
  loop : Loop F X.w l v
  chosen : ix.Chosen (select F X.w l v)

namespace Atlas
variable {ix : Index F N p X} (atlas : Atlas ix l v)
include atlas

theorem find (ri : Rich F X.w q I) (it : inner l v I) (phase : Phase F X.w l v q I) :
    ∃ j, Site F p X N l v j ∧ X.s j = I ∧ p j = q := by
  have allow := atlas.loop.admit ri it phase
  obtain ⟨z,m,rfl,rfl⟩ := ri.hit
  have good : Anchors.Admissible F X.w z :=
    allow.elim (fun e => (Anchors.left _ _).sound _ (Anchors.left_iff.mpr e))
      (fun e => (Anchors.right _ _).sound _ (Anchors.right_iff.mpr e))
  obtain ⟨j,on,s,w⟩ := atlas.chosen.covers _ m (.inr ⟨good,it,phase⟩)
  exact ⟨_,⟨on,by rw [s];exact it,by rw [s,w];exact phase⟩,s,w⟩

theorem exists_site (ri : Rich F X.w q I) (it : inner l v I) :
    ∃ j, Site F p X N l v j := by
  obtain ⟨r,J,rj,jt,phase⟩ := has_phase ri it
  obtain ⟨j,s,_,_⟩ := atlas.find rj jt phase
  exact ⟨_,s⟩

theorem complete (on : On N i) (it : inner l v (X.s i)) (pad : OpenAt F X.w l v (X.s i)) :
    Site F p X N l v i := by
  refine ⟨on,it,?_⟩
  obtain ⟨z,m,e,q,required|other⟩ := atlas.chosen.picked _ on
  · apply atlas.loop.spread (ix.rich45 on) it _ pad
    rw [e,q]
    rcases required with full|⟨low,low'⟩
    · exact .inl full
    exact merge (Anchors.left_iff.mp (.inr low)) (Anchors.right_iff.mp (.inr low'))
  rw [e,q]
  exact other.2.2

theorem next (si : Site F p X N l v i) (room : (X.s i).stop+v < l+10*v) :
    ∃ j, Site F p X N l v j ∧ (X.s j).start = (X.s i).start+v ∧
      (X.s j).width = (X.s i).width ∧ p j = p i := by
  obtain ⟨J,rj,jt,s,w⟩ := atlas.loop.next (ix.rich45 si.1) si.2.1 room
  obtain ⟨j,hj,e,pe⟩ := atlas.find rj jt (si.2.2.same s w)
  exact ⟨_,hj,by rw [e,s],by rw [e,w],pe⟩

theorem prev (sj : Site F p X N l v j) (room : l+v < (X.s j).start) :
    ∃ i, Site F p X N l v i ∧ (X.s j).start = (X.s i).start+v ∧
      (X.s j).width = (X.s i).width ∧ p j = p i := by
  obtain ⟨I,ri,it,s,w⟩ := atlas.loop.prev (ix.rich45 sj.1) sj.2.1 room
  obtain ⟨i,hi,e,pe⟩ := atlas.find ri it (sj.2.2.prev s w)
  exact ⟨_,hi,by rw [e,s],by rw [e,w],pe.symm⟩

theorem between {t u : ℕ} (st : Site F p X N l v t) (su : Site F p X N l v u)
    (lo : t < i) (hi : i < u) :
    inner l v (X.s i) ∧ OpenAt F X.w l v (X.s i) := by
  have on : On N i := ⟨st.1.1.trans lo,hi.le.trans su.1.2⟩
  have left := (ix.strict st.1 on lo).1
  obtain ⟨right,fin⟩ := ix.strict on su.1 hi
  exact ⟨⟨st.2.1.1.trans left,fin.trans su.2.1.2⟩,
    ⟨_,_,ix.rich45 st.1,st.2.1.1,left⟩,⟨_,_,ix.rich45 su.1,right,su.2.1.2⟩⟩

theorem interval (found : ∃ i, Site F p X N l v i) :
    ∃ t u, Site F p X N l v t ∧ Site F p X N l v u ∧
      (∀ i, Site F p X N l v i ↔ t ≤ i ∧ i ≤ u) ∧
      (∀ i, t < i → i < u → Essential F X.w (p i) (X.s i)) := by
  classical
  let P := Site F p X N l v
  let t := Nat.find found
  let u := Nat.findGreatest P N
  have low (i) (si : P i) : t ≤ i := Nat.find_min' found si
  have high (i) (si : P i) : i ≤ u := by
    by_contra! lt
    exact Nat.findGreatest_is_greatest (P:=P) lt si.1.2 si
  have st : P t := Nat.find_spec found
  have su : P u :=
    Nat.findGreatest_of_ne_zero (P:=P) (n:=N) rfl (st.1.1.trans_le (high _ st)).ne'
  have core (i) (l : t < i) (r : i < u) := atlas.between st su l r
  have site (i) (l : t < i) (r : i < u) : P i :=
    atlas.complete ⟨st.1.1.trans l,r.le.trans su.1.2⟩ (core _ l r).1 (core _ l r).2
  refine ⟨t,u,st,su,?_,?_⟩
  · intro i
    refine ⟨fun si => ⟨low _ si,high _ si⟩,?_⟩
    rintro ⟨l,r⟩
    rcases l.eq_or_lt with rfl|lt
    · exact st
    rcases r.eq_or_lt with rfl|gt
    · exact su
    exact site _ lt gt
  intro i lt gt
  have h := site i lt gt
  exact h.2.2.core (ix.rich45 h.1) h.2.1 (core _ lt gt).2

end Atlas
#print axioms Atlas.interval
end Burnside253.Paths.Track.Orbit
end

-- Burnside253/NextStrict
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The exact interval of strict sites of the output list.  Translation
by one word period is a constant index shift over the whole interval. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
variable {m n k N t u i j e r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {L R a : Wd m} {X : Config m} {p : ℕ → ℕ} {A : Chain}
    {g : Cube T (withRoots T) hn N p X} {F : Roots (Fin m × Bool)}

def InsideTen (X : Config m) (N l v i : ℕ) : Prop :=
  On N i ∧ l < (X.s i).start ∧ (X.s i).stop < l+10*v

structure StrictSites (X : Config m) (N l v t u : ℕ) : Prop where
  first : InsideTen X N l v t
  last : InsideTen X N l v u
  range : ∀ j, t ≤ j ∧ j ≤ u → InsideTen X N l v j
  lo : (X.s t).start ≤ l+v
  hi : l+10*v ≤ (X.s u).stop+v

namespace Index
variable (ix : Index F N p X)
include ix

theorem gap31 (hi : On N i) (hj : On N j) (he : On N e)
    (ij : i < j) (je : j < e) :
    (X.s i).stop + 25*p j < (X.s e).start := by
  have bar (s) (hs : On N s) : Bar F X.w (p s) (X.s s) := by
    obtain ⟨_,hit,h,w⟩ := ix.label hs
    rw [h,w]
    exact Square.marked_bar hit
  obtain ⟨_,x,cx,_,rx⟩ := bar i hi
  obtain ⟨_,z,cz,_,rz⟩ := bar e he
  obtain ⟨y,cy,py,ry,rhy⟩ := ix.rich45 hj
  have good : Marks.Good _ _ ⟨y,(X.s j).start,(X.s j).stop⟩ := ⟨cy,ry,rhy⟩
  obtain ⟨a,h₁,h₂,c⟩ := rhy
  obtain ⟨al,ar⟩ := ix.strict hi hj ij
  obtain ⟨bl,br⟩ := ix.strict hj he je
  have l : (X.s i).stop < a + 10*y.p := good.before cx rx al ar h₁ c
  have r : a + 35*y.p < (X.s e).start := good.after cz rz bl br h₂ c
  omega

end Index
end Burnside253.Paths.Track
end

-- Burnside253/NextShift
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The same shift on a maximal block can be read in either direction. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
variable {m n k N t u i j e r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {L R a : Wd m} {X : Config m} {p : ℕ → ℕ} {A : Chain}
    {g : Cube T (withRoots T) hn N p X} {F : Roots (Fin m × Bool)}

structure StrictShift (X : Config m) (p : ℕ → ℕ) (N l v t u r : ℕ) : Prop
    extends StrictSites X N l v t u where
  pos : 0 < r
  room : t+r ≤ u
  move : ∀ j, t ≤ j → j+r ≤ u → (X.s (j+r)).start = (X.s j).start+v ∧
    (X.s (j+r)).width = (X.s j).width ∧ p (j+r) = p j
  enough : ∀ j, t ≤ j → j ≤ u → (X.s j).stop+v < l+10*v → j+r ≤ u

  early : ∀ j, t ≤ j → j < t+r → (X.s j).start ≤ l+v

end Burnside253.Paths.Track
end

-- Burnside253/NextShiftBlock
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

theorem Records.period_range (h : Records g A) (ex : X.w = L++ten a++R)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ht : 0 < t) (hr : 0 < r)
    (inside : ∀ j, t ≤ j → j ≤ u → InsideTen X N L.length a.length j)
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
    apply h.three_entry (q:=10) ex _ tg
    intro b hb
    have m := inside (j-1+b) (by omega) (by omega)
    have v := inside (j-1+b+r) (by omega) (by omega)
    have mov := move (j-1+b) (by omega) (by omega)
    exact ⟨m.1,v.1,m.2.1,v.2.2,mov.1,mov.2.symm⟩

namespace StrictShift
variable (s : StrictShift X p N L.length a.length t u r)
    (ex : X.w = L++ten a++R)
include s ex

theorem block (h : Records g A)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j) :
    Incoming.Repeated A t u r :=
  h.period_range ex tg s.first.1.1 s.pos (fun j l d => (s.range j) ⟨l,d⟩)
    (fun j l d => ⟨(s.move j l d).1,(s.move j l d).2.2⟩)

variable {Y : Config m} {q : ℕ → ℕ} {f : Cube T (withRoots T) hn N q Y}


theorem mirror_inside (base : Reflected N p q X Y)
    (lo : N+1-u ≤ j) (hi : j ≤ N+1-t) :
    InsideTen Y N (invRev R).length (invRev a).length j := by
  have st := s.first.1.1
  have en := s.last.1.2
  have v := (s.range (N+1-j)) ⟨by omega,by omega⟩
  have len : X.w.length = L.length+10*a.length+R.length := by
    rw [ex,List.length_append,List.length_append,ten,length_flatten_replicate]
  have l := v.2.1
  have d := v.2.2
  have b := base.start v.1
  have c := base.stop v.1 (by omega)
  rw [show N+1-(N+1-j)=j by omega] at b c
  unfold InsideTen On
  rw [b,c,FreeGroup.invRev_length,FreeGroup.invRev_length]
  unfold Span.stop at d ⊢
  omega

theorem mirror_block (base : Reflected N p q X Y) (hf : Records f A)
    (tf : ∀ j, live A j → (entry A j).tie = f.priority listCode j) :
    Incoming.Repeated A (N+1-u) (N+1-t) r := by
  have eq : Y.w = invRev R++ten (invRev a)++invRev L := by
    simp only [base.word,ex,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have st := s.first.1.1
  have en := s.last.1.2
  apply hf.period_range eq tf (by omega) s.pos (fun _ => s.mirror_inside ex base)
  intro j lo hi
  let b := N+1-(j+r)
  have l : t ≤ b := by unfold b;omega
  have d : b+r ≤ u := by unfold b;omega
  obtain ⟨start,width,per⟩ := s.move b l d
  have v := (s.range b) ⟨l,by omega⟩
  have w := (s.range (b+r)) ⟨by omega,d⟩
  have right := v.2.2
  have bound := w.2.2
  have len : X.w.length = L.length+10*a.length+R.length := by
    rw [ex,List.length_append,List.length_append,ten,length_flatten_replicate]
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

end StrictShift
end Burnside253.Paths.Track
end

-- Burnside253/NextShiftCount
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A single phase gives eight occurrences. At least two phases
force nine occurrences of every phase. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
variable {m n k N t u i j e r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {L R a : Wd m} {X : Config m} {p : ℕ → ℕ} {A : Chain}
    {g : Cube T (withRoots T) hn N p X} {F : Roots (Fin m × Bool)}

namespace StrictShift
variable (s : StrictShift X p N L.length a.length t u r)
include s

theorem advance (l : t ≤ j) (d : j ≤ u) (b : ℕ)
    (en : (X.s j).stop+b*a.length < L.length+10*a.length) :
    j+b*r ≤ u ∧ (X.s (j+b*r)).stop = (X.s j).stop+b*a.length := by
  induction b with
  | zero => simpa
  | succ b ih =>
    rw [Nat.succ_mul] at en
    obtain ⟨h,e⟩ := ih (by omega)
    have enough := s.enough _ (by omega) h (by omega)
    obtain ⟨st,w,_⟩ := s.move _ (by omega) enough
    rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc]
    refine ⟨enough,?_⟩
    unfold Span.stop at e ⊢
    omega

variable (ix : Index (nextRoots T hn) N p X)
    (ha : NewFree T a) (old : X.w ∈ T.Can k) (ex : X.w = L++ten a++R)
include ix ha old ex

theorem eight : t+7*r ≤ u := by
  have b := s.first
  have stop := ix.stop_in_power (d:=10) (z:=a.length) ha old ⟨L,R,ex.symm⟩ ex
    b.1 s.lo (by omega)
  exact (s.advance le_rfl ((Nat.le_add_right t r).trans s.room) 7 (by omega)).1

theorem nine (many : 2 ≤ r) : t+9*r ≤ u+1 := by
  let j := t+r-1
  have left : t ≤ j := by unfold j;omega
  have mid : j < t+r := by unfold j;omega
  have right := mid.le.trans s.room
  have b := (s.range j) ⟨left,right⟩
  have lo := b.2.1
  have en := b.2.2
  have early := s.early j left mid
  have cap := ix.stop_in_power (d:=10) (z:=a.length) ha old ⟨L,R,ex.symm⟩ ex
    b.1 early (by omega)
  have nxt := s.enough _ left right (by omega)
  have after := ((s.range (j+r)) ⟨by omega,nxt⟩).1
  have bet := ((s.range (j+1)) ⟨by omega,by omega⟩).1
  have gap := ix.gap31 b.1 bet after (by omega) (by omega)
  have mov := (s.move j left nxt).1
  have extra := (s.advance left right 8 (by omega)).1
  unfold j at extra
  omega

end StrictShift

end Burnside253.Paths.Track
end

-- Burnside253/OrbitPositions
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The retained phases form an interval with a common index shift. -/
namespace Burnside253.Paths.Track.Orbit
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich Label span)
variable {m n k N l v d q r i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {F : Roots (Fin m × Bool)} {L R a Z W : Wd m} {X : Config m} {p : ℕ → ℕ}
    {I J K : Span}

namespace Atlas
variable {ix : Index F N p X} (atlas : Atlas ix l v)
include atlas

theorem positions (found : ∃ i, Site F p X N l v i) :
    ∃ t u r, StrictShift X p N l v t u r ∧
      ∀ i, t < i → i < u → Essential F X.w (p i) (X.s i) := by
  obtain ⟨t,u,st,su,sites,core⟩ := atlas.interval found
  have pos := atlas.loop.pos
  have first := st.2.1
  have last := su.2.1
  have lo : (X.s t).start ≤ l+v := by
    by_contra! gt
    obtain ⟨i,si,e,_,_⟩ := atlas.prev st gt
    have := (ix.le_start st.1 si.1).mp ((sites _).mp si).1
    omega
  have hi : l+10*v ≤ (X.s u).stop+v := by
    by_contra! gt
    obtain ⟨i,si,e,_,_⟩ := atlas.next su gt
    have := (ix.le_start si.1 su.1).mp ((sites _).mp si).2
    omega
  have inside (j) (inRange : t ≤ j ∧ j ≤ u) : InsideTen X N l v j := by
    have h := (sites _).mpr inRange
    exact ⟨h.1,h.2.1⟩
  have start : StrictSites X N l v t u :=
    ⟨⟨st.1,first⟩,⟨su.1,last⟩,inside,lo,hi⟩
  have top := atlas.loop.short _ _ (ix.rich45 st.1) (by omega)
  obtain ⟨b,sb,bs,bw,bp⟩ := atlas.next st (by omega)
  have tb : t < b := by
    by_contra! le
    have := (ix.le_start sb.1 st.1).mp le
    omega
  have bu := ((sites _).mp sb).2
  have base := first.1
  have late := (ix.le_start sb.1 su.1).mp bu
  obtain ⟨c,sc,us,uw,up⟩ := atlas.prev su (by omega)
  obtain ⟨tc,cu⟩ := (sites _).mp sc
  let r := b-t
  have valid (j) (a : t ≤ j) (d : j ≤ u) := (sites j).mpr ⟨a,d⟩
  have fwd (j) (a : t ≤ j) (d : j ≤ c) :
      ∃ z, b ≤ z ∧ z ≤ u ∧ (X.s z).start = (X.s j).start+v := by
    have sj := valid j a (by omega)
    have en := ix.le_stop sj.1 sc.1 d
    have cap : (X.s j).stop+v < l+10*v := by
      have := last.2
      unfold Span.stop at en this ⊢
      omega
    obtain ⟨z,sz,e,_,_⟩ := atlas.next sj cap
    have := (ix.le_start st.1 sj.1).mp a
    exact ⟨z,(ix.le_start sb.1 sz.1).mpr (by omega),((sites _).mp sz).2,e⟩
  have back (z) (a : b ≤ z) (d : z ≤ u) :
      ∃ j, t ≤ j ∧ j ≤ c ∧ (X.s z).start = (X.s j).start+v := by
    have sz := valid z (by omega) d
    have := (ix.le_start sb.1 sz.1).mp a
    obtain ⟨j,sj,e,_,_⟩ := atlas.prev sz (by omega)
    have := (ix.le_start sz.1 su.1).mp d
    exact ⟨j,((sites _).mp sj).1,(ix.le_start sj.1 sc.1).mpr (by omega),e⟩
  have move (j) (a : t ≤ j) (d : j ≤ c) : b ≤ j+r ∧ j+r ≤ u ∧
      (X.s (j+r)).start = (X.s j).start+v :=
    shift_indices (f:=fun t => (X.s t).start) tb.le cu
      (fun x y l r l' r' => ix.le_start (valid _ l r).1 (valid _ l' r').1)
      bs fwd back a d
  have endp : c+r = u := by
    obtain ⟨l,r,e⟩ := move c tc le_rfl
    exact le_antisymm r ((ix.le_start su.1 (valid _ (by omega) r).1).mpr (us.trans e.symm).le)
  have size : t+r = b := Nat.add_sub_of_le tb.le
  refine ⟨t,u,r,⟨start,by omega,by omega,?_,?_,?_⟩,core⟩
  · intro j a d
    obtain ⟨l,e,s⟩ := move j a (by omega)
    have sj := valid j a (by omega)
    have sh := valid (j+r) (by omega) e
    have z := sj.2.1.1
    obtain ⟨i,si,eq,w,p⟩ := atlas.prev sh (by omega)
    have ij := (ix.le_start si.1 sj.1).mpr (by omega)
    have ji := (ix.le_start sj.1 si.1).mpr (by omega)
    obtain rfl : i=j := le_antisymm ij ji
    exact ⟨s,w,p⟩
  · intro j a d cap
    obtain ⟨z,sz,e,_,_⟩ := atlas.next (valid _ a d) cap
    have zu := (ix.le_start sz.1 su.1).mp ((sites _).mp sz).2
    have := (ix.le_start (valid _ a d).1 sc.1).mpr (by omega)
    omega
  intro j a d
  have sj := valid j a (by omega)
  have cmp := (ix.strict sj.1 sb.1 (by omega)).1
  by_contra! bad
  obtain ⟨i,si,e,_,_⟩ := atlas.prev sj bad
  have := (ix.le_start st.1 si.1).mp ((sites _).mp si).1
  omega

theorem shift (ri : Rich F X.w q I) (it : inner l v I) :
    ∃ t u r, StrictShift X p N l v t u r ∧
      ∀ i, t < i → i < u → Essential F X.w (p i) (X.s i) :=
  atlas.positions (atlas.exists_site ri it)

end Atlas

open Burnside253.Step (withRoots)
open Descending (Chain live entry)

theorem chart (lb : 144 ≤ n) (fl : Flexible T hn W)
    (ha : NewFree T a) (ex : W = L++ten a++R) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m) (A : Chain)
      (g : Cube T (withRoots T) hn N p O) (ix : Index (nextRoots T hn) N p O),
      O.w = W ∧ Records g A ∧
      (∀ i, live A i → (entry A i).tie = g.priority listCode i) ∧
      Atlas ix L.length a.length := by
  obtain ⟨N,p,O,rfl,v,ix,choose⟩ := initial_policy lb fl (policy _ _ L.length a.length)
  let g := Cube.make (Track.rules (D:=withRoots T) rfl) v
  obtain ⟨A,h,tg⟩ := g.frames ix (g.priority listCode)
  exact ⟨_,_,_,_,g,ix,rfl,h,tg,loop ha fl.1 ex,choose⟩

#print axioms Atlas.shift
#print axioms chart
end Burnside253.Paths.Track.Orbit
end
