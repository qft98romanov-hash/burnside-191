module
public import Stage15
public import Stage16
public import Stage17
public import Stage20
public import Stage21
public import Stage23
public import Stage24
public import Stage27
public import Stage28
public import Stage32

@[expose] public section

-- Burnside253/NextInnerCount
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! Active images in the open interval. An actual active image forces
at least six other readings which are not active images, including
the blocking letters on both sides of each reading. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


open Descending (State)
open Square (Span Bar)

def innerTurns (N : ℕ) (H : Config m) (x : State) (q d : ℕ) :=
  (active N x).filter (fun i => q < (H.s i).start ∧ (H.s i).stop < q+10*d)

theorem mem_innerTurns {x : State} {H : Config m} {q d : ℕ} :
    i ∈ innerTurns N H x q d ↔ InsideTen H N q d i ∧ x i = true := by
  simp only [innerTurns,Finset.mem_filter,mem_active,InsideTen]
  tauto

end Burnside253.Paths.Track
end

-- Burnside253/ClearTight
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! A turned image without thirty clean periods has two active neighbours.
Neither adjacent open interval contains a full current tenth power. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


def NoDoor (T : TowerFull m n 10 0 (k : ℕ∞)) (Y : Config m) (i j : ℕ) : Prop :=
  ∀ P a Q, Y.w = P++ten a++Q → Selection.Root T k a →
    (Y.s i).stop ≤ P.length → (P++ten a).length ≤ (Y.s j).start → False

namespace Cube
variable (g : Cube T D one N p O)


def Broad (g : Cube T D one N p O) (x : State) (i : ℕ) : Prop :=
  30*p i < ((g.v x).s i).width ∧ g.mark x i 30

private theorem fifty {p q v : ℕ} {A B : Wd m} {I I' J J' : Span}
    (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (before : Bar (nextRoots T one) A p I) (after : Bar (nextRoots T one) B p I')
    (lt : I.start < J.start) (keep : Front p v A B I I') (big : 51*p ≤ I.width) :
    Marked (nextRoots T one) B p I' 30 := by
  have old := (ed.bars sel one).1
  have h : Marked (nextRoots T one) A p I (30+20) := Marked.of_long before big
  apply h.pay_front after old lt keep.same (Marked.take_prefix keep.full keep.same)
  have := (before.contact old lt).1
  exact (ed.loss_left sel before after keep.same (by omega)).le

private theorem copy_flat30 (hi : On N i) (x : State) (j : ℕ) (ne : i ≠ j)
    (eq : g.w (Function.update x j false) i = g.w x i)
    (mark : g.mark (Function.update x j false) i 30) : g.mark x i 30 := by
  by_cases hj : On N j
  swap
  · have e : g.v (Function.update x j false) = g.v x := by
      apply g.agree
      intro u hu
      exact Function.update_of_ne (by rintro rfl;contradiction) ..
    unfold Cube.mark at *
    rwa [e] at mark
  cases bit : x j
  · rwa [←bit,Function.update_eq_self] at mark
  have step := g.pair hj x
  rw [←bit,Function.update_eq_self] at step
  have old := (g.valid (Function.update x j false)).bar _ hi
  have now := (g.valid x).bar _ hi
  rcases lt_or_gt_of_ne ne with lt|gt
  · have h := step.left _ hi lt
    exact Marked.copy_front mark now h.same (Marked.take_prefix h.full h.same)
      (by have := old.1;omega) eq.le
  · have h := step.right _ hi gt
    have rev := Marked.mirror mark (by decide) (old.mirror g.rules.selected)
    exact Marked.unmirror now (by decide)
      (rev.copy_front (now.mirror g.rules.selected) (Front.same h)
        (Marked.take_prefix (Front.full h) (Front.same h))
        (by rw [Square.Span.width_reflect];have := old.1;omega) eq.le)

theorem beside_strict (on : On N i) (own : x i = true) (no : j ∉ active N x)
    (near : i+1 = j ∨ j+1 = i) : g.Broad x i := by
  have pos := on.1
  have pd := (g.pin_start.bar _ on).pos
  have aux (r : ℕ) (ar : r ∈ active N x) (nr : i+1 = r ∨ r+1 = i)
      (lr : j ≠ r) : g.Broad x i := by
    obtain ⟨hr,bit⟩ := mem_active.mp ar
    have cap : OverlapCap (nextRoots T one).family (p i) (p r) (11*p i-1) := by
      intro z w s u hz hw pz pw ne mt
      have := (overlap hz hw ne mt).1
      omega
    have e := g.pair hr x
    rw [←bit,Function.update_eq_self] at e
    have step := (e.near i on nr).edit g.rules.selected
    have cost := step.exact_cost pd cap
    have old := (g.valid (Function.update x r false)).turned _ on (mem_active.mpr ⟨on, by rwa [Function.update_of_ne (show i ≠ r by omega)]⟩)
    have pre : i-1 ∉ (active N x).erase r := by
      simp only [Finset.mem_erase]; rintro ⟨ne,in'⟩
      exact no (by rwa [show j = i-1 by omega])
    have post : i+1 ∉ (active N x).erase r := by
      simp only [Finset.mem_erase]; rintro ⟨ne,in'⟩
      exact no (by rwa [show j = i+1 by omega])
    rw [active_minus,debt,ite_eq_right pre,ite_eq_right post] at old
    refine ⟨by omega,?_⟩
    have bar := (g.valid (Function.update x r false)).bar _ on
    have now := (g.valid x).bar _ on
    rcases lt_or_gt_of_ne (by omega : i ≠ r) with lt|gt
    · exact fifty e.side g.rules.selected bar now ((g.valid _).lt _ _ on hr lt)
        (e.left _ on lt) (by omega)
    apply Marked.unmirror now (by decide)
    have other := (g.valid (Function.update x r false)).bar _ hr
    exact fifty (e.side.mirror g.rules.selected) g.rules.selected (bar.mirror g.rules.selected)
      (now.mirror g.rules.selected) ((Marked.reflect_lt other bar).mpr ((g.valid _).lt _ _ hr on gt))
      (e.right _ on gt) (by rw [Span.width_reflect];omega)
  by_cases pre : i-1 ∈ active N x
  · exact aux _ pre (.inr (by omega)) (by rintro rfl;contradiction)
  by_cases post : i+1 ∈ active N x
  · exact aux _ post (.inl rfl) (by rintro rfl;contradiction)
  have lo := (g.valid x).turned _ on (mem_active.mpr ⟨on,own⟩)
  rw [debt,ite_eq_right pre,ite_eq_right post] at lo
  exact ⟨by omega,Marked.of_long ((g.valid x).bar _ on) (by omega)⟩

theorem small_neighbors (on : On N i) (own : x i = true) (tiny : ¬g.Broad x i) :
    i-1 ∈ active N x ∧ i+1 ∈ active N x := by
  have pos := on.1
  exact ⟨Classical.byContradiction fun no => tiny (g.beside_strict on own no (.inr (by omega))),
    Classical.byContradiction fun no => tiny (g.beside_strict on own no (.inl rfl))⟩

theorem tiny_door (on : On N i) (own : x i = true) (tiny : ¬g.Broad x i) :
    NoDoor T (g.v x) (i-1) i ∧ NoDoor T (g.v x) i (i+1) := by
  have pos := on.1
  obtain ⟨prev,nxt⟩ := g.small_neighbors on own tiny
  have val := (g.valid x).toOrdered
  constructor
  · intro P a Q eq root start stop
    obtain ⟨on',bit⟩ := mem_active.mp prev
    have e := g.pair on' x
    rw [←bit,Function.update_eq_self] at e
    have old := g.valid (Function.update x (i-1) false)
    have bound := g.beside_strict (x:=Function.update x (i-1) false) (j:=i-1) on (by rwa [Function.update_of_ne (by omega)]) (by rw [active_minus];simp) (.inr (by omega))
    have fix := congrArg Span.width
      (e.output_shield g.rules.selected old.toOrdered val on (by omega) eq root start stop)
    simp only [Span.width_reflect] at fix
    exact tiny ⟨by have := bound.1;omega,g.copy_flat30 on x _ (by omega) fix bound.2⟩
  · intro P a Q eq root start stop
    obtain ⟨on',bit⟩ := mem_active.mp nxt
    have e := g.pair on' x
    rw [←bit,Function.update_eq_self] at e
    have old := g.valid (Function.update x (i+1) false)
    have bound := g.beside_strict (x:=Function.update x (i+1) false) (j:=i+1) on (by rwa [Function.update_of_ne (by omega)]) (by rw [active_minus];simp) (.inl rfl)
    have keep := e.side.output_keep_before g.rules.selected eq root stop (val.bar _ on) start
    have fix := ((old.bar _ on).inject keep (e.left _ on (by omega)).same).1
    have fix := congrArg Span.width fix
    exact tiny ⟨by have := bound.1;omega,g.copy_flat30 on x _ (by omega) fix bound.2⟩

theorem near_lower (hi : On N i) (hj : On N j)
    (near : i+1=j ∨ j+1=i) (cheap : p j ≤ p i) (own : x i = true) (bit : x j = true) :
    18*p i < g.w x i := by
  have cap : OverlapCap (nextRoots T one).family (p i) (p j) (2*p i-1) := by
    intro z w s u hz hw pz pw ne mt
    have := (overlap hz hw ne mt).2.1
    omega
  have e := g.pair hj x
  rw [←bit,Function.update_eq_self] at e
  have step := (e.near i hi near).edit g.rules.selected
  have cost := step.exact_cost (g.pin_start.bar _ hi).pos cap
  have next := g.beside_strict (x:=Function.update x j false) hi (by rw [Function.update_of_ne (show i ≠ j by omega),own])
    (j:=j) (by rw [active_minus];simp) near
  have := (g.pin_start.bar _ hi).pos
  have := next.1
  unfold w
  omega

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/ClearTicks
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! An ordered list of eight translations with intact blockers. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


structure EightRuns (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (Y : Config m) (q s a d B : ℕ) : Prop where
  pos : 0 < d
  wide : 11*d ≤ B
  step : B < s+d
  copies : ∀ j, j < 8 → q < a+j*s ∧ a+j*s+B < q+10*s ∧
    Bar (nextRoots T one) Y.w d ⟨a+j*s,B⟩

theorem Cube.turned_width (g : Cube T D one N p O) (hi : On N i) (bit : x i = true) :
    11*p i ≤ ((g.v x).s i).width := by
  have step := ((g.pair hi x).side.cost g.rules.selected).1
  rw [←bit, Function.update_eq_self] at step
  have v := g.valid (Function.update x i false)
  have room := v.reserve.turn_room v.toOrdered hi (by rw [active_minus];simp)
  omega

theorem eight_runs (hw : Primitive W) (eq : Y.w = F++ten W++G)
    (bar : Bar (nextRoots T one) Y.w d (Y.s i))
    (inside : InsideTen Y N F.length W.length i) (enough : 11*d ≤ (Y.s i).width) :
    ∃ a, EightRuns T one Y F.length W.length a d (Y.s i).width := by
  obtain ⟨v,pv,read⟩ := ten_reads hw F G
  unfold ten at eq
  rw [←eq,←pv] at read
  obtain ⟨big,y,cur,py,run⟩ := bar
  have endp := inside.2.2
  rw [←pv] at endp
  have fit := run_fit read run inside.2.1 endp
  have pos := y.pos
  obtain ⟨a,_,_,_,all⟩ := eight read cur run inside.2.1 endp (fit.2 (by omega))
  refine ⟨a,by omega,enough,by omega,?_⟩
  intro j hj
  obtain ⟨lo,hi,z,cz,pz,hz⟩ := all ⟨j,hj⟩
  rw [←pv]
  exact ⟨lo,hi,Bar.of_long enough cz (pz.trans py) hz⟩

set_option maxHeartbeats 800000 in
private theorem eight_marked30 {V y : Line (Fin m × Bool)}
    (block : Reads Y.w V q (q+10*V.p)) (cy : (nextRoots T one).family.current y)
    (run : Run Y.w y s (s+B)) (hl : q < s) (hr : s+B < q+10*V.p)
    (step : B < V.p+y.p)
    (cl : ∃ t, s ≤ t ∧ t+30*y.p ≤ s+B ∧ y.clean t) :
    ∃ a, EightRuns T one Y q V.p a y.p B ∧
      (∀ j, j < 8 → Marked (nextRoots T one) Y.w y.p ⟨a+j*V.p,B⟩ 30) := by
  obtain ⟨t,l,r,clean⟩ := cl
  let a₀ := q+1+(s-q-1)%V.p
  let k₀ := (s-q-1)/V.p
  have left₀ : q < a₀ := by unfold a₀; omega
  have right₀ : a₀ ≤ q+V.p := by
    have := Nat.mod_lt (s-q-1) V.pos
    unfold a₀; omega
  have rep : s = a₀+k₀*V.p := by
    have := Nat.mod_add_div' (s-q-1) V.p
    unfold a₀ k₀; omega
  have pos := y.pos
  obtain ⟨a,left,right,bf,trans⟩ : ∃ a, q < a ∧ a+8*V.p+11*y.p ≤ q+10*V.p ∧
      q+V.p+11*y.p ≤ a+B ∧ ∀ i, V.letter (a-1+i) = V.letter (a₀-1+i) := by
    by_cases ok : q+V.p+11*y.p ≤ a₀+B
    · exact ⟨a₀,left₀,by omega,ok,fun _ => rfl⟩
    exact ⟨a₀+V.p,by omega,by omega,by omega,fun i => by
      rw [show a₀+V.p-1+i=a₀-1+i+V.p by omega,V.periodic]⟩
  have inside (j : ℕ) (le : j ≤ 7) : q < a+j*V.p ∧ a+j*V.p+B < q+10*V.p := by
    have := Nat.mul_le_mul_right V.p le
    omega
  suffices all : ∀ j, j ≤ 7 → Marked (nextRoots T one) Y.w y.p ⟨a+j*V.p,B⟩ 30 by
    refine ⟨a,⟨pos,by omega,step,?_⟩,fun j hj => all j (by omega)⟩
    intro j hj
    obtain ⟨z,cz,pz,rz,_⟩ := all j (by omega)
    exact ⟨(inside j (by omega)).1,(inside j (by omega)).2,
      Bar.of_long (by dsimp;omega) cz pz rz⟩
  intro j hj
  obtain ⟨lo,hi⟩ := inside j hj
  obtain ⟨z,cz,pz,ez⟩ := (nextRoots T one).translate cy (s-1) (a+j*V.p-1)
  have copy (i : ℕ) (fit : i ≤ B+1) : Y.w[a+j*V.p-1+i]? = Y.w[s-1+i]? := by
    rw [block.at_pos _ (by omega) (by omega), block.at_pos _ (by omega) (by omega)]
    rw [show a+j*V.p-1+i = a-1+i+j*V.p by omega,
        show s-1+i = a₀-1+i+k₀*V.p by omega,
        periodic_add_mul V.periodic, periodic_add_mul V.periodic,trans]
  refine ⟨z,cz,pz,?_,a+j*V.p+(t-s),by dsimp;omega,by dsimp [Span.stop];omega,?_⟩
  · change Run Y.w z (a+j*V.p) (a+j*V.p+B)
    refine ⟨⟨by omega,by have := block.bound;omega,?_⟩,?_,?_⟩
    · intro i le lt
      let u := i-(a+j*V.p-1)
      have hu : a+j*V.p-1+u = i := by unfold u; omega
      have cp := copy u (by omega)
      rw [hu] at cp
      rw [cp,run.at_pos _ (by omega) (by omega),←hu,ez]
    · intro i h
      have cp := copy 0 (by omega)
      have letter := ez 0
      simp only [add_zero] at cp letter
      rw [show i=a+j*V.p-1 by omega,cp,letter]
      exact run.left _ (by omega)
    · have cp := copy (B+1) le_rfl
      have letter := ez (B+1)
      rw [show a+j*V.p-1+(B+1) = a+j*V.p+B by omega,
        show s-1+(B+1) = s+B by omega] at cp letter
      rw [cp,letter]
      exact run.right
  · apply (Line.clean_transfer pz (fun i => ?_)).mpr clean
    have lin := ez (t-s+1+i)
    rw [show s-1+(t-s+1+i)=t+i by omega,
      show a+j*V.p-1+(t-s+1+i)=a+j*V.p+(t-s)+i by omega] at lin
    exact lin



theorem eight_broad (hw : Primitive W) (eq : (g.v x).w = F++ten W++G)
    (inside : InsideTen (g.v x) N F.length W.length i) (wide : g.Broad x i) :
    ∃ a, EightRuns T one (g.v x) F.length W.length a (p i) ((g.v x).s i).width ∧
      (∀ j, j < 8 → Marked (nextRoots T one) (g.v x).w (p i)
        ⟨a+j*W.length,((g.v x).s i).width⟩ 30) := by
  obtain ⟨v,pv,read⟩ := ten_reads hw F G
  unfold ten at eq
  rw [←eq,←pv] at read
  have endp := inside.2.2
  rw [←pv] at endp
  obtain ⟨big,y,cur,py,run,cl⟩ := wide
  rw [←py] at cl big ⊢
  have fit := run_fit read run inside.2.1 endp
  rw [←pv]
  exact eight_marked30 read cur run inside.2.1 endp fit.1 cl

theorem NoDoor.narrow (closed : NoDoor T Y i j)
    (bar : Bar (nextRoots T one) Y.w d ⟨b,B⟩) (wide : 10*d ≤ B) :
    (Y.s i).stop + 10*d > b+B ∨ b+10*d > (Y.s j).start ∨
      (Y.s i).stop + 10*d > (Y.s j).start := by
  by_contra! room
  obtain ⟨P,r,Q,hr,pr,len,eq⟩ := Bridge.block
    (d:=(Y.s i).stop-b) (e:=0) bar (by dsimp;omega)
  dsimp only at len
  exact closed P r Q eq hr (by omega) (by rw [List.length_append,ten,length_flatten_replicate,pr];omega)

theorem NoDoor.short_pair (closed : NoDoor T Y i j)
    (lhs : Bar (nextRoots T one) Y.w h (Y.s i)) (rhs : Bar (nextRoots T one) Y.w r (Y.s j))
    (low : h ≤ d) (up : r ≤ d) (bar : Bar (nextRoots T one) Y.w d ⟨b,B⟩)
    (left : (Y.s i).start < b) (right : b < (Y.s j).start) : B < 14*d := by
  have early := lhs.order bar left
  have late := bar.order rhs right
  have wide := bar.1
  have block := closed.narrow bar (by dsimp at wide;omega)
  obtain ⟨_,z,cz,pz,run⟩ := bar
  obtain ⟨_,f,cf,pf,l⟩ := lhs
  obtain ⟨_,g,cg,pg,e⟩ := rhs
  have side := (l.ordered_overlap run cf cz left early).2.2.1
  have last := (run.ordered_overlap e cz cg right late).2.2.1
  dsimp [Span.stop] at side last block wide
  omega

theorem NoDoor.no_chain (closed : NoDoor T Y i j)
    (lhs : Bar (nextRoots T one) Y.w h (Y.s i)) (rhs : Bar (nextRoots T one) Y.w r (Y.s j))
    (first : Bar (nextRoots T one) Y.w d ⟨a,B⟩)
    (mid : Bar (nextRoots T one) Y.w d ⟨b,B⟩)
    (last : Bar (nextRoots T one) Y.w d ⟨c,B⟩)
    (left : (Y.s i).start < a) (right : c < (Y.s j).start)
    (big : 11*d ≤ B) (lo : a+10*d ≤ b) (up : b+11*d ≤ c) : False := by
  have wide : 11*d ≤ B := big
  have l := (lhs.contact first left).2
  have e := (last.contact rhs right).1
  simp only [Span.contact,Span.stop] at l e
  have block := closed.narrow mid (by omega)
  unfold Span.stop at block
  omega

namespace EightRuns
variable (run : EightRuns T one Y q s a d B)
include run

theorem space : 10*d < s := by
  have := run.wide
  have := run.step
  omega

theorem four (closed : NoDoor T Y i j)
    (lhs : Bar (nextRoots T one) Y.w h (Y.s i)) (rhs : Bar (nextRoots T one) Y.w r (Y.s j))
    (last : t+3 < 8)
    (left : (Y.s i).start < a+t*s) (right : a+(t+3)*s < (Y.s j).start) : False := by
  have sp := run.space
  apply closed.no_chain lhs rhs (run.copies t (by omega)).2.2
    (run.copies (t+1) (by omega)).2.2 (run.copies _ last).2.2 left right run.wide
  · rw [Nat.succ_mul t s];omega
  rw [Nat.succ_mul t s,Nat.add_mul t 3];omega

theorem three (closed : NoDoor T Y i j)
    (lhs : Bar (nextRoots T one) Y.w h (Y.s i)) (rhs : Bar (nextRoots T one) Y.w r (Y.s j))
    (last : t+2 < 8) (long : 18*d < B)
    (left : (Y.s i).start < a+t*s) (right : a+(t+2)*s < (Y.s j).start) : False := by
  have sp := run.step
  apply closed.no_chain lhs rhs (run.copies t (by omega)).2.2
    (run.copies (t+1) (by omega)).2.2 (run.copies _ last).2.2 left right run.wide
  · rw [Nat.succ_mul t s];omega
  rw [Nat.succ_mul t s,Nat.add_mul t 2];omega

end EightRuns
end Burnside253.Paths.Track
end

-- Burnside253/ClearSmall
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Among at most two internal turns there must be a reading of
thirty clean periods. The proof counts the available translated
positions directly against the neighbouring active images. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


namespace EightRuns
variable (run : EightRuns T one Y q s a d B)
    (ord : Ordered (nextRoots T one) N p Y)
include run ord

theorem beyond (src : InsideTen Y N q s i) (last : j ∈ active N x)
    (lt : i < j) (out : j ∉ innerTurns N Y x q s) :
    a+7*s < (Y.s j).start := by
  obtain ⟨hj,bit⟩ := mem_active.mp last
  obtain ⟨_,late,bar⟩ := run.copies 7 (by decide)
  have before := src.2.1.trans (ord.lt _ _ src.1 hj lt)
  have bound : q+10*s ≤ (Y.s j).stop := by
    by_contra! bad
    exact out (mem_innerTurns.mpr ⟨⟨hj,before,bad⟩,bit⟩)
  rcases lt_trichotomy (Y.s j).start (a+7*s) with low|eq|gt
  · have e : (Y.s j).stop < a+7*s+B := (ord.bar _ hj).order bar low
    omega
  · have e := ((ord.bar _ hj).inject bar eq).1
    rw [e] at bound
    exact (late.not_ge bound).elim
  exact gt

theorem preceding (src : InsideTen Y N q s i) (prev : j ∈ active N x)
    (lt : j < i) (out : j ∉ innerTurns N Y x q s) :
    (Y.s j).start < a+0*s := by
  obtain ⟨hj,bit⟩ := mem_active.mp prev
  have endp := ((ord.bar _ hj).order (ord.bar _ src.1)
    (ord.lt _ _ hj src.1 lt)).trans src.2.2
  by_contra! bad
  exact out (mem_innerTurns.mpr ⟨⟨hj,(run.copies 0 (by decide)).1.trans_le bad,endp⟩,bit⟩)

theorem no_single (mid : InsideTen Y N q s i)
    (prev : i-1 ∈ active N x) (nxt : i+1 ∈ active N x)
    (lp : i-1 ∉ innerTurns N Y x q s) (rp : i+1 ∉ innerTurns N Y x q s)
    (left : NoDoor T Y (i-1) i) (right : NoDoor T Y i (i+1)) : False := by
  have front := run.preceding ord mid prev (by have := mid.1.1;omega) lp
  have last := run.beyond ord mid nxt (by omega) rp
  have pos := run.space
  by_cases e : a+3*s < (Y.s i).start
  · exact run.four left (ord.bar _ (mem_active.mp prev).1) (ord.bar _ mid.1)
      (t:=0) (by decide) front e
  exact run.four right (ord.bar _ mid.1) (ord.bar _ (mem_active.mp nxt).1)
    (t:=4) (by decide) (by omega) last

theorem no_pair (first : InsideTen Y N q s i) (second : InsideTen Y N q s (i+1))
    (prev : i-1 ∈ active N x) (nxt : i+1+1 ∈ active N x)
    (lp : i-1 ∉ innerTurns N Y x q s) (rp : i+1+1 ∉ innerTurns N Y x q s)
    (left : NoDoor T Y (i-1) i) (mid : NoDoor T Y i (i+1))
    (right : NoDoor T Y (i+1) (i+1+1))
    (h₁ : p i ≤ d) (h₂ : p (i+1) ≤ d) (long : 18*d < B) : False := by
  have front := run.preceding ord first prev (by have := first.1.1;omega) lp
  have last := run.beyond ord second nxt (by omega) rp
  have pos := run.space
  by_cases e : a+2*s < (Y.s i).start
  · exact run.three left (ord.bar _ (mem_active.mp prev).1) (ord.bar _ first.1)
      (t:=0) (by decide) long front e
  by_cases f : (Y.s (i+1)).start < a+5*s
  · exact run.three right (ord.bar _ second.1) (ord.bar _ (mem_active.mp nxt).1)
      (t:=5) (by decide) long f last
  have := mid.short_pair (ord.bar _ first.1) (ord.bar _ second.1) h₁ h₂
    (run.copies 3 (by decide)).2.2 (by omega) (by omega)
  omega

end EightRuns

theorem Cube.inner_wide (g : Cube T D one N p O) (hw : Primitive W)
    (eq : (g.v x).w = F++ten W++G)
    (count : (innerTurns N (g.v x) x F.length W.length).card ≤ 2)
    (someTurn : (innerTurns N (g.v x) x F.length W.length).Nonempty) :
    ∃ j ∈ innerTurns N (g.v x) x F.length W.length, g.Broad x j := by
  by_contra! tiny
  let S := innerTurns N (g.v x) x F.length W.length
  let i := S.min' someTurn
  have hi : i ∈ S := S.min'_mem someTurn
  obtain ⟨first,bi⟩ := mem_innerTurns.mp hi
  have pos := first.1.1
  have lp : i-1 ∉ S := fun e => by have : i ≤ i-1 := S.min'_le _ e;omega
  have ord := (g.valid x).toOrdered
  have small := tiny i hi
  obtain ⟨prev,nxt⟩ := g.small_neighbors first.1 bi small
  obtain ⟨left,mid⟩ := g.tiny_door first.1 bi small
  obtain ⟨a,run⟩ := eight_runs hw eq (ord.bar _ first.1) first (g.turned_width first.1 bi)
  by_cases hj : i+1 ∈ S
  swap
  · exact run.no_single ord first prev nxt lp hj left mid

  have rp : i+1+1 ∉ S := by
    intro e
    have sub : ({i,i+1,i+1+1} : Finset ℕ) ⊆ S := by
      simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hi (And.intro hj e)
    have max := (Finset.card_le_card sub).trans count
    rw [Finset.card_insert_of_notMem (by simp <;> omega),Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton] at max
    omega
  obtain ⟨second,bj⟩ := mem_innerTurns.mp hj
  have short := tiny (i+1) hj
  have last := (g.small_neighbors second.1 bj short).2
  have right := (g.tiny_door second.1 bj short).2
  rcases le_total (p (i+1)) (p i) with le|le
  · have long := g.near_lower first.1 second.1 (.inl rfl) le bi bj
    exact run.no_pair ord first second prev last lp rp left mid right le_rfl le long
  have long := g.near_lower second.1 first.1 (.inr rfl) le bj bi
  obtain ⟨a',run'⟩ := eight_runs hw eq (ord.bar _ second.1) second (g.turned_width second.1 bj)
  exact run'.no_pair ord first second prev last lp rp left mid right le le_rfl long

end Burnside253.Paths.Track
end

-- Burnside253/ClearCorridor
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A whole range assigned to one cut in the active list. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


def Corridor (Y : Config m) (S : Finset ℕ) (j a b : ℕ) : Prop :=
  (∀ i ∈ S, i ≤ j → (Y.s i).start < a) ∧
  (∀ i ∈ S, j < i → b < (Y.s i).start)

theorem Corridor.sub {S : Finset ℕ} (h : Corridor Y S j a b)
    (left : a ≤ c) (right : r ≤ b) : Corridor Y S j c r :=
  ⟨fun i hi e => (h.1 i hi e).trans_le left, fun i hi e => right.trans_lt (h.2 i hi e)⟩

theorem Corridor.move {S : Finset ℕ} (h : Corridor Y S j a b)
    (same : ∀ i ∈ S, i ≤ j ↔ i ≤ r) : Corridor Y S r a b :=
  ⟨fun i hi e => h.1 i hi ((same i hi).mpr e),
    fun i hi e => h.2 i hi (by have := same i hi;omega)⟩

namespace Cube
variable (g : Cube T D one N p O)

theorem corridor_front (bar : Bar (nextRoots T one) (g.v x).w d ⟨a,B⟩)
    (gap : Corridor (g.v x) (active N x) j a a) (big : Marked (nextRoots T one) (g.v x).w d ⟨a,B⟩ 30) (src : j ∈ active N x) :
    (g.v (Function.update x (j+1) false)).s j = (g.v x).s j := by
  have hj := (mem_active.mp src).1
  by_cases h : j+1 ∈ active N x
  · obtain ⟨on,yes⟩ := mem_active.mp h
    have e := g.pair on x
    rw [← yes,Function.update_eq_self] at e
    have old := (g.valid (Function.update x (j+1) false)).bar _ hj
    have copy := (GapShield.protected_marked g.rules.selected e.side bar
      ((g.valid x).bar _ hj) (gap.1 _ src le_rfl) (gap.2 _ h (by omega)) big).1
    exact (old.inject copy (e.left _ hj (by omega)).same).1
  · have eq : g.v (Function.update x (j+1) false) = g.v x := by
      apply g.agree
      intro i hi
      by_cases a : i = j+1
      · subst i
        rw [Function.update_self]
        cases b : x (j+1)
        · rfl
        exact (h (mem_active.mpr ⟨hi,b⟩)).elim
      rw [Function.update_of_ne a]
    rw [eq]

/-- Coordinates from the right endpoint are equally stable. -/
theorem corridor_back (bar : Bar (nextRoots T one) (g.v x).w d ⟨a,B⟩)
    (gap : Corridor (g.v x) (active N x) j a a) (big : Marked (nextRoots T one) (g.v x).w d ⟨a,B⟩ 30) (src : j+1 ∈ active N x) :
    ((g.v (Function.update x j false)).s (j+1)).reflect
      (g.v (Function.update x j false)).w.length =
    ((g.v x).s (j+1)).reflect (g.v x).w.length := by
  have hj := (mem_active.mp src).1
  by_cases h : j ∈ active N x
  · obtain ⟨on,yes⟩ := mem_active.mp h
    have e := g.pair on x
    rw [← yes,Function.update_eq_self] at e
    have old := ((g.valid (Function.update x j false)).bar _ hj).mirror g.rules.selected
    have now := (g.valid x).bar _ hj
    have turned := (g.valid x).bar _ on
    have first := (GapShield.reflect_lt bar now).mpr (gap.2 _ src (by omega))
    have last := (GapShield.reflect_lt turned bar).mpr (gap.1 _ h le_rfl)
    have copy := (GapShield.protected_marked g.rules.selected (e.side.mirror g.rules.selected)
      (bar.mirror g.rules.selected) (now.mirror g.rules.selected) first last
      (big.mirror (by decide) (bar.mirror g.rules.selected))).1
    exact (old.inject copy (Front.same (e.right _ hj (by omega)))).1
  · have eq : g.v (Function.update x j false) = g.v x := by
      apply g.agree
      intro i hi
      by_cases a : i = j
      · subst i
        rw [Function.update_self]
        cases b : x j
        · rfl
        exact (h (mem_active.mpr ⟨hi,b⟩)).elim
      rw [Function.update_of_ne a]
    rw [eq]

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/NextNoLong
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A long current reading anywhere on the periodic stream can be
moved into three copies of the period. Its maximal extension then
supplies a strict site inside the given tenth power. -/

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
variable {m n k K : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {v : ℕ → ℕ} {Y : Track.Config m}
    {F G W Z a P : Wd m}

/-- The stream of a new free word has less than the sum of the two
periods in common with each current line, and less than two of its own. -/
theorem Hub.NewFree.stream_bounds (ha : NewFree T W) (one : 1 ≤ n)
    (old : Z ∈ T.Can k) (sub : ten W <:+: Z) (root : a ∈ (nextRoots T one).set)
    (pw : FracPower W P) (pa : FracPower a P) :
    P.length < W.length+a.length ∧ P.length < 2*W.length := by
  have sel : Selection.Root T k a := root
  rw [nextRoots_eq T (withRoots T) one rfl] at root
  refine ⟨?_,splice_overlap one rfl ha.1 ha.2.2 old sub root pw pa⟩
  by_contra! long
  obtain ⟨M,occ⟩ := pw
  obtain ⟨j,d,eq⟩ := fw_power sel.prim (List.length_pos_iff.mp ha.1.length_pos) pa occ long
  have unit := ha.1 _ _ eq
  rw [unit,S41.pow_one] at eq
  apply ha.2.2 (k+1) le_rfl
  rw [setData_rel_succ]
  exact (Selection.root_iff one).mpr (eq.symm ▸ sel.rotate one le_rfl j)

namespace Track.Index

theorem no_long (il : Index (nextRoots T one) K v Y) (core : il.Core) (ha : NewFree T W)
    (old : Y.w ∈ T.Can k) (eq : Y.w = F++ten W++G)
    (none : ∀ i, ¬InsideTen Y K F.length W.length i) :
    ∀ {a : Wd m}, a ∈ (nextRoots T one).set → ∀ {P : Wd m},
      FracPower W P → FracPower a P → P.length < 52*a.length := by
  intro a root P pw pa
  have short := (ha.stream_bounds one old ⟨F,G,eq.symm⟩ root pw pa).2
  obtain ⟨j,d,pre⟩ := S44b.frac_prefix_rot ha.1.length_pos pw
  have two : P <+: (List.replicate 2 (W.rotate j)).flatten :=
    S44b.prefix_pow_comparable pre (List.prefix_refl _)
      (by rw [length_flatten_replicate,List.length_rotate];omega)
  have three := two.isInfix.trans (rotation_infix W j 2)
  by_contra! long
  obtain ⟨i,r,block⟩ := il.long_of_cube (M:=10) (u:=0) core eq (by decide) (by decide)
    ha.1 root pa three le_rfl long
  have last : On K (i+(0+1)*r) := ⟨by have := block.first; omega,block.last⟩
  have first : On K i := ⟨block.first,(Nat.le_add_right _ _).trans last.2⟩
  exact none i ⟨first,block.left,(il.le_stop first last (Nat.le_add_right _ _)).trans_lt block.right⟩

end Track.Index
end Burnside253.Paths
end

-- Burnside253/NextNoRigid
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A long reading in one circuit forces a rigid rotation. End that
rotation at the first wrong letter on the current line. The preceding
eleven periods recognize the line and ten provide a separator. -/
namespace Burnside253.Windows
open BurnsideOdd Geometry
variable {α : Type} {D : Roots α} {W a P : List α}

private theorem strictly_longer (hw : Primitive W) (pw' : FracPower W P)
    (pa : FracPower a P) (fit : P.length ≤ W.length) (big : 11*a.length ≤ P.length) :
    11*a.length < W.length := by
  by_contra! bad
  obtain ⟨r,e⟩ := Sec72.eq_rotate_pow_of_frac (k:=1) pw' (by omega)
  obtain ⟨s,f⟩ := Sec72.eq_rotate_pow_of_frac (k:=11) pa (by omega)
  rw [S41.pow_one] at e
  have := L515.primitive_rotate hw r _ _ (e.symm.trans f)
  omega

theorem Roots.rigid_of_long (D : Roots α) (hw : Primitive W) (ha : a ∈ D.set)
    (pw' : FracPower W P) (pa : FracPower a P) (fit : P.length ≤ W.length)
    (big : 11*a.length ≤ P.length) : ∃ j, j < W.length ∧ Rigid D (W.rotate j) := by
  classical
  have span := strictly_longer hw pw' pa fit big
  have pos := (D.primitive _ ha).length_pos
  obtain ⟨r,hr⟩ := pw'.letters
  obtain ⟨q,hq⟩ := pa.letters
  let x := lineOf W hw r
  let y := lineOf a (D.primitive _ ha) q
  have cur : D.family.current y := ⟨_,ha,q,rfl⟩
  have bad : ∃ i, x.letter i ≠ y.letter i := by
    by_contra! all
    have e : W.length = a.length := congrArg Line.p (Line.ext all)
    omega
  let j := Nat.find bad
  have wrong : x.letter j ≠ y.letter j := Nat.find_spec bad
  have past : 11*a.length ≤ j := by
    by_contra! lt
    apply wrong
    apply Option.some.inj
    exact (lineOf_pw hw r j).trans ((hr j (by omega)).symm.trans
      ((hq j (by omega)).trans (lineOf_pw (D.primitive _ ha) q j).symm))
  let Z := W.rotate (r+j+1)
  let s := W.length-1-11*a.length
  have len : Z.length = s+11*a.length+1 := by
    unfold Z s
    rw [List.length_rotate]
    omega
  obtain ⟨z,live,pz,atZ⟩ := D.translate cur (j-11*a.length) s
  have val (t : ℕ) (ht : t ≤ 11*a.length) :
      Z[s+t]? = some (x.letter (j-11*a.length+t)) := by
    rw [← pw_of_lt (by omega)]
    unfold Z x
    rw [Sec72.pw_rotate,lineOf_pw,
      show s+t+(r+j+1) = r+(j-11*a.length+t)+W.length by unfold s;omega,pw_add_length]
  have read (t : ℕ) (ht : t < 11*a.length) : Z[s+t]? = some (z.letter (s+t)) := by
    rw [atZ,val t ht.le]
    exact congrArg some (not_not.mp (Nat.find_min bad (show j-11*a.length+t < j by omega)))
  have blocked : Z[s+11*a.length]? ≠ some (z.letter (s+11*a.length)) := by
    rw [atZ,val _ le_rfl,Nat.sub_add_cancel past]
    exact fun e => wrong (Option.some.inj e)
  refine ⟨(r+j+1)%W.length,Nat.mod_lt _ hw.length_pos,?_⟩
  rw [List.rotate_mod]
  change Rigid D Z
  constructor
  · let V := (Z.drop s).take (10*a.length)
    have size : V.length = 10*a.length := by
      unfold V
      rw [List.length_take,List.length_drop]
      omega
    have frac : FracPower a V := by
      apply fracPower_of_letters pos (ρ:=q+(j-11*a.length))
      intro t ht
      rw [size] at ht
      unfold V
      rw [List.getElem?_take_of_lt ht,List.getElem?_drop,read _ (by omega),atZ]
      unfold y
      rw [lineOf_pw,Nat.add_assoc]
    obtain ⟨i,e⟩ := Sec72.eq_rotate_pow_of_frac frac size
    refine ⟨_,D.rotate _ ha i,?_⟩
    rw [← e]
    exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  · intro b hb fr
    obtain ⟨k,hk⟩ := fr.letters
    let u := lineOf b (D.primitive _ hb) k
    have live' : D.family.current u := ⟨_,hb,k,rfl⟩
    have text (i : ℕ) (hi : i < Z.length) : Z[i]? = some (u.letter i) :=
      (hk i hi).trans (lineOf_pw (D.primitive _ hb) k i).symm
    have match' : Match z u s (11*a.length) := by
      intro i lo hi
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lo
      exact Option.some.inj ((read t (by omega)).symm.trans (text _ (by omega)))
    have same : z = u := by
      by_contra ne
      have small := (overlap live live' ne match').1
      rw [show z.p = a.length from pz] at small
      exact lt_irrefl _ small
    exact blocked (same.symm ▸ text _ (by omega))


/-- Absence of rigid rotations bounds every reading fitting into
a single circuit, in every phase. -/
theorem Roots.short_of_no_rigid (D : Roots α) (hw : Primitive W)
    (none : ∀ j, j < W.length → ¬Rigid D (W.rotate j))
    (ha : a ∈ D.set) (pw' : FracPower W P) (pa : FracPower a P)
    (fit : P.length ≤ W.length) : P.length < 11*a.length := by
  by_contra! long
  obtain ⟨j,hj,hit⟩ := D.rigid_of_long hw ha pw' pa fit long
  exact none j hj hit

/-- Formulation in terms of the rank's literal power test. -/
theorem Roots.free_of_no_rigid (D : Roots α) (hw : Primitive W)
    (none : ∀ j, j < W.length → ¬Rigid D (W.rotate j)) (i : ℕ) :
    Sec72.Free D.set 11 (W.rotate i) := by
  intro b hb sub
  have pw' : FracPower W (List.replicate 11 b).flatten :=
    S44b.frac_of_rotate i ⟨1,by rwa [S41.pow_one]⟩
  have fit := sub.length_le
  rw [List.length_rotate] at fit
  exact (D.short_of_no_rigid hw none hb pw' ⟨11,List.infix_refl _⟩ fit).ne
    (length_flatten_replicate ..)

theorem Roots.rigid_of_not_free (D : Roots α) (hw : Primitive W)
    {i : ℕ} (bad : ¬Sec72.Free D.set 11 (W.rotate i)) :
    ∃ j, j < W.length ∧ Rigid D (W.rotate j) := by
  by_contra! none
  exact bad (D.free_of_no_rigid hw none i)

end Burnside253.Windows
end

-- Burnside253/NextNoMark
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Any fresh tenth power that contains a complete strict mark is
inherited. No minimality or choice of enumeration is required. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Decided (fixedWords)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D L E R U M V F G X Z W : Wd m}

def NoStrict (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (D F W : Wd m) : Prop :=
  ∀ q ∈ Marks.all (nextRoots T one).family D,
    F.length < q.start → q.stop < F.length+10*W.length → False

theorem copy_inside {α : Type} {B : Roots α} {P Q : List α} {a b l r s : ℕ}
    (mk : Marks.marked B.family P a b)
    (lt : l < a) (gt : b < r) (fits : s+(r-l) ≤ Q.length)
    (same : ∀ j, j < r-l → P[l+j]? = Q[s+j]?) :
    Marks.marked B.family Q (s+(a-l)) (s+(b-l)) := by
  obtain ⟨u,h,rfl,rfl⟩ := mk
  have good := Marks.mem_iff.mp h
  have ord := good.run.order
  obtain ⟨y,cy,py,az⟩ := B.translate good.current l s
  have matchQ (i : ℕ) (li : s ≤ i) (hi : i < s+(r-l)) :
      Q[i]? = some (y.letter i) ↔ P[l+(i-s)]? = some (u.line.letter (l+(i-s))) := by
    have e := same (i-s) (by omega)
    have f := az (i-s)
    rw [Nat.add_sub_of_le li] at e f
    rw [e,f]
  refine ⟨⟨y,s+(u.start-l),s+(u.stop-l)⟩,Marks.mem_iff.mpr ⟨cy,?_,?_⟩,rfl,rfl⟩
  · change Run Q y (s+(u.start-l)) (s+(u.stop-l))
    refine ⟨⟨by omega,by omega,?_⟩,?_,?_⟩
    · intro i li hi
      exact (matchQ _ (by omega) (by omega)).mpr (good.run.at_pos _ (by omega) (by omega))
    · intro i eq bad
      exact good.run.left (l+(i-s)) (by omega) ((matchQ i (by omega) (by omega)).mp bad)
    · intro bad
      have h' := (matchQ (s+(u.stop-l)) (by omega) (by omega)).mp bad
      rw [show l+(s+(u.stop-l)-s)=u.stop by omega] at h'
      exact good.run.right h'
  · change y.rich45 (s+(u.start-l)) (s+(u.stop-l))
    refine (Line.rich45_transfer (x:=y) (y:=u.line) (s:=s+(u.start-l)) (t:=u.start) (a:=s+(u.stop-l)) (b:=u.stop) py ?_ (by omega)).mpr good.rich45
    intro i
    rw [Nat.add_assoc,az,show l+(u.start-l+i)=u.start+i by omega]


theorem NoStrict.transfer (none : NoStrict T one D F W) (eq : D = F++ten W++G)
    {Y A B : Wd m} (eq' : Y = A++ten W++B) : NoStrict T one Y A W := by
  intro q mq lo hi
  have bd : F.length + 10*W.length ≤ D.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate];omega
  have ord := (Marks.mem_iff.mp mq).run.order
  have out := copy_inside (B:=nextRoots T one) (s:=F.length) (l:=A.length) (r:=A.length+10*W.length)
    (P:=Y) (Q:=D) (a:=q.start) (b:=q.stop) ⟨q,mq,rfl,rfl⟩ lo hi (by omega) (by
      intro i h
      rw [eq,eq',at_middle A _ B (by rw [ten,length_flatten_replicate];omega),
        at_middle F _ G (by rw [ten,length_flatten_replicate];omega)])
  obtain ⟨z,mz,hz,tz⟩ := out
  exact none z mz (by omega) (by omega)

/-- Every reading of a current line on the entire periodic word is short. -/
def Stream53 (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (W : Wd m) : Prop :=
  (∀ {a : Wd m}, a ∈ (nextRoots T one).set → ∀ {P : Wd m},
    FracPower W P → FracPower a P → P.length < 52*a.length) ∧
  ∀ {Y A B : Wd m}, Y = A++ten W++B → NoStrict T one Y A W

theorem NoStrict.stream [st : Stable T] (none : NoStrict T one D F W)
    (fixed : D ∈ fixedWords T) (hw : NewFree T W) (eq : D = F++ten W++G) :
    Stream53 T one W := by
  refine ⟨?_,fun eq2 => none.transfer eq eq2⟩
  have fl := (show Computed T D D from fixed).input (by have := st.lb; omega)
  obtain ⟨K,v,Y,ey,val,il,core⟩ := initial_core (by have := st.lb; omega) fl
  rw [← ey] at none eq
  have old := val.can
  intro a root P pw pa
  refine il.no_long core hw old eq ?_ root pw pa
  rintro i ⟨hi,lo,up⟩
  obtain ⟨q,mq,sq,_⟩ := il.label hi
  rw [sq] at lo up
  have endpt : (Square.span q).stop = q.stop := Nat.add_sub_of_le (Marks.mem_iff.mp mq).run.order
  rw [endpt] at up
  exact none q mq lo up

end Burnside253.Paths.Hub
end

-- Burnside253/NextReflect
section
-- SPDX-License-Identifier: GPL-3.0-only



namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X a : Wd m} {A : Chain}

theorem fixed_rev146 [Burnside253.Paths.Hub.Stable T] (hn : 144 ≤ n) (hx : X ∈ Decided.fixedWords T) :
    invRev X ∈ Decided.fixedWords T := by
  have c : Computed T X X := hx
  have strip := (c.input (by omega)).inv
  obtain ⟨Y,b⟩ := (Computed.domain (by omega)).mpr strip
  have eq := c.reflection b rfl
  rw [eq] at b
  exact b

theorem ChartOf.rev_exists146 (c : ChartOf T X A) (hn : 144 ≤ n) :
    ∃ B, ChartOf T (invRev X) B := by
  obtain ⟨g,ix,h,tg⟩ := c
  have strip := (Computed.make g ix h tg).input (by omega)
  exact ChartOf.of_flexible (by omega) (strip.inv)


end Burnside253.Paths.Hub
end

-- Burnside253/NextPin
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! The eleven-period retained gate determines a common left endpoint
of the two isolated turns. Their right cuts cost less than ten periods
each, even without a later visible marker. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Descending (State Chain entry live)
open Square (Bar Span)
open Burnside253.Step (withRoots)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p q : ℕ → ℕ} {x : State}
    {L U R a S X G Y : Wd m}
theorem Ready.seed31Sharp (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y)
    (upper : U.length+52*a.length ≤ n*a.length) :
    ∃ Q, Pair.Cut (X++G++Y) (eleven (invRev a)) Q ∧
      X.length+21*a.length ≤ Q.length ∧ Q.length+11*a.length ≤ X.length+G.length ∧
      X.length+U.length+G.length+31*a.length < Q.length+n*a.length+10*a.length ∧
      Q.length+n*a.length < X.length+U.length+G.length+41*a.length ∧
      T.toTower.cls k Q = T.toTower.cls k L * T.toTower.cls k (Track.offset a true) := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',F,H,cut,hp,hq,rfl⟩ := g
  obtain ⟨hd,he,_,hh,_,_⟩ := h.margins sel cut hp hq hm
  have size := congrArg List.length h.eq
  have invsize := congrArg List.length cut.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size invsize
  have len : 42*a.length ≤ d₂.length+V.length := by omega
  have long : 31+11 ≤ n := by
    by_contra! low
    have := Nat.mul_le_mul_right a.length (show n ≤ 41 by omega)
    have := h.root.prim.length_pos
    omega
  have base : (d₂++V) <+: (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,cut.hv]
    exact ⟨e₁++invRev U,by simp only [List.append_assoc]⟩
  let b := (List.replicate 31 (invRev a)).flatten
  let t := eleven (invRev a)
  have lb : b.length = 31*a.length := by
    unfold b;rw [length_flatten_replicate,FreeGroup.invRev_length]
  have lt : t.length = 11*a.length := by rw [show t = eleven (invRev a) from rfl,eleven,length_flatten_replicate,FreeGroup.invRev_length]
  have both : b++t <+: (List.replicate n (invRev a)).flatten := by
    rw [show b++t = (List.replicate (31+11) (invRev a)).flatten by rw [flatten_replicate_add];rfl]
    exact S41.pow_prefix_pow _ long
  have pre : b++t <+: d₂++V :=
    List.prefix_of_prefix_length_le both base (by simp only [List.length_append,lb,lt];omega)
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
  refine ⟨L'++d₃++C,⟨E++H++Y,?_⟩,?_,?_,?_,?_,?_⟩
  · change _ = _ ++ t ++ _
    rw [← hv,← List.append_assoc X,← List.append_assoc X,← hp]
    simp only [List.append_assoc]
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · have eq : T.can k (L'++d₃++C) = T.can k (L++b) := by
      rw [cut.hL,← hC,← setData_can_of_le T D le_rfl]
      apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
      have tr := (setData T D).toTower.triAt_cls (i:=k) cut.triD
      simp only [(setData T D).toTower.cls_append,← tr,mul_assoc]
    exact ((T.toTower.cls_eq_iff le_rfl).mpr eq).trans (T.toTower.cls_append _ _ _)


namespace Track
open Hub
variable {O O' : Config m} {A B : Chain}
    {g : Cube T D hn N p O} {f : Cube T D hn M q O'}
local notation "cv" => T.toTower.cls k

private theorem left_of_gate {F : Roots (Fin m × Bool)} {p : ℕ} {I J : Span}
    {P V W A : Wd m}
    (first : Bar F (P++A++V) p I) (second : Bar F (P++A++W) p J)
    (l : I.start ≤ P.length) (r : J.start ≤ P.length)
    (l' : P.length+p ≤ I.stop) (r' : P.length+p ≤ J.stop)
    (w : p ≤ A.length) : J.start ≤ I.start := by
  by_contra! bad
  obtain ⟨_,x,_,xp,rx⟩ := first
  obtain ⟨_,y,_,yp,ry⟩ := second
  have copy (s : ℕ) (hs : s < P.length+A.length) : (P++A++V)[s]? = (P++A++W)[s]? := by
    rw [← List.length_append] at hs
    rw [List.getElem?_append_left hs,List.getElem?_append_left hs]
  let t := J.start-1
  have eq : t+1=J.start := by unfold t;omega
  have pos := x.pos
  apply ry.left _ eq
  calc
    _ = (P++A++V)[t]? := (copy t (by omega)).symm
    _ = some (x.letter t) := rx.at_pos _ (by omega) (by omega)
    _ = some (x.letter (t+p)) := by rw [←xp,x.periodic]
    _ = (P++A++V)[t+p]? := (rx.at_pos _ (by omega) (by omega)).symm
    _ = (P++A++W)[t+p]? := copy _ (by omega)
    _ = some (y.letter (t+p)) := ry.at_pos _ (by omega) (by omega)
    _ = _ := by rw [←yp,y.periodic]

namespace Cube
variable (g : Cube T D hn N p O)

theorem pin_gate (hi : On N i) :
    let z := patch i false true false
    ∃ Q, Pair.Cut (g.v z).w (eleven (invRev (O.phase p i))) Q ∧
      ((g.v z).s i).start ≤ Q.length ∧ Q.length+p i ≤ ((g.v z).s i).stop ∧
      ((g.v z).s i).start+(O.s i).width+g.w z i+31*p i < Q.length+n*p i+10*p i ∧
      Q.length+n*p i < ((g.v z).s i).start+(O.s i).width+g.w z i+41*p i ∧
      cv Q = cv (O.pre i) * cv (offset (O.phase p i) true) := by
  obtain ⟨L,U,R,a,S,X,G,Y,r,w,per,old,out,st,st',wd,wd'⟩ := (g.pin_step hi).side
  obtain ⟨e,b⟩ := Config.at_ready r old st per
  have upper : ((g.v zero).s i).width + 52*p i ≤ n*p i := by
    have hh := (g.valid zero).high i hi (by simp [active_zero])
    simp only [active_zero,debt,Finset.notMem_empty,ite_false,Nat.add_zero] at hh
    omega
  rw [g.start,wd,per] at upper
  obtain ⟨Q,cut,lo,up,s,t,eq⟩ := r.seed31Sharp g.rules.selected w upper
  dsimp only [Cube.w,Span.stop]
  rw [out,e,b,wd,per,wd',st']
  exact ⟨Q,cut,by omega,by omega,s,t,eq⟩

theorem pin_transfer (f : Cube T D hn M q O') (hi : On N i) (hj : On M j)
    (span : O.s i = O'.s j) (pr : p i = q j)
    (base : O.pre i = O'.pre j) (phase : O.phase p i = O'.phase q j) :
    f.w (patch j false true false) j < g.w (patch i false true false) i + 20*p i := by
  let z := patch i false true false
  obtain ⟨P,⟨V,ex⟩,lo,up,_,s,eq⟩ := g.pin_gate hi
  obtain ⟨Q,⟨W,ey⟩,lo',up',t,_,eq'⟩ := f.pin_gate hj
  rw [←base,←phase] at eq'
  rw [←phase] at ey
  have c := (g.valid z).can
  let y := patch j false true false
  have d := (f.valid y).can
  change (g.v z).w = _ at ex
  change (f.v y).w = _ at ey
  rw [ex] at c
  rw [ey] at d
  have gate := gate11 ((g.phase_root hi).inverse le_rfl)
  obtain rfl := gate.left_eq (T:=T.toTower) le_rfl c d (eq.trans eq'.symm)
  have a := (g.valid z).bar _ hi
  have b := (f.valid y).bar _ hj
  rw [ex] at a
  rw [ey,←pr] at b
  rw [←pr] at up' t
  have h := left_of_gate a b lo lo' up up' (by
    rw [eleven,length_flatten_replicate,FreeGroup.invRev_length,g.phase_length hi];omega)
  have e := left_of_gate b a lo' lo up' up (by
    rw [eleven,length_flatten_replicate,FreeGroup.invRev_length,g.phase_length hi];omega)
  rw [←span] at t
  unfold z y at *
  omega

end Cube
end Track
end Burnside253.Paths
end

-- Burnside253/PinMix209
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! An overshoot by two periods is impossible under Mix.
For two isolated turns with the same origin, one overrun and one
shortfall thus sum to less than twelve periods. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Descending (State Chain entry live)
open Square (Bar Span)
open Burnside253.Step (withRoots)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p q : ℕ → ℕ} {x : State}
    {L U R a S X G Y : Wd m}
theorem Ready.seed31Mix (h : Ready T D L U R a S) (mix : Hub.Mix T) (pos : 2 ≤ n)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y)
    (upper : U.length+52*a.length ≤ n*a.length) :
    ∃ Q, Pair.Cut (X++G++Y) (eleven (invRev a)) Q ∧
      X.length+21*a.length ≤ Q.length ∧ Q.length+11*a.length ≤ X.length+G.length ∧
      X.length+U.length+G.length+31*a.length < Q.length+n*a.length+2*a.length ∧
      Q.length+n*a.length < X.length+U.length+G.length+41*a.length ∧
      T.toTower.cls k Q = T.toTower.cls k L * T.toTower.cls k (Track.offset a true) := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',F,H,cut,hp,hq,rfl⟩ := g
  obtain ⟨hd,he,_,hh,_,_⟩ := h.margins sel cut hp hq hm
  have bound := (h.margins8 mix pos sel cut hp hq hm).2
  have size := congrArg List.length h.eq
  have invsize := congrArg List.length cut.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size invsize
  have len : 42*a.length ≤ d₂.length+V.length := by omega
  have long : 31+11 ≤ n := by
    by_contra! low
    have := Nat.mul_le_mul_right a.length (show n ≤ 41 by omega)
    have := h.root.prim.length_pos
    omega
  have base : (d₂++V) <+: (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,cut.hv]
    exact ⟨e₁++invRev U,by simp only [List.append_assoc]⟩
  let b := (List.replicate 31 (invRev a)).flatten
  let t := eleven (invRev a)
  have lb : b.length = 31*a.length := by
    unfold b;rw [length_flatten_replicate,FreeGroup.invRev_length]
  have lt : t.length = 11*a.length := by rw [show t = eleven (invRev a) from rfl,eleven,length_flatten_replicate,FreeGroup.invRev_length]
  have both : b++t <+: (List.replicate n (invRev a)).flatten := by
    rw [show b++t = (List.replicate (31+11) (invRev a)).flatten by rw [flatten_replicate_add];rfl]
    exact S41.pow_prefix_pow _ long
  have pre : b++t <+: d₂++V :=
    List.prefix_of_prefix_length_le both base (by simp only [List.length_append,lb,lt];omega)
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
  refine ⟨L'++d₃++C,⟨E++H++Y,?_⟩,?_,?_,?_,?_,?_⟩
  · change _ = _ ++ t ++ _
    rw [← hv,← List.append_assoc X,← List.append_assoc X,← hp]
    simp only [List.append_assoc]
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · have eq : T.can k (L'++d₃++C) = T.can k (L++b) := by
      rw [cut.hL,← hC,← setData_can_of_le T D le_rfl]
      apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
      have tr := (setData T D).toTower.triAt_cls (i:=k) cut.triD
      simp only [(setData T D).toTower.cls_append,← tr,mul_assoc]
    exact ((T.toTower.cls_eq_iff le_rfl).mpr eq).trans (T.toTower.cls_append _ _ _)


namespace Track
open Hub
variable {O O' : Config m} {A B : Chain}
    {g : Cube T D hn N p O} {f : Cube T D hn M q O'}
local notation "cv" => T.toTower.cls k

private theorem PinMix209_left_of_gate {F : Roots (Fin m × Bool)} {p : ℕ} {I J : Span}
    {P V W A : Wd m}
    (first : Bar F (P++A++V) p I) (second : Bar F (P++A++W) p J)
    (l : I.start ≤ P.length) (r : J.start ≤ P.length)
    (l' : P.length+p ≤ I.stop) (r' : P.length+p ≤ J.stop)
    (w : p ≤ A.length) : J.start ≤ I.start := by
  by_contra! bad
  obtain ⟨_,x,_,xp,rx⟩ := first
  obtain ⟨_,y,_,yp,ry⟩ := second
  have copy (s : ℕ) (hs : s < P.length+A.length) : (P++A++V)[s]? = (P++A++W)[s]? := by
    rw [← List.length_append] at hs
    rw [List.getElem?_append_left hs,List.getElem?_append_left hs]
  let t := J.start-1
  have eq : t+1=J.start := by unfold t;omega
  have pos := x.pos
  apply ry.left _ eq
  calc
    _ = (P++A++V)[t]? := (copy t (by omega)).symm
    _ = some (x.letter t) := rx.at_pos _ (by omega) (by omega)
    _ = some (x.letter (t+p)) := by rw [←xp,x.periodic]
    _ = (P++A++V)[t+p]? := (rx.at_pos _ (by omega) (by omega)).symm
    _ = (P++A++W)[t+p]? := copy _ (by omega)
    _ = some (y.letter (t+p)) := ry.at_pos _ (by omega) (by omega)
    _ = _ := by rw [←yp,y.periodic]

namespace Cube
variable (g : Cube T D hn N p O)

theorem pin_gate_mix (mix : Mix T) (pos : 2 ≤ n) (hi : On N i) :
    let z := patch i false true false
    ∃ Q, Pair.Cut (g.v z).w (eleven (invRev (O.phase p i))) Q ∧
      ((g.v z).s i).start ≤ Q.length ∧ Q.length+p i ≤ ((g.v z).s i).stop ∧
      ((g.v z).s i).start+(O.s i).width+g.w z i+31*p i < Q.length+n*p i+2*p i ∧
      Q.length+n*p i < ((g.v z).s i).start+(O.s i).width+g.w z i+41*p i ∧
      cv Q = cv (O.pre i) * cv (offset (O.phase p i) true) := by
  obtain ⟨L,U,R,a,S,X,G,Y,r,w,per,old,out,st,st',wd,wd'⟩ := (g.pin_step hi).side
  obtain ⟨e,b⟩ := Config.at_ready r old st per
  have upper : ((g.v zero).s i).width + 52*p i ≤ n*p i := by
    have hh := (g.valid zero).high i hi (by simp [active_zero])
    simp only [active_zero,debt,Finset.notMem_empty,ite_false,Nat.add_zero] at hh
    omega
  rw [g.start,wd,per] at upper
  obtain ⟨Q,cut,lo,up,s,t,eq⟩ := r.seed31Mix mix pos g.rules.selected w upper
  dsimp only [Cube.w,Span.stop]
  rw [out,e,b,wd,per,wd',st']
  exact ⟨Q,cut,by omega,by omega,s,t,eq⟩

theorem pin_transfer_mix (mix : Mix T) (pos : 2 ≤ n) (f : Cube T D hn M q O') (hi : On N i) (hj : On M j)
    (span : O.s i = O'.s j) (pr : p i = q j)
    (base : O.pre i = O'.pre j) (phase : O.phase p i = O'.phase q j) :
    f.w (patch j false true false) j < g.w (patch i false true false) i + 12*p i := by
  let z := patch i false true false
  obtain ⟨P,⟨V,ex⟩,lo,up,_,s,eq⟩ := g.pin_gate hi
  obtain ⟨Q,⟨W,ey⟩,lo',up',t,_,eq'⟩ := f.pin_gate_mix mix pos hj
  rw [←base,←phase] at eq'
  rw [←phase] at ey
  have c := (g.valid z).can
  let y := patch j false true false
  have d := (f.valid y).can
  change (g.v z).w = _ at ex
  change (f.v y).w = _ at ey
  rw [ex] at c
  rw [ey] at d
  have gate := gate11 ((g.phase_root hi).inverse le_rfl)
  obtain rfl := gate.left_eq (T:=T.toTower) le_rfl c d (eq.trans eq'.symm)
  have a := (g.valid z).bar _ hi
  have b := (f.valid y).bar _ hj
  rw [ex] at a
  rw [ey,←pr] at b
  rw [←pr] at up' t
  have h := PinMix209_left_of_gate a b lo lo' up up' (by
    rw [eleven,length_flatten_replicate,FreeGroup.invRev_length,g.phase_length hi];omega)
  have e := PinMix209_left_of_gate b a lo' lo up' up (by
    rw [eleven,length_flatten_replicate,FreeGroup.invRev_length,g.phase_length hi];omega)
  rw [←span] at t
  unfold z y at *
  omega

end Cube
open Cube (patch)

theorem Cube.pin_beforeMix [Burnside253.Paths.Hub.Stable T] (g : Cube T (withRoots T) hn N p O)
    (mix : Mix T ∨ 211 ≤ n) (lb209 : 191 ≤ n) (ix : Index (nextRoots T hn) N p O)
    (mem : X ∈ Decided.fixedWords T) (u : U <+: O.w) (u' : U <+: X)
    (hi : On N i) (before : (O.s i).stop < U.length) :
    68*p i < g.w (patch i false true false) i := by
  obtain ⟨B,chart⟩ := ChartOf.of_fixed mem
  have fixed := chart.membership.mp mem
  obtain @⟨M,q,O',_,_,f,iy,hf,_⟩ := chart
  obtain ⟨V,eq⟩ := u
  obtain ⟨W,ew⟩ := u'
  by_contra! small
  have sum : n*p i + 2 ≤ (O.s i).width + g.w (patch i false true false) i + 20*p i :=
    ((g.pin_step hi).side.cost g.rules.selected).1
  have floor := Nat.mul_le_mul_right (p i) lb209
  have same : SamePrefix O.w O'.w U.length := by
    intro t ht
    rw [←eq,←ew,List.getElem?_append_left ht,List.getElem?_append_left ht]
  have bar : Bar (nextRoots T hn) O'.w (p i) (O.s i) := by
    obtain ⟨sz,w,cw,per,run⟩ := g.pin_start.bar _ hi
    exact Bar.of_long (by omega) cw per (run.copy same before (by rw [←ew,List.length_append];omega))
  obtain ⟨j,on,span,pr⟩ := Pin.locate iy f.pin_start bar (by omega)
  have head : (O.s i).start+p i ≤ U.length := by
    have := ix.width_lower hi
    unfold Span.stop at before
    omega
  have epre : O.pre i = O'.pre j := by
    simp only [Config.pre,←eq,←ew,←span,List.take_append_of_le_length
        (show (O.s i).start ≤ U.length by omega)]
  have ephase : O.phase p i = O'.phase q j := by
    simp only [Config.phase,←eq,←ew,←span,←pr,List.take_drop,List.take_append_of_le_length head]
  have ins : Function.update zero j true = patch j false true false := by
    funext u
    by_cases e : u = j <;> simp [patch,e,zero]
  rcases mix with mix|big
  · have pin := g.pin_transfer_mix mix (by omega) f hi on span pr epre ephase
    have cmp := hf.near_width (Incoming.zero_iff.mpr fixed) on (j:=102)
      (by rw [←span,←pr];omega) (by rw [←span,←pr];omega)
    rw [←pr,ins] at cmp
    unfold Cube.w at pin small
    omega
  have pin := g.pin_transfer f hi on span pr epre ephase
  have np := Nat.mul_le_mul_right (p i) big
  have cmp := hf.near_width (Incoming.zero_iff.mpr fixed) on (j:=116)
    (by rw [←span,←pr];omega) (by rw [←span,←pr];omega)
  rw [←pr,ins] at cmp
  unfold Cube.w at pin small
  omega

theorem Records.pin_afterMix [Burnside253.Paths.Hub.Stable T] {g : Cube T (withRoots T) hn N p O} (h : Records g A)
    (mix : Mix T ∨ 211 ≤ n) (lb209 : 191 ≤ n) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 144 ≤ n) (mem : X ∈ Decided.fixedWords T)
    (u : U <:+ O.w) (u' : U <:+ X)
    (hi : On N i) (after : O.w.length < U.length+(O.s i).start) :
    68*p i < g.w (patch i false true false) i := by
  obtain ⟨q,Z,B,f,base,iz,_,_⟩ := g.reversed_chart ix lb
  rw [g.reflect_width f base hi,←base.period _ hi]
  apply f.pin_beforeMix mix lb209 iz (fixed_rev146 lb mem)
    (by rw [base.word];exact prefix_invRev_of_suffix u) (prefix_invRev_of_suffix u') hi.reverse
  have bound := (g.pin_start.bar _ hi).bound
  rw [base.stop hi bound,FreeGroup.invRev_length]
  unfold Span.stop at bound
  omega

end Track
end Burnside253.Paths
end

-- Burnside253/PinStrict
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! A fixed extension and a short isolated image imply a genuine
interaction with a smaller predecessor.  The interaction is numerical
and can therefore be transported through the common prefix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (State Chain entry live next site)
open Burnside253.Step (withRoots)
open Square (Bar Span)
open Cube (patch)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {L X : Wd m}

def Cube.StrictLeft (g : Cube T (withRoots T) hn N p O) (i : ℕ) : Prop :=
  On N (i-1) ∧ p (i-1) ≤ p i ∧
    g.w (patch i false false false) i ≠ g.w (patch i true false false) i

theorem Records.strict_prior (h : Records g A) (mix : PairMix T) (lb : 188 ≤ n)
    (ix : Index (nextRoots T hn) N p O) (fixed : Incoming.solve A n = zero) (hi : On N i)
    (wide : 100*p i ≤ (O.s i).width) (small : g.w (patch i false true false) i ≤ 83*p i) :
    PriorSmall (nextRoots T hn) O.w (p i) (O.s i).start ∧ g.StrictLeft i := by
  have v := h.force_valid
  have li := h.isOn.mpr hi
  obtain ⟨a,b,best⟩ := v.best li
  have act (d) : Incoming.Usable A n i d false := by
    have use := v.actual i d
    rwa [fixed] at use
  have lo := (v.rectangle li (act false) (act true) best).2.1 true
  rw [fixed] at lo
  simp only [site,↓reduceIte,zero,h.period _ li] at lo
  have cheap := v.cheap li (act true) (.inr best.right) a false
  change (entry A i).F a false false < (entry A i).F a false b + 12*(entry A i).p at cheap
  rw [h.period _ li] at cheap
  have width : g.w (patch i false false false) i = (O.s i).width := by
    rw [Cube.base_patch];unfold Cube.w;rw [g.start]
  rw [h.reading _ li] at cheap
  simp only [h.reading _ li] at lo
  have small' : g.w (patch i a false false) i < 100*p i := by
    rw [h.reading _ li] at cheap
    omega
  cases a
  · omega
  have left := best.left
  rw [fixed] at left
  obtain ⟨hj,le⟩ := h.allow_small li false left
  exact ⟨h.prior_of_allow ix v mix lb hi hj le left,hj,le,by omega⟩

theorem PriorSmall.maximal {F : Roots (Fin m × Bool)} (v : PriorSmall F O.w (p i) (O.s i).start)
    (ix : Index F N p O) (hi : On N i) {r : ℕ} {J : Span}
    (big : Square.Rich F O.w r J) (lt : J.start < (O.s i).start) :
    J.start ≤ (O.s (i-1)).start := by
  obtain ⟨u,K,bar,wide,le,before,keep,nxt⟩ := v
  obtain ⟨j,hj,rfl,per⟩ := ix.essential wide (keep.essential bar.pos nxt)
  have : j < i := by
    rcases lt_trichotomy j i with h|rfl|h
    · exact h
    · exact (lt_irrefl _ before).elim
    · exact (not_lt_of_ge (ix.strict hi hj h).1.le before).elim
  have eq : j=i-1 := by
    by_contra bad
    have hk : On N (i-1) := by unfold On at *;omega
    exact nxt _ _ (ix.bar hk) (ix.rich45 hk) (ix.strict hj hk (by omega)).1
      (ix.strict hk hi (by omega)).1
  subst j
  exact le_of_not_gt (fun low => nxt _ _ ((rich_iff_mark.mp big).bar (by decide)) big low lt)

private theorem before_prior {F : Roots (Fin m × Bool)}
    (v : PriorSmall F Y.w (q j) (Y.s j).start)
    (ix : Index F N p O) (iy : Index F M q Y) (hi : On N i) (hj : On M j)
    (il : On N (i-1)) (span : O.s i = Y.s j) (pr : p i = q j)
    (long : (O.s i).start+11*p i ≤ L.length) (a : L <+: O.w) (b : L <+: Y.w) :
    Square.Rich F Y.w (p (i-1)) (O.s (i-1)) ∧ (O.s (i-1)).start ≤ (Y.s (j-1)).start := by
  have lt := (ix.strict il hi (by have := hi.1;omega)).1
  have c := ((ix.bar il).contact (ix.bar hi) lt).2
  unfold Span.contact at c
  have rich45 : Square.Rich F Y.w (p (i-1)) (O.s (i-1)) := by
    obtain ⟨x,cx,px,rx,rg⟩ := ix.rich45 il
    refine ⟨x,cx,px,rx.copy (l:=L.length) ?_ (by omega) b.length_le,rg⟩
    obtain ⟨V,va⟩ := a
    obtain ⟨W,wb⟩ := b
    intro u hu
    rw [←va,←wb,List.getElem?_append_left hu,List.getElem?_append_left hu]
  exact ⟨rich45,v.maximal iy hj rich45 (by rwa [←span])⟩


private theorem same_incident (ord : Ordered (nextRoots T hn) N p O) (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q Y)
    (prv : PriorSmall (nextRoots T hn) Y.w (q j) (Y.s j).start)
    (hi : On N i) (hj : On M j) (il : On M (j-1)) (span : O.s i = Y.s j) (pr : p i = q j)
    (long : (O.s i).start+11*p i ≤ L.length) (a : L <+: O.w) (b : L <+: Y.w) :
    On N (i-1) ∧ O.s (i-1) = Y.s (j-1) ∧ p (i-1) = q (j-1) := by
  have after := prv.transfer (iy.bar hj) (J:=O.s i) (B:=O.w) (by rw [←pr];exact ix.bar hi) (congrArg Span.start span.symm)
    (by rw [←pr];exact long) b a
  rw [←pr] at after
  have prev := (after.index ix ord hi).1
  obtain ⟨rich45,le⟩ := before_prior prv ix iy hi hj prev span pr long a b
  obtain ⟨_,ge⟩ := before_prior after iy ix hj hi il span.symm pr.symm
    (by rw [←span,←pr];exact long) b a
  exact ⟨prev,((rich_iff_mark.mp rich45).bar (by decide)).inject (iy.bar il) (le.antisymm ge)⟩

theorem Cube.StrictLeft.transfer (g : Cube T (withRoots T) hn N p O)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q Y)
    (prv : PriorSmall (nextRoots T hn) Y.w (q j) (Y.s j).start)
    (strict : f.StrictLeft j)
    (hi : On N i) (hj : On M j) (span : O.s i = Y.s j) (pr : p i = q j)
    (long : (O.s i).start+11*p i ≤ L.length) (a : L <+: O.w) (b : L <+: Y.w)
    (pre : O.pre i = Y.pre j) (phase : O.phase p i = Y.phase q j) : g.StrictLeft i := by
  obtain ⟨il,ll,ne⟩ := strict
  obtain ⟨prev,e,r⟩ := same_incident g.pin_start ix iy prv hi hj il span pr long a b
  refine ⟨prev,by omega,?_⟩
  obtain ⟨V,va⟩ := a
  obtain ⟨W,wb⟩ := b
  have low := (ix.strict prev hi (by have := hi.1;omega)).1
  have pre' : O.pre (i-1) = Y.pre (j-1) := by
    simp only [Config.pre,←va,←wb,←e,List.take_append_of_le_length
      (show (O.s (i-1)).start ≤ L.length by omega)]
  have phase' : O.phase p (i-1) = Y.phase q (j-1) := by
    have head : (O.s (i-1)).start+p (i-1) ≤ L.length := by omega
    simp only [Config.phase,←va,←wb,←e,←r,List.take_drop,List.take_append_of_le_length head]
  have same (l : Bool) : g.leftAt i false l = f.leftAt j false l := by
    have eq := g.consecutive f (x:=patch i l false false) (y:=patch j l false false)
      (z:=1) prev (by rwa [Nat.sub_add_cancel hi.1]) il (by rwa [Nat.sub_add_cancel hj.1]) phase'
    rw [Nat.sub_add_cancel hi.1,Nat.sub_add_cancel hj.1] at eq
    exact eq phase (by simp [patch,show i-1≠i by have := hi.1;omega,
      show j-1≠j by have := hj.1;omega]) (by simp [patch]) (by rw [one_mul,pre']) (by rw [one_mul,pre])
  have a := g.leftAt_diff hi false false true
  have b := f.leftAt_diff hj false false true
  rw [same,same] at a
  simp only [Bool.false_eq_true,↓reduceIte] at a b
  omega

theorem Cube.pin_strict [Burnside253.Paths.Hub.Stable T] (g : Cube T (withRoots T) hn N p O)
    (mix : Mix T ∨ 211 ≤ n) (lb209 : 191 ≤ n) (ix : Index (nextRoots T hn) N p O)
    (mem : X ∈ Decided.fixedWords T) (u : L <+: O.w) (u' : L <+: X)
    (hi : On N i) (before : (O.s i).stop < L.length)
    (small : g.w (patch i false true false) i ≤ 71*p i) : g.StrictLeft i := by
  obtain ⟨B,chart⟩ := ChartOf.of_fixed mem
  have fixed := chart.membership.mp mem
  obtain @⟨M,q,Y,_,_,f,iy,hf,_⟩ := chart
  have a := u
  have b := u'
  obtain ⟨V,eq⟩ := u
  obtain ⟨W,ew⟩ := u'

  have sum : n*p i + 2 ≤ (O.s i).width + g.w (patch i false true false) i + 20*p i :=
    ((g.pin_step hi).side.cost g.rules.selected).1
  have floor := Nat.mul_le_mul_right (p i) lb209
  have same : SamePrefix O.w Y.w L.length := by
    intro t ht
    rw [←eq,←ew,List.getElem?_append_left ht,List.getElem?_append_left ht]
  have bar : Bar (nextRoots T hn) Y.w (p i) (O.s i) := by
    obtain ⟨sz,w,cw,per,run⟩ := g.pin_start.bar _ hi
    exact Bar.of_long (by omega) cw per (run.copy same before (by rw [←ew,List.length_append];omega))
  obtain ⟨j,on,span,pr⟩ := Pin.locate iy f.pin_start bar (by omega)
  have head : (O.s i).start+p i ≤ L.length := by
    have := ix.width_lower hi
    unfold Span.stop at before
    omega
  have epre : O.pre i = Y.pre j := by
    simp only [Config.pre,←eq,←ew,←span,List.take_append_of_le_length
        (show (O.s i).start ≤ L.length by omega)]
  have ephase : O.phase p i = Y.phase q j := by
    simp only [Config.phase,←eq,←ew,←span,←pr,List.take_drop,List.take_append_of_le_length head]
  have ins : Function.update zero j true = patch j false true false := by
    funext u
    by_cases e : u = j <;> simp [patch,e,zero]
  rcases mix with mix|big
  · have pin := g.pin_transfer_mix mix (by omega) f hi on span pr epre ephase
    obtain ⟨prv,strict⟩ := hf.strict_prior Stable.mix (by omega) iy (Incoming.zero_iff.mpr fixed) on
      (by rw [←span,←pr];omega) (by rw [←pr];omega)
    exact strict.transfer g ix iy prv hi on span pr (by unfold Span.stop at before;omega) a b epre ephase
  exfalso
  have pin := g.pin_transfer f hi on span pr epre ephase
  have np := Nat.mul_le_mul_right (p i) big
  have cmp := hf.near_width (Incoming.zero_iff.mpr fixed) on (j:=116)
    (by rw [←span,←pr];omega) (by rw [←span,←pr];omega)
  rw [←pr,ins] at cmp
  unfold Cube.w at pin small
  omega

#print axioms Cube.pin_strict
end Burnside253.Paths.Track
end

-- Burnside253/PinBarrier
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! On the preceding side the fixed prefix has forced an actual
change. A heavy guard on the new bar would survive the inverse turn,
preventing the change in the old bar. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Bar Span)
open Cube (patch)
open Marked (reflect_lt)
variable {m n k N M i j a : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m} {x : State}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {H : Span}

namespace Cube

private theorem quiet31 (hi : On N i) (hj : On N j) (lt : j < i)
    (guard : Bar (nextRoots T hn) (g.v x).w a H) (wide : 31*a ≤ H.width)
    (low : ((g.v x).s j).start < H.start) (high : H.start < ((g.v x).s i).start) :
    g.w (Function.update x j true) i = g.w (Function.update x j false) i := by
  have step := g.pair hj x
  have sel := g.rules.selected
  have bar := ((g.valid x).bar _ hi)
  have next := ((g.valid x).bar _ hj)
  have left := (reflect_lt guard bar).mpr high
  have right := (reflect_lt next guard).mpr low
  cases bit : x j
  · rw [←bit,Function.update_eq_self] at step ⊢
    have smaller := (g.valid (Function.update x j true)).bar _ hi
    exact (Hidden.keep (step.side.mirror sel) sel (bar.mirror sel) (smaller.mirror sel)
      (Front.same (step.right _ hi lt)) (guard.mirror sel) left right (.inl wide)).symm
  rw [←bit,Function.update_eq_self] at step ⊢
  have other := (g.valid (Function.update x j false)).bar _ hi
  have copy := (GapShield.protected_front sel (step.side.mirror sel)
    (guard.mirror sel) (bar.mirror sel) left right wide).1
  have eq := (copy.inject (other.mirror sel) (Front.same (step.right _ hi lt)).symm).1
  have out := congrArg Span.width eq
  exact out

theorem StrictLeft.low (strict : g.StrictLeft i) (hi : On N i) (lb : 188 ≤ n)
    (bit : x i = true) (small : g.w x i < 51*p i)
    (guard : Bar (nextRoots T hn) (g.v x).w a H)
    (wide : 45*a ≤ H.width) (lt : H.start < ((g.v x).s i).start) :
    H.contact ((g.v x).s i) < 2*p i := by
  obtain ⟨hj,le,ne⟩ := strict
  have prec : i-1 < i := by have := hi.1; omega
  have left := (g.valid x).bar _ hj
  have center := (g.valid x).bar _ hi
  have earlier := (g.valid x).lt _ _ hj hi prec
  have cross := guard.smaller_contact center lt
  by_contra! deep
  have before : ((g.v x).s (i-1)).start < H.start := by
    rcases lt_trichotomy ((g.v x).s (i-1)).start H.start with h|h|h
    · exact h
    · have := (left.inject guard h).2;omega
    have := guard.order left h
    have := left.smaller_contact center earlier
    unfold Span.contact at *
    omega
  let y := Function.update x i false
  have step := g.pair hi x
  rw [←bit,Function.update_eq_self] at step
  have big : ((g.v x).s i).width + 31*p i ≤ n*p i+2 := by
    have := Nat.mul_le_mul_right (p i) lb
    unfold w at small
    omega
  obtain ⟨C,K,ret⟩ := center.turn g.rules.selected step.side.can big
  obtain ⟨rfl,rfl⟩ := Transport.undo_side step.side ret g.rules.selected
  obtain ⟨J,newbar,front,rear,_⟩ := Corner.passLeft (d:=21*a) ret g.rules.selected
    guard lt (.inl ⟨rfl,.inl (by omega)⟩)
  have loss := ret.loss_left g.rules.selected guard newbar front.same (by omega)
  have prior : ((g.v y).s (i-1)).start < J.start := by
    rw [←front.same, (step.left _ hj prec).same]
    exact before
  have eq := quiet31 hi hj prec newbar (by omega) prior rear
  apply ne
  rw [g.reduce hi,g.reduce hi (Function.update _ _ false)] at eq
  simp only [Function.update_self,Function.update_of_ne (show i ≠ i-1 by omega),
    Function.update_of_ne (show i+1 ≠ i-1 by omega),Function.update_of_ne (show i+1 ≠ i by omega)] at eq
  have := g.additive hi false
  cases right : x (i+1) <;> rw [right] at eq <;> omega

/-- A label every registration contains. -/
def Mandatory {D : RankData m} (g : Cube T D hn N p O) (x : State) (i : ℕ) : Prop :=
  g.mark x i 45 ∧ Essential (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i)

def Protected {D : RankData m} (g : Cube T D hn N p O) (x : State) (i : ℕ) : Prop :=
  g.w (Function.update x (i-1) false) i = g.w x i ∨
    g.w (Function.update x (i+1) false) i = g.w x i

theorem mandatory_of_full {D : RankData m} {g : Cube T D hn N p O} (full : g.mark x i 50) :
    g.Mandatory x i := ⟨Marked.weaken (d:=5) full,.inl full⟩

theorem StrictLeft.light (strict : g.StrictLeft i) (hi : On N i)
    (bit : x i = true) (small : g.w x i < 51*p i)
    (big : 68*p i < g.w (patch i false true false) i) :
    g.w (Function.update x (i+1) false) i ≠ g.w x i := by
  intro eq
  rw [←eq,g.reduce hi (Function.update x _ _),Function.update_self,
    Function.update_of_ne (by omega : i ≠ i+1),Function.update_of_ne (by omega : i-1 ≠ i+1),bit] at small
  obtain ⟨hj,sm,_⟩ := strict
  have lt : i-1<i := by have := hi.1;omega
  cases l : x (i-1) <;> rw [l] at small
  · omega
  let z := patch i false true false
  have step := g.next (x:=z) hj (by simp [z,patch,lt.ne])
  have before := (g.valid z).bar _ hj
  have center := (g.valid z).bar _ hi
  have c := before.smaller_contact center ((g.valid z).lt _ _ hj hi lt)
  have big' : 68*p i < ((g.v z).s i).width := big
  have loss := step.side.loss_right g.rules.selected center ((g.valid _).bar _ hi)
    (Front.same (step.right _ hi lt)) (by omega)
  unfold z at loss c
  rw [updL hi] at loss
  unfold w at small big
  omega

private theorem copy_flat47 {D : RankData m} {g : Cube T D hn N p O} (hi : On N i) (x : State) (j : ℕ) (ne : i ≠ j)
    (eq : g.w (Function.update x j false) i = g.w x i)
    (mark : g.mark (Function.update x j false) i 45) : g.mark x i 45 := by
  by_cases hj : On N j
  swap
  · have e : g.v (Function.update x j false) = g.v x := by
      apply g.agree
      intro u hu
      exact Function.update_of_ne (by rintro rfl;contradiction) ..
    unfold Cube.mark at *
    rwa [e] at mark
  cases bit : x j
  · rwa [←bit,Function.update_eq_self] at mark
  have step := g.pair hj x
  rw [←bit,Function.update_eq_self] at step
  have old := (g.valid (Function.update x j false)).bar _ hi
  have now := (g.valid x).bar _ hi
  rcases lt_or_gt_of_ne ne with lt|gt
  · have h := step.left _ hi lt
    exact Marked.copy_front mark now h.same (Marked.take_prefix h.full h.same)
      (by have := old.1;omega) eq.le
  · have h := step.right _ hi gt
    have rev := Marked.mirror mark (by decide) (old.mirror g.rules.selected)
    exact Marked.unmirror now (by decide)
      (rev.copy_front (now.mirror g.rules.selected) (Front.same h)
        (Marked.take_prefix (Front.full h) (Front.same h))
        (by rw [Square.Span.width_reflect];have := old.1;omega) eq.le)

theorem StrictLeft.mandatory (strict : g.StrictLeft i) (mix : PairMix T) (hi : On N i)
    (lb : 188 ≤ n) (bit : x i = true)
    (side : g.Protected x i) (big : 68*p i < g.w (patch i false true false) i) :
    g.Mandatory x i := by
  by_cases small : g.w x i < 51*p i
  swap
  · exact mandatory_of_full (Marked.of_long ((g.valid x).bar _ hi) (le_of_not_gt small))
  have eq := side.resolve_right (strict.light hi bit small big)
  have pos := hi.1
  have mk : g.mark x i 45 := by
    apply copy_flat47 hi x _ (by omega) eq
    apply g.mark_slide (j:=i+1) hi _ (.inl rfl) false (by decide)
    apply Marked.of_long ((g.valid _).bar _ hi)
    change 66*p i ≤ g.w _ i
    rw [g.reduce hi,Function.update_of_ne (show i-1≠i+1 by omega),Function.update_self,
      Function.update_of_ne (show i≠i+1 by omega),Function.update_of_ne (show i≠i-1 by omega),
      bit,Function.update_self]
    omega
  refine ⟨mk,.inr ?_⟩
  intro a H bar rich45
  refine ⟨strict.low hi lb bit small bar rich45.width,?_⟩
  intro lt
  by_contra! deep
  have block : Cut49.BlocksRight (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) :=
    ⟨_,_,bar,lt,(rich_iff_mark.mp rich45).weaken (d:=15),deep⟩
  have bound := g.blocked_bound (j:=i+1) mix hi (fun bad => by omega) (fun _ => block) (by omega) false
  rw [g.reduce hi,g.reduce hi x] at eq bound
  simp only [Function.update_self,Function.update_of_ne (show i ≠ i-1 by omega),
    Function.update_of_ne (show i+1 ≠ i-1 by omega),Function.update_of_ne (show i ≠ i+1 by omega),
    Function.update_of_ne (show i-1 ≠ i+1 by omega),bit] at eq bound
  rw [g.reduce hi,bit] at small
  have add := g.additive hi true
  cases l : x (i-1) <;> cases r : x (i+1) <;> rw [l,r] at eq <;> rw [l,r] at bound small <;> omega

#print axioms StrictLeft.mandatory
end Cube
end Burnside253.Paths.Track
end

-- Burnside253/NextCost
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! A short active image with a free neighbour bit costs at least
n-94 periods in the original word. Such a source crosses the seam. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


open Descending (State)
namespace Cube
variable {D : RankData m}

/-- A protected active image omitted by an admissible list forces contact. -/
def ShortCost (g : Cube T D one N p O) (U M : Wd m) : Prop :=
  ∀ i (x : State), On N i → x i = true → g.Protected x i → ¬g.Mandatory x i → Meets U M (O.s i)

private theorem copy_flat {g : Cube T D one N p O} (hi : On N i) (x : State) (j : ℕ) (ne : i ≠ j) (size : 45 ≤ t)
    (eq : g.w (Function.update x j false) i = g.w x i)
    (mark : g.mark (Function.update x j false) i t) : g.mark x i t := by
  by_cases hj : On N j
  swap
  · have e : g.v (Function.update x j false) = g.v x := by
      apply g.agree
      intro u hu
      exact Function.update_of_ne (by rintro rfl;contradiction) ..
    unfold Cube.mark at *
    rwa [e] at mark
  cases bit : x j
  · rwa [←bit,Function.update_eq_self] at mark
  have step := g.pair hj x
  rw [←bit,Function.update_eq_self] at step
  have old := (g.valid (Function.update x j false)).bar _ hi
  have now := (g.valid x).bar _ hi
  rcases lt_or_gt_of_ne ne with lt|gt
  · have h := step.left _ hi lt
    exact Marked.copy_front mark now h.same (Marked.take_prefix h.full h.same)
      (by have := old.1;omega) eq.le
  · have h := step.right _ hi gt
    have rev := Marked.mirror mark (by omega) (old.mirror g.rules.selected)
    exact Marked.unmirror now (by omega)
      (rev.copy_front (now.mirror g.rules.selected) (Front.same h)
        (Marked.take_prefix (Front.full h) (Front.same h))
        (by rw [Square.Span.width_reflect];have := old.1;omega) eq.le)

/-- A missing mark persists after resetting a flat neighbour.
After resetting the other, the isolated image cannot contain a
clean run of the requested number of copies. -/
theorem isolated_short {g : Cube T D one N p O} {x : State}
    (size : 45 ≤ t) (hi : On N i) (bit : x i = true)
    (eq : g.w (Function.update x (i-1) false) i = g.w x i ∨
      g.w (Function.update x (i+1) false) i = g.w x i)
    (miss : ¬g.mark x i t) :
    g.w (patch i false true false) i < (t+21)*p i := by
  by_contra! big
  apply miss
  have pos := hi.1
  rcases eq with e|e
  · apply copy_flat hi x _ (by omega) size e
    apply g.mark_slide (j:=i+1) hi _ (.inl rfl) false size
    apply Marked.of_long ((g.valid _).bar _ hi)
    change (t+21)*p i ≤ g.w _ i
    rw [g.reduce hi,Function.update_of_ne (show i-1≠i+1 by omega),Function.update_self,
      Function.update_of_ne (show i≠i+1 by omega),Function.update_of_ne (show i≠i-1 by omega),
      bit,Function.update_self]
    rw [Nat.add_mul] at big
    rw [Nat.add_mul];exact big
  apply copy_flat hi x _ (by omega) size e
  apply g.mark_slide (j:=i-1) hi _ (.inr (by omega)) false size
  apply Marked.of_long ((g.valid _).bar _ hi)
  change (t+21)*p i ≤ g.w _ i
  rw [g.reduce hi,Function.update_self,Function.update_of_ne (show i≠i-1 by omega),
    Function.update_of_ne (show i≠i+1 by omega),bit,
    Function.update_of_ne (show i+1≠i-1 by omega),Function.update_self]
  exact big


theorem ShortCost.protected_high {g : Cube T D one N p O} (cost : ShortCost g U M)
    {x : State} (hi : On N i) (bit : x i = true)
    (eq : g.Protected x i) (miss : ¬g.Mandatory x i) :
    Meets U M (O.s i) := cost i x hi bit eq miss

theorem pin_mandatory [Stable T] (g : Cube T (withRoots T) one N p O)
    (ix : Index (nextRoots T one) N p O)
    (mix : Mix T ∨ 211 ≤ n) (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T)
    (pre : U <+: O.w) (pre' : U <+: X) (hi : On N i) (bad : (O.s i).stop < U.length)
    {x : State} (bit : x i = true) (side : g.Protected x i) : g.Mandatory x i := by
  by_cases full : g.mark x i 50
  · exact mandatory_of_full full
  have small := isolated_short (by decide) hi bit side full
  have strict := g.pin_strict mix lb ix left pre pre' hi bad small.le
  exact strict.mandatory Stable.mix hi (by omega) bit side (g.pin_beforeMix mix lb ix left pre pre' hi bad)

theorem pin_mandatory_right [Stable T] (g : Cube T (withRoots T) one N p O)
    (ix : Index (nextRoots T one) N p O)
    (mix : Mix T ∨ 211 ≤ n) (lb : 191 ≤ n) (right : Z ∈ Decided.fixedWords T)
    (suf : V <:+ O.w) (suf' : V <:+ Z) (hi : On N i) (bad : O.w.length < V.length+(O.s i).start)
    {x : State} (bit : x i = true) (side : g.Protected x i) : g.Mandatory x i := by
  obtain ⟨q,H,B,f,base,iz,_,_⟩ := g.reversed_chart ix (by omega)
  let y := fun j => x (N+1-j)
  have bits (j : ℕ) (hj : On N j) : y (N+1-j) = x j := by
    unfold y
    rw [show N+1-(N+1-j)=j by have := hj.2;omega]
  have rev := g.reflect_from f base bits
  have width : f.w y (N+1-i) = g.w x i := rev.width hi
  have protected' : f.Protected y (N+1-i) := by
    rcases side with e|e
    · right
      rw [width,←e]
      apply Reflected.width (p:=p) (q:=q) _ hi
      apply g.reflect_from f base
      intro j hj
      simp only [Function.update_apply,bits _ hj]
      have := hi.1
      have := hi.2
      have := hj.2
      split_ifs <;> first | rfl | omega
    left
    rw [width,←e]
    apply Reflected.width (p:=p) (q:=q) _ hi
    apply g.reflect_from f base
    intro j hj
    simp only [Function.update_apply,bits _ hj]
    have := hi.2
    have := hj.2
    split_ifs <;> first | rfl | omega
  have early : (H.s (N+1-i)).stop < (invRev V).length := by
    have bound := (g.pin_start.bar _ hi).bound
    rw [base.stop hi bound,FreeGroup.invRev_length]
    unfold Square.Span.stop at bound
    omega
  obtain ⟨mk,ess⟩ := f.pin_mandatory iz mix lb (fixed_rev146 (by omega) right)
    (by rw [base.word];exact prefix_invRev_of_suffix suf) (prefix_invRev_of_suffix suf') hi.reverse
    early ((bits _ hi).trans bit) protected'
  unfold mark at mk
  rw [rev.word,rev.span _ hi,rev.period _ hi] at mk ess
  have old := (g.valid x).bar _ hi
  have back := ess.mirror (old.mirror g.rules.selected)
  rw [FreeGroup.invRev_length,FreeGroup.invRev_invRev,Square.Span.refl_twice old.bound] at back
  exact ⟨Marked.unmirror old (by decide) mk,back⟩

end Cube

theorem Contact.unseen_not50 {D : RankData m} {g : Cube T D one N p O} {l : Cube T D one K v Y}
    {x : State} (ct : Contact g l x) (il : Index (nextRoots T one) K v Y)
    (mem : i ∈ g.unseen x K Y) : ¬g.Mandatory x i := by
  rintro ⟨full,essential⟩
  obtain ⟨act,absent⟩ := Cube.mem_unseen.mp mem
  unfold Cube.mark at full
  rw [ct.word] at full essential
  obtain ⟨j,hj,e,_⟩ := il.essential (rich_iff_mark.mpr full) essential
  exact absent j ⟨act.1,hj,congrArg Square.Span.start e.symm⟩

theorem Records.pin_contact [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (mix : Mix T ∨ 211 ≤ n) (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : U <+: X) (suf : V <:+ Z) (word : O.w = U++M++V) : Cube.ShortCost g U M := by
  intro i x hi bit side miss
  constructor
  · by_contra! bad
    exact miss (g.pin_mandatory ix mix lb left (show U <+: O.w from ⟨M++V,by rw [word,List.append_assoc]⟩)
      pre hi bad bit side)
  by_contra! bad
  exact miss (g.pin_mandatory_right ix mix lb right (show V <:+ O.w from ⟨U++M,word.symm⟩)
    suf hi (by rw [word,List.length_append,List.length_append];omega) bit side)
#print axioms Records.pin_contact
end Burnside253.Paths.Track
end

-- Burnside253/ClearSource
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A short active image can face wide copies on at most one side.
Its original length then forces it to meet the seam. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


def OpenBefore (g : Cube T D one N p O) (x : State) (i : ℕ) : Prop :=
  g.w (Function.update x (i-1) false) i = g.w x i

def OpenAfter (g : Cube T D one N p O) (x : State) (i : ℕ) : Prop :=
  g.w (Function.update x (i+1) false) i = g.w x i

theorem Cube.protected_left (g : Cube T D one N p O)
    (gap : Corridor (g.v x) (active N x) (i-1) a a)
    (bar : Bar (nextRoots T one) (g.v x).w d ⟨a,B⟩) (big : Marked (nextRoots T one) (g.v x).w d ⟨a,B⟩ 30)
    (src : i ∈ active N x) : OpenBefore g x i := by
  have pos := (mem_active.mp src).1.1
  have e := g.corridor_back bar gap big (by rwa [Nat.sub_add_cancel pos])
  rw [Nat.sub_add_cancel pos] at e
  have fix := congrArg Span.width e
  exact fix

theorem Cube.protected_right (g : Cube T D one N p O)
    (gap : Corridor (g.v x) (active N x) i a a)
    (bar : Bar (nextRoots T one) (g.v x).w d ⟨a,B⟩) (big : Marked (nextRoots T one) (g.v x).w d ⟨a,B⟩ 30)
    (src : i ∈ active N x) : OpenAfter g x i :=
  congrArg Span.width (g.corridor_front bar gap big src)

theorem not_both (small : i ∈ g.shortActive x)
    (l : OpenBefore g x i) (r : OpenAfter g x i) : False := by
  obtain ⟨⟨hi,bit⟩,lt⟩ := Cube.mem_shortActive.mp small
  exact lt.not_ge (g.two_protected hi bit l r)

structure StrongSource (O : Config m) (U M : Wd m) (p : ℕ → ℕ) (i : ℕ) : Prop where
  meets : Meets U M (O.s i)
  wide : 105*p i ≤ (O.s i).width

theorem Cube.strong_source (g : Cube T D one N p O)
    (lb : 191 ≤ n) (cost : Cube.ShortCost g U M) (fitL : Fits (nextRoots T one).set (n+44) U)
    (fitR : Fits (nextRoots T one).set (n+44) V)
    (word : O.w = U++M++V)
    (small : i ∈ g.shortActive x) (unmark : ¬g.mark x i 45)
    (reach : OpenBefore g x i ∨ OpenAfter g x i) : StrongSource O U M p i := by
  obtain ⟨⟨hi,bit⟩,lt⟩ := mem_shortActive.mp small
  have big := cost.protected_high hi bit reach (fun h => unmark h.1)
  have cut := Cube.isolated_short (by decide) hi bit reach unmark
  have wide := ((g.pin_step hi).side.cost g.rules.selected).1
  unfold Cube.w at cut
  have np := Nat.mul_le_mul_right (p i) lb
  exact ⟨big,by omega⟩

private theorem anchor109 {I : Span}
    (seam : Seam (nextRoots T one) U M V)
    (bar : Bar (nextRoots T one) (U++M++V) r I) (wide : 105*r ≤ I.width) :
    I.start+35*r ≤ U.length ∨ U.length+M.length+35*r ≤ I.stop := by
  obtain ⟨_,_,recognize⟩ := seam.recognize
  by_contra! bad
  have hlen : max I.start U.length + 31*r < min I.stop (U.length+M.length) := by
    unfold Span.stop at *
    have := bar.pos
    omega
  have := (recognize bar hlen).2.2
  omega

theorem strong_pair (ix : Index (nextRoots T one) N p O)
    (ord : Ordered (nextRoots T one) N p O) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V)
    (hi : On N i) (hj : On N j) (lt : i < j)
    (l : StrongSource O U M p i) (r : StrongSource O U M p j) :
    (O.s i).start ≤ U.length ∧ U.length+M.length ≤ (O.s j).stop := by
  have first := ord.bar _ hi
  have last := ord.bar _ hj
  have sep := first.contact last (ix.strict hi hj lt).1
  rw [word] at first last
  have lo := anchor109 seam first l.wide
  have up := anchor109 seam last r.wide
  have pre := l.meets.1
  have suf := r.meets.2
  unfold Span.contact at sep
  omega

end Burnside253.Paths.Track
end

-- Burnside253/NextTriples
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A triple of output places requires a seam contact, provided
the only possible matched sources there are seam contacts. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}

namespace Records
variable (h : Records g A) (ix : Index (nextRoots T one) N p O)
    {x : Descending.State}
    (ct : Contact g l x) (il : Index (nextRoots T one) K v Y)
    (cost : Cube.ShortCost g U M)
    (fitL : Fits (nextRoots T one).set (n+44) U)
    (fitR : Fits (nextRoots T one).set (n+44) V)
    (word : O.w = U++M++V)
include h ix ct il cost fitL fitR word

theorem triple [Stable T] (core : Essential (nextRoots T one) Y.w (v b) (Y.s b)) (oa : On K a) (ob : On K b) (oc : On K c)
    (ab : a < b) (bc : b < c)
    (meet : ∀ i j, MatchSites N K (g.v x) Y i j → a ≤ j → j ≤ c → Meets U M (O.s i)) :
    ∃ j, On N j ∧ Meets U M (O.s j) ∧ (Y.s a).start ≤ ((g.v x).s j).start ∧
      ((g.v x).s j).start ≤ (Y.s c).start := by
  by_contra! no
  have avoid (i) (hi : On N i) (lo : (Y.s a).start ≤ ((g.v x).s i).start)
      (up : ((g.v x).s i).start ≤ (Y.s c).start) :
      ¬ Meets U M (O.s i) := fun m => (no i hi m lo).not_ge up
  have short (i) (hi : On N i) (lo : (Y.s a).start ≤ ((g.v x).s i).start)
      (up : ((g.v x).s i).start ≤ (Y.s c).start) : ¬g.Mandatory x i := by
    rintro ⟨wide,ess⟩
    unfold Cube.mark at wide
    rw [ct.word] at wide ess
    obtain ⟨j,hj,eq,_⟩ := il.essential (rich_iff_mark.mpr wide) ess
    have v : MatchSites N K (g.v x) Y i j := ⟨hi,hj,congrArg Square.Span.start eq.symm⟩
    exact avoid _ hi lo up (meet _ _ v ((il.le_start oa v.2.1).mpr (lo.trans_eq v.2.2))
      ((il.le_start v.2.1 oc).mpr (v.2.2.symm.le.trans up)))
  have d := (il.strict oa ob ab).1
  have e := (il.strict ob oc bc).1
  have miss (i) (hi : On N i) : ((g.v x).s i).start ≠ (Y.s b).start := by
    intro eq
    exact avoid _ hi (by omega) (by omega) (meet i b ⟨hi,ob,eq⟩ ab.le bc.le)
  obtain ⟨i,on,bit,lo,hi,eq⟩ := ct.protected_triple il Stable.mix ix core oa ob oc ab bc ⟨ob, fun i h => miss i h.1 h.2.2⟩
  exact avoid _ on lo hi (cost.protected_high on bit eq (short _ on lo hi))

end Records
end Burnside253.Paths.Track
end
