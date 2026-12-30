module
public import Stage20
public import Stage32
public import Stage36
public import Stage38

@[expose] public section

-- Burnside253/ClearFront
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Apply the phase obstruction to a full cyclic mark of the actual
word at any position of the grid, including the final mark. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Windows.Terminal
open FreeGroup (invRev)
variable {m n k i b s t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {W a P Q Z F G : Wd m} {y V : Line (Fin m × Bool)}

theorem CyclicMark.length_eq (h : CyclicMark T one W a P Q i) :
    W.length = P.length+Q.length := by
  simpa only [List.length_rotate,List.length_append] using congrArg List.length h.word

theorem CyclicMark.position (h : CyclicMark T one W a P Q i)
    (vp : V.p = W.length)
    (cell : ∀ j, j < W.length → (W.rotate i)[j]? = some (V.letter (s+j))) :
    ∃ x, (nextRoots T one).family.current x ∧ x.p = a.length ∧ Match V x s P.length ∧
      (P.length < V.p → V.letter (s+V.p-1) ≠ x.letter (s+x.p-1)) := by
  have ha := (nextRoots T one).primitive _ h.root
  have pos := ha.length_pos
  have len := h.length_eq
  obtain ⟨r,rd⟩ := h.power.letters
  obtain ⟨u,align'⟩ := Windows.align ha r 0 s
  let x := lineOf a ha u
  have txt (j : ℕ) (hj : j < P.length) : P[j]? = some (x.letter (s+j)) := by
    unfold x
    rw [align',zero_add,lineOf_pw,rd _ hj]
  refine ⟨x,⟨_,h.root,u,rfl⟩,rfl,?_,?_⟩
  · intro j lo hi
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
    have e := cell d (by omega)
    rw [h.word,List.getElem?_append_left (by omega),txt _ (by omega)] at e
    exact (Option.some.inj e).symm
  · intro lt same
    have q : Q ≠ [] := by intro nil;rw [nil,List.length_nil] at len;omega
    let z := Q.getLast q
    have split : Q = Q.dropLast++[z] := (List.dropLast_concat_getLast q).symm
    have last : some z = some (x.letter (s+a.length-1)) := by
      have e := cell (W.length-1) (by omega)
      rw [h.word,split,←List.append_assoc,List.getElem?_append_right
        (by rw [List.length_append,List.length_dropLast];omega),
        show W.length-1-(P++Q.dropLast).length = 0 by
          rw [List.length_append,List.length_dropLast];omega,
        show s+(W.length-1)=s+V.p-1 by omega,same] at e
      exact e
    apply h.left _ _ split
    apply fracPower_of_letters pos (ρ:=u+(s+a.length-1))
    intro j hj
    cases j with
    | zero =>
      rw [Nat.add_zero,←lineOf_pw ha]
      exact last
    | succ j =>
      rw [List.length_cons] at hj
      rw [List.getElem?_cons_succ,txt _ (by omega),show u+(s+a.length-1)+(j+1)=u+(s+j)+a.length by omega,
        pw_add_length,lineOf_pw]

theorem CyclicMark.front (h : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Z = F++ten W++G)
    (at_grid : s = F.length+i+t*W.length)
    (fin : s+(W.length+2*a.length) ≤ F.length+10*W.length)
    (cy : (nextRoots T one).family.current y)
    (rd : Reads Z y s (s+(W.length+2*a.length))) : False := by
  obtain ⟨V,vp,rv⟩ := ten_reads hw F G
  rw [eq] at rd
  have cell (j : ℕ) (hj : j < W.length) : (W.rotate i)[j]? = some (V.letter (s+j)) := by
    have bound : i+t*W.length+j < 10*W.length := by omega
    have e := rv.at_pos (F.length+(i+t*W.length+j)) (by omega) (by omega)
    rw [at_middle _ _ _ (by rw [length_flatten_replicate];omega),
      Sec72.getElem?_pow bound,show F.length+(i+t*W.length+j)=s+j by omega,
      show i+t*W.length+j=j+i+t*W.length by omega,
      periodic_add_mul (pw_add_length W)] at e
    rwa [←pw_of_lt (by rw [List.length_rotate];exact hj),Sec72.pw_rotate]
  obtain ⟨x,cx,xp,hx,block⟩ := h.position vp cell
  have len := h.length_eq
  have start := h.start
  apply terminal_forward cx cy hx (by omega) (by omega) block
  intro j lo hi
  exact Option.some.inj ((rv.at_pos j (by omega) (by omega)).symm.trans
    (rd.at_pos j lo (by omega)))

end Burnside253.Paths.Hub
end

-- Burnside253/ClearTerminalRev
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! Reversal of a cyclic mark in the actual phase of the inverse word. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Windows.Terminal
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {W a P Q : Wd m}

theorem NewFree.rev_prim (hw : NewFree T W) : Primitive (invRev W) :=
  S41.primitive_invRev hw.1

private theorem back_word (ph : i < W.length) (eq : W.rotate i = P++Q) :
    (invRev W).rotate (back i W.length P.length) = invRev P ++ invRev Q := by
  have rev : (invRev W).rotate (W.length-i) = invRev (W.rotate i) := by
    rw [List.rotate_eq_drop_append_take ph.le,FreeGroup.invRev_append]
    have split : invRev W = invRev (W.drop i) ++ invRev (W.take i) := by
      rw [←FreeGroup.invRev_append,List.take_append_drop]
    have size : W.length-i = (invRev (W.drop i)).length := by
      rw [FreeGroup.invRev_length,List.length_drop]
    rw [split,size,List.rotate_append_length_eq]
  have turn : (invRev W).rotate (W.length-i+Q.length) = invRev P ++ invRev Q := by
    rw [←List.rotate_rotate,rev,eq,FreeGroup.invRev_append,
      ←FreeGroup.invRev_length (L₁:=Q),List.rotate_append_length_eq]
  have len := congrArg List.length eq
  rw [List.length_rotate,List.length_append] at len
  by_cases early : i+P.length ≤ W.length
  · have d : delta i W.length P.length = 1 := ite_eq_left early
    rw [show W.length-i+Q.length = (invRev W).length+back i W.length P.length by
      rw [FreeGroup.invRev_length,back,d];omega,←List.rotate_rotate,List.rotate_length] at turn
    exact turn
  have d : delta i W.length P.length = 0 := ite_eq_right early
  rwa [show W.length-i+Q.length = back i W.length P.length by rw [back,d];omega] at turn

theorem CyclicMark.rev (h : CyclicMark T one W a P Q i) :
    CyclicMark T one (invRev W) (invRev a) (invRev P) (invRev Q)
      (back i W.length P.length) := by
  have len := congrArg List.length h.word
  rw [List.length_rotate,List.length_append] at len
  have start := h.start
  have pos := h.root.prim.length_pos
  refine ⟨h.root.inverse le_rfl,?_,back_word h.phase h.word,fracPower_invRev h.power,?_,?_,?_,?_⟩
  · rw [FreeGroup.invRev_length]
    exact (back_spec h.phase (by omega) (by omega)).1
  · rwa [FreeGroup.invRev_length,FreeGroup.invRev_length]
  · rw [FreeGroup.invRev_length,FreeGroup.invRev_length]
    exact h.stop
  · intro x R eq fr
    have cut := congrArg invRev eq
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_cons,S71d.invRev_singleton] at cut
    have p := fracPower_invRev fr
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append,FreeGroup.invRev_invRev,
      S71d.invRev_singleton,List.singleton_append] at p
    exact h.left _ _ cut p
  intro R x eq fr
  have cut := congrArg invRev eq
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append,S71d.invRev_singleton,
    List.singleton_append] at cut
  have p := fracPower_invRev fr
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_cons,FreeGroup.invRev_invRev,
    S71d.invRev_singleton] at p
  exact h.right _ _ cut p

end Burnside253.Paths.Hub
end

-- Burnside253/ClearEnd
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! Both terminal inequalities for actual readings, with no
assumption about the state of the product or the active list. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Windows.Terminal
open FreeGroup (invRev)
variable {m n k i b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {W a P Q Z F G : Wd m}

theorem CyclicMark.leftOK (h : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Z = F++ten W++G) :
    ∀ y, (nextRoots T one).family.current y → ∀ b, b ≤ F.length+10*W.length →
      Reads Z y F.length b → endOK i W.length P.length a.length (b-F.length) := by
  intro y cy b up rd inside
  have ord := rd.order
  constructor
  · by_contra! bad
    obtain ⟨z,cz,_,rev⟩ := Track.reverse_read cy rd
    have revword : invRev Z = invRev G++ten (invRev W)++invRev F := by
      simp only [eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
    have size : Z.length = F.length+10*W.length+G.length := by
      rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
    have len := h.length_eq
    have pos := ((nextRoots T one).primitive _ h.root).length_pos
    have wide := h.start
    have spec := (back_spec (w:=P.length) h.phase (by omega) (by omega)).2.1
    apply h.rev.front (S41.primitive_invRev hw) revword
      (t:=8+delta i W.length P.length) rfl _ cz
    · simp only [FreeGroup.invRev_length]
      exact rev.restrict (by omega) (by omega) (by omega)
    · simp only [FreeGroup.invRev_length]
      omega
  · by_contra! bad
    apply h.front hw eq (t:=0) (s:=F.length+i) (by simp) (by omega) cy
    exact rd.restrict (by omega) (by omega) (by omega)

theorem CyclicMark.rightOK (h : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Z = F++ten W++G) :
    ∀ y, (nextRoots T one).family.current y → ∀ b, F.length ≤ b →
      Reads Z y b (F.length+10*W.length) →
        endOK (back i W.length P.length) W.length P.length a.length (F.length+10*W.length-b) := by
  intro y cy b lo rd
  obtain ⟨z,cz,_,rev⟩ := Track.reverse_read cy rd
  have revword : invRev Z = invRev G++ten (invRev W)++invRev F := by
    simp only [eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have size : Z.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have test := h.rev.leftOK (S41.primitive_invRev hw) revword z cz (Z.length-b)
  simp only [FreeGroup.invRev_length] at test
  rw [show Z.length-(F.length+10*W.length) = G.length by omega] at rev
  have test' := test (by omega) rev
  rwa [show Z.length-b-G.length = F.length+10*W.length-b by omega] at test'

end Burnside253.Paths.Hub
end

-- Burnside253/ClearTerminalPhase
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The root in the phase of a cyclic mark, its terminal remainder,
and the period bound for every current reading through the mark. -/
namespace Burnside253.Paths.Hub.CyclicMark
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows

variable {m n k i s t z : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {W a b P Q R Z : Wd m} {y : Line (Fin m × Bool)}

theorem phase_root (h : CyclicMark T one W a P Q i) :
    ∃ b ∈ (nextRoots T one).set, b.length = a.length ∧
      ∃ R, R <+: b ∧ R.length < b.length ∧ P = ten b ++ R := by
  have pos := (nextRoots T one).primitive _ h.root
  obtain ⟨j,M,pre⟩ := S44b.frac_prefix_rot pos.length_pos h.power
  let b := a.rotate j
  have size : b.length = a.length := List.length_rotate a j
  have hit : b ∈ (nextRoots T one).set := (nextRoots T one).rotate _ h.root j
  have start := h.start
  have stop := h.stop
  have lower : ten b <+: P :=
    S44b.prefix_pow_comparable (List.prefix_refl _) pre
      (by rw [ten,length_flatten_replicate,size];exact start)
  have upper : P <+: (List.replicate (10+1) b).flatten :=
    S44b.prefix_pow_comparable pre (List.prefix_refl _)
      (by rw [length_flatten_replicate,size];exact stop.le)
  obtain ⟨R,eq⟩ := lower
  obtain ⟨U,up⟩ := upper
  have base : R <+: b := by
    rw [←eq,List.append_assoc,S71d.pow_succ_eq'] at up
    exact ⟨U,List.append_cancel_left up⟩
  have len := congrArg List.length eq
  rw [List.length_append,ten,length_flatten_replicate] at len
  exact ⟨b,hit,size,R,base,by omega,eq.symm⟩

theorem remainder_pos (h : CyclicMark T one W a P Q i)
    (hw : Primitive W) (nil : Q = []) (eq : P = ten b ++ R) : 0 < R.length := by
  by_contra! small
  have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
  have rot : W.rotate i = ten b := by
    rw [h.word,nil,eq,empty,List.append_nil,List.append_nil]
  have := L515.primitive_rotate hw i b 10 rot
  omega

theorem full_phase (h : CyclicMark T one W a P [] i) (hw : Primitive W) :
    ∃ b ∈ (nextRoots T one).set, b.length = a.length ∧
      ∃ R, R <+: b ∧ 0 < R.length ∧ R.length < b.length ∧ P = ten b ++ R := by
  obtain ⟨b,hit,size,R,pre,lt,eq⟩ := h.phase_root
  exact ⟨b,hit,size,R,pre,h.remainder_pos hw rfl eq,lt,eq⟩

theorem period_of_letters (h : CyclicMark T one W a P Q i)
    (cy : (nextRoots T one).family.current y)
    (rd : ∀ j, j < 10*a.length → P[j]? = some (y.letter (z+j))) : y.p < 10*a.length := by
  obtain ⟨r,hp⟩ := h.power.letters
  have start := h.start
  let x := lineOf a ((nextRoots T one).primitive _ h.root) r
  have cx : (nextRoots T one).family.current x := ⟨a,h.root,r,rfl⟩
  by_contra! bad
  apply (nextRoots T one).family.exclude cx cy bad 0 z
  intro j hj
  change j < 10*a.length at hj
  apply Option.some.inj
  unfold x
  rw [Nat.zero_add,lineOf_pw,←hp _ (by omega),rd _ hj]

theorem read_period (h : CyclicMark T one W a P Q i)
    (cy : (nextRoots T one).family.current y) (rd : Reads Z y s t)
    (lo : s ≤ z) (hi : z+P.length ≤ t)
    (cell : ∀ j, j < P.length → Z[z+j]? = P[j]?) : y.p < 10*a.length := by
  have start := h.start
  apply h.period_of_letters (z:=z) cy
  intro j hj
  rw [←cell _ (by omega),rd.at_pos _ (by omega) (by omega)]

theorem frac_period (h : CyclicMark T one W a P Q i)
    (root : b ∈ (nextRoots T one).set) (fr : FracPower b P) : b.length < 10*a.length := by
  obtain ⟨r,hp⟩ := fr.letters
  have start := h.start
  let y := lineOf b ((nextRoots T one).primitive _ root) r
  have cy : (nextRoots T one).family.current y := ⟨b,root,r,rfl⟩
  apply h.period_of_letters (z:=0) cy
  intro j hj
  unfold y
  rw [Nat.zero_add,lineOf_pw,hp _ (by omega)]

end Burnside253.Paths.Hub.CyclicMark
end

-- Burnside253/ClearCellsGrid
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! The terminal estimates leave six consecutive complete markers
between the two flanks. The two outside ones serve as guards. -/
namespace Burnside253.Windows.Terminal
variable {q h v w ρ b e : ℕ}

theorem six_between (phase : h < v) (pos : 0 < w) (fit : w ≤ v) (big : 10*ρ ≤ w)
    (left : endOK h v w ρ (b-q))
    (right : endOK (back h v w) v w ρ (q+10*v-e)) :
    let G := grid q h v w pos fit
    ∃ i, i+5 < G.size ∧ b ≤ G.lo i ∧ G.hi (i+5) ≤ e ∧
      G.hi i ≤ G.lo (i+5) ∧ 4 ≤ G.whole (G.hi i) (G.lo (i+5)) := by
  let G := grid q h v w pos fit
  have all : G.whole q (q+10*v) = 9+delta h v w := total phase pos fit
  have sides := bound phase pos fit big left right
  have enough : 6 ≤ G.whole b e := by
    have cut1 := G.one_cut q b (q+10*v)
    have cut2 := G.one_cut b e (q+10*v)
    change G.whole q b + G.whole e (q+10*v) ≤ 1+delta h v w at sides
    omega
  unfold Grid.whole at enough
  let i := G.starts b
  obtain ⟨last,_,high⟩ := (G.contains_iff (a:=b) (b:=e) (i:=i+5)).mpr
    ⟨by unfold i;omega,by unfold i;omega⟩
  have low := ((G.contains_iff (a:=b) (b:=e) (i:=i)).mpr
    ⟨le_rfl,by unfold i;omega⟩).2.1
  have pre : G.starts (G.hi i) ≤ i+1 := by
    by_contra! bad
    exact (G.starts_spec.mp bad).2.not_ge (next_cell G i)
  have post : i+4 < G.ends (G.lo (i+5)) :=
    G.ends_spec.mpr ⟨by omega,next_cell G (i+4)⟩
  have mid := G.ends_le_starts (G.lo (i+5))
  have lt : G.hi i ≤ G.lo (i+5) := by
    by_contra! bad
    have := G.starts_mono bad.le
    omega
  exact ⟨i,last,low,high,lt,by change 4 ≤ G.ends (G.lo (i+5))-G.starts (G.hi i);omega⟩

end Burnside253.Windows.Terminal

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (State)
open Windows.Terminal (back grid endOK)
variable {m n k N i j r s c d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ} {O Y : Config m} {x : State}
    {P Q a F G W Z : Wd m}

namespace Hub.CyclicMark
theorem mark_pos (mark : CyclicMark T one W a P Q i) : 0 < P.length := by
  have := ((nextRoots T one).primitive a mark.root).length_pos
  have := mark.start
  omega

theorem mark_fit (mark : CyclicMark T one W a P Q i) : P.length ≤ W.length := by
  have := congrArg List.length mark.word
  rw [List.length_rotate,List.length_append] at this
  omega

/-- Place ten periods at the start of any complete mark. This includes
index nine whenever the partial final turn is long enough. -/
theorem mark_gate (mark : CyclicMark T one W a P Q i) (eq : Z = F++ten W++G)
    (base : F.length+i+r*W.length+P.length ≤ F.length+10*W.length) :
    ClearGate (nextRoots T one) Z (F.length+i+r*W.length)
      (F.length+i+r*W.length+10*a.length) := by
  let t := F.length+i+r*W.length
  have hp := (nextRoots T one).primitive a mark.root
  have long := mark.start
  obtain ⟨u,occ⟩ := mark.power.letters
  obtain ⟨b,shift⟩ := Windows.align hp u 0 t
  have len : Z.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  refine ⟨lineOf a hp b,⟨_,mark.root,b,rfl⟩,rfl,?_⟩
  change Reads Z _ t (t+10*a.length)
  refine ⟨by omega,by unfold t;omega,?_⟩
  intro l lo hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  have lt : k < P.length := by omega
  have le : k < (W.rotate i).length := by rw [mark.word,List.length_append];omega
  have bd : k+i+r*W.length < 10*W.length := by omega
  rw [shift,lineOf_pw,Nat.zero_add,←occ k lt,eq,
    show t+k=F.length+(k+i+r*W.length) by unfold t;omega,
    at_middle _ _ _ (by rw [ten,length_flatten_replicate];omega),ten,
    Sec72.getElem?_pow bd,periodic_add_mul (pw_add_length W),←Sec72.pw_rotate,
    pw_of_lt le,mark.word,List.getElem?_append_left lt]

end Hub.CyclicMark
end Burnside253.Paths
end

-- Burnside253/ClearCellsTerminal
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Apply the terminal obstruction to the actual flanks. The four
middle marks are kept by undoing turns with the outside two as guards. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (State)
open Windows.Terminal (back grid endOK)
variable {m n k N i j r s c d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ} {O Y : Config m} {x : State}
    {P Q a F G W Z : Wd m}

private theorem maximal_length (test : ℕ → Prop) (n : ℕ) (zero : test 0) :
    ∃ l, l ≤ n ∧ test l ∧ ∀ t, t ≤ n → test t → t ≤ l := by
  classical
  let l := Nat.findGreatest test n
  refine ⟨l,Nat.findGreatest_le _,?_,?_⟩
  · by_cases eq : l = 0
    · rwa [eq]
    exact Nat.findGreatest_of_ne_zero (P:=test) (n:=n) rfl eq
  intro t tn ht
  by_contra! bad
  exact Nat.findGreatest_is_greatest (P:=test) bad tn ht

namespace Track.Cube

variable (g : Cube T D one N p O) (ha : NewFree T W) (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅)
    (mark : CyclicMark T one W a P Q i)
    (leftOK : ∀ y, (nextRoots T one).family.current y → ∀ b, b ≤ F.length+10*W.length →
      Reads (g.v x).w y F.length b → endOK i W.length P.length a.length (b-F.length))
    (rightOK : ∀ y, (nextRoots T one).family.current y → ∀ b, F.length ≤ b →
      Reads (g.v x).w y b (F.length+10*W.length) →
      endOK (back i W.length P.length) W.length P.length a.length (F.length+10*W.length-b))
include g ha eq none mark leftOK rightOK
theorem terminal_flanks :
    ∃ j b e, j ≤ N ∧ F.length ≤ b ∧ e ≤ F.length+10*W.length ∧
      endOK i W.length P.length a.length (b-F.length) ∧
      endOK (back i W.length P.length) W.length P.length a.length (F.length+10*W.length-e) ∧
      (∀ t ∈ active N x, t ≤ j → ((g.v x).s t).stop ≤ b) ∧
      (∀ t ∈ active N x, j < t → e ≤ ((g.v x).s t).start) := by
  have valid := g.valid x
  obtain ⟨j,hj,left,right⟩ := valid.toOrdered.window_split none
  have mp := mark.mark_pos
  have vp := ha.1.length_pos
  obtain ⟨l,hl,lok,lmax⟩ := maximal_length (endOK i W.length P.length a.length)
    (10*W.length) (by intro bad;omega)
  obtain ⟨r,hr,rok,rmax⟩ := maximal_length
    (endOK (back i W.length P.length) W.length P.length a.length)
    (10*W.length) (by intro bad;omega)
  refine ⟨j,F.length+l,F.length+10*W.length-r,hj,by omega,by omega,?_,?_,?_,?_⟩
  · rwa [Nat.add_sub_cancel_left]
  · rwa [show F.length+10*W.length-(F.length+10*W.length-r)=r by omega]
  · intro t ht tj
    have on := (mem_active.mp ht).1
    have start := left _ on tj
    obtain ⟨_,y,cy,_,rd⟩ := valid.bar t on
    by_contra! bad
    have short : ((g.v x).s t).stop ≤ F.length+10*W.length := by
      by_contra! big
      have := window_less_two ha valid.can eq cy
        (rd.toReads.restrict start (by omega) big.le) le_rfl le_rfl
      omega
    have := lmax _ (by omega : ((g.v x).s t).stop-F.length ≤ 10*W.length)
      (leftOK _ cy _ short (rd.toReads.restrict start (by omega) le_rfl))
    omega
  · intro t ht jt
    have stop := right _ ht jt
    obtain ⟨_,y,cy,_,rd⟩ := valid.bar t (mem_active.mp ht).1
    by_contra! bad
    have short : F.length ≤ ((g.v x).s t).start := by
      by_contra! big
      have := window_less_two ha valid.can eq cy
        (rd.toReads.restrict big.le (by omega) stop) le_rfl le_rfl
      omega
    have := rmax _ (by omega : F.length+10*W.length-((g.v x).s t).start ≤ 10*W.length)
      (rightOK _ cy _ short (rd.toReads.restrict le_rfl (by omega) stop))
    omega

/-- The first and sixth of the six complete marks serve as guards.
The retained segment starts at the end of the first and ends at the
start of the sixth, so none of the four intervening marks is cut. -/
theorem terminal_indices :
    let H := grid F.length i W.length P.length mark.mark_pos mark.mark_fit
    ∃ j r s, j ≤ N ∧ r+5 < H.size ∧
      F.length ≤ H.lo r ∧ H.hi (r+5) ≤ F.length+10*W.length ∧
      H.hi r ≤ H.lo (r+5) ∧
      (∀ t ∈ active N x, t ≤ j → ((g.v x).s t).stop ≤ H.lo r) ∧
      (∀ t ∈ active N x, j < t → H.hi (r+5) ≤ ((g.v x).s t).start) ∧
      ClearCopy O (g.v x) (active N x) j (H.hi r) (H.lo (r+5)-H.hi r) s ∧
      4 ≤ H.whole (H.hi r) (H.lo (r+5)) := by
  let H := grid F.length i W.length P.length mark.mark_pos mark.mark_fit
  obtain ⟨j,b,e,hj,lo,hi,lb,rb,early,late⟩ :=
    g.terminal_flanks ha eq none mark leftOK rightOK
  obtain ⟨r,fit,first,last,ord,num⟩ :=
    Terminal.six_between mark.phase mark.mark_pos mark.mark_fit mark.start lb rb
  have l : F.length ≤ H.lo r := lo.trans first
  have u : H.hi (r+5) ≤ F.length+10*W.length := last.trans hi
  have left : ∀ t ∈ active N x, t ≤ j → ((g.v x).s t).stop ≤ H.lo r :=
    fun t ht tj => (early _ ht tj).trans first
  have right : ∀ t ∈ active N x, j < t → H.hi (r+5) ≤ ((g.v x).s t).start :=
    fun t ht jt => last.trans (late _ ht jt)
  have large : 10*a.length ≤ H.width := mark.start
  change H.hi r ≤ H.lo (r+5) at ord
  have e1 : H.hi r = H.lo r + H.width := rfl
  have e2 : H.hi (r+5) = H.lo (r+5) + H.width := rfl
  have pos := H.pos
  have firstGate : ClearGate (nextRoots T one) (g.v x).w (H.lo r)
      (H.lo r+10*a.length) :=
    mark.mark_gate (r:=r) eq (show H.hi r ≤ F.length+10*W.length by omega)
  have lastGate : ClearGate (nextRoots T one) (g.v x).w (H.lo (r+5))
      (H.lo (r+5)+10*a.length) := mark.mark_gate (r:=r+5) eq u
  have wp := firstGate.bounds.1
  have bound := lastGate.bounds
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy (j:=j)
    (c:=H.lo r+10*a.length) (w:=H.lo (r+5)-(H.lo r+10*a.length))
    g.rules (by omega) (by omega)
    (fun t ht tj => ⟨_,firstGate,left t ht tj⟩)
    (fun t ht jt => ⟨H.lo (r+5)+10*a.length,by rw [Nat.add_sub_of_le (by omega)];exact lastGate,
      by have := right t ht jt;omega⟩)
  exact ⟨j,r,_,hj,fit,l,u,ord,left,right,cp.trim (a:=H.hi r) (b:=H.lo (r+5)-H.hi r) (by omega) (by omega),num⟩

theorem clear_terminal :
    ∃ j c d s, j ≤ N ∧ F.length ≤ c ∧ d ≤ F.length+10*W.length ∧ c ≤ d ∧
      ClearCopy O (g.v x) (active N x) j c (d-c) s ∧
      4 ≤ (grid F.length i W.length P.length mark.mark_pos mark.mark_fit).whole c d := by
  let H := grid F.length i W.length P.length mark.mark_pos mark.mark_fit
  obtain ⟨j,r,s,hj,_,lo,hi,mid,_,_,cp,num⟩ := g.terminal_indices ha eq none mark leftOK rightOK
  exact ⟨j,_,_,s,hj,lo.trans (Nat.le_add_right _ _),
    (Nat.le_add_right _ _).trans hi,mid,cp,num⟩

omit leftOK rightOK in
theorem clear_mark :
    ∃ j c d s, j ≤ N ∧ F.length ≤ c ∧ d ≤ F.length+10*W.length ∧ c ≤ d ∧
      ClearCopy O (g.v x) (active N x) j c (d-c) s ∧
      4 ≤ (grid F.length i W.length P.length mark.mark_pos mark.mark_fit).whole c d :=
  g.clear_terminal ha eq none mark (mark.leftOK ha.1 eq) (mark.rightOK ha.1 eq)

end Track.Cube
end Burnside253.Paths
end

-- Burnside253/SideBoth
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! Propagate acceptance of both bits towards the left through the
common entries. The last entry need only agree at right bit zero. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B : Chain} {n : ℤ} {i j t u : ℕ}

def BothAt (A : Chain) (n : ℤ) (u : ℕ) : Prop :=
  ∀ s, request n (walk A u true) 0 s = true

theorem Valid.accept_zero (w : Valid B n) (fixed : ZeroTest B n) (i : ℕ) :
    request n (walk B i true) 0 false = true := by
  by_cases hi : live B i
  · have a := w.accepted hi true
    rw [zero_iff.mpr fixed] at a
    exact a
  have e : walk B i true = [] := by
    unfold walk
    cases room B i true <;> simp [routeCells,hi]
  rw [e,request]

theorem Valid.right_zero (w : Valid B n) (fixed : ZeroTest B n) (i : ℕ) :
    allow B n Paths.zero i true false = true := by
  simp [allow_zero,w.accept_zero fixed]

theorem accept_other (v : Valid A n) (hi : live A i) (hj : live B i)
    (big : (entry B i).p < (entry B (i-1)).p) (same : paySite A i true = paySite B i true) (both : BothAt B n (i+1)) :
    request n (walk B i true) 0 (solve A n i) = true := by
  obtain ⟨l,b,minimal⟩ := v.best hi
  unfold Best at minimal
  have price := minimal.low l minimal.left b minimal.right (!(solve A n i))
  rw [walk_eq hj]
  apply winner_large (c:=atSite B i true) big (l:=l) _ (both b)
  simp only [atSite,site,↓reduceIte,←same]
  exact price

namespace PrefixMatch
variable (h : PrefixMatch A B u)
    (col : ∀ l s, (entry A u).F l s false = (entry B u).F l s false)
    (lin : linearly A) (lin' : linearly B)
include h col lin lin'

theorem left_flat_equiv (le : i ≤ u) :
    flat (site A i false) ↔ flat (site B i false) := by
  rcases le.eq_or_lt with rfl|lt
  · exact h.end_left col lin lin'
  simp only [flat,site,h.read lt]

theorem left_same (le : i ≤ u)
    (head : (entry A (i-1)).p ≤ (entry A i).p ∨ solve A n (i-1) = false) :
    allow A n (solve A n) i false = allow B n zero i false := by
  have prev : next i false < u := by simp [next];have := h.lastA.1;omega
  have sil : silent A i false ↔ silent B i false := by
    have liveEq : live A (next i false) ↔ live B (next i false) := by
      have := h.lastA.2
      have := h.lastB.2
      unfold live;omega
    have nxt : flat (site A (next i false) true) ↔ flat (site B (next i false) true) := by
      simp only [flat,site,h.read prev]
    simp only [silent,liveEq,h.left_flat_equiv col lin lin' le,Bool.not_false,nxt]
  funext b
  rw [allow,allow_zero]
  simp only [sil,←h.period le,←h.period prev.le,h.left prev]
  split
  · rfl
  split
  · next gt => rw [show next i false = i-1 from rfl,head.resolve_left gt.not_ge];cases b <;> rfl
  · rfl

theorem right_both (lt : i < u) (small : (entry A (i+1)).p ≤ (entry A i).p)
    (aa : BothAt A n (i+1)) (bb : BothAt B n (i+1)) :
    allow A n (solve A n) i true = allow B n zero i true := by
  have l : live A (next i true) := h.liveA (Nat.succ_pos i) lt
  have r : live B (next i true) := h.liveB (Nat.succ_pos i) lt
  have sil : silent A i true ↔ silent B i true := by
    have nxt : flat (site A i true) ↔ flat (site B i true) := by
      simp only [flat,site,h.read lt]
    simp only [silent,l,r,Bool.not_true,nxt,h.left_flat_equiv col lin lin' (i:=next i true) lt]
  funext b
  rw [allow,allow_zero]
  simp only [sil,←h.period lt.le,←h.period (i:=i+1) lt,
    show next i true = i+1 from rfl,ite_eq_right small.not_gt,aa b,bb b]

/-- If both choices pass from the right, a winning change further
left with larger period would move the very same property to the left.
At the first place where it stops, both admissible sets agree. -/
theorem previous_off (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (lt : i < u) (small : (entry A (i+1)).p ≤ (entry A i).p)
    (aa : BothAt A n (i+1)) (bb : BothAt B n (i+1)) : solve A n i = false := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases pos : 0 < i
    swap
    · exact outside (fun live => pos live.1) _
    have yes := h.liveA pos lt.le
    have yes' := h.liveB pos lt.le
    have e := h.read lt
    by_contra! bad
    have bit : solve A n i = true := Bool.eq_true_of_not_eq_false bad
    have off : solve B n i = false := by rw [zero_iff.mpr fixed];rfl
    have head : (entry A (i-1)).p ≤ (entry A i).p ∨ solve A n (i-1) = false := by
      by_cases big : (entry A i).p < (entry A (i-1)).p
      swap
      · exact .inl (le_of_not_gt big)
      have big' : (entry B i).p < (entry B (i-1)).p := by
        rw [←h.period lt.le,←h.period (i:=i-1) (by omega)]
        exact big
      have a := accept_other v yes yes' big' (h.paidAt lt) bb
      have b := accept_other w yes' yes big (h.paidAt lt).symm aa
      rw [bit] at a
      rw [off] at b
      have l := v.accepted yes true
      have r := w.accepted yes' true
      rw [bit] at l
      rw [off] at r
      right
      apply ih (i-1) (by omega) (by omega)
      · rw [Nat.sub_add_cancel pos];exact big.le
      · rw [Nat.sub_add_cancel pos];intro s;cases s;exact b;exact l
      · rw [Nat.sub_add_cancel pos];intro s;cases s;exact r;exact a
    have ls := h.left_same col lin lin' lt.le head
    have rs := h.right_both col lin lin' lt small aa bb
    apply bad
    rw [solve_eq,←fixed _ yes']
    simp only [step,yes,yes',↓reduceIte,ls,rs,pick,optimal,basis,site,e,h.paidAt lt]

end PrefixMatch
end Burnside253.Incoming
end

-- Burnside253/SideLast
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The last common place. In the fixed chart its unturned reading
may grow when the right neighbour turns. Only shortening matters. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B : Chain} {n : ℤ} {i u : ℕ}

theorem price_keep {p f g y : ℤ} {a b c : Bool}
    (sum : 171*p+2 ≤ f+g) (mark : a = true ∨ b = true)
    (low : price p f y a c true ≤ price p g f b a true) :
    price p f g a b true ≤ price p f y a c true := by
  cases a
  · have hb := mark.resolve_left (by decide)
    subst b
    have alt : price p f y false c true = f ∨ price p f y false c true = 85*p+2 := by
      unfold price
      split_ifs <;> simp_all
    rcases alt with e|e
    · rw [e]
      rcases price_band (p:=p) (f:=f) (g:=g) (a:=false) (b:=true) (on:=true) with h|h
      · exact h.le
      exact (h.2.2.2.2.2.2.1 rfl).le
    rw [e]
    have val := price_band (p:=p) (f:=f) (g:=y) (a:=false) (b:=c) (on:=true)
    simp only [price,band] at *
    split_ifs at e ⊢ <;> simp_all <;> omega
  · have up : f ≤ price p f y true c true := by
      rcases price_band (p:=p) (f:=f) (g:=y) (a:=true) (b:=c) (on:=true) with h|h
      · exact h.ge
      exact h.2.2.2.2.2.2.2 rfl
    by_cases h : band p f g ∧ true ≠ b
    · have m : band p g f ∧ b ≠ true := by
        unfold band at *;exact ⟨⟨by omega,by omega,by omega⟩,Ne.symm h.2⟩
      have pk : price p g f b true true = 85*p+2 := by
        rw [price,ite_eq_left (And.intro rfl m),ite_eq_right m.2]
      rw [pk] at low
      unfold band at h
      omega
    rw [price,ite_eq_right (fun z => h z.2)]
    simp only [Bool.true_eq_false,false_and,and_false,↓reduceIte];exact up

theorem pick_last {t v : Site} {L R S : SetB} {fav favA : Bool}
    (table : ∀ l z r, t.F l z r = v.F l z false)
    (keep : ∀ l b, S b = true → v.F l false b ≤ v.F l true false → v.F l false false ≤ v.F l false b)
    (zeroS : S false = true) (non : ∃ b, R b = true)
    (opt : optimal v L S false) (fixed : pick v L S fav = false)
    (prefer : favA = true → fav = true) :
    pick t L R favA = false := by
  obtain ⟨b,ok⟩ := non
  obtain ⟨l,r,hl,hr,minimal⟩ := opt
  have hold : optimal t L R false := by
    refine ⟨l,b,hl,ok,?_⟩
    intro j hj a _ z
    rw [table,table]
    exact (keep _ _ hr (minimal l hl false zeroS true)).trans (minimal _ hj false zeroS z)
  cases fav
  · have fs : favA = false := by cases favA <;> simp_all
    simp [fs,pick,hold]
  have no : ¬optimal t L R true := by
    rintro ⟨j,d,hj,hd,low⟩
    have alt : optimal v L S true := by
      refine ⟨j,false,hj,zeroS,?_⟩
      intro i hi a ha z
      have key := low _ hl b ok false
      rw [table,table] at key
      exact key.trans ((keep _ _ hr (minimal l hl false zeroS true)).trans (minimal _ hi _ ha z))
    simp [pick,alt] at fixed
  cases favA <;> simp [pick,no,hold]

namespace PrefixMatch
variable (h : PrefixMatch A B u)
    (col : ∀ l s, (entry A u).F l s false = (entry B u).F l s false)
    (paid : ∀ l s, (paySite A u true).F l s false = (paySite B u true).F l s false)
    (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (flatA : flat (site A u true))
    (keep : ∀ l b, allow B n zero u true b = true →
       (entry B u).F l false false ≤ (entry B u).F l false b)
    (good : ∀ l b, allow B n zero u true b = true →
       (paySite B u true).F l false b ≤ (paySite B u true).F l true false →
       (paySite B u true).F l false false ≤ (paySite B u true).F l false b)
include h paid v w fixed flatA good

theorem accept_last (big : (entry A u).p < (entry A (u-1)).p)
    (bit : solve A n u = true) : BothAt A n u ∧ BothAt B n u := by
  have a := v.accepted h.lastA true
  rw [bit] at a
  have eq (l s r : Bool) : (paySite A u true).F l s r = (paySite B u true).F l s false := by
    rw [←paid];cases r
    · rfl
    exact (paid_of_flat flatA l s).symm
  constructor
  · intro s
    cases s
    swap
    · exact a
    obtain ⟨l,b,low⟩ := w.best h.lastB
    unfold Best at low
    rw [zero_iff.mpr fixed] at low
    have test := low.low l low.left false (w.right_zero fixed _) true
    obtain ⟨r,pass⟩ := admitted (v.walk_good (next u true) true)
    rw [walk_eq h.lastA]
    apply winner_large (c:=atSite A u true) big (l:=l) _ pass
    change (paySite A u true).F l false r ≤ (paySite A u true).F l true r
    rw [eq,eq]
    exact (good _ _ low.right test).trans test
  · intro s
    cases s
    · exact w.accept_zero fixed _
    obtain ⟨l,b,low⟩ := v.best h.lastA
    unfold Best at low
    rw [bit] at low
    have test := low.low l low.left b low.right false
    change (paySite A u true).F l true b ≤ (paySite A u true).F l false b at test
    rw [eq,eq] at test
    rw [walk_eq h.lastB]
    have big' : (entry B u).p < (entry B (u-1)).p := by
      rw [←h.period le_rfl,←h.period (i:=u-1) (by omega)]
      exact big
    exact winner_large (c:=atSite B u true) (l:=l) (b:=false)
      big' test (w.accept_zero fixed _)

include col keep in
theorem last_off (lin : linearly A) (lin' : linearly B)
    (tie : ∀ L R S, (entry A u).tie L R = (entry B u).tie L S) :
    solve A n u = false := by
  by_contra! changed
  have pos := h.lastA.1
  have head : (entry A (u-1)).p ≤ (entry A u).p ∨ solve A n (u-1) = false := by
    rcases le_or_gt (entry A (u-1)).p (entry A u).p with le|lt
    · exact .inl le
    right
    obtain ⟨aa,bb⟩ := h.accept_last paid v w fixed flatA good lt (Bool.eq_true_of_not_eq_false changed)
    apply h.previous_off col lin lin' v w fixed (by omega)
    · rw [Nat.sub_add_cancel pos];exact lt.le
    · rwa [Nat.sub_add_cancel pos]
    · rwa [Nat.sub_add_cancel pos]
  have ls := h.left_same col lin lin' le_rfl head
  have old := w.optimal_bit h.lastB
  unfold achieves at old
  rw [zero_iff.mpr fixed] at old
  have hold := fixed u h.lastB
  simp only [step,h.lastB,↓reduceIte] at hold
  apply changed
  rw [solve_eq]
  simp only [step,h.lastA,↓reduceIte,ls]
  refine pick_last ?_ good (w.right_zero fixed _) (v.nonempty _ _ _) old hold ?_
  · intro l s r
    rw [←paid]
    cases r
    · rfl
    exact (paid_of_flat flatA l s).symm
  intro win
  by_contra! bad
  have off := Bool.eq_false_iff.mpr bad
  have opt : optimal (site B u true) (allow B n zero u false) (allow B n zero u true) false := by
    obtain ⟨l,r,low⟩ := pick_minimum (site B u true)
      (w.nonempty zero u false) (w.nonempty zero u true)
      ((entry B u).tie (allow B n zero u false) (allow B n zero u true))
    unfold basis at off
    rw [off] at low
    exact ⟨l,r,low.left,low.right,low.low⟩
  have cancel : basis A u (allow B n zero u false) (allow A n (solve A n) u true) = false := by
    unfold basis at off ⊢
    refine pick_last ?_ (fun l b a _ => keep l b a) (w.right_zero fixed _) (v.nonempty _ _ _) opt off ?_
    · intro l s r
      change (entry A u).F l s r = (entry B u).F l s false
      rw [←col]
      cases r
      · rfl
      exact (flatA l s).symm
    · rw [tie _ _ (allow B n zero u true)]
      exact id
  exact Bool.noConfusion (cancel.symm.trans win)

end PrefixMatch
end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (Chain entry site orientedTag live flat)
open Incoming (paySite pay_as proposed price)
open Cube (patch)
variable {m n k N M i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D D' : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D' hn M q Y}

theorem Records.paid_keep (h : Records g A) (hi : live A i)
    {l r : Bool} (keep : (entry A i).F l false false = (entry A i).F l false r)
    (test : (paySite A i true).F l false r ≤ (paySite A i true).F l true false) :
    (paySite A i true).F l false false ≤ (paySite A i true).F l false r := by
  have tag : (entry A i).tag l false false = (entry A i).tag l false r :=
    (h.variation hi true l false false r).flat keep
  have el := h.eligible h.force_valid hi
  rw [pay_as el,pay_as el] at test ⊢
  simp only [proposed,site,orientedTag,↓reduceIte,h.boost _ hi,← keep,← tag] at test ⊢
  by_cases eq : n = 191
  swap
  · simp [price,eq]
  rw [decide_eq_true eq] at test ⊢
  have on := h.isOn.mp hi
  have step := g.pair on (patch i l false false)
  rw [Cube.updC,Cube.updC] at step
  apply Incoming.price_keep _ _ test
  · rw [h.reading _ hi,h.reading _ hi,h.period _ hi]
    have t := (step.side.cost g.rules.selected).1
    have u := Nat.mul_le_mul_right (p i) eq.ge
    norm_cast
    unfold Cube.w
    omega
  rw [h.tags _ hi,h.tags _ hi]
  exact complementary_marks (hn:=hn) step.side g.rules.selected (by omega)

theorem Records.paid_col (h : Records g A) (hf : Records f B)
    (pref : Incoming.PrefixMatch A B i)
    (cols : ∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i)
    (tags : ∀ l s, g.mark (patch i l s false) i 85 ↔ f.mark (patch i l s false) i 85)
    (l s : Bool) :
    (paySite A i true).F l s false = (paySite B i true).F l s false := by
  have tag (b : Bool) : (entry A i).tag l b false = (entry B i).tag l b false :=
    Bool.eq_iff_iff.mpr ((h.tags _ pref.lastA _ _ _).trans
      ((tags _ _).trans (hf.tags _ pref.lastB _ _ _).symm))
  rw [pay_as (h.eligible h.force_valid pref.lastA),pay_as (hf.eligible hf.force_valid pref.lastB)]
  simp only [proposed,site,orientedTag,↓reduceIte,tag,h.reading _ pref.lastA,
    hf.reading _ pref.lastB,h.boost _ pref.lastA,hf.boost _ pref.lastB,cols,pref.period (i:=i) le_rfl]

theorem Records.last_from_columns (h : Records g A) (hf : Records f B)
    (pref : Incoming.PrefixMatch A B i) (fixed : Incoming.ZeroTest B n)
    (cols : ∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i)
    (tags : ∀ l s, g.mark (patch i l s false) i 85 ↔ f.mark (patch i l s false) i 85)
    (flatA : flat (site A i true))
    (keep : ∀ l r, Incoming.allow B n zero i true r = true →
      (entry B i).F l false false = (entry B i).F l false r)
    (tie : ∀ L R S, (entry A i).tie L R = (entry B i).tie L S) :
    Incoming.solve A n i = false := by
  have col (l s : Bool) : (entry A i).F l s false = (entry B i).F l s false := by
    rw [h.reading _ pref.lastA,hf.reading _ pref.lastB,cols]
  exact pref.last_off col (h.paid_col hf pref cols tags) h.force_valid hf.force_valid fixed flatA
    (fun l r hr => (keep l r hr).le)
    (fun l r hr => hf.paid_keep pref.lastB (keep l r hr)) h.linear hf.linear tie

end Burnside253.Paths.Track
end

-- Burnside253/SideSingle
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Column agreement with a single separator preserved by the
singleton turn, and the unturned row with a single separator. -/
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


namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

theorem unturned (hi : On N i) (e : O.w = P++ten b++U)
    (hb : Selection.Root T k b) (before : (O.s i).stop ≤ P.length)
    (after : On N (i+1) → (P++ten b).length ≤ (O.s (i+1)).start)
    (l : Bool) :
    g.w (patch i l false false) i = g.w (patch i l false true) i := by
  by_cases hj : On N (i+1)
  swap
  · unfold w;rw [g.flatR hj]
  have st := g.next (x:=patch i false false false) hj (by
    simp [patch,show i+1 ≠ i-1 by omega])
  rw [updR,base_patch,g.start] at st
  have same := st.keeps_prefix g.rules.selected g.pin_start
    (g.valid _).toOrdered e hb (after hj) hi (by omega) before
  have base : g.w (patch i false false false) i = g.w (patch i false false true) i := by
    unfold w;rw [base_patch,g.start,same]
  have add := g.additive hi false
  cases l <;> omega

theorem kept_single (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++U) (e' : O'.w = P++ten b++U')
    (hb : Selection.Root T k b)
    (before : (O.s i).stop ≤ P.length) (span : O.s i = O'.s i)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (s : Bool) (kept : ∃ V, (g.v (patch i false s false)).w = V++ten b++U) :
    (g.v (patch i false s false)).s i = (f.v (patch i false s false)).s i ∧
    g.leftAt i s false = f.leftAt i s false := by
  let x := patch i false s false
  obtain ⟨V,op⟩ := kept
  have a := g.single_jump hi s
  have b' := f.single_jump hi' s
  change cv (g.v x).w = _ at a
  change cv (f.v x).w = _ at b'
  change (g.v x).w = _ at op
  rw [op,e,phase,pr] at a
  rw [e'] at b'
  rw [Tower.cls_append,T.toTower.cls_append k (P++ten b),← mul_assoc] at a
  rw [T.toTower.cls_append k (P++ten b),←mul_assoc] at b'
  have z := mul_right_cancel a
  have can := (g.valid x).can
  rw [op] at can
  have old := (f.valid zero).can
  rw [f.start,e'] at old
  have gate : Pair.Gate (T.Can k) (ten b) :=
    Pair.gate_of_fresh (T:=T.toTower) T.ih11 le_rfl hb.prim hb.red hb.fresh
  have eqCls : cv (f.v x).w = cv (V++ten b++U') := by
    rw [b',T.toTower.cls_append k (V++ten b),z]
  have oq := (T.toTower.cls_eq_iff le_rfl).mp eqCls
  rw [T.ih6 k le_rfl _ (f.valid x).can,T.ih6 k le_rfl _ (gate _ _ _ _ can old)] at oq
  obtain ⟨V₁,h₁,lo⟩ := g.single_barrier hi e hb before s
  obtain ⟨V₂,h₂,lo'⟩ := f.single_barrier hi' e' hb (span ▸ before) s
  rw [List.append_cancel_right (h₁.symm.trans op)] at lo
  rw [List.append_cancel_right (h₂.symm.trans oq)] at lo'
  have equal : (g.v x).w.take (V++ten b).length = (f.v x).w.take (V++ten b).length := by
    rw [op,oq,List.take_left,List.take_left]
  have link := g.link f (x:=x) (y:=x) hi hi' phase rfl (z:=1)
    (by rw [one_mul,pr])
  have clean : ∀ t, On N t → t < i → x t = false :=
    fun t _ lt => by simp [x,patch,lt.ne]
  rw [g.corr_initial hi clean,f.corr_initial hi' (fun t _ lt => by simp [x,patch,lt.ne]),
    mul_one,inv_one,mul_one] at link
  have per : p i = p' i := by rw [← g.phase_length hi,← f.phase_length hi',phase]
  have other := (f.valid x).bar _ hi'
  rw [← per] at other
  obtain ⟨d,l,r,l',r',_⟩ := link.prefix (g.valid x).can (f.valid x).can ((g.valid x).bar _ hi) other
  have bars := Transport.same_bar ((g.valid x).bar _ hi) other (s:=0) (s':=0)
    (t:=(V++ten b).length) (t':=(V++ten b).length) (d:=d)
    (by omega) lo.le (by omega) lo'.le
    (by simpa only [Transport.part,List.drop_zero,Nat.sub_zero] using equal)
    (by omega) (by omega) (by omega) (by omega)
  have eq : (g.v x).s i = (f.v x).s i := by
    simp [Transport.atCut] at bars
    exact Span.eq bars.1 bars.2
  have preEq : (g.v x).pre i = (f.v x).pre i := by
    have le : ((g.v x).s i).start ≤ (V++ten b).length := by
      change ((g.v x).s i).stop < (V++ten b).length at lo
      unfold Span.stop at lo;omega
    rw [Config.pre,Config.pre,← eq]
    simpa only [List.take_take,Nat.min_eq_left le] using
      congrArg (List.take ((g.v x).s i).start) equal
  have val := congrArg cv preEq
  unfold x at val
  rw [g.single_pre hi,f.single_pre hi',← phase,← pr] at val
  exact ⟨eq,Priority.walk_injective T (g.phase_root hi) (mul_left_cancel val)⟩


/-- The left coordinate fixes the phase independently of the right bit. -/
theorem align_tags (hi : On N i) (hi' : On N' i)
    (phase : O.phase p i = O'.phase p' i) (same : ∀ s, g.leftAt i s = f.leftAt i s)
    (l s r r' : Bool) (wd : g.w (patch i l s r) i = f.w (patch i l s r') i) :
    g.mark (patch i l s r) i 85 ↔ f.mark (patch i l s r') i 85 := by
  have per : p i = p' i := by rw [←g.phase_length hi,←f.phase_length hi',phase]
  have eq : (g.v (patch i l s r)).phase p i = (f.v (patch i l s r')).phase p' i := by
    rw [g.vertex_phase hi,f.vertex_phase hi',g.coord_actual hi,f.coord_actual hi',phase,same]
    have pos := hi.1
    simp [patch,show i-1 ≠ i by omega]
  have bg := (g.valid (patch i l s r)).bar _ hi
  have bf := (f.valid (patch i l s r')).bar _ hi'
  unfold Config.phase at eq
  unfold Cube.mark
  rw [per] at bg eq ⊢
  exact ⟨fun h => h.of_phase bf eq wd,fun h => h.of_phase bg eq.symm wd.symm⟩

theorem mark_right (hi : On N i) (l s r : Bool)
    (wd : g.w (patch i l s false) i = g.w (patch i l s r) i) :
    g.mark (patch i l s false) i 85 ↔ g.mark (patch i l s r) i 85 :=
  g.align_tags g hi hi rfl (fun _ => rfl) l s false r wd

theorem kept_tag_column (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++U) (e' : O'.w = P++ten b++U')
    (hb : Selection.Root T k b)
    (kept : ∃ V, (g.v (patch i false true false)).w = V++ten b++U)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s, g.mark (patch i l s false) i 85 ↔ f.mark (patch i l s false) i 85) := by
  have ord := (g.valid zero).toOrdered
  rw [g.start] at ord
  have data (j : ℕ) (hj : 0 < j) (le : j ≤ i) :
      O.phase p j = O'.phase p' j ∧ cv (O.pre j) = cv (O'.pre j) := by
    obtain ⟨span,per⟩ := marks j hj le
    have on : On N j := ⟨hj,le.trans hi.2⟩
    have stop : (O.s j).stop ≤ P.length := by
      rcases le.lt_or_eq with lt|rfl
      · exact (((ord.bar _ on).order (ord.bar _ hi) (ord.lt _ _ on hi lt)).le.trans before)
      · exact before
    unfold Span.stop at stop
    have large := (ord.bar _ on).1
    have atHead : (O.s j).start+p j ≤ P.length := by omega
    have left : (O.s j).start ≤ P.length := by omega
    constructor
    · simp only [Config.phase,e,e',← span,← per,List.take_drop,List.append_assoc,
        List.take_append_of_le_length atHead]
    · simp only [Config.pre,e,e',← span,List.append_assoc,List.take_append_of_le_length left]
  obtain ⟨span,per⟩ := marks i hi.1 le_rfl
  obtain ⟨phase,pr⟩ := data i hi.1 le_rfl
  have key := g.kept_single f hi hi' e e' hb before span phase pr
  have stay (s : Bool) : ∃ V, (g.v (patch i false s false)).w = V++ten b++U := by
    cases s
    · rw [base_patch,g.start];exact ⟨_,e⟩
    exact kept
  have single := fun s => key s (stay s)
  have head (s : Bool) : g.w (patch i false s false) i = f.w (patch i false s false) i :=
    congrArg Span.width (single s).1
  have same (s : Bool) : g.leftAt i s = f.leftAt i s := by
    funext l
    by_cases pos : 1 < i
    · have left : On N (i-1) := ⟨by omega,(Nat.sub_le i _).trans hi.2⟩
      have left' : On N' (i-1) := ⟨by omega,(Nat.sub_le i _).trans hi'.2⟩
      obtain ⟨ph,pre⟩ := data (i-1) left.1 (Nat.sub_le i _)
      have eq := g.consecutive f (x:=patch i l s false) (y:=patch i l s false) (z:=1)
        left (by rw [Nat.sub_add_cancel hi.1];exact hi) left'
        (by rw [Nat.sub_add_cancel hi'.1];exact hi') ph
      rw [Nat.sub_add_cancel hi.1] at eq
      exact eq phase rfl rfl (by rw [one_mul,pre]) (by rw [one_mul,pr])
    have a := g.leftAt_diff hi s false true
    have b₀ := f.leftAt_diff hi' s false true
    unfold w at a b₀
    rw [g.flatL (by unfold On;omega)] at a
    rw [f.flatL (by unfold On;omega)] at b₀
    have := (single s).2
    cases l <;> cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega
  have col (l s : Bool) : g.w (patch i l s false) i = f.w (patch i l s false) i := by
    have x := g.leftAt_diff hi s l false
    have y := f.leftAt_diff hi' s l false
    rw [same,head] at x
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at x y <;> omega
  refine ⟨col,?_,fun l s => g.align_tags f hi hi' phase same l s false false (col l s)⟩
  funext L R
  unfold priority center
  rw [per,phase,same false,same true]

theorem kept_column (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++U) (e' : O'.w = P++ten b++U')
    (hb : Selection.Root T k b)
    (kept : ∃ V, (g.v (patch i false true false)).w = V++ten b++U)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i := by
  obtain ⟨col,tie,_⟩ := g.kept_tag_column f hi hi' e e' hb kept before marks code
  exact ⟨col,tie⟩

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/SideTransfer
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Transfer with an asymmetric boundary. The output word needs
two intervening separators on its input, the fixed operand just one.
The second may extend beyond the common prefix when the first survives. -/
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


theorem Records.transfer_last (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) N' p' O')
    [Forward ix (P++ten b).length] [Forward iy (P++ten b).length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (fixed : Incoming.ZeroTest B n) (hi : On N i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (after : On N (i+1) → (P++ten b++Q++ten c).length ≤ (O.s (i+1)).start)
    (after' : On N' (i+1) → (P++ten b).length ≤ (O'.s (i+1)).start)
    (link : P++ten b++Q++ten c <+: O'.w ∨
      ∃ V, (g.v (patch i false true false)).w = V++ten b++(Q++ten c++U)) :
    Incoming.solve A n i = false := by
  have wide : (O.s i).stop < (P++ten b).length := by
    have := hb.prim.length_pos
    rw [List.length_append,ten,length_flatten_replicate];omega
  have ex : O.w = P++ten b++(Q++ten c++U) := by simp only [e,List.append_assoc]
  have pref := h.prefix_match hf ix iy ex e' hi wide tg tf
  have mks j (lo : 0 < j) (le : j ≤ i) :=
    (ix.prefix_sites iy ex e' hi wide j ⟨lo,le.trans hi.2⟩ le).2
  have on := hf.isOn.mp pref.lastB
  have data : (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
      g.priority listCode i = f.priority listCode i ∧
      (∀ l s, g.mark (patch i l s false) i 85 ↔ f.mark (patch i l s false) i 85) := by
    rcases link with ⟨V,hv⟩ | kept
    · exact g.barrier_tag_column f hi on e hv.symm hb hc before mks listCode
    exact g.kept_tag_column f hi on ex e' hb kept before mks listCode
  refine h.last_from_columns hf pref fixed data.1 data.2.2 ?_ ?_ ?_
  · intro l s
    change (entry A i).F l s false = (entry A i).F l s true
    rw [h.reading _ pref.lastA,h.reading _ pref.lastA,g.barrier_flat hi e hb hc before after]
  · intro l r _
    cases r
    · rfl
    rw [hf.reading _ pref.lastB,hf.reading _ pref.lastB,
      f.unturned on e' hb (by rw [←(mks i hi.1 le_rfl).1];exact before) after']
  · intro L R S
    rw [tg _ pref.lastA,tf _ pref.lastB,data.2.1]
    rfl

end Burnside253.Paths.Track
end

-- Burnside253/SoftRawPairBase
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Compare a returned site on two cubes. The preserved right
blocker is needed on only one side. A retained simultaneous cut of
eleven periods identifies the other side at the same coordinates. -/
namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k N N' i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D D' : RankData m}
    {hn : 1 ≤ n} {p p' : ℕ → ℕ} {O O' : Config m} {x y : State}
    {L U R a S X G Y Z I P Q A B C V H b M : Wd m}
    (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')
local notation "cv" => T.toTower.cls k

theorem return_link (hi : On N i) (hi' : On N' i)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (bit : x i = y i)
    (clean : ∀ j, On N j → j < i → x j = false)
    (clean' : ∀ j, On N' j → j < i → y j = false)
    (first : P <+: (g.v x).w) (second : P <+: (f.v y).w)
    (keep : ((g.v x).s i).stop < P.length) :
    (g.v x).s i = (f.v y).s i ∧ g.coord x i = f.coord y i := by
  have link := g.link f hi hi' phase bit (z:=1) (by rw [one_mul,pr])
  rw [g.corr_initial hi clean,f.corr_initial hi' clean',mul_one,inv_one,mul_one] at link
  have per : p i = p' i := by rw [←g.phase_length hi,←f.phase_length hi',phase]
  obtain ⟨d,lo,stop,lo',stop',_⟩ := link.prefix (g.valid x).can (f.valid y).can
    ((g.valid x).bar _ hi) (by rw [per];exact (f.valid y).bar _ hi')
  have size := second.length_le
  obtain ⟨A,eq⟩ := first
  obtain ⟨B,eq'⟩ := second
  have same : SamePrefix (g.v x).w (f.v y).w P.length := by
    intro j hj
    rw [←eq,←eq',List.getElem?_append_left hj,List.getElem?_append_left hj]
  have bar : Bar (nextRoots T hn) (f.v y).w (p i) ((g.v x).s i) := by
    exact transport_bar ((g.valid x).bar _ hi) same keep size
  have bar' := (f.valid y).bar _ hi'
  rw [←per] at bar'
  have span := Bridge.common bar bar' lo (by omega) lo' (by omega)
  have preEq : (g.v x).pre i = (f.v y).pre i := by
    have bound : ((g.v x).s i).start ≤ P.length := by unfold Span.stop at keep;omega
    rw [Config.pre,Config.pre,←span,←eq,←eq',List.take_append_of_le_length bound,
      List.take_append_of_le_length bound]
  have val := congrArg cv preEq
  rw [g.pre_walk hi,f.pre_walk hi',g.corr_initial hi clean,f.corr_initial hi' clean',
    ←phase,←pr] at val
  exact ⟨span,Priority.walk_injective T (g.phase_root hi) (mul_left_cancel val)⟩

/-- Identification of the right singleton with the turn at the
actual maximal reading, without assuming that the phase was chosen
in advance by the list. -/
theorem return_next (hi : On N (i+1))
    (h : Ready T D L U R a S) (corr : Corresponds T D L R S X G Y)
    (init : O.w=L++U++R) (hit : (O.s (i+1)).start=L.length) :
    (g.v (patch i false false true)).w = X++G++Y := by
  obtain ⟨_,_,_,_,_,per,ch,_⟩ := h.left_change g.rules.selected corr
  have other : Bar (nextRoots T hn) O.w a.length ⟨L.length,U.length⟩ := by
    rw [init]
    exact ⟨⟨h.large,Closed.of_maxOcc (nextRoots_ctx T D hn g.rules.selected) h.maximal⟩,_,ch.oldCurrent,per,ch.old⟩
  have q := ((g.pin_start.bar _ hi).inject other hit).2
  obtain ⟨pre,phase⟩ := Config.at_ready h init hit q
  have patchEq : patch i false false true = patch (i+1) false true false := by
    funext j
    by_cases e : j = i+1
    · simp [patch,e,show i+1≠i-1 by omega]
    simp [patch,e]
  rw [patchEq]
  have can : X++G++Y ∈ T.Can k := by rw [←corr.result];exact T.toTower.can_mem _ le_rfl _
  apply Bridge.can_eq (g.valid _).can can
  rw [g.single_jump hi,pre,phase,init,←corr.result,Diamond.leftClass T L U R S,
    h.eq,T.toTower.cls_pow]
  rfl

/-- A site at i has the same multiplier after turning only i+1. -/
theorem return_jump (hi : On N i) (r : Bool) :
    cv (g.v (patch i false true r)).w =
      jump (cv (O.pre i)) (cv (O.phase p i)^n) true * cv (g.v (patch i false false r)).w := by
  let x := patch i false false r
  have past : ∀ j ∈ active N x, i < j := by
    intro j hj
    have := (mem_active.mp hj).2
    by_contra! le
    simp [x,patch,show j ≠ i+1 by omega] at this
  obtain ⟨pr,ph⟩ := g.past_phase hi past
  have ch := (g.next (x:=x) hi (by simp [x,patch])).jump_eq
  have eq : Function.update x i true = patch i false true r := by
    funext j
    by_cases e : j=i <;> simp [e,x,patch]
  rw [eq,←pr,←ph] at ch
  exact ch

end Burnside253.Paths.Track.Cube
end

-- Burnside253/SoftRawPairWord
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The returned prefix and the two adjacent choices. In the fixed
operand the gate itself need not survive, but one letter does. -/
namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k N N' i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D D' : RankData m}
    {hn : 1 ≤ n} {p p' : ℕ → ℕ} {O O' : Config m}
    {L U R a S X G Y Z P Q b M : Wd m}
    (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')
local notation "cv" => T.toTower.cls k

private theorem return_mult (hi : On N i)
    (word : O.w = Q++ten b++Z)
    (kept : (g.v (patch i false true false)).w = M++ten b++Z) :
    jump (cv (O.pre i)) (cv (O.phase p i)^n) true = cv M * (cv Q)⁻¹ := by
  have cls := g.single_jump hi true
  rw [word,kept,List.append_assoc Q,List.append_assoc M,T.toTower.cls_append,
    T.toTower.cls_append k Q _,←mul_assoc] at cls
  have key := mul_right_cancel cls
  rw [key,mul_inv_cancel_right]

theorem return_word (hi : On N i) (hi' : On N' i)
    (word : O.w = Q++ten b++Z)
    (kept : (g.v (patch i false true false)).w = M++ten b++Z)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (rt : Selection.Root T k b)
    (h : Ready T D' L U R a S) (corr : Corresponds T D' L R S X G Y)
    (init : O'.w = L++U++R) (gate : Q++ten b <+: X) :
    M++(ten b).take 1 <+: (f.v (patch i false true false)).w := by
  have old : M++ten b++Z ∈ T.Can k := kept ▸ (g.valid _).can
  have out := (h.return_prefix f.rules.selected corr rt gate ⟨Z,old⟩).2.2
  have mult := g.return_mult hi word kept
  rw [phase,pr] at mult
  have run : T.can k (M++invRev Q++(L++U++R)) = (f.v (patch i false true false)).w := by
    apply T.toTower.can_eq_of_cls_mem le_rfl (f.valid _).can
    rw [f.single_jump hi',mult,init,T.toTower.cls_append,T.toTower.cls_append k M _,
      T.toTower.cls_invRev]
  rwa [run] at out

theorem return_both (hi : On N i) (hi' : On N' i)
    (word : O.w = Q++ten b++Z)
    (kept : (g.v (patch i false true false)).w = M++ten b++Z)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (rt : Selection.Root T k b)
    (h : Ready T D' L U R a S) (corr : Corresponds T D' L R S X G Y)
    (init : O'.w = L++U++R) (gate : Q++ten b <+: X)
    (next : On N' (i+1)) (hit : (O'.s (i+1)).start = L.length) :
    M++ten b <+: (f.v (patch i false true true)).w := by
  have old : M++ten b++Z ∈ T.Can k := kept ▸ (g.valid _).can
  have mult := g.return_mult hi word kept
  rw [phase,pr] at mult
  have w := f.return_next next h corr init hit
  obtain ⟨C,hc⟩ := gate
  rw [←hc,List.append_assoc (Q++ten b),List.append_assoc (Q++ten b)] at w
  have old' : Q++ten b++(C++G++Y) ∈ T.Can k := by
    rw [←w]
    exact (f.valid _).can
  have new := T.ih11 k le_rfl b M Z Q (C++G++Y) rt.prim rt.red rt.fresh old old' 10 le_rfl
  change M++ten b++(C++G++Y) ∈ T.Can k at new
  have out : (f.v (patch i false true true)).w = M++ten b++(C++G++Y) := by
    apply Bridge.can_eq (f.valid _).can new
    rw [f.return_jump hi',mult,w]
    simp only [T.toTower.cls_append]
    group
  exact ⟨_,out.symm⟩

end Burnside253.Paths.Track.Cube
end

-- Burnside253/SideGrid
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Compare a source and its fixed extension on a copied subinterval
of the tenfold output. The beginning of the copy is measured by π in
the source and c in the output, and its end in the output by d. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)

variable {m n k N M z f c π d a b e i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p q : ℕ → ℕ} {O X Y : Config m} {A B U V W F G : Wd m}
    {H : Grid} {D : Roots (Fin m × Bool)}

class Directed (ix : Index D N p O) : Prop where
  all : ∀ d, Forward ix d

instance {ix : Index D N p O} [h : Directed ix] (d : ℕ) : Forward ix d := h.all d

structure GridSlice (A B : Wd m) (c π d : ℕ) : Prop where
  order : c ≤ d
  bound : d ≤ B.length
  oldBound : π+(d-c) ≤ A.length
  copy : ∀ t, t < d-c → A[π+t]? = B[c+t]?

namespace GridSlice
/-- A clean cut can be followed by strictly less than eleven periods
inside a soft stream. Any longer copy would produce a square at the cut. -/
theorem clean_clip (sl : GridSlice A B c π d) (st : Stream12 T one W)
    (eq : B = F++ten W++G) (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    {x : Line (Fin m × Bool)} {l t : ℕ} (cx : (nextRoots T one).family.current x)
    (rd : Reads A x l t) (clean : x.clean l)
    (start : π ≤ l) (fit : t ≤ π+(d-c)) : t < l+11*x.p := by
  by_contra! bad
  let P := Transport.part A l (l+11*x.p)
  have bound := rd.bound
  have size : P.length = 11*x.p := by
    unfold P;rw [Transport.size (by omega)];omega
  have pos := x.pos
  have letter (i : ℕ) (lt : i < 11*x.p) : P[i]? = some (x.letter (l+i)) := by
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt (by omega),List.getElem?_drop,rd.at_pos _ (by omega) (by omega)]
  have wp : 0 < W.length := by omega
  have pw0 : FracPower W P := by
    apply fracPower_of_letters wp (ρ:=c-F.length+(l-π))
    intro i lt
    rw [size] at lt
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt (by omega),List.getElem?_drop,
      show l+i=π+(l-π+i) by omega,sl.copy _ (by omega),eq,
      show c+(l-π+i) = F.length+(c-F.length+(l-π)+i) by omega,
      at_middle F _ G (by rw [ten,length_flatten_replicate];omega),ten,
      Sec72.getElem?_pow (by omega)]
  have win : 10*x.p < W.length ∧ W.length < 11*x.p := by
    obtain ⟨v,hv,u,rfl⟩ := cx
    have pv : FracPower v P := by
      apply fracPower_of_letters ((nextRoots T one).primitive _ hv).length_pos (ρ:=u+l)
      intro i lt
      rw [size] at lt
      rw [letter i lt,lineOf_pw,Nat.add_assoc]
    exact (st hv pw0 pv).2 size.ge
  let δ := 11*x.p - W.length
  apply clean δ (by unfold δ;omega) (by unfold δ;omega)
  intro i lt
  obtain ⟨z,ff⟩ := pw0.letters
  unfold δ at *
  have same : x.letter (l+(i+W.length)) = x.letter (l+i) := by
    apply Option.some.inj
    rw [←letter _ (by omega),←letter _ (by omega),ff _ (by omega),ff _ (by omega),
      ←Nat.add_assoc,pw_add_length]
  have shift (a : ℕ) : x.letter (a+10*x.p) = x.letter a := by
    simp only [show 10*x.p=x.p+x.p+x.p+x.p+x.p+x.p+x.p+x.p+x.p+x.p by omega,←Nat.add_assoc,x.periodic]
  rw [←shift,show l+x.p+i-(11*x.p-W.length)+10*x.p=l+(i+W.length) by omega,same]

theorem clean_remainder (sl : GridSlice A B c π d) (st : Stream12 T one W)
    (eq : B = F++ten W++G) (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    {u : Marks.Mark (Fin m × Bool)} {t : ℕ} (good : Marks.Good (nextRoots T one).family A u)
    (start : π ≤ u.start) (fit : t ≤ π+(d-c)) (last : t ≤ u.stop) :
    t+34*u.line.p < u.stop := by
  obtain ⟨a,l,h,cx⟩ := good.rich45
  have := u.line.pos
  by_cases le : a ≤ t
  · have := sl.clean_clip st eq lo hi good.current (good.run.toReads.restrict l le last) cx (by omega) fit
    omega
  omega



theorem of_prefix (s : GridSlice A B c π d) (pre : U <+: X.w) (src : U <+: A)
    (lo : c ≤ e) (hi : e ≤ d) (fit : π+(e-c) ≤ U.length) : GridSlice X.w B c π e := by
  refine ⟨lo,hi.trans s.bound,fit.trans pre.length_le,?_⟩
  intro t ht
  have bound : π+t < U.length := by omega
  have align : X.w[π+t]? = A[π+t]? := by
    obtain ⟨R,w⟩ := pre
    obtain ⟨Q,v⟩ := src
    rw [←w,←v,List.getElem?_append_left bound,List.getElem?_append_left bound]
  exact align.trans (s.copy t (by omega))

/-- A subreading expressed in the coordinates of the output. -/
theorem transfer (s : GridSlice A B c π d) {x : Line (Fin m × Bool)}
    (cx : D.family.current x) (rd : Reads A x a b)
    (lo : π ≤ a) (hi : b ≤ π+(d-c)) :
    ∃ y, D.family.current y ∧ y.p = x.p ∧ Reads B y (c+(a-π)) (c+(b-π)) := by
  obtain ⟨y,cy,py,align⟩ := D.translate cx π c
  have bound := s.bound
  have ord := s.order
  have le := rd.order
  refine ⟨y,cy,py,by omega,by omega,?_⟩
  intro t lt ht
  have eq := s.copy (t-c) (by omega)
  have line := align (t-c)
  rw [Nat.add_sub_of_le (show c ≤ t by omega)] at eq line
  rw [←eq,line,rd.at_pos _ (by omega) (by omega)]

theorem short (s : GridSlice A B c π d)
    (stream : Stream32 T one W) (eq : B = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    {x : Line (Fin m × Bool)} (cx : (nextRoots T one).family.current x)
    (rd : Reads A x a b) (left : π ≤ a) (right : b ≤ π+(d-c)) :
    b ≤ a+31*x.p := by
  obtain ⟨y,cy,py,read⟩ := s.transfer cx rd left right
  have := s.order
  have := stream.short eq cy read (by omega) (by omega)
  omega

theorem short_clean (s : GridSlice A B c π d)
    (stream : Stream32 T one W) (eq : B = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    {x : Line (Fin m × Bool)} {t : ℕ} (cx : (nextRoots T one).family.current x)
    (rd : Reads A x a b) (left : π ≤ a) (right : b ≤ π+(d-c)) (clean : x.clean t)
    (l : a ≤ t) (r : t+22*x.p ≤ b) (wide : a+22*x.p < b) : False := by
  let P := Transport.part A a b
  have size : P.length = b-a := Transport.size rd.bound
  have letter (i : ℕ) (lt : i < P.length) : P[i]? = some (x.letter (a+i)) := by
    rw [size] at lt
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt lt,List.getElem?_drop,rd.at_pos _ (by omega) (by omega)]
  have wp : 0 < W.length := by omega
  have pw : FracPower W P := by
    apply fracPower_of_letters wp (ρ:=c-F.length+(a-π))
    intro i lt
    rw [size] at lt
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt lt,List.getElem?_drop,
      show a+i=π+(a-π+i) by omega,s.copy _ (by omega),eq,
      show c+(a-π+i) = F.length+(c-F.length+(a-π)+i) by omega,
      at_middle F _ G (by rw [ten,length_flatten_replicate];omega),ten,
      Sec72.getElem?_pow (by omega)]
  obtain ⟨y,cy,py,align⟩ := (nextRoots T one).translate cx a 0
  have ry : Reads P y 0 P.length := by
    refine ⟨Nat.zero_le _,le_rfl,?_⟩
    intro i _ lt
    have lin := align i
    rw [zero_add] at lin
    rw [lin,letter i lt]
  have tag : Marked (nextRoots T one) P x.p ⟨0,P.length⟩ 22 := by
    refine ⟨y,cy,py,by simpa only [Span.stop,zero_add] using complete_run ry,t-a,
      Nat.zero_le _,by dsimp [Span.stop];omega,?_⟩
    apply (Line.clean_transfer py (fun i => ?_)).mpr clean
    have lin := align (t-a+i)
    rw [zero_add,show a+(t-a+i)=t+i by omega] at lin
    exact lin
  obtain ⟨v,hv,u,rfl⟩ := cx
  have pv : FracPower v P := by
    apply fracPower_of_letters ((nextRoots T one).primitive _ hv).length_pos (ρ:=u+a)
    intro i lt
    rw [letter _ lt,lineOf_pw,Nat.add_assoc]
  apply stream hv pw pv _ tag
  change a+22*v.length < b at wide
  omega

theorem blocked (s : GridSlice A B c π d)
    (cells : Cells B V H) (rigid : Rigid D V)
    (hj : j < H.size) (lo : c ≤ H.lo j) (hi : H.hi j ≤ d)
    {x : Line (Fin m × Bool)} (cx : D.family.current x)
    (rd : Reads A x a b) (left : a ≤ π+(H.lo j-c)) (right : π+(H.hi j-c) ≤ b) :
    False := by
  have le : H.lo j ≤ H.hi j := Nat.le_add_right .. 
  have sub := rd.restrict (a:=π+(H.lo j-c)) (b:=π+(H.hi j-c)) left (by omega) right
  obtain ⟨y,cy,_,read⟩ := s.transfer cx sub (by omega) (by omega)
  exact cells.not_line rigid hj cy read (by omega) (by omega)

end GridSlice


namespace Index

private theorem grid_bar (ix : Index D N p O) (hi : On N i) :
    Bar D O.w (p i) (O.s i) := by
  obtain ⟨u,hit,s,per⟩ := ix.label hi
  rw [s,per]
  exact Square.marked_bar hit

/-- The overlap with an earlier mark costs less than 11 periods and
the absorbed side less than 10 periods. -/
theorem grid_entry (ix : Index (nextRoots T one) N p O)
    [dir : Directed ix] (on : On N z) (after : On N i) (lt : z < i)
    (side : Geometry.Side (nextRoots T one).family O.w (O.s z).stop π) :
    π < (O.s i).start + 21*p i := by
  have contact := ix.viewer_earlier after on lt
  have width := ix.width_lower after
  obtain ⟨_,x,cx,px,run⟩ := grid_bar ix after
  by_contra! bad
  apply side x cx ((O.s i).start+11*p i) ((O.s i).start+11*p i) (by omega) (by omega)
  intro j hj
  exact run.at_pos _ (by omega) (by unfold Span.stop;omega)

/-- Every later site must reach past the visible copy. This also
covers a putative site stopping in the absorbed side itself. -/
theorem grid_exit (ix : Index (nextRoots T one) N p O)
    [dir : Directed ix] (on : On N z) (after : On N i) (lt : z < i)
    (side : Geometry.Side (nextRoots T one).family O.w (O.s z).stop π)
    (s : GridSlice O.w B c π d) (stream : Stream32 T one W) (eq : B = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length) :
    π+(d-c) < (O.s i).stop := by
  have select := (dir.all ((O.s i).stop+1)).light _ after (Nat.lt_succ_self _)
  have data : ∃ x, (nextRoots T one).family.current x ∧ x.p = p i ∧
      Run O.w x (O.s i).start (O.s i).stop ∧ ∃ a, (O.s i).start ≤ a ∧
      a+45*x.p ≤ (O.s i).stop ∧ x.clean a ∧
      (a+50*x.p ≤ (O.s i).stop ∨ (O.s z).stop < a+2*x.p) := by
    rcases select with hit|low
    · obtain ⟨x,cx,px,run,a,la,ra,clean⟩ := hit
      exact ⟨x,cx,px,run,a,la,by omega,clean,.inl (by omega)⟩
    obtain ⟨x,cx,px,run,a,la,ra,clean⟩ := ix.rich45 after
    have less := low _ _ (ix.bar on) (ix.rich45 on) (ix.lt _ _ on after lt)
    unfold Span.contact at less
    exact ⟨x,cx,px,run,a,la,by omega,clean,.inr (by omega)⟩
  obtain ⟨x,cx,px,run,a,la,ra,clean,extra⟩ := data
  obtain ⟨_,y,cy,_,ry⟩ := grid_bar ix on
  have good : Marks.Good (nextRoots T one).family O.w ⟨x,(O.s i).start,(O.s i).stop⟩ :=
    ⟨cx,run,a,la,ra,clean⟩
  have contact : (O.s z).stop < a+10*x.p :=
    good.before cy ry (ix.strict on after lt).1 (ix.strict on after lt).2 la clean
  have xpos := x.pos
  obtain ⟨r,over,space⟩ : ∃ r : ℕ, (O.s z).stop < a+r*x.p ∧ a+r*x.p+40*x.p ≤ (O.s i).stop := by
    rcases extra with full|small
    · exact ⟨10,contact,by omega⟩
    exact ⟨2,small,by omega⟩
  have start : π < a+r*x.p+10*x.p := by
    by_contra! bad
    apply side x cx (a+r*x.p) (a+r*x.p) (by omega) (by omega)
    intro j hj
    exact run.at_pos _ (by omega) (by omega)
  by_contra! bad
  have rd := run.toReads.restrict (a:=max π (O.s i).start) (b:=(O.s i).stop)
    (le_max_right ..) (by omega) le_rfl
  exact s.short_clean stream eq lo hi cx rd (le_max_left ..) bad
    ((x.clean_mul a (r+10)).mpr clean) (by rw [Nat.add_mul];omega) (by rw [Nat.add_mul];omega) (by omega)

theorem grid_start (ix : Index (nextRoots T one) N p O)
    [dir : Directed ix] (on : On N z) (after : On N i) (lt : z < i)
    (side : Geometry.Side (nextRoots T one).family O.w (O.s z).stop π)
    (s : GridSlice O.w B c π d) (stream : Stream32 T one W) (eq : B = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (cells : Cells B V H) (rigid : Rigid (nextRoots T one) V)
    (hj : j < H.size) (left : c ≤ H.lo j) (right : H.hi j ≤ d) :
    π+(H.lo j-c) < (O.s i).start := by
  have exit := ix.grid_exit on after lt side s stream eq lo hi
  obtain ⟨_,x,cx,_,run⟩ := grid_bar ix after
  by_contra! bad
  exact s.blocked cells rigid hj left right cx run.toReads bad (by omega)

end Index

end Burnside253.Paths.Track
end

-- Burnside253/SoftRawPair
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The two rows at a common site. The first registration is exact
even when the operand only shares one letter of the separator.
When the returning occurrence is the next site, both rows are
independent of the right bit, at either value of the left bit. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
open FreeGroup (invRev)
open Square (Span Bar)
open Cube (patch)
variable {m n k N N' i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D D' : RankData m}
    {hn : 1 ≤ n} {p p' : ℕ → ℕ} {O O' : Config m}
    {L U R a S X G Y Z P Q b M : Wd m}
local notation "cv" => T.toTower.cls k

structure ReturnPair (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')
    (i u : ℕ) : Prop where
  on : On N i
  on' : On N' i
  pre : ∃ P A B, O.w=P++A ∧ O'.w=P++B ∧ (O.s i).stop < P.length
  earlier : (O'.s i).stop < u
  marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j
  pos : ∀ s, (g.v (patch i false s false)).s i = (f.v (patch i false s false)).s i
  coord : ∀ s, g.leftAt i s false = f.leftAt i s false
  flat : On N' (i+1) → (O'.s (i+1)).start = u →
    ∀ l s, f.w (patch i l s false) i = f.w (patch i l s true) i

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

private theorem return_data (hi : On N i)
    (e : O.w = P++U) (e' : O'.w=P++R) (early : (O.s i).stop < P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (j : ℕ) (hj : 0 < j) (le : j ≤ i) (ord : Ordered (nextRoots T hn) N p O) :
    O.phase p j = O'.phase p' j ∧ cv (O.pre j) = cv (O'.pre j) := by
  obtain ⟨span,per⟩ := marks j hj le
  have on : On N j := ⟨hj,le.trans hi.2⟩
  have stop : (O.s j).stop ≤ P.length := by
    rcases le.lt_or_eq with lt|rfl
    · exact (((ord.bar _ on).order (ord.bar _ hi) (ord.lt _ _ on hi lt)).le.trans early.le)
    exact early.le
  unfold Span.stop at stop
  have large := (ord.bar _ on).1
  have atHead : (O.s j).start+p j ≤ P.length := by omega
  have left : (O.s j).start ≤ P.length := by omega
  constructor
  · simp only [Config.phase,e,e',← span,← per,List.take_drop,
      List.take_append_of_le_length atHead]
  · simp only [Config.pre,e,e',← span,List.take_append_of_le_length left]

theorem return_pair (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) N' p' O')
    [Directed ix] [Directed iy] (hi : On N i) (word : O.w = Q++ten b++Z)
    (kept : (g.v (patch i false true false)).w = M++ten b++Z)
    (before : (O.s i).stop ≤ Q.length)
    (after : ((g.v (patch i false true false)).s i).stop ≤ M.length)
    (rt : Selection.Root T k b)
    (h : Ready T D' L U R a S) (corr : Corresponds T D' L R S X G Y)
    (init : O'.w = L++U++R) (gate : Q++ten b <+: X) :
    ReturnPair g f i L.length := by
  have sz : ((ten b).take 1).length = 1 := by
    rw [List.length_take,ten,length_flatten_replicate];have := rt.prim.length_pos;omega
  have sub (P : Wd m) : P++(ten b).take 1 <+: P++ten b :=
    ⟨(ten b).drop 1,by rw [List.append_assoc,List.take_append_drop]⟩
  have start : Q++(ten b).take 1 <+: O.w := (sub Q).trans ⟨_,word.symm⟩
  have endp : M++(ten b).take 1 <+: (g.v (patch i false true false)).w :=
    (sub M).trans ⟨_,kept.symm⟩
  obtain ⟨lt,pref⟩ := h.old_gate f.rules.selected corr rt gate
  have orig : Q++(ten b).take 1 <+: O'.w :=
    pref.trans (by rw [init,List.append_assoc];exact List.prefix_append _ _)
  have early : (O.s i).stop < (Q++(ten b).take 1).length := by rw [List.length_append,sz];omega
  obtain ⟨P,hp⟩ := start
  obtain ⟨P',hp'⟩ := orig
  have all := ix.prefix_sites iy hp.symm hp'.symm hi early
  obtain ⟨hi',span,per⟩ := all i hi le_rfl
  have mks j hj le := (all j ⟨hj,le.trans hi.2⟩ le).2
  obtain ⟨phase,pr⟩ := return_data hi hp.symm hp'.symm early mks i hi.1 le_rfl g.pin_start
  have align (s r : Bool)
      (front : (if s then M else Q)++(ten b).take 1 <+: (f.v (patch i false s r)).w) :
      (g.v (patch i false s false)).s i = (f.v (patch i false s r)).s i ∧
      g.coord (patch i false s false) i = f.coord (patch i false s r) i := by
    apply g.return_link f hi hi' phase pr (by simp [patch]) _ _ _ front
    · cases s
      · rw [base_patch,g.start];simpa only [Bool.false_eq_true,↓reduceIte] using early
      simp only [↓reduceIte,List.length_append,sz];omega
    · intro j _ l;simp [patch,l.ne,show j ≠ i+1 by omega]
    · intro j _ l;simp [patch,l.ne,show j ≠ i+1 by omega]
    · cases s
      · rw [base_patch,g.start];exact ⟨P,hp⟩
      exact endp
  have single (s : Bool) :
      (g.v (patch i false s false)).s i = (f.v (patch i false s false)).s i ∧
      g.leftAt i s false = f.leftAt i s false := by
    apply align s false
    cases s
    · rw [base_patch,f.start];exact ⟨P',hp'⟩
    exact g.return_word f hi hi' word kept phase pr rt h corr init gate
  refine ⟨hi,hi',⟨_,_,_,hp.symm,hp'.symm,early⟩,by rw [←span];omega,
    mks,fun s => (single s).1,fun s => (single s).2,?_⟩
  intro next hit l s
  have double : (g.v (patch i false s false)).s i = (f.v (patch i false s true)).s i := by
    apply (align s true _).1
    cases s
    · rw [f.return_next next h corr init hit]
      exact ((sub Q).trans gate).trans ((List.prefix_append _ _).trans (List.prefix_append _ _))
    exact (sub M).trans (g.return_both f hi hi' word kept phase pr rt h corr init gate next hit)
  have same : f.w (patch i false s false) i = f.w (patch i false s true) i :=
    congrArg Span.width ((single s).1.symm.trans double)
  have add := f.additive hi' s
  cases l <;> omega

theorem return_tag_column {u : ℕ} (pair : ReturnPair g f i u) (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s, g.mark (patch i l s false) i 85 ↔ f.mark (patch i l s false) i 85) := by
  obtain ⟨_,_,_,e,e',early⟩ := pair.pre
  have hi := pair.on
  have hi' := pair.on'
  have data j hj le := return_data hi e e' early pair.marks j hj le g.pin_start
  have per := (pair.marks i hi.1 le_rfl).2
  obtain ⟨phase,pr⟩ := data i hi.1 le_rfl
  have head (s : Bool) : g.w (patch i false s false) i = f.w (patch i false s false) i :=
    congrArg Span.width (pair.pos s)
  have same (s : Bool) : g.leftAt i s = f.leftAt i s := by
    funext l
    by_cases pos : 1 < i
    · have left : On N (i-1) := ⟨by omega,(Nat.sub_le i _).trans hi.2⟩
      have left' : On N' (i-1) := ⟨by omega,(Nat.sub_le i _).trans hi'.2⟩
      obtain ⟨ph,pre⟩ := data (i-1) left.1 (Nat.sub_le i _)
      have eq := g.consecutive f (x:=patch i l s false) (y:=patch i l s false) (z:=1)
        left (by rw [Nat.sub_add_cancel hi.1];exact hi) left'
        (by rw [Nat.sub_add_cancel hi'.1];exact hi') ph
      rw [Nat.sub_add_cancel hi.1] at eq
      exact eq phase rfl rfl (by rw [one_mul,pre]) (by rw [one_mul,pr])
    have a := g.leftAt_diff hi s false true
    have b₀ := f.leftAt_diff hi' s false true
    unfold w at a b₀
    rw [g.flatL (by unfold On;omega)] at a
    rw [f.flatL (by unfold On;omega)] at b₀
    have := pair.coord s
    cases l <;> cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at * <;> omega
  have col (l s : Bool) : g.w (patch i l s false) i = f.w (patch i l s false) i := by
    have x := g.leftAt_diff hi s l false
    have y := f.leftAt_diff hi' s l false
    rw [same,head] at x
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at x y <;> omega
  refine ⟨col,?_,fun l s => g.align_tags f hi hi' phase same l s false false (col l s)⟩
  funext L R
  unfold priority center
  rw [per,phase,same false,same true]

theorem return_column {u : ℕ} (pair : ReturnPair g f i u) (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i := by
  obtain ⟨col,tie,_⟩ := g.return_tag_column f pair code
  exact ⟨col,tie⟩

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/SideGridPair
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Extract literal tenfold separators inside the first two complete
cells of an arbitrary grid copy. Distinct phases at the two positions
are allowed by the API. In fact the same root works at both positions. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub

variable {m n k c π d i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {A B U V : Wd m} {H : Grid} {D : Roots (Fin m × Bool)}

namespace GridSlice

/-- Lift a literal subword of a cell to the source word. -/
theorem literal (s : GridSlice A B c π d) (cells : Cells B V H)
    (sub : U <:+: V) (hj : j < H.size) (lo : c ≤ H.lo j) (hi : H.hi j ≤ d) :
    ∃ t, π+(H.lo j-c) ≤ t ∧ t+U.length ≤ π+(H.hi j-c) ∧
      Transport.part A t (t+U.length) = U := by
  obtain ⟨L,R,eq⟩ := sub
  have len := congrArg List.length eq
  simp only [List.length_append] at len
  have width := cells.width
  unfold Grid.hi at hi ⊢
  let t := π+(H.lo j-c+L.length)
  refine ⟨t,by unfold t;omega,by unfold t;omega,?_⟩
  apply List.ext_getElem?
  intro u
  by_cases hu : u < U.length
  · have occ := cells.at_pos j hj (L.length+u) (by omega)
    rw [←eq,at_middle _ _ _ hu] at occ
    rw [Transport.part,Nat.add_sub_cancel_left,List.getElem?_take_of_lt hu,List.getElem?_drop,
      show t+u = π+(H.lo j-c+L.length+u) by unfold t;omega,
      s.copy _ (by omega),show c+(H.lo j-c+L.length+u)=H.lo j+(L.length+u) by omega,occ]
  have := s.oldBound
  rw [List.getElem?_eq_none (by rw [Transport.size (by unfold t;omega)];omega),
    List.getElem?_eq_none (by omega)]

private theorem take_add (A : Wd m) (i j : ℕ) (le : i ≤ j) (fit : j ≤ A.length) :
    A.take j = A.take i ++ Transport.part A i j := by
  rw [Transport.take_eq A le le_rfl,←Transport.size (s:=i) fit,List.take_length]

theorem double (s : GridSlice A B c π d) (cells : Cells B V H)
    (sub : U <:+: V) (num : 2 ≤ H.whole c d) :
    ∃ P Q R, A = P++U++Q++U++R ∧ π ≤ P.length ∧
      (P++U).length ≤ π+(H.hi (H.starts c)-c) ∧
      (P++U++Q++U).length ≤ π+(H.hi (H.starts c+1)-c) := by
  unfold Grid.whole at num
  obtain ⟨h₁,l₁,r₁⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c)).mpr
    ⟨le_rfl,by omega⟩
  obtain ⟨h₂,l₂,r₂⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+1)).mpr
    ⟨by omega,by omega⟩
  obtain ⟨a,la,ha,wa⟩ := s.literal cells sub h₁ l₁ r₁
  obtain ⟨b,lb,hb,wb⟩ := s.literal cells sub h₂ l₂ r₂
  have next := next_cell H (H.starts c)
  have fit := s.oldBound
  have out := (Transport.join A (Nat.le_add_right b U.length)).symm
  rw [wb,take_add A (a+U.length) b (by omega) (by omega),
    take_add A a (a+U.length) (by omega) (by omega),wa] at out
  refine ⟨_,_,_,out,?_,?_,?_⟩
  · rw [List.length_take];omega
  · rw [List.length_append,List.length_take];omega
  simp only [List.length_append,List.length_take,Transport.size (show b ≤ A.length by omega)]
  omega

theorem pair (s : GridSlice A B c π d) (cells : Cells B V H)
    (rigid : Rigid (nextRoots T one) V) (num : 2 ≤ H.whole c d) :
    ∃ P a Q b R, A = P++ten a++Q++ten b++R ∧ π ≤ P.length ∧
      (P++ten a).length ≤ π+(H.hi (H.starts c)-c) ∧
      (P++ten a++Q++ten b).length ≤ π+(H.hi (H.starts c+1)-c) ∧
      Selection.Root T k a ∧ Selection.Root T k b := by
  obtain ⟨a,ha,sub⟩ := rigid.separator
  obtain ⟨P,Q,R,eq,l,r,t⟩ := s.double cells sub num
  exact ⟨P,a,Q,a,R,eq,l,r,t,ha,ha⟩

end GridSlice
end Burnside253.Paths.Track
end

-- Burnside253/Redirect
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Registration of a guarded copy with one prescribed direction.
A left comparison uses all markers with a light left edge.  The
opposite comparison can use another chart: the assigned word, the
position of the copy and all active spans are preserved. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
open Descending (Chain State entry live)
open Square (Span)
open Incoming (solve)
variable {m n k N K j c w s : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n} {O Y : Config m} {p q : ℕ → ℕ}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn K q Y}
    {A B : Chain} {x y : State}

private theorem restrict_pair (bits : MatchBits N K O Y x y)
    (u v : ℕ → Bool)
    (ord : ∀ i l, MatchSites N K O Y i l → x i = true → u i = v l) :
    MatchBits N K O Y (fun i => if u i then x i else false)
      (fun i => if v i then y i else false) := by
  refine ⟨?_,?_,?_⟩
  · intro i l hit
    dsimp only
    rw [← bits.1 _ _ hit]
    cases e : x i
    · simp
    rw [ord _ _ hit e]
  · intro i hi yes
    exact bits.2.1 _ hi (by dsimp only at yes;split at yes <;> simp_all)
  intro l hl yes
  exact bits.2.2 _ hl (by dsimp only at yes;split at yes <;> simp_all)

private theorem recut (iy : Index (nextRoots T hn) K q Y) (s : ℕ) :
    ∃ r, r ≤ K ∧ ∀ l, On K l → (l ≤ r ↔ (Y.s l).start < s) := by
  classical
  let ok i := On K i ∧ (Y.s i).start < s
  let r := Nat.findGreatest ok K
  have atR : 0 < r → ok r := fun pos =>
    Nat.findGreatest_of_ne_zero (P:=ok) (n:=K) rfl pos.ne'
  refine ⟨r,?_,?_⟩
  · by_cases pos : 0 < r
    · exact (atR pos).1.2
    omega
  intro l hl
  constructor
  · intro le
    have last := atR (hl.1.trans_le le)
    rcases le.lt_or_eq with lt|rfl
    · exact (iy.lt _ _ hl last.1 lt).trans last.2
    exact last.2
  intro early
  by_contra! bad
  exact Nat.findGreatest_is_greatest (P:=ok) bad hl.2 ⟨hl,early⟩

private theorem change_copy (cp : StrongCopy g x j c w s) (iy : Index (nextRoots T hn) K q Y)
    (word : Y.w = O.w) (bits : MatchBits N K (g.v zero) Y x y) :
    ∃ r, r ≤ K ∧ (f.v y).w = (g.v x).w ∧ StrongCopy f y r c w s ∧
      ∀ l ∈ active K y, ∃ i ∈ active N x,
        (i ≤ j ↔ l ≤ r) ∧ ((g.v x).s i = (f.v y).s l) := by
  have z : Contact g f zero := ⟨by rw [g.start,word]⟩
  obtain ⟨r,bound,cut⟩ := recut iy s
  have classify (i l) (hit : MatchSites N K (g.v zero) Y i l) (pos : x i = true) :
      i ≤ j ↔ l ≤ r := by
    have active := mem_active.mpr ⟨hit.1,pos⟩
    rw [cut _ hit.2.1,← hit.2.2,g.start]
    constructor
    · intro le
      have := cp.left _ active le
      unfold Span.stop at this;omega
    intro early
    by_contra! late
    have := cp.right _ active late
    omega
  have before : MatchBits N K (g.v zero) Y (beforeIndex x j) (beforeIndex y r) := by
    have h := restrict_pair bits (fun i => decide (i ≤ j)) (fun l => decide (l ≤ r))
      (fun i l hit pos => by simp [classify i l hit pos])
    simp only [decide_eq_true_eq] at h
    exact h
  have later : MatchBits N K (g.v zero) Y (fromIndex x (j+1)) (fromIndex y (r+1)) := by
    have h := restrict_pair bits (fun i => decide (j+1 ≤ i)) (fun l => decide (r+1 ≤ l))
      (fun i l hit pos => by have := classify i l hit pos; simp only [decide_eq_decide];omega)
    simp only [decide_eq_true_eq] at h
    exact h
  have after := z.after_iff bits
  have out : (f.v y).w = (g.v x).w := after.1.symm
  have out₁ : (f.v (beforeIndex y r)).w = (g.v (beforeIndex x j)).w :=
    (z.after_iff before).1.symm
  have out₂ : (f.v (fromIndex y (r+1))).w = (g.v (fromIndex x (j+1))).w :=
    (z.after_iff later).1.symm
  have lift (l) (hl : l ∈ active K y) :
      ∃ i ∈ active N x, (i ≤ j ↔ l ≤ r) ∧ O.s i = Y.s l ∧ (g.v x).s i = (f.v y).s l := by
    obtain ⟨on,bit⟩ := mem_active.mp hl
    obtain ⟨i,hit⟩ := bits.2.2 _ on bit
    have fresh : MatchSites N K (g.v x) (f.v y) i l := (after.2 _ _).mp hit
    have win := (bits.1 _ _ hit).trans bit
    refine ⟨i,mem_active.mpr ⟨hit.1,win⟩,classify _ _ hit win,?_,
      (fresh.span_period (g.valid _).toOrdered (f.valid _).toOrdered out.symm).1⟩
    rw [g.start] at hit
    exact (hit.span_period g.pin_start f.pin_start word.symm).1
  have prior (i) (hi : i ∈ active N x) : ∃ l ∈ active K y, (i ≤ j ↔ l ≤ r) := by
    obtain ⟨on,bit⟩ := mem_active.mp hi
    obtain ⟨l,hit⟩ := bits.2.1 _ on bit
    exact ⟨l,mem_active.mpr ⟨hit.2.1,(bits.1 _ _ hit).symm.trans bit⟩,classify _ _ hit bit⟩
  have noneL (h : ∀ l ∈ active K y, r < l) : ∀ i ∈ active N x, j < i := by
    intro i hi
    obtain ⟨l,hl,co⟩ := prior i hi
    exact lt_of_not_ge (fun a => (h l hl).not_ge (co.mp a))
  have noneR (h : ∀ l ∈ active K y, l ≤ r) : ∀ i ∈ active N x, i ≤ j := by
    intro i hi
    obtain ⟨l,hl,co⟩ := prior i hi
    exact co.mpr (h l hl)
  refine ⟨r,bound,out,⟨⟨cp.pos,cp.oldPos,?_,?_,?_,?_,?_,fun a => cp.first (noneL a),
    ?_,?_,?_⟩,?_,?_⟩,?_⟩
  · rw [out];exact cp.bound
  · rw [word];exact cp.oldBound
  · rw [out,word];exact cp.letter
  · intro l hl le
    obtain ⟨i,hi,co,eq,_⟩ := lift l hl
    rw [←eq]
    exact cp.left i hi (co.mpr le)
  · intro l hl lt
    obtain ⟨i,hi,co,eq,_⟩ := lift l hl
    rw [←eq]
    exact cp.right i hi (by omega)
  · rw [out,word];exact fun a => cp.last (noneR a)
  · rw [out,word];exact fun a => cp.prefix_same (noneL a)
  · rw [out,word];exact fun a => cp.suffix_same (noneR a)
  · rw [out₁,word];exact cp.shiftL
  · rw [out,out₂];exact cp.shiftR
  intro l hl
  obtain ⟨i,hi,co,_,eq⟩ := lift l hl
  exact ⟨i,hi,co,eq⟩

theorem Records.redirect [st : Stable T] (h : Records g A)
    (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority listCode i)
    (cp : StrongCopy g (solve A n) j c w s) :
    ∃ (K : ℕ) (q : ℕ → ℕ) (Y : Config m) (B : Chain)
      (f : Cube T (withRoots T) hn K q Y) (iy : Index (nextRoots T hn) K q Y),
      Y.w = O.w ∧ Records f B ∧
      (∀ i, live B i → (entry B i).tie = f.priority listCode i) ∧ Directed iy ∧
      ∃ r, r ≤ K ∧ (f.v (solve B n)).w = (g.v (solve A n)).w ∧
        StrongCopy f (solve B n) r c w s ∧
        ∀ l ∈ active K (solve B n), ∃ i ∈ active N (solve A n),
          (i ≤ j ↔ l ≤ r) ∧ ((g.v (solve A n)).s i = (f.v (solve B n)).s l) := by
  have band := (Computed.make g ix h tg).input (by have := st.lb;omega)
  obtain ⟨K,q,Y,B,f,iy,word,hf,tf,front⟩ := flex_front (hn:=hn) (by have := st.lb;omega) band
  refine ⟨K,q,Y,B,f,iy,word,hf,tf,⟨front⟩,change_copy cp iy word ?_⟩
  have z : Contact g f zero := ⟨by rw [g.start];exact word.symm⟩
  have ga := h.force_valid
  have gb := hf.force_valid
  have pin := z.pin_left208 h ga iy st.mix st.lb
  have pin' := z.edge_right208 st.mix ix hf st.lb
  have same := z.edge_sync h hf pin pin' listCode_injective st.ho st.hs st.hk tg tf
  refine ⟨?_,?_,?_⟩
  · intro i l hit
    have eq := same.solve_eq (ga.relabel zero) gb hit
    rw [ga.relabel_solve zero (h.isOn.mpr hit.1)] at eq
    exact eq
  · intro i hi active
    by_contra! miss
    have e := (pin i (((Incoming.relabel_mirror A zero).places i).mpr (h.isOn.mpr hi)) miss).1
    rw [ga.relabel_solve zero (h.isOn.mpr hi)] at e
    exact Bool.noConfusion (active.symm.trans e)
  intro l hl active
  by_contra! miss
  rw [(pin' l (hf.isOn.mpr hl) miss).1] at active
  contradiction

#print axioms Records.redirect
end Burnside253.Paths.Track
end
