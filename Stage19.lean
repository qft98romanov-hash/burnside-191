module
public import Stage06
public import Stage08
public import Stage09
public import Stage10
public import Stage13
public import Stage16
public import Stage17
public import Stage18

@[expose] public section

-- Burnside253/CubeFixed
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A nonempty set of turns cannot return the initial word.
At the first changed label a ten-period prefix prevents either end
of the new reading from escaping the initial span. Two different
starts would then give more than a period of common letters. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
open Square (Bar Span)
variable {m n k N i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {D : RankData m} {hn : 1 ≤ n} {W V : Wd m} {I J : Span}

/-- In the turned word the actual new run can start before the retained
part. Its right endpoint still passes the old start by a full period. -/
theorem Square.Side.overlap_prefix (ed : Square.Side T D d W V I J)
    (sel : D.Rel = Selection.nextRel T k)
    (pre : W.take (I.start+10*d) = V.take (I.start+10*d)) :
    J.start < I.start+10*d ∧ I.start+d < J.stop := by
  obtain ⟨L,U,R,a,S,X,G,Y,h,f,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨u,v,l,c,e,pu,ch,_,lo,_,up⟩ := h.left_change_plus sel f
  have pv : v.p = a.length := ch.lengthEq.symm.trans pu
  rw [st] at pre
  have same : SamePrefix (L++U++R) (X++G++Y) (L.length+10*a.length) := by
    intro i hi
    rw [← List.getElem?_take_of_lt hi,pre,List.getElem?_take_of_lt hi]
  have early : X.length < L.length + 10*a.length := by
    by_contra! bad
    apply ch.newSide u ch.oldCurrent L.length L.length ch.oldCut (by omega)
    intro j hj
    have large := h.large
    exact (same _ (by omega)).symm.trans (ch.old.at_pos _ (by omega) (by omega))
  have late : L.length < c + 10*a.length := by
    by_contra! bad
    apply ch.oldSide v ch.newCurrent c c ch.newCut (by omega)
    intro j hj
    have := ch.residual
    exact (same _ (by omega)).trans (ch.newRead.at_pos _ (by omega) (by omega))
  have := ch.residual
  rw [Span.stop,st,st',wd']
  omega

/-- Two readings of equal period in one word have the same start if
the overlap reaches one period. -/
theorem Square.Bar.start_of_intersection {F : Roots (Fin m × Bool)}
    (a : Bar F W d I) (b : Bar F W d J)
    (u : J.start+d ≤ I.stop) (v : I.start+d ≤ J.stop) :
    I.start = J.start := by
  rcases lt_trichotomy I.start J.start with lt|eq|gt
  · have le := a.order b lt
    obtain ⟨_,x,hx,px,h⟩ := a
    obtain ⟨_,y,hy,py,g⟩ := b
    have := (h.ordered_overlap g hx hy lt le).2.2.2 (px.trans py.symm)
    omega
  · exact eq
  · have le := b.order a gt
    obtain ⟨_,x,hx,px,h⟩ := a
    obtain ⟨_,y,hy,py,g⟩ := b
    have := (g.ordered_overlap h hy hx gt le).2.2.2 (py.trans px.symm)
    omega


namespace Track.Cube
variable {p : ℕ → ℕ} {O : Config m} (g : Cube T D hn N p O)

theorem first_change (x : State) (hi : On N i) (bit : x i = true)
    (before : ∀ j, On N j → j < i → x j = false) : (g.v x).w ≠ O.w := by
  intro eq
  let y := Function.update x i false
  have past : ∀ j ∈ active N y, i < j := by
    intro j hj
    obtain ⟨on,t⟩ := mem_active.mp hj
    rcases lt_trichotomy j i with lt|rfl|gt
    · rw [show y j = x j from Function.update_of_ne lt.ne _ _,before j on lt] at t
      contradiction
    · simp [y] at t
    · exact gt
  obtain ⟨st,_,pre⟩ := g.first32 hi y past
  have side := (g.pair hi x).side
  rw [← bit,Function.update_eq_self] at side
  have key : (g.v y).w.take (((g.v y).s i).start+10*p i) =
      (g.v x).w.take (((g.v y).s i).start+10*p i) := by
    rw [eq,st]
    have h := congrArg (List.take ((O.s i).start+10*p i)) pre
    simpa only [List.take_take,Nat.min_eq_left
      (by omega : (O.s i).start+10*p i ≤ (O.s i).start+25*p i)] using h
  obtain ⟨early,late⟩ := side.overlap_prefix g.rules.selected key
  unfold y at st
  rw [st] at early late
  have old := (g.valid zero).bar i hi
  rw [g.start] at old
  have now := (g.valid x).bar i hi
  rw [eq] at now
  have large := (g.valid zero).low i hi
  rw [g.start,active_zero] at large
  simp [debt] at large
  have same := old.start_of_intersection now (by unfold Span.stop;omega) late.le
  have ph := g.vertex_phase hi x
  rw [bit] at ph
  have identical : (g.v x).phase p i = O.phase p i := by
    rw [Config.phase,Config.phase,eq,same]
  have rt := g.phase_root hi
  exact Hub.rotate_ne_invRev rt.prim rt.red 0
    ((g.coord x i) % ((O.phase p i).length:ℤ)).toNat
    ((List.rotate_zero _).trans (identical.symm.trans ph))

theorem fixed_zero (x : State) (eq : (g.v x).w = O.w) :
    ∀ i, On N i → x i = false := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases bit : x i
    · rfl
    · exact (g.first_change x hi bit (fun j hj lt => ih j lt hj) eq).elim

end Track.Cube
end Burnside253.Paths
end

-- Burnside253/ReflectCubePhase
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! # The phase and the prefix at a reflected mark

The new initial block is the inverse of the last full period in the
span. Its initial vertex in the old group is computed from the other
end of the original word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k N i : ℕ} {A B O Y : Config m} {p q : ℕ → ℕ}
    {F : Roots (Fin m × Bool)}

theorem Config.last_period (bar : Square.Bar F A.w (p i) (A.s i)) :
    ((A.w.drop ((A.s i).stop-p i)).take (p i)) =
      Priority.phase (A.phase p i) (A.s i).width := by
  have large := bar.1
  have bound := bar.bound
  have size := Config.bar_length bar
  unfold Square.Span.stop at bound ⊢
  rw [Priority.phase_nat]
  apply List.ext_getElem (by rw [List.length_take,List.length_drop,List.length_rotate,size]; omega)
  intro j hj hj'
  rw [List.length_rotate,size] at hj'
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hj,← List.getElem?_eq_getElem (by
    rwa [List.length_rotate,size]),List.getElem?_take,ite_eq_left hj',List.getElem?_drop,
    List.getElem?_rotate (by omega)]
  let z := (A.s i).width-p i+j
  rw [show (A.s i).start+(A.s i).width-p i+j=(A.s i).start+z by unfold z;omega,
    Config.bar_letter bar (by unfold z;omega),pw,size,
    show j+(A.s i).width=z+p i by unfold z;omega,Nat.add_mod_right]

namespace Reflected

theorem phase (h : Reflected N p q A B) (oa : Ordered F N p A) (hi : On N i) :
    B.phase q (N+1-i) = Priority.flipAt (A.phase p i) (A.s i).width := by
  have bar := oa.bar _ hi
  have bound := bar.bound
  have large := bar.1
  let s := (A.s i).stop-p i
  let L := A.w.take s
  let M := (A.w.drop s).take (p i)
  let R := (A.w.drop s).drop (p i)
  have eq : B.w = invRev R ++ (invRev M ++ invRev L) := by
    rw [h.word,← FreeGroup.invRev_append,← FreeGroup.invRev_append]
    simp only [L,M,R,List.append_assoc,List.take_append_drop]
  have lm : (invRev M).length = p i := by
    unfold M s
    unfold Square.Span.stop at bound ⊢
    rw [FreeGroup.invRev_length,List.length_take,List.length_drop]
    omega
  have lr : (invRev R).length = A.w.length - (A.s i).stop := by
    unfold R s
    unfold Square.Span.stop at bound ⊢
    rw [FreeGroup.invRev_length,List.length_drop,List.length_drop]
    omega
  rw [Config.phase,h.period i hi,h.start hi,eq,← lr,List.drop_left,
    show (invRev M ++ invRev L).take (p i) = invRev M by rw [← lm,List.take_left]]
  exact congrArg invRev (Config.last_period bar)

theorem pre_walk (T : TowerFull m n 10 0 (k : ℕ∞)) (h : Reflected N p q A B)
    (oa : Ordered F N p A) (hi : On N i) :
    T.toTower.cls k (B.pre (N+1-i)) =
      (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k (A.pre i) *
        Priority.walk T (A.phase p i) (A.s i).width := by
  let L := A.w.take (A.s i).stop
  let R := A.w.drop (A.s i).stop
  have len : L.length = (A.s i).stop := by
    rw [List.length_take,Nat.min_eq_left (oa.bar _ hi).bound]
  have inv : B.w = invRev R ++ invRev L := by
    rw [h.word,← FreeGroup.invRev_append]
    simp only [L,R,List.take_append_drop]
  have lr : (invRev R).length = A.w.length - (A.s i).stop := by
    rw [FreeGroup.invRev_length,List.length_drop]
  have pre : B.pre (N+1-i) = invRev R := by
    rw [Config.pre,h.start hi,inv,← lr,List.take_left]
  have eq := Config.bar_walk (T:=T) (oa.bar _ hi)
    (show L <+: A.w from List.take_prefix _ _)
    (by rw [len,Square.Span.stop];omega) len.le
  rw [len,Square.Span.stop,Nat.add_sub_cancel_left] at eq
  have w : T.toTower.cls k A.w = T.toTower.cls k L * T.toTower.cls k R := by
    rw [← T.toTower.cls_append]
    simp only [L,R,List.take_append_drop]
  rw [pre,Tower.cls_invRev,w,mul_assoc _ (T.toTower.cls k (A.pre i)),← eq]
  group

end Reflected

namespace Cube
variable {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {hn : 1 ≤ n}

theorem reflect_phase (g : Cube T D hn N p O) (_f : Cube T D hn N q Y)
    (base : Reflected N p q O Y) (hi : On N i) :
    Y.phase q (N+1-i) = Priority.flipAt (O.phase p i) (g.w zero i) := by
  have oa := (g.valid zero).toOrdered
  rw [g.start] at oa
  rw [w,g.start]
  exact base.phase oa hi

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/ReflectCoord
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! Reflection sends a marked left endpoint to the corresponding right
endpoint in the inverse word. A turned site introduces one full period
of the relator in the old group. Injectivity of the walk recovers the
signed displacement, including its winding number. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open FreeGroup (invRev)
open Descending (Chain live entry)
open Priority (walk walk_inv walk_add walk_pow walk_injective)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
local notation "cv" => T.toTower.cls k

theorem Reflected.end_walk (base : Reflected N p q O Y) (hi : On N i)
    (ord : Ordered F N p O) :
    cv O.w * cv (Y.pre (N+1-i)) =
      cv (O.pre i) * walk T (O.phase p i) (O.s i).width := by
  rw [base.pre_walk T ord hi,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

private theorem jump_walk (u : FreeGroup (Fin m) ⧸ T.toTower.N k) (a : Wd m)
    (b : Bool) (z : ℤ) :
    jump u (cv a ^ n) b * (u * walk T a z) =
      u * walk T a (z - (if b then (n:ℤ)*a.length else 0)) := by
  cases b
  · simp [jump]
  have per : Priority.phase a ((n:ℤ)*a.length) = a := by
    simp [Priority.phase]
  have e := walk_add T a ((n:ℤ)*a.length) (z - (n:ℤ)*a.length)
  rw [add_sub_cancel,per,walk_pow,Tower.cls_pow] at e
  simp only [jump,↓reduceIte]
  rw [e]
  group

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D hn N q Y)

theorem single_jump (hi : On N i) (b : Bool) :
    cv (g.v (patch i false b false)).w =
      jump (cv (O.pre i)) (cv (O.phase p i)^n) b * cv O.w := by
  have e : patch i false b false = Function.update zero i b := by
    funext j
    by_cases h : j = i
    · simp [patch,h]
    · simp [patch,zero,h]
  rw [e]
  cases b
  · rw [show Function.update zero i false = zero from Function.update_eq_self i zero,
      g.start]
    simp [jump]
  have u := (g.next (x:=zero) hi rfl).jump_eq
  rwa [g.start] at u

theorem single_pre (hi : On N i) (b : Bool) :
    cv ((g.v (patch i false b false)).pre i) =
      cv (O.pre i) * walk T (O.phase p i) (g.leftAt i b false) := by
  rw [g.pre_walk hi,g.corr_initial hi (fun j _ lt => by simp [patch,ne_of_lt lt]),one_mul]
  rfl

/-- Read the right endpoint in the initial orientation. The reversed
prefix removes the suffix of the word, and the exponent is negative
exactly when the site was turned. -/
theorem single_end (base : Reflected N p q O Y) (hi : On N i) (b : Bool) :
    cv (g.v (patch i false b false)).w *
        cv ((f.v (patch (N+1-i) false b false)).pre (N+1-i)) =
      cv (O.pre i) * walk T (O.phase p i) (g.leftAt i b false +
        (if b then -(g.w (patch i false b false) i : ℤ)
          else (g.w (patch i false b false) i : ℤ))) := by
  have e := g.reflect_patch f base hi false b false
  rw [e.end_walk hi (g.valid _).toOrdered,g.single_pre hi,g.vertex_phase hi]
  have bit : patch i false b false i = b := by simp [patch]
  rw [bit,mul_assoc]
  unfold leftAt w
  cases b <;> simp only [signedRoot,Bool.false_eq_true,↓reduceIte,walk_inv,walk_add]

/-- Read the same endpoint from the reflected initial configuration.
The single jump accounts for the full relator in the first word. -/
theorem single_reverse (base : Reflected N p q O Y) (hi : On N i) (b : Bool) :
    cv (g.v (patch i false b false)).w *
        cv ((f.v (patch (N+1-i) false b false)).pre (N+1-i)) =
      cv (O.pre i) * walk T (O.phase p i) ((g.w zero i : ℤ)
        + -f.leftAt (N+1-i) b false - (if b then (n:ℤ)*p i else 0)) := by
  have ord := (g.valid zero).toOrdered
  rw [g.start] at ord
  have ini := base.end_walk (T:=T) hi ord
  have wd : (O.s i).width = g.w zero i := by rw [w,g.start]
  rw [wd] at ini
  rw [g.single_jump hi,f.single_pre hi.reverse,g.reflect_phase f base hi,
    Priority.flipAt,walk_inv,mul_assoc _ (cv O.w),← mul_assoc (cv O.w),
    ini,mul_assoc (cv (O.pre i)),← walk_add,jump_walk,g.phase_length hi]

theorem reflect_single (base : Reflected N p q O Y) (hi : On N i) (b : Bool) :
    f.leftAt (N+1-i) b false =
      (g.w zero i : ℤ) - (if b then (n:ℤ)*p i else 0) - g.leftAt i b false
        - (if b then -(g.w (patch i false b false) i : ℤ)
          else (g.w (patch i false b false) i : ℤ)) := by
  have eq := (g.single_end f base hi b).symm.trans (g.single_reverse f base hi b)
  have u := walk_injective T (g.phase_root hi) (mul_left_cancel eq)
  omega

theorem reflect_coord (base : Reflected N p q O Y) (hi : On N i) (l b r : Bool) :
    f.leftAt (N+1-i) b r =
      (g.w zero i : ℤ) - (if b then (n:ℤ)*p i else 0) - g.leftAt i b l
        - (if b then -(g.w (patch i l b r) i : ℤ) else (g.w (patch i l b r) i : ℤ)) := by
  have one := g.reflect_single f base hi b
  have x := g.leftAt_diff hi b l false
  have y := f.leftAt_diff hi.reverse b r false
  rw [← g.reflect_width f base hi false b r,← g.reflect_width f base hi false b false] at y
  have add := g.additive hi b
  cases l <;> cases r <;> cases b <;>
    simp only [Bool.false_eq_true,↓reduceIte] at one x y ⊢ <;> omega

theorem reflected_at (base : Reflected N p q O Y) (hi : On N i) :
    ReflectedAt g f i (N+1-i) :=
  by
    refine ⟨base.period i hi,g.reflect_phase f base hi,g.reflect_width f base hi,?_,g.reflect_coord f base hi⟩
    intro l b r
    have e := g.reflect_patch f base hi l b r
    have a := (g.valid (patch i l b r)).bar _ hi
    have c := (f.valid (patch (N+1-i) r b l)).bar _ hi.reverse
    unfold Cube.mark
    rw [e.span i hi,e.word,e.period i hi] at c ⊢
    exact ⟨fun h => h.mirror (by decide) c,fun h => Marked.unmirror a (by decide) h⟩

end Cube
namespace Records
variable {A B : Chain} {code : Wd m → ℕ} {g : Cube T D hn N p O}
    {f : Cube T D hn N q Y}

theorem reflect_output (h : Records g A) (hf : Records f B)
    (base : Reflected N p q O Y)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) :
    Reflected N p q (g.v (Incoming.solve A n)) (f.v (Incoming.solve B n)) :=
  g.reflect_from f base (h.reflect_solve hf (fun _ hi => g.reflected_at f base hi) tg tf)

end Records
end Burnside253.Paths.Track
end

-- Burnside253/GlueBarrier
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! Two disjoint tenth powers separate a left-hand table from all
right neighbours.  A forward side suffices on the unturned row.
For the turned row the reverse move bounds the extended image. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open FreeGroup (invRev)
open Descending (State SetB)
open Square (Span Bar)
variable {m n k N N' i j d r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {A B P Q U U' b c : Wd m} {I J K H : Span}

namespace Square.Side

private theorem cut {s t : ℕ} (e : A = P++ten b++Q)
    (hb : Selection.Root T k b)
    (side : Geometry.Side (nextRoots T hn).family A s t)
    (endp : (P++ten b).length ≤ t) : P.length < s := by
  subst A
  obtain ⟨u,h⟩ := (frac_iff hb.prim P (ten b) Q).mp ⟨10,List.infix_refl _⟩
  rw [List.length_append] at endp
  by_contra! le
  have cur : (nextRoots T hn).family.current (lineOf b hb.prim u) := ⟨b,hb,u,rfl⟩
  have impossible := side.bound cur h le endp
  rw [ten,length_flatten_replicate] at impossible
  exact (lt_irrefl _) impossible

/-- A single separator retains the old maximal reading, including its
right blocker. No lower bound on either span beyond the definition of
a bar or a side is needed. -/
theorem keep_before (ed : Square.Side T D d A B I J)
    (sel : D.Rel = Selection.nextRel T k)
    (e : A = P++ten b++Q) (hb : Selection.Root T k b)
    (endp : (P++ten b).length ≤ I.start)
    (old : Bar (nextRoots T hn) A r K) (before : K.stop ≤ P.length) :
    Bar (nextRoots T hn) B r K := by
  obtain ⟨L,W,R,a,S,X,G,Y,w,f,_,rfl,rfl,st,_⟩ := ed
  obtain ⟨_,_,l,_,_,_,ch,_⟩ := w.left_change sel f
  have lt := cut e hb ch.oldSide (st ▸ endp)
  obtain ⟨big,x,cx,px,run⟩ := old
  have cl : Closed (nextRoots T hn) (X++G++Y) K.start K.stop := by
    intro v s t cv rd le ge
    have := ch.oldCut
    have bnd := ch.old.bound
    have ord := ch.old.order
    have rev : SamePrefix (X++G++Y) (L++W++R) l := fun j hj => (ch.same j hj).symm
    have pre := (rd.restrict (a:=s) (b:=min t l) le_rfl
      (by have := run.order;omega) (by omega)).copy rev (by omega) (by omega)
    have := big.2 cv pre le (by omega)
    omega
  exact ⟨⟨big.1,cl⟩,x,cx,px,run.copy ch.same (before.trans_lt lt)
    (ch.newCut.trans (ch.newRead.order.trans ch.newRead.bound))⟩

private theorem prefix_inj (can : A ∈ T.Can k) (l : P <+: A) (r : Q <+: A)
    (eq : T.can k P = T.can k Q) : P = Q := by
  have part {X Y : Wd m} (x : X <+: A) (y : Y <+: A) (e : T.can k X = T.can k Y)
      (le : X.length ≤ Y.length) : X = Y := by
    obtain ⟨U,rfl⟩ := List.prefix_of_prefix_length_le x y le
    by_cases nil : U = []
    · rw [nil,List.append_nil]
    apply False.elim
    apply T.ih9 k le_rfl A U can ((List.suffix_append _ _).isInfix.trans y.isInfix) nil
    exact (T.toTower.cls_eq_one_iff k U).mp (by
      have ec := (T.toTower.cls_eq_iff le_rfl).mpr e
      rw [Tower.cls_append] at ec
      exact mul_left_cancel (by rw [mul_one,←ec]))
  rcases le_total P.length Q.length with le|le
  · exact part l r eq le
  exact (part r l eq.symm le).symm

set_option maxHeartbeats 1600000 in
/-- For a fifty-period turn, the reverse middle need not have eleven
periods. Its first anchor of ten periods is still available, and fixes
the start of the old run by comparison on a single period. -/
theorem prefix_barrier (ed : Square.Side T D d A B I J)
    (sel : D.Rel = Selection.nextRel T k) (large : 45*d ≤ I.width)
    (e : A = P++ten b++Q) (hb : Selection.Root T k b)
    (endp : (P++ten b).length ≤ I.start) :
    ∃ V, B = P++V ∧ P.length < J.start := by
  have can := ed.can
  obtain ⟨L,U,R,a,S,X,G,Y,h,g,qa,rfl,rfl,st,st',wd,wd'⟩ := ed
  rw [st] at endp
  have upper := (h.cost sel g).2.1
  have lower := (h.cost sel g).2.2.1
  obtain ⟨c,W,rc,pc,pow,out⟩ := h.reverse_at sel g (by omega)
  obtain ⟨K,⟨F,hf⟩,hc⟩ := Track.Transport.back_anchor h sel g pow (.inr (by omega)) pc
  have ax := selected_axioms h.pos sel
  have root := (at_root sel h.pos).mpr rc
  have compl : ((setData T D).toTower.ctxS (k+1) 10).IsCompl c G (invRev W) :=
    ⟨W,pow,(TowerGlue.winv_linv _).symm⟩
  have ctx : X++G++Y ∈ ((setData T D).toTower.ctxS (k+1) 10).Can := by
    change X++G++Y ∈ (setData T D).Can k
    rw [setData_Can_of_le T D le_rfl]; exact can
  obtain ⟨L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',cut'⟩ :=
    ax.lemma_4_25 c root X G Y _ ctx g.1 compl
      (show 10*c.length ≤ G.length by omega)
      (show G.length+2*(10*c.length) ≤ n*c.length by rw [pc]; omega)
  obtain ⟨hd,he,eq⟩ := ax.cost_sides root compl cut'
  change d₂.length < 10*c.length at hd
  change e₁.length < 10*c.length at he
  have size := congrArg List.length pow
  have invsize := congrArg List.length cut'.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size invsize
  have room : G.length+25*c.length+2 ≤ n*c.length := by rw [pc];omega
  have len : 11*c.length ≤ d₂.length+V.length := by omega
  have long : 11 ≤ n := by
    by_contra! hn
    have := Nat.mul_le_mul_right c.length (show n ≤ 10 by omega)
    have := rc.prim.length_pos
    omega
  have base : (d₂++V) <+: (List.replicate n (invRev c)).flatten := by
    rw [← S41.invRev_pow,← pow,FreeGroup.invRev_append,cut'.hv]
    exact ⟨e₁++invRev G,by simp only [List.append_assoc]⟩
  let b := ten (invRev c)
  have lb : b.length = 10*c.length := ten_size c
  have twice : b++invRev c <+: (List.replicate n (invRev c)).flatten := by
    rw [show b++invRev c = (List.replicate (10+1) (invRev c)).flatten by
      rw [flatten_replicate_add,S41.pow_one];rfl]
    exact S41.pow_prefix_pow _ long
  have pre : b++invRev c <+: d₂++V :=
    List.prefix_of_prefix_length_le twice base (by simp only [List.length_append,lb,FreeGroup.invRev_length];omega)
  have init : d₂ <+: b := List.prefix_of_prefix_length_le
    (List.prefix_append _ V) ((List.prefix_append _ _).trans pre) (by omega)
  obtain ⟨C,hC⟩ := init
  obtain ⟨E,hE⟩ := pre
  have hv : C++invRev c++E = V := by
    have aux : d₂++(C++invRev c++E) = d₂++V := calc
      _ = (d₂++C)++invRev c++E := by simp only [List.append_assoc]
      _ = _ := by rw [hC,hE]
    exact List.append_cancel_left aux
  have hp : T.can k (L'++d₃++C) = T.can k (X++b) := by
    rw [cut'.hL,← hC,← setData_can_of_le T D le_rfl]
    apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
    have tr := (setData T D).toTower.triAt_cls (i:=k) cut'.triD
    simp only [(setData T D).toTower.cls_append,← tr,mul_assoc]
  have old : L++U++R = L++K++b++(F++R) := by
    rw [← hf];simp only [b,List.append_assoc]
  have out' : L++U++R = L'++d₃++V++(e₃++R') := by
    have ev := cut'.hres
    change (setData T D).can k _ = _ at ev
    rw [setData_can_of_le T D le_rfl,out] at ev
    simpa only [List.append_assoc] using ev
  have label := rc.inverse le_rfl
  have oldpre : L++K <+: L++U++R := by
    rw [old,List.append_assoc (L++K)]
    exact List.prefix_append _ _
  have newpre : L'++d₃++C <+: L++U++R := by
    rw [out',←hv]
    exact ⟨invRev c++E++(e₃++R'),by simp only [List.append_assoc]⟩
  have equal := prefix_inj h.can oldpre newpre (hc.trans hp.symm)
  have anchor := congrArg List.length equal
  have len1 := congrArg List.length hf
  have len2 := congrArg List.length hv
  simp only [List.length_append,lb,ten_size,FreeGroup.invRev_length] at anchor len1 len2
  have sub : V <:+: invRev W := ⟨d₂,e₁,cut'.hv.symm⟩
  have fv : FracPower (invRev c) V :=
    ⟨n,sub.trans (show invRev W <+: (List.replicate n (invRev c)).flatten
      from ⟨invRev G,by rw [← S41.invRev_pow,← pow,FreeGroup.invRev_append]⟩).isInfix⟩
  obtain ⟨r,read⟩ := (frac_iff label.prim (L'++d₃) V (e₃++R')).mp fv
  rw [← out',List.length_append] at read
  obtain ⟨x,_,_,_,_,px,ch,_⟩ := h.left_change sel g
  have pos := rc.prim.length_pos
  have mat := ch.old.common read (l:=L.length+K.length) (r:=L.length+K.length+c.length)
    (by omega) (by omega) (by omega) (by omega)
  have xy := eq_of_one mat
    (show x.p = (lineOf (invRev c) label.prim r).p from
      px.trans (pc.symm.trans FreeGroup.invRev_length.symm)) (by omega)
  rw [← xy] at read
  have lo := (ch.old.contains read (by omega) (by omega)).1
  have free : Sec72.Free (nextRoots T h.pos).set 10 d₃ := by
    rw [nextRoots_ctx T D h.pos sel]
    exact ax.side_runs d₃ ⟨_,_,_,cut'.triD,.inr (.inr rfl)⟩
  have side : Geometry.Side (nextRoots T h.pos).family (L++U++R)
      L'.length (L'.length+d₃.length) := by
    rw [out',List.append_assoc (L'++d₃)]
    exact side_of_free _ free _ _
  have lt := cut e hb side (endp.trans lo)
  have pre : P <+: L' := by
    have ppre : P <+: L++U++R := by
      rw [e,List.append_assoc]
      exact List.prefix_append _ _
    have lpre : L' <+: L++U++R := by
      rw [out'];simp only [List.append_assoc];exact List.prefix_append _ _
    exact List.prefix_of_prefix_length_le ppre lpre lt.le
  obtain ⟨Z,hz⟩ := pre
  rw [st',cut'.hL]
  exact ⟨Z++d₁++G++Y,by rw [← hz];simp only [List.append_assoc],
    by rw [List.length_append];omega⟩

theorem suffix_barrier (ed : Square.Side T D d A B I J)
    (sel : D.Rel = Selection.nextRel T k) (large : 45*d ≤ I.width)
    (e : A = P++ten b++Q) (hb : Selection.Root T k b)
    (before : I.stop ≤ P.length) :
    ∃ V, B = V++Q ∧ J.stop < V.length := by
  have eq : invRev A = invRev Q ++ ten (invRev b) ++ invRev P := by
    simp only [e,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  obtain ⟨W,out,bound⟩ := (ed.mirror sel).prefix_barrier sel large eq
    (hb.inverse le_rfl) (by
      simp only [Span.reflect,e,List.length_append,FreeGroup.invRev_length,
        ten,length_flatten_replicate];omega)
  have after : B = invRev W ++ Q := by
    simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append] using congrArg invRev out
  refine ⟨_,after,?_⟩
  simp only [Span.reflect,after,List.length_append,FreeGroup.invRev_length] at bound
  rw [FreeGroup.invRev_length]
  omega

end Square.Side


namespace Track
open Cube (patch)
variable {O O' Y : Config m}
local notation "cv" => T.toTower.cls k

theorem Step.keeps_suffix (ed : Step T D hn N p i O Y)
    (sel : D.Rel = Selection.nextRel T k)
    (o : Ordered (nextRoots T hn) N p O) (y : Ordered (nextRoots T hn) N p Y)
    (e : O.w = P++ten b++Q) (hb : Selection.Root T k b)
    (before : (O.s i).stop ≤ P.length)
    (hj : On N j) (lt : i < j)
    (after : (P++ten b).length ≤ (O.s j).start) :
    Y.w.length - (Y.s j).start ≤ Q.length := by
  have eq : invRev O.w = invRev Q ++ ten (invRev b) ++ invRev P := by
    simp only [e,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have old := o.bar _ hj
  have other := (ed.side.mirror sel).keep_before sel eq (hb.inverse le_rfl) (by
      simp only [Span.reflect,e,List.length_append,FreeGroup.invRev_length,ten,
        length_flatten_replicate];omega)
    (old.mirror sel) (by
      rw [Span.end_refl old.bound,e,List.length_append,FreeGroup.invRev_length]
      omega)
  have got := y.bar _ hj
  have same := (other.inject (got.mirror sel) (ed.right _ hj lt).same).1
  have stop := congrArg Span.stop same
  rw [Span.end_refl old.bound,Span.end_refl got.bound] at stop
  rw [← stop,e,List.length_append,Nat.sub_le_iff_le_add]
  omega

theorem Step.keeps_prefix (ed : Step T D hn N p j O Y)
    (sel : D.Rel = Selection.nextRel T k)
    (o : Ordered (nextRoots T hn) N p O) (y : Ordered (nextRoots T hn) N p Y)
    (e : O.w = P++ten b++Q) (hb : Selection.Root T k b)
    (after : (P++ten b).length ≤ (O.s j).start)
    (hi : On N i) (lt : i < j)
    (before : (O.s i).stop ≤ P.length) : O.s i = Y.s i := by
  have other := ed.side.keep_before sel e hb after (o.bar _ hi) before
  exact (other.inject (y.bar _ hi) (ed.left _ hi lt).same).1

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

private theorem single_step (hi : On N i) :
    Step T D hn N p i O (g.v (patch i false true false)) := by
  have e : patch i false true false = Function.update zero i true := by
    funext j
    by_cases h : j = i
    · simp [patch,h]
    · simp [patch,zero,h]
  have st := g.next (x:=zero) hi rfl
  rwa [g.start,← e] at st

/-- The first separator lies between the site and all right neighbours.
After the single turn its image still lies before the second separator. -/
theorem single_barrier (hi : On N i) (e : O.w = P++ten b++Q)
    (hb : Selection.Root T k b) (before : (O.s i).stop ≤ P.length)
    (s : Bool) :
    ∃ V, (g.v (patch i false s false)).w = V++Q ∧
      ((g.v (patch i false s false)).s i).stop < V.length := by
  cases s
  · rw [base_patch,g.start]
    have pos := hb.prim.length_pos
    exact ⟨_,e,by rw [List.length_append,ten,length_flatten_replicate];omega⟩
  have val := g.valid zero
  rw [g.start,active_zero] at val
  have large := val.low _ hi
  simp only [debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero] at large
  exact (g.single_step hi).side.suffix_barrier g.rules.selected (by omega) e hb before

theorem barrier_flat (hi : On N i) (e : O.w = P++ten b++Q++ten c++U)
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (after : On N (i+1) → (P++ten b++Q++ten c).length ≤ (O.s (i+1)).start)
    (l s : Bool) :
    g.w (patch i l s false) i = g.w (patch i l s true) i := by
  by_cases hj : On N (i+1)
  swap
  · unfold w;rw [g.flatR hj l s]
  have init : O.w = P++ten b++(Q++ten c++U) := by
    simp only [e,List.append_assoc]
  obtain ⟨V,out,lo⟩ := g.single_barrier hi init hb before s
  have hi' : (V++Q++ten c).length ≤ ((g.v (patch i false s false)).s (i+1)).start := by
    have ord := (g.valid zero).toOrdered
    rw [g.start] at ord
    have moved := (g.valid (patch i false s false)).toOrdered
    have size : (g.v (patch i false s false)).w.length -
        ((g.v (patch i false s false)).s (i+1)).start ≤ U.length := by
      cases s
      · rw [base_patch,g.start,init,Nat.sub_le_iff_le_add]
        have on := after hj
        simp only [List.length_append] at on ⊢
        omega
      · exact (g.single_step hi).keeps_suffix g.rules.selected ord moved e hc
          (by simp only [List.length_append];omega) hj (by omega) (after hj)
    rw [out,Nat.sub_le_iff_le_add] at size
    simp only [List.length_append] at size ⊢
    omega
  have step := g.next (x:=patch i false s false) hj (by
    simp [patch,show i+1 ≠ i-1 by omega])
  rw [updR] at step
  have same := step.keeps_prefix g.rules.selected (g.valid _).toOrdered
    (g.valid _).toOrdered (P:=V++Q) (Q:=U) (by simpa only [List.append_assoc] using out)
    hc hi' hi (by omega) (by rw [List.length_append];omega)
  have base : g.w (patch i false s false) i = g.w (patch i false s true) i :=
    congrArg Span.width same
  have add := g.additive hi s
  cases l <;> omega


/-- The literal prefixes of the two singleton outputs agree up to the
second separator.  The cut inside the changed site is then located by
its retained eleven periods. -/
theorem barrier_single (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++Q++ten c++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length) (span : O.s i = O'.s i)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (s : Bool) :
    (g.v (patch i false s false)).s i = (f.v (patch i false s false)).s i ∧
    g.leftAt i s false = f.leftAt i s false := by
  let x := patch i false s false
  obtain ⟨V,out,lo⟩ := g.single_barrier hi (Q:=Q++ten c++U)
    (by simp only [e,List.append_assoc]) hb before s
  obtain ⟨W,out',lo'⟩ := f.single_barrier hi' (Q:=Q++ten c++U')
    (by simp only [e',List.append_assoc]) hb (span ▸ before) s
  have op : (g.v x).w = V++Q++ten c++U := by simpa only [List.append_assoc] using out
  have oq : (f.v x).w = W++Q++ten c++U' := by simpa only [List.append_assoc] using out'
  have a := g.single_jump hi s
  have b' := f.single_jump hi' s
  change cv (g.v x).w = _ at a
  change cv (f.v x).w = _ at b'
  rw [op,e,phase,pr] at a
  rw [oq,e'] at b'
  rw [Tower.cls_append,T.toTower.cls_append k (P++ten b++Q++ten c),← mul_assoc] at a b'
  have z := (mul_right_cancel a).trans (mul_right_cancel b').symm
  rw [Tower.cls_append,T.toTower.cls_append k (W++Q)] at z
  have can := (g.valid x).can
  have can' := (f.valid x).can
  rw [op] at can
  rw [oq] at can'
  have gate : Pair.Gate (T.Can k) (ten c) :=
    Pair.gate_of_fresh (T:=T.toTower) T.ih11 le_rfl hc.prim hc.red hc.fresh
  obtain rfl := List.append_cancel_right (gate.left_eq (T:=T.toTower)
    le_rfl can can' (mul_right_cancel z))
  have equal : (g.v x).w.take V.length = (f.v x).w.take V.length := by
    rw [op,oq];simp only [List.append_assoc,List.take_left]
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
    (t:=V.length) (t':=V.length) (d:=d)
    (by omega) lo.le (by omega) lo'.le
    (by simpa only [Transport.part,List.drop_zero,Nat.sub_zero] using equal)
    (by omega) (by omega) (by omega) (by omega)
  have eq : (g.v x).s i = (f.v x).s i := by
    simp [Transport.atCut] at bars
    exact Span.eq bars.1 bars.2
  have preEq : (g.v x).pre i = (f.v x).pre i := by
    have le : ((g.v x).s i).start ≤ V.length := by
      change ((g.v x).s i).stop < V.length at lo
      unfold Span.stop at lo;omega
    rw [Config.pre,Config.pre,← eq]
    simpa only [List.take_take,Nat.min_eq_left le] using
      congrArg (List.take ((g.v x).s i).start) equal
  have val := congrArg cv preEq
  unfold x at val
  rw [g.single_pre hi,f.single_pre hi',← phase,← pr] at val
  exact ⟨eq,Priority.walk_injective T (g.phase_root hi) (mul_left_cancel val)⟩


/-- Common column at zero and equal priority even if a right neighbour
passes through one of the separators. -/
private theorem barrier_column_core (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++Q++ten c++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s r, g.w (patch i l s r) i = f.w (patch i l s r) i →
      (g.mark (patch i l s r) i 85 ↔ f.mark (patch i l s r) i 85)) := by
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
  have single := g.barrier_single f hi hi' e e' hb hc before span phase pr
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
  refine ⟨?_,?_,?_⟩
  · intro l s
    have x := g.leftAt_diff hi s l false
    have y := f.leftAt_diff hi' s l false
    rw [same,head] at x
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte] at x y <;> omega
  · funext L R
    unfold priority center
    rw [per,phase,same false,same true]
  intro l s r wd
  have eq : (g.v (patch i l s r)).phase p i = (f.v (patch i l s r)).phase p' i := by
    rw [g.vertex_phase hi,f.vertex_phase hi',g.coord_actual hi,f.coord_actual hi',phase,same]
  have bg := (g.valid (patch i l s r)).bar _ hi
  have bf := (f.valid (patch i l s r)).bar _ hi'
  unfold Config.phase at eq
  unfold Cube.mark
  rw [per] at bg eq ⊢
  exact ⟨fun h => h.of_phase bf eq wd,fun h => h.of_phase bg eq.symm wd.symm⟩

theorem barrier_tag_column (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++Q++ten c++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s, g.mark (patch i l s false) i 85 ↔ f.mark (patch i l s false) i 85) := by
  obtain ⟨col,tie,tags⟩ := g.barrier_column_core f hi hi' e e' hb hc before marks code
  exact ⟨col,tie,fun l s => tags l s false (col l s)⟩

theorem barrier_column (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++Q++ten c++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s, g.w (patch i l s false) i = f.w (patch i l s false) i) ∧
    g.priority code i = f.priority code i := by
  obtain ⟨col,tie,_⟩ := g.barrier_tag_column f hi hi' e e' hb hc before marks code
  exact ⟨col,tie⟩

theorem barrier_data (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++Q++ten c++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (after : On N (i+1) → (P++ten b++Q++ten c).length ≤ (O.s (i+1)).start)
    (after' : On N' (i+1) → (P++ten b++Q++ten c).length ≤ (O'.s (i+1)).start)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l s r, g.w (patch i l s r) i = f.w (patch i l s r) i) ∧
    g.priority code i = f.priority code i ∧
    (∀ l s r, g.mark (patch i l s r) i 85 ↔ f.mark (patch i l s r) i 85) := by
  obtain ⟨column,tie,tags⟩ := g.barrier_column_core f hi hi' e e' hb hc before marks code
  have width (l s r) : g.w (patch i l s r) i = f.w (patch i l s r) i := by
    cases r
    · exact column l s
    have before' : (O'.s i).stop ≤ P.length := (marks i hi.1 le_rfl).1 ▸ before
    rw [← g.barrier_flat hi e hb hc before after,
      ← f.barrier_flat hi' e' hb hc before' after',column]
  exact ⟨width,tie,fun l s r => tags l s r (width l s r)⟩

end Cube

namespace Records
open Descending (Chain live entry site flat)
variable {R S : Chain} {code : Wd m → ℕ} {g : Cube T D hn N p O}
    {f : Cube T D' hn N' p' O'}

theorem barrier_entry (h : Records g R) (hf : Records f S)
    (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++Q++ten c++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (after : On N (i+1) → (P++ten b++Q++ten c).length ≤ (O.s (i+1)).start)
    (after' : On N' (i+1) → (P++ten b++Q++ten c).length ≤ (O'.s (i+1)).start)
    (marks : ∀ j, 0 < j → j ≤ i → O.s j = O'.s j ∧ p j = p' j)
    (tg : ∀ j, live R j → (entry R j).tie = g.priority code j)
    (tf : ∀ j, live S j → (entry S j).tie = f.priority code j) :
    entry R i = entry S i ∧ flat (site R i true) ∧
      ∀ L V V' : SetB, (entry R i).tie L V = (entry S i).tie L V' := by
  have data := g.barrier_data f hi hi' e e' hb hc before after after' marks code
  have eq := h.entry_of_data hf hi hi' (marks i hi.1 le_rfl).2 data tg tf
  refine ⟨eq,?_,?_⟩
  · intro l s
    change (entry R i).F l s false = (entry R i).F l s true
    rw [h.reading _ (h.isOn.mpr hi),h.reading _ (h.isOn.mpr hi),
      g.barrier_flat hi e hb hc before after]
  intro L V V'
  rw [← eq,tg _ (h.isOn.mpr hi)]
  rfl

end Records
end Track
end Burnside253.Paths
end

-- Burnside253/Gap231Flat
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Two disjoint tenth powers close both directions of a gap.
The argument also covers cubes with no index for the other marks. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open FreeGroup (invRev)
open Descending (State Chain flat site silent entry)
open Cube (patch)
open Square (Span Bar)
variable {m n k M t j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {q : ℕ → ℕ} {P Q U b c : Wd m}
    {Y Z : Config m} {B : Chain}

theorem Step.keeps_width (ed : Step T D hn M q t Y Z)
    (sel : D.Rel = Selection.nextRel T k)
    (o : Ordered (nextRoots T hn) M q Y) (y : Ordered (nextRoots T hn) M q Z)
    (e : Y.w = P++ten b++Q) (hb : Selection.Root T k b)
    (before : (Y.s t).stop ≤ P.length)
    (hj : On M j) (lt : t < j)
    (after : (P++ten b).length ≤ (Y.s j).start) :
    (Y.s j).width = (Z.s j).width := by
  have eq : invRev Y.w = invRev Q ++ ten (invRev b) ++ invRev P := by
    simp only [e,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have old := o.bar _ hj
  have other := (ed.side.mirror sel).keep_before sel eq (hb.inverse le_rfl) (by
      simp only [Span.reflect,e,List.length_append,FreeGroup.invRev_length,ten,
        length_flatten_replicate];omega)
    (old.mirror sel) (by
      rw [Span.end_refl old.bound,e,List.length_append,FreeGroup.invRev_length]
      omega)
  have same := (other.inject ((y.bar _ hj).mirror sel) (ed.right _ hj lt).same).1
  simpa only [Span.width_reflect] using congrArg Span.width same

theorem Cube.barrier_left (f : Cube T D hn M q Y) (ht : On M t) (hj : On M (t+1))
    (e : Y.w = P++ten b++Q++ten c++U)
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (Y.s t).stop ≤ P.length)
    (after : (P++ten b++Q++ten c).length ≤ (Y.s (t+1)).start) (s r : Bool) :
    f.w (patch (t+1) false s r) (t+1) = f.w (patch (t+1) true s r) (t+1) := by
  have init : Valid T hn M q ∅ Y := by
    have u := f.valid zero
    rwa [f.start,active_zero] at u
  have cut :
      ∃ W, (f.v (patch (t+1) false s false)).w = P++ten b++W ∧
        ((f.v (patch (t+1) false s false)).s t).stop ≤ P.length ∧
        (P++ten b).length ≤ ((f.v (patch (t+1) false s false)).s (t+1)).start := by
    cases s
    · rw [base_patch,f.start]
      exact ⟨Q++ten c++U,by simp only [e,List.append_assoc],before,by
        simp only [List.length_append] at after ⊢;omega⟩
    have turn := f.next (x:=zero) hj rfl
    have patch_eq : patch (t+1) false true false = Function.update zero (t+1) true := by
      funext i
      by_cases h : i=t+1
      · simp [patch,h]
      · simp [patch,h,zero]
    rw [f.start,← patch_eq] at turn
    have large := init.low _ hj
    simp [debt] at large
    obtain ⟨W,out,lo⟩ := turn.side.prefix_barrier f.rules.selected (by omega) e hc after
    have same := turn.keeps_prefix f.rules.selected init.toOrdered (f.valid _).toOrdered
      e hc after ht (by omega) (by simp only [List.length_append];omega)
    exact ⟨Q++W,by rw [out,List.append_assoc (P++ten b)],by rwa [← same],
      by rw [List.length_append] at lo;omega⟩
  obtain ⟨W,eq,pre,post⟩ := cut
  have step := f.next (x:=patch (t+1) false s false) ht (by simp [patch])
  have up := Cube.updL hj false s false true
  rw [Nat.add_sub_cancel] at up
  rw [up] at step
  have base : f.w (patch (t+1) false s false) (t+1) = f.w (patch (t+1) true s false) (t+1) :=
    step.keeps_width f.rules.selected (f.valid _).toOrdered (f.valid _).toOrdered
      eq hb pre hj (by omega) post
  have add := f.additive hj s
  cases r <;> omega

theorem Records.silent_pair {f : Cube T D hn M q Y}
    (h : Records f B) (ht : On M t) (hj : On M (t+1))
    (e : Y.w = P++ten b++Q++ten c++U)
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (Y.s t).stop ≤ P.length)
    (after : (P++ten b++Q++ten c).length ≤ (Y.s (t+1)).start) :
    silent B t true ∧ silent B (t+1) false := by
  have left : flat (site B t true) := by
    intro l s
    change (entry B t).F l s false = (entry B t).F l s true
    rw [h.reading _ (h.isOn.mpr ht),h.reading _ (h.isOn.mpr ht),
      f.barrier_flat ht e hb hc before (fun _ => after)]
  have right : flat (site B (t+1) false) := by
    intro r s
    change (entry B (t+1)).F false s r = (entry B (t+1)).F true s r
    rw [h.reading _ (h.isOn.mpr hj),h.reading _ (h.isOn.mpr hj),
      f.barrier_left ht hj e hb hc before after]
  exact ⟨.inr ⟨left,right⟩,.inr ⟨right,left⟩⟩

end Burnside253.Paths.Track
end

-- Burnside253/BridgePost
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Prefix and suffix extensions compare only canonicals at their
actual endpoints. Between the endpoints the proof uses core words. -/
namespace Burnside253.Paths.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard mix)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {X Y Z U V : Wd m} {x y : State}
local notation "Letter" => Fin m × Bool

namespace Projection
variable (r : Projection T D)

include r in
theorem post_core (hx : Core T D X) (z : Letter) :
    PanelWord T D (T.can k (X++[z])) :=
  by
    obtain ⟨P,U,V,he,hout,_,hv⟩ := tails T D (by have := r.lb;omega) r.sel hx.1 z
    exact panel_of_tail (T.toTower.can_mem _ le_rfl _) hout
      (hx.2.infix (show P <+: X from ⟨_,he.symm⟩).isInfix) hv

include r in
theorem reverse (hx : PanelWord T D X) : PanelWord T D (invRev X) :=
  hx.inv (by have := r.lb;omega) r.sel

theorem post_together (z : Letter) (hx : PanelWord T D X) (hy : PanelWord T D Y)
    (e : Together T D X Y) (a : PanelWord T D (T.can k (X++[z])))
    (b : PanelWord T D (T.can k (Y++[z]))) :
    r.code (T.can k (X++[z])) = r.code (T.can k (Y++[z])) := by
  obtain ⟨P,x,y,rfl,rfl⟩ := e
  let v : State := fun i => if live P.A i then y i else x i
  have yv : P.w v = P.w y := P.sheet.same _ _ (fun _ h => by simp [v,h])
  have eq : Sweep.target P.A x = Sweep.target P.A v :=
    Sweep.target_eq_of_out (fun _ h => by simp [v,h])
  obtain ⟨Q,qa⟩ := Panel.create r.lb r.sel a
  obtain ⟨R,rb⟩ := Panel.create r.lb r.sel b
  obtain ⟨u,eu⟩ := P.post_lift Q z hx.1 qa.symm
  obtain ⟨w,ew⟩ := P.post_lift R z (x:=v) (by rw [yv];exact hy.1) (by rw [yv,rb])
  rw [← eq] at ew
  have core := r.post_core (P.target x) z
  exact (r.same a core ⟨Q,zero,u,qa,eu.symm⟩).trans
    (r.same core b ⟨R,w,zero,ew.symm,rb⟩)

theorem on_link {f : Wd m → Point T D}
    (step : ∀ X Y, PanelWord T D X → PanelWord T D Y → Together T D X Y →
      f X = f Y) (eq : r.code X = r.code Y)
    (hx : PanelWord T D X) (hy : PanelWord T D Y) : f X = f Y := by
  have walk : ∀ A B, Linked T D A B → f A.val = f B.val := by
    intro A B path
    induction path with
    | rel a b e =>
      exact step _ _ (panel_of_core a.property)
        (panel_of_core b.property) e
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have bridge (A : Wd m) (ha : PanelWord T D A) : f A = f (r.lift A).val :=
    step _ _ ha (panel_of_core (r.lift A).property) (r.attached ha)
  exact (bridge X hx).trans ((walk _ _ (tag_eq eq)).trans (bridge Y hy).symm)

theorem inverse (hx : PanelWord T D X) (hy : PanelWord T D Y) (eq : r.code X = r.code Y) :
    r.code (invRev X) = r.code (invRev Y) := by
  apply r.on_link (f:=fun Z => r.code (invRev Z)) _ eq hx hy
  rintro _ _ a b ⟨P,x,y,rfl,rfl⟩
  exact r.same (r.reverse a) (r.reverse b) (P.mirror x y)

theorem post (z : Letter) (hx : PanelWord T D X) (hy : PanelWord T D Y)
    (e : r.code X = r.code Y) (a : PanelWord T D (T.can k (X++[z])))
    (b : PanelWord T D (T.can k (Y++[z]))) :
    r.code (T.can k (X++[z])) = r.code (T.can k (Y++[z])) := by
  let f : Wd m → Point T D := fun A => r.code (T.can k (A++[z]))
  have walk : ∀ A B, Linked T D A B → f A.val = f B.val := by
    intro A B path
    induction path with
    | rel a b e =>
      exact r.post_together z (panel_of_core a.property)
        (panel_of_core b.property) e
        (r.post_core a.property _) (r.post_core b.property _)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have bridge (A : Wd m) (ha : PanelWord T D A) (c : PanelWord T D (T.can k (A++[z]))) :
      f A = f (r.lift A).val :=
    r.post_together z ha (panel_of_core (r.lift A).property) (r.attached ha)
      c (r.post_core (r.lift A).property _)
  exact (bridge X hx a).trans ((walk _ _ (tag_eq e)).trans (bridge Y hy b).symm)

open First in
theorem pre (z : Letter) (hx : PanelWord T D X) (hy : PanelWord T D Y)
    (e : r.code X = r.code Y) (a : PanelWord T D (T.can k (z::X)))
    (b : PanelWord T D (T.can k (z::Y))) :
    r.code (T.can k (z::X)) = r.code (T.can k (z::Y)) := by
  have eq (A : Wd m) : T.can k (invRev A++[li z]) = invRev (T.can k (z::A)) := by
    rw [← T.ih7 _ le_rfl,show z::A = [z]++A from rfl,FreeGroup.invRev_append]
    rfl
  have aa : PanelWord T D (T.can k (invRev X++[li z])) := by rw [eq];exact r.reverse a
  have bb : PanelWord T D (T.can k (invRev Y++[li z])) := by rw [eq];exact r.reverse b
  have l := r.inverse aa bb (r.post _ (r.reverse hx) (r.reverse hy) (r.inverse hx hy e) aa bb)
  simpa only [eq,FreeGroup.invRev_invRev] using l

theorem anchored (hx : Core T D X) (hy : Core T D Y) (a : Insertion T 41 X Y) :
    r.code X = r.code Y := by
  have x := panel_of_core hx
  have hn := r.lb
  obtain ⟨P,rfl⟩ := Panel.create hn r.sel x
  obtain ⟨L,M,R,b,S,e,rt,occ,pow,w,res⟩ :=
    Paths.realize r.sel (by omega) (by omega) x.1 a
  have big := Nat.mul_le_mul_right b.length (show 106 ≤ n-41 by omega)
  obtain ⟨y,ey⟩ := P.follow (widen x.1 (by decide)) e rt occ pow
    (.inr ⟨rfl,by omega⟩) res
  exact r.same x (panel_of_core hy) ⟨P,zero,y,rfl,ey⟩

end Projection
end Burnside253.Paths.Bridge
end

-- Burnside253/BridgeClass
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Equality in the new quotient, tested on the partial chart
of words with a central bound and two bounded corrections. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State live site)
open Sweep (Width len bound Flip Guard)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {f : Wd m → D.Can} {hn : 191 ≤ n} {X Z P U V : Wd m}
    {A : Chain} {w : State → Wd m} {s : State → ℕ → ℕ} {x y : State}

namespace Sheet205
theorem thin (h : Sheet205 T D A w s hn)
    (ord : ∀ i j, live A i → live A j → i < j → s x i < s x j)
    (last : Sweep.Boundary A n x) :
    Marks.Thin (nextRoots T (by omega)) n (w x) := by
  intro u hit
  obtain ⟨hu,endmost⟩ := Marks.last_iff.mp hit
  by_cases lg : 95*u.line.p < u.width
  swap
  · have := Nat.mul_le_mul_right u.line.p (show 190 ≤ n+20 by omega)
    omega
  obtain ⟨i,hi,st,per,len'⟩ := h.cover x u hu lg
  by_contra! bad
  have large : ¬ bound A n 20 x i := by
    unfold bound
    rw [len',per]
    exact_mod_cast bad.not_ge
  obtain ⟨j,hj,ij,big⟩ := last i hi large
  obtain ⟨L,U,R,a,eq,l,p,su,root,occ,fr,_⟩ := h.locate x hj
  rw [p,su] at big
  obtain ⟨v,⟨hv,left,right,period⟩,_⟩ :=
    Marks.of_maxOcc (nextRoots_ctx T D (by omega) h.selected) eq occ
      ((at_root h.selected (by omega)).mpr root) fr (by exact_mod_cast big)
  have := endmost v hv
  have := ord i j hi hj ij
  omega
end Sheet205
end Burnside253.Paths


namespace Burnside253.Paths.Bridge.Projection
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action First BurnsideOdd.S72
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {X Y Z U V : Wd m} (r : Projection T D)
local notation "Letter" => Fin m × Bool

def OK (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (X : Wd m) :=
  PanelWord T D (T.can k X)

include r in
theorem pre_core (hx : Core T D X) (z : Letter) : OK T D (z::X) := by
  have hn := r.lb
  have hi := strip_inv T D (by omega) r.sel (q:=41) hx
  have h := r.reverse (r.post_core hi (li z))
  rw [← T.ih7 k le_rfl,FreeGroup.invRev_append,FreeGroup.invRev_invRev,
    show invRev [li z] = [z] from congrArg (fun c => [c]) (li_li z)] at h
  exact h

include r in
theorem readable (hx : Core T D X) : Readable (OK T D) X := by
  intro Z pre
  have hn := r.lb
  have hc : X ∈ (setData T D).Can k := by rw [setData_Can_of_le T D le_rfl]; exact hx.1
  obtain ⟨P,U,V,tri,eq,e⟩ := (setData T D).ih12 k le_rfl X Z hc pre
  rw [setData_can_of_le T D le_rfl] at e
  have fit : Fits (roots D n) (n+41) P :=
    hx.2.infix ((show P <+: Z from ⟨U,eq.symm⟩).trans pre).isInfix
  apply panel_of_tail (T.toTower.can_mem k le_rfl _) e fit
  rw [← rt_eq T D]
  have h3 := selected_ih3 T D (by omega) r.sel
  have hv := ((setData T D).toTower.sideFree_zero k h3 _ _ _ tri).2.2
  intro a ha W sub fr
  have := Sec72.Free.bnd (rt_rot _ h3) ha ((tfree_iff _ _ _).mp hv) W sub fr
  omega

theorem suitable (q : Point T D) : ∃ X, Core T D X ∧ r.code X = q ∧
    ∀ z : Letter, Core T D (T.can k (X++[z])) := by
  have hn := r.lb
  obtain ⟨A,rfl⟩ := r.onto q
  have h := panel_of_core A.property
  obtain ⟨P,e⟩ := Panel.create hn r.sel h
  obtain ⟨y,hy,b⟩ := Sweep.boundary P.sheet.good (by omega) zero
  have u := P.sheet.fit _ 41 le_rfl hy
  have thin := P.sheet.thin (x:=y)
    (fun i j hi hj => (P.g.valid y).lt i j (P.h.isOn.mp hi) (P.h.isOn.mp hj)) b
  exact ⟨_,u,r.same (panel_of_core u) h ⟨P,y,zero,rfl,e⟩,
    fun z => thin.post_core (by omega) r.sel u z⟩

noncomputable def chart : PartialChart m (Point T D) where
  F A := r.code (T.can k A)
  L z q := r.code (T.can k (z::r.rep q))
  R z q := r.code (T.can k (r.rep q++[z]))
  ok := OK T D
  left := by
    intro A h z t
    obtain ⟨b,e⟩ := r.spec (r.code (T.can k A))
    have eq : T.can k (z::T.can k A) = T.can k (z::A) :=
      T.toTower.can_append_right le_rfl [z] A
    have ans := r.pre z (panel_of_core b) h e (r.pre_core b z) (by rw [eq]; exact t)
    rwa [eq] at ans
  right := by
    intro A h z t
    obtain ⟨b,e⟩ := r.spec (r.code (T.can k A))
    have eq := T.toTower.can_append_left le_rfl A [z]
    have ans := r.post z (panel_of_core b) h e (r.post_core b z) (by rw [eq]; exact t)
    rwa [eq] at ans
  letter_ok := fun z => r.pre_core (nil_core r.lb T D) z
  free := by
    intro A B e
    apply congrArg r.code
    apply (T.toTower.cls_eq_iff le_rfl).mp
    unfold Tower.cls;rw [e]
  cover := by
    intro q
    obtain ⟨A,a,eq,all⟩ := r.suitable q
    refine ⟨A,(congrArg r.code (T.ih6 _ le_rfl _ a.1)).trans eq,r.readable a,?_⟩
    intro x
    refine ⟨r.pre_core a x,?_,r.post_core a x,?_⟩
    · have e : T.can k (li x::x::A) = T.can k A := by
        apply (T.toTower.cls_eq_iff le_rfl).mp
        change T.toTower.cls k (invRev [x] ++ ([x] ++ A)) = _
        rw [T.toTower.cls_append,T.toTower.cls_append,T.toTower.cls_invRev,inv_mul_cancel_left]
      unfold OK;rw [e,T.ih6 _ le_rfl _ a.1]; exact panel_of_core a
    · intro y
      have h := r.pre_core (all y) x
      unfold OK at h
      rw [show x::T.can k (A++[y]) = [x]++T.can k (A++[y]) from rfl,
        T.toTower.can_append_right le_rfl] at h
      exact h


theorem chart_F (h : X ∈ T.Can k) : r.chart.F X = r.code X :=
  congrArg r.code (T.ih6 _ le_rfl _ h)

theorem checks (hs : Selection.UpTo T k) :
    r.chart.Checks (setData T D).toTower (k+1) := by
  have hn := r.lb
  refine partial_all_checks T (by omega) D r.sel hs (fun _ h => panel_of_core h) ?_ ?_
  · intro Z
    exact (r.chart_F (T.toTower.can_mem k le_rfl Z)).symm
  · intro G V Y Z b root pv len a b' ins
    rw [r.chart_F a.1,r.chart_F b'.1]
    exact r.anchored a b' ⟨G,V,Y,b,rfl,root,pv,len,ins⟩

theorem sound : r.chart.Sound (setData T D).toTower r.rep (k+1) := by
  intro A h
  change PanelWord T D (T.can k A) at h
  change (setData T D).toTower.cls (k+1) (r.rep (r.code (T.can k A))) = _
  obtain ⟨b,e⟩ := r.spec (r.code (T.can k A))
  have t := tag_sound ((r.tag_code ⟨_,b⟩).trans e)
  have v := (r.attached h).sound.1
  have w : (setData T D).toTower.cls (k+1) A =
      (setData T D).toTower.cls (k+1) (T.can k A) :=
    QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _))
  exact t.1.trans (v.symm.trans w.symm)

theorem read_core (h : Core T D X) : r.chart.eval X = r.code X :=
  (r.chart.read X (r.readable h)).trans (r.chart_F h.1)

theorem eval (hs : Selection.UpTo T k) (hx : PanelWord T D X) :
    r.chart.eval X = r.code X := by
  have e := r.chart.agree (setData T D).toTower (r.checks hs) (r.attached hx).sound.1
  exact e.trans ((r.read_core (r.lift X).property).trans (r.tag_code _).symm)

theorem equal (hs : Selection.UpTo T k) (hx : PanelWord T D X) (hy : PanelWord T D Y)
    (eq : (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) Y) :
    r.code X = r.code Y :=
  (r.eval hs hx).symm.trans ((r.chart.agree _ (r.checks hs) eq).trans (r.eval hs hy))

include r in
theorem linked (hs : Selection.UpTo T k) (hx : Core T D X) (hy : Core T D Y)
    (eq : (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) Y) :
    Linked T D ⟨X,hx⟩ ⟨Y,hy⟩ :=
  tag_eq ((r.tag_code ⟨X,hx⟩).trans ((r.equal hs (panel_of_core hx)
    (panel_of_core hy) eq).trans (r.tag_code ⟨Y,hy⟩).symm))

include r in
theorem nonempty (hs : Selection.UpTo T k) (hx : PanelWord T D X) (ne : X ≠ []) :
    FreeGroup.mk X ∉ (setData T D).toTower.N (k+1) := by
  intro bad
  have h0 : PanelWord T D [] := panel_of_core (nil_core r.lb T D)
  have e : (setData T D).toTower.cls (k+1) [] = (setData T D).toTower.cls (k+1) X :=
    QuotientGroup.eq.mpr (by
      simpa only [show FreeGroup.mk ([] : Wd m) = 1 from rfl,inv_one,one_mul] using bad)
  have t := tag_sound (r.equal hs h0 hx e)
  exact ne ((r.attached hx).sound.2.mpr (t.2.mp ((r.attached h0).sound.2.mp rfl)))

include r in
theorem representative (X : Wd m) : ∃ Y, Core T D Y ∧
    (setData T D).toTower.cls (k+1) Y = (setData T D).toTower.cls (k+1) X :=
  ⟨_,(r.spec (r.chart.eval X)).1,r.chart.correct _ _ r.sound X⟩

end Burnside253.Paths.Bridge.Projection
end

-- Burnside253/BridgeIH9
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Nontriviality of all nonempty subwords of words in strip 44.
The two end corrections in the old canonical form are absorbed by
the end credits. No global 81- or 101-strip chart is required. -/
namespace Burnside253.Paths.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {X Y U V L R : Wd m}

theorem trim_ends (hn : 191 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : X ∈ T.Can k) (eq : X = L++V++R)
    (fl : Fits (roots D n) 20 L) (fv : Fits (roots D n) (n+44) V)
    (fr : Fits (roots D n) 20 R) (ne : X ≠ []) :
    ∃ Y, Core T D Y ∧ (setData T D).toTower.cls (k+1) X =
      (setData T D).toTower.cls (k+1) Y ∧ Y ≠ [] := by
  obtain ⟨N,p,O,rfl,v,c,ix⟩ := initial_ends hn sel hx eq fl fv fr
  let g := Cube227.make (rules227 sel) v
  obtain ⟨f,h,_⟩ := g.frames ix (fun _ _ _ => false)
  have sh := h.sheet205 hn hx c
  let A := f
  let y := Sweep.target A zero
  have fit := sh.fit y 41 le_rfl (Sweep.target_core sh.good zero)
  refine ⟨_,fit,((g.reach y).value sel).symm,?_⟩
  intro empty
  have off : ∀ i, ¬ On N i := by
    intro i hi
    have a := (g.valid y).bar i hi
    have no := a.bound
    rw [empty,List.length_nil] at no
    have := a.1
    have := a.pos
    unfold Square.Span.stop at no
    omega
  rw [g.agree (y:=zero) (fun i hi => (off i hi).elim),g.start] at empty
  exact ne empty

theorem subword (hn : 191 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hs : Selection.UpTo T k) (hx : Strip T D 44 X) (sub : U <:+: X) (ne : U ≠ []) :
    FreeGroup.mk U ∉ (setData T D).toTower.N (k+1) := by
  have nz : T.can k U ≠ [] := by
    intro e
    apply T.ih9 k le_rfl X U hx.1 sub ne
    have hm := (T.ih8 k le_rfl [] U).mpr
      ((T.toTower.can_nil (by omega) le_rfl).trans e.symm)
    simpa only [show FreeGroup.mk ([] : Wd m) = 1 from rfl,inv_one,one_mul] using hm
  obtain ⟨L,V,R,b,l,v,t⟩ := subshape T D (by omega) sel hx.1 sub hx.2
  obtain ⟨Z,hz,eq,nze⟩ := trim_ends hn sel (T.toTower.can_mem _ le_rfl _) b l v t nz
  have e : (setData T D).toTower.cls (k+1) U =
      (setData T D).toTower.cls (k+1) (T.can k U) :=
    QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _))
  intro bad
  have eq0 : (setData T D).toTower.cls (k+1) [] = (setData T D).toTower.cls (k+1) U :=
    QuotientGroup.eq.mpr (by
      simpa only [show FreeGroup.mk ([] : Wd m) = 1 from rfl,inv_one,one_mul] using bad)
  apply (project hn sel).nonempty hs (panel_of_core hz) nze
  have test := QuotientGroup.eq.mp (eq0.trans (e.trans eq))
  simpa only [show FreeGroup.mk ([] : Wd m) = 1 from rfl,inv_one,one_mul] using test

theorem forms_for {q : ℕ} (hq : q ≤ 104) (hn : 191 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (f : Wd m → Wd m) (out : ∀ X, Strip T D 44 (f X))
    (cls : ∀ X, (setData T D).toTower.cls (k+1) (f X) = (setData T D).toTower.cls (k+1) X)
    (congr : ∀ X Y, (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) Y →
      f X = f Y)
    (symm : ∀ X, f (invRev X) = invRev (f X))
    (small : ∀ X, (X ∈ T.Can k ∧ Fits (roots D n) (n-q) X) → f X = X)
    (hs : Selection.UpTo T k) :
    Step.Canonical T {D with Can := Set.range f, can := f} := by
  have fixes (X : Wd m) : f (f X) = f X := congr _ _ (cls X)
  refine ⟨sel,?_,?_,?_,?_,?_,symm,?_,?_⟩
  · intro X
    exact congr _ _ (QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl X)))
  · change Set.range f = f '' T.Can k
    ext A
    constructor
    · rintro ⟨X,rfl⟩
      exact ⟨f X,(out X).1,fixes X⟩
    · rintro ⟨X,_,rfl⟩
      exact ⟨X,rfl⟩
  · change Set.range f ⊆ T.Can k
    rintro _ ⟨X,rfl⟩
    exact (out X).1
  · intro X old bound
    refine ⟨X,small X ⟨old,?_⟩⟩
    intro a ha u sub pow
    have len := bound a u ha pow sub
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right a.length hq
    omega
  · rintro _ ⟨X,rfl⟩
    exact fixes X
  · intro X Y
    change (FreeGroup.mk X)⁻¹ * FreeGroup.mk Y ∈ (setData T D).toTower.N (k+1) ↔ f X = f Y
    constructor
    · intro h
      exact congr _ _ (QuotientGroup.eq.mpr h)
    · intro h
      exact QuotientGroup.eq.mp ((cls X).symm.trans (by rw [h];exact cls Y))
  · rintro _ U ⟨X,rfl⟩ sub ne
    exact subword hn sel hs (out X) sub ne

end Burnside253.Paths.Bridge
end

-- Burnside253/HubSelect
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Choosing core representatives compatibly with inversion. Short words
take precedence. All remaining choices are made once per unordered
pair of inverse classes, without an ordering of the quotient. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open FreeGroup (invRev)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}

def Short (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (X : Wd m) : Prop :=
  X ∈ T.Can k ∧ Fits (roots D n) (n-44) X

theorem Short.core {X : Wd m} (hx : Short T D X) : Core T D X :=
  ⟨hx.1,hx.2.mono (by omega)⟩

end Burnside253.Paths.Hub
end

-- Burnside253/HubRank
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Canonical representatives exist. Their compatibility with cutting
and gluing is a separate question. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}

structure Basic (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) : Prop
    extends Step.Canonical T D where
  small : ∀ X, Short T D X → X ∈ D.Can

end Burnside253.Paths.Hub
end

-- Burnside253/HubEasy
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Parts of the repair conditions that hold for every Basic choice. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry Action
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {A B U V W P X Y : Wd m}

theorem free_next (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (f : FreeMod n T.Rel 10 k U) : FreeMod n (setData T D).Rel 10 (k+1) U := by
  refine ⟨f.1,?_⟩
  intro a prim fresh
  apply f.2 a prim
  intro j hj le
  rw [← setData_rel_of_le T D le]
  exact fresh j hj (by omega)

theorem tri_next (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (t : CanTriAt n 10 T.Rel k k U V W) :
    CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U V W :=
  ⟨free_next T D t.1,free_next T D t.2.1,free_next T D t.2.2.1,
    old_subgroup T D t.2.2.2⟩

namespace Basic
variable (c : Basic T D)
include c

theorem product_old (ha : A ∈ D.Can) (hb : B ∈ D.Can)
    (mem : T.can k (A++B) ∈ D.Can) :
    (T.dec k A B).Holds n 10 0 (setData T D).Rel D.can (k+1) A B := by
  obtain ⟨t,a,b,r,e⟩ := T.ih10 _ le_rfl _ _ (c.ih2 ha) (c.ih2 hb)
  exact ⟨tri_next T D t,a,b,r,(c.can_ext _).trans ((c.ih6 _ mem).trans e)⟩

theorem product_small (ha : A ∈ D.Can) (hb : B ∈ D.Can)
    (fit : Fits (roots D n) (n-44) (T.can k (A++B))) :
    (T.dec k A B).Holds n 10 0 (setData T D).Rel D.can (k+1) A B :=
  c.product_old ha hb (c.small _ ⟨T.toTower.can_mem _ le_rfl _,fit⟩)

theorem prefix_old (ha : A ∈ D.Can) (sub : P <+: A) (mem : T.can k P ∈ D.Can) :
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ D.can P = X++V := by
  obtain ⟨X,U,V,t,e,z⟩ := T.ih12 _ le_rfl _ _ (c.ih2 ha) sub
  exact ⟨_,_,_,tri_next T D t,e,(c.can_ext _).trans ((c.ih6 _ mem).trans z)⟩

end Basic
end Burnside253.Paths.Hub
end

-- Burnside253/HubWord
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A criterion through IH12 involving a set of words only.
There are no choices of values of can, of paths, or of decompositions
required in advance. The product test itself supplies coverage. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open FreeGroup (invRev)
variable {m n k w d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {S : Set (Wd m)} {A B P U X Y : Wd m}

def carrier (T : TowerFull m n 10 0 (k : ℕ∞)) (S : Set (Wd m)) : RankData m :=
  { Step.withRoots T with Can := S }

end Burnside253.Paths.Hub
end

-- Burnside253/HubClauses
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Word rules in Horn form, with at most three word variables per rule.
The coverage and power requirements will be purely positive clauses. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open FreeGroup (invRev)
variable {m n k w d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {S : Set (Wd m)} {A B P U X Y : Wd m}

def ProductCut (T : TowerFull m n 10 0 (k : ℕ∞)) (A B C : Wd m) : Prop :=
  ∃ P M Q, C = P++M++Q ∧
    P <+: (T.dec k A B).A'++(T.dec k A B).D₁ ∧
    Q <:+ (T.dec k A B).D₂++(T.dec k A B).B' ∧
    FreeMod n (setData T (Step.withRoots T)).Rel 10 (k+1) M

def PrefixCut (T : TowerFull m n 10 0 (k : ℕ∞)) (P C : Wd m) : Prop :=
  ∃ X V, C = X++V ∧ X <+: P ∧ FreeMod n (setData T (Step.withRoots T)).Rel 10 (k+1) V

def NewFree (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) : Prop :=
  Primitive a ∧ CycRed a ∧
    ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T (Step.withRoots T)).Rel j

def joinAt (a : Wd m) (t : ℕ) (L R : Wd m) := L ++ (List.replicate t a).flatten ++ R

end Burnside253.Paths.Hub
end

-- Burnside253/SpliceFit
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Periodic splicing at the old rank, with no loss in the cutoff.
A reading on a selected line meets the inserted periodic interval
in less than two periods of that interval. Three copies therefore
suffice for the literal part of the argument. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {a b X U L₁ R₁ L₂ R₂ : Wd m}

/-- On the line of an unlisted primitive period with an old tenth power,
no current reading can span two turns. This also covers a current root
longer than the period, using an unresolved tenth power inside the period. -/
theorem splice_overlap (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (pa : Primitive a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (old : X ∈ T.Can k) (sub : (List.replicate 10 a).flatten <:+: X)
    (hb : b ∈ roots D n) (fa : FracPower a U) (fb : FracPower b U) :
    U.length < 2*a.length := by
  have freshOld : Selection.Fresh T k a := by
    intro j hj
    rw [← setData_rel_of_le T D hj]
    exact fresh j (by omega)
  have freshNew := fresh (k+1) le_rfl
  rw [setData_rel_succ,sel] at freshNew
  have root : Selection.Root T k b := by
    apply (Selection.root_iff hn).mp
    rw [← sel]
    exact hb
  by_contra! long
  rcases le_or_gt b.length a.length with le | gt
  · obtain ⟨N,occur⟩ := fa
    obtain ⟨j,r,eq⟩ := fw_power root.prim (List.length_pos_iff.mp pa.length_pos)
      fb occur (by omega)
    have one := pa _ _ eq
    rw [one,S41.pow_one] at eq
    exact freshNew ((Selection.root_iff hn).mpr (eq.symm ▸ root.rotate hn le_rfl j))
  · obtain ⟨d,hd,inside⟩ := Selection.mark hn le_rfl pa freshOld freshNew old sub
    obtain ⟨r,pre⟩ := S44.rot_pow_prefix pa.length_pos fa long
    rw [S41.pow_two] at pre
    obtain ⟨j,back⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate r) from ⟨r,rfl⟩)
    have mark : CycContains (a.rotate r) (List.replicate 10 d).flatten :=
      cycContains_rotate (k:=j) (by rw [back];exact inside)
    have cut := Sec72.fracPower_infix fb (mark.infix_double.trans pre.isInfix)
    obtain ⟨z,front⟩ := S41.fracPower_cycle cut (inside.length_le.trans gt.le)
    exact hd.excludes root ⟨z,front.isInfix⟩

/-- Every selected reading in the spliced word is already in the first
or the last three copies, together with the corresponding outside text.
This statement works for an arbitrary alphabet and any pair of periods
satisfying the strict overlap estimate. -/
theorem splice_locality {α : Type} {A B L R V : List α}
    (pos : 0 < A.length)
    (short : ∀ {Y}, FracPower A Y → FracPower B Y → Y.length < 2*A.length)
    {M N : ℕ} (hM : 3 ≤ M) (hN : M ≤ N)
    (sub : V <:+: L ++ (List.replicate N A).flatten ++ R)
    (fr : FracPower B V) :
    V <:+: L ++ (List.replicate M A).flatten ∨
    V <:+: (List.replicate M A).flatten ++ R := by
  have room := Nat.mul_le_mul_right A.length hM
  have big := Nat.mul_le_mul_right A.length hN
  have suf : (List.replicate M A).flatten <:+ (List.replicate N A).flatten :=
    ⟨(List.replicate (N-M) A).flatten,by rw [← flatten_replicate_add,Nat.sub_add_cancel hN]⟩
  rcases List.infix_append_iff.mp sub with left | right | ⟨Y,Z,rfl,hy,hz⟩
  · left
    rcases List.infix_append_iff.mp left with before | center | ⟨Y,Z,rfl,hy,hz⟩
    · exact before.trans List.infix_append_left
    · have fa : FracPower A V := ⟨N,center⟩
      have bound := short fa fr
      obtain ⟨j,q,pref⟩ := S44b.frac_prefix_rot pos fa
      have two : V <+: (List.replicate 2 (A.rotate j)).flatten :=
        S44b.prefix_pow_comparable pref (List.prefix_refl _)
          (by rw [length_flatten_replicate,List.length_rotate];omega)
      exact (two.isInfix.trans (rotation_infix A j 2)).trans
        ((S41.pow_prefix_pow A hM).isInfix.trans List.infix_append_right)
    · have bound := short ⟨N,hz.isInfix⟩ (Sec72.fracPower_infix fr List.infix_append_right)
      have head := List.prefix_of_prefix_length_le hz (S41.pow_prefix_pow A hN)
        (by rw [length_flatten_replicate];omega)
      exact List.infix_append_iff.mpr (.inr (.inr ⟨Y,Z,rfl,hy,head⟩))
  · exact .inr (right.trans List.infix_append_right)
  · have fy := Sec72.fracPower_infix fr List.infix_append_left
    have tail := List.suffix_append L (List.replicate N A).flatten
    have le : Y.length ≤ (List.replicate N A).flatten.length := by
      by_contra! lt
      have cross := List.suffix_of_suffix_length_le tail hy lt.le
      have bad := short ⟨N,List.infix_rfl⟩ (Sec72.fracPower_infix fy cross.isInfix)
      rw [length_flatten_replicate] at bad
      omega
    have part := List.suffix_of_suffix_length_le hy tail le
    have bound := short ⟨N,part.isInfix⟩ fy
    have last := List.suffix_of_suffix_length_le part suf (by rw [length_flatten_replicate];omega)
    exact .inr (List.infix_append_iff.mpr (.inr (.inr ⟨Y,Z,rfl,last,hz⟩)))


variable {L R : Wd m} {q M N : ℕ}

/-- The cutoff in the glued word is determined exactly by the two
retained ends. In particular it is independent of the exponent N ≥ 3.
No lower bound on the cutoff q is required. -/
theorem splice_fit_iff (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (pa : Primitive a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (old : X ∈ T.Can k) (sub : (List.replicate 10 a).flatten <:+: X)
    (hM : 3 ≤ M) (hN : M ≤ N) :
    Fits (roots D n) q (L ++ (List.replicate N a).flatten ++ R) ↔
    Fits (roots D n) q (L ++ (List.replicate M a).flatten) ∧
    Fits (roots D n) q ((List.replicate M a).flatten ++ R) := by
  constructor
  · intro fit
    constructor
    · apply fit.infix
      refine ⟨[], (List.replicate (N-M) a).flatten ++ R, ?_⟩
      rw [List.nil_append,List.append_assoc L,← List.append_assoc _ _ R,
        ← flatten_replicate_add,Nat.add_sub_of_le hN,List.append_assoc]
    · apply fit.infix
      refine ⟨L ++ (List.replicate (N-M) a).flatten, [], ?_⟩
      rw [List.append_nil,List.append_assoc L,← List.append_assoc _ _ R,
        ← flatten_replicate_add,Nat.sub_add_cancel hN,List.append_assoc]
  · rintro ⟨left,right⟩ b hb V occ fr
    rcases splice_locality pa.length_pos (fun fa fb =>
        splice_overlap hn sel pa fresh old sub hb fa fb) hM hN occ fr with l | r
    · exact left b hb V l fr
    · exact right b hb V r fr

/-- Old canonicality and all bounds on current readings are inherited
simultaneously. The two unused ends need not satisfy a cutoff. -/
theorem splice_fit_ends (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (pa : Primitive a) (cy : CycRed a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (left : L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ T.Can k)
    (right : L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ T.Can k)
    (fitL : Fits (roots D n) q (L₁ ++ (List.replicate 3 a).flatten))
    (fitR : Fits (roots D n) q ((List.replicate 3 a).flatten ++ R₂))
    (N : ℕ) (hN : 10 ≤ N) :
    L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ T.Can k ∧
    Fits (roots D n) q (L₁ ++ (List.replicate N a).flatten ++ R₂) := by
  have old : Selection.Fresh T k a := by
    intro j hj
    rw [← setData_rel_of_le T D hj]
    exact fresh _ (by omega)
  exact ⟨T.ih11 k le_rfl _ _ _ _ _ pa cy old left right N hN,
    (splice_fit_iff hn sel pa fresh left (List.infix_append _ _ _)
      le_rfl (by omega : 3 ≤ N)).mpr ⟨fitL,fitR⟩⟩

/-- Splicing two bounded inputs at an unlisted tenth power. -/
theorem splice_fit (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (pa : Primitive a) (cy : CycRed a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (left : L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ T.Can k)
    (right : L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ T.Can k)
    (fitL : Fits (roots D n) q (L₁ ++ (List.replicate 10 a).flatten ++ R₁))
    (fitR : Fits (roots D n) q (L₂ ++ (List.replicate 10 a).flatten ++ R₂))
    (N : ℕ) (hN : 10 ≤ N) :
    L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ T.Can k ∧
    Fits (roots D n) q (L₁ ++ (List.replicate N a).flatten ++ R₂) := by
  have test (L R : Wd m) := splice_fit_iff (L:=L) (R:=R) (by omega : 1 ≤ n) sel pa fresh left
    (List.infix_append _ _ _) (M:=3) (N:=10) le_rfl (by decide) (q:=q)
  exact splice_fit_ends (by omega) sel pa cy fresh left right
    ((test L₁ R₁).mp fitL).1 ((test L₂ R₂).mp fitR).2 N hN

namespace Basic
variable (c : Basic T D)
include c

/-- The small language is closed under full splicing for every Basic
selector. The result is selected and can be used as another small input. -/
theorem splice_inputs (hn : 229 ≤ n) (pa : Primitive a) (cy : CycRed a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (left : Short T D (L₁ ++ (List.replicate 10 a).flatten ++ R₁))
    (right : Short T D (L₂ ++ (List.replicate 10 a).flatten ++ R₂))
    (N : ℕ) (hN : 10 ≤ N) :
    Short T D (L₁ ++ (List.replicate N a).flatten ++ R₂) ∧
    L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ D.Can := by
  have h := splice_fit hn c.selected pa cy fresh left.1 right.1 left.2 right.2 N hN
  exact ⟨h,c.small _ h⟩

/-- Even for large input words only the retained ends need be small. -/
theorem splice_ends (hn : 229 ≤ n) (pa : Primitive a) (cy : CycRed a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (left : L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ D.Can)
    (right : L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can)
    (fitL : Fits (roots D n) (n-44) (L₁ ++ (List.replicate 3 a).flatten))
    (fitR : Fits (roots D n) (n-44) ((List.replicate 3 a).flatten ++ R₂))
    (N : ℕ) (hN : 10 ≤ N) :
    L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ D.Can :=
  c.small _ (splice_fit_ends (by omega) c.selected pa cy fresh (c.ih2 left)
    (c.ih2 right) fitL fitR N hN)

end Basic
end Burnside253.Paths.Hub
end

-- Burnside253/ChooseGate
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Splicing and extension reduce to the minimal unlisted tenth powers.
A return in any one word suffices for all extensions of a fixed period. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c LocalGeometry Action
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {S : Set (Wd m)} {a b L R P Q X : Wd m}

def MinimalTen (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) : Prop :=
  ∀ b, NewFree T b → ten b <:+: ten a → b = a

/-- Properly nested primitive tenth powers have very different periods.
Two periods of the outer line in any phase contain a copy of the inner one. -/
theorem nested_ten (ha : Primitive a) (hb : Primitive b)
    (sub : ten b <:+: ten a) (ne : b ≠ a) :
    9*b.length < a.length ∧ ten b <:+: (List.replicate 3 a).flatten := by
  have short : 9*b.length < a.length := by
    by_contra! bad
    obtain ⟨r,j,eq⟩ := fw_power hb (List.length_pos_iff.mp ha.length_pos)
      (show FracPower b (ten b) from ⟨10,List.infix_refl _⟩)
      (show ten b <:+: (List.replicate 10 a).flatten from sub)
      (by rw [ten,length_flatten_replicate];omega)
    have one := ha _ _ eq
    rw [one,S41.pow_one] at eq
    have len := congrArg List.length eq
    rw [List.length_rotate] at len
    have eq10 : ten b = ten a := by
      obtain ⟨F,G,e⟩ := sub
      have l := congrArg List.length e
      simp only [ten,List.length_append,length_flatten_replicate] at l
      rw [List.eq_nil_of_length_eq_zero (show F.length=0 by omega),
          List.eq_nil_of_length_eq_zero (show G.length=0 by omega),
          List.nil_append,List.append_nil] at e
      exact e
    exact ne (TowerGlue.flatten_replicate_inj (by decide : 1≤10) eq10)
  obtain ⟨r,j,pre⟩ := S44b.frac_prefix_rot ha.length_pos
    (show FracPower a (ten b) from ⟨10,sub⟩)
  have two : ten b <+: (List.replicate 2 (a.rotate r)).flatten :=
    S44b.prefix_pow_comparable pre (List.prefix_refl _)
      (by rw [ten,length_flatten_replicate,length_flatten_replicate,List.length_rotate];omega)
  exact ⟨short,two.isInfix.trans (rotation_infix a r 2)⟩

theorem NewFree.minimal_sub {a : Wd m} (ha : NewFree T a) :
    ∃ b, NewFree T b ∧ MinimalTen T b ∧ ten b <:+: ten a := by
  by_cases h : MinimalTen T a
  · exact ⟨a,ha,h,List.infix_refl _⟩
  unfold MinimalTen at h
  push Not at h
  obtain ⟨b,hb,sub,ne⟩ := h
  have smaller := (nested_ten ha.1 hb.1 sub ne).1
  obtain ⟨c,hc,mc,occ⟩ := minimal_sub hb
  exact ⟨c,hc,mc,occ.trans sub⟩
termination_by a.length
decreasing_by omega

theorem extended_gate (g : Pair.Gate S b) (sub : b <:+: a) : Pair.Gate S a := by
  obtain ⟨F,G,rfl⟩ := sub
  exact g.extend F G

/-- Two copies of the same gate one period apart already give all extensions. -/
theorem extend_of_sub (g : Pair.Gate S b) (sub : b <:+: (List.replicate 9 a).flatten)
    (h : joinAt a 10 L R ∈ S) : joinAt a 11 L R ∈ S := by
  have gate := extended_gate g sub
  have e : (List.replicate 10 a).flatten = a ++ (List.replicate 9 a).flatten := by
    rw [List.replicate_succ,List.flatten_cons]
  have f : (List.replicate 10 a).flatten = (List.replicate 9 a).flatten ++ a :=
    Sec72.flatten_replicate_succ _ _
  have z : (List.replicate 11 a).flatten = (List.replicate 10 a).flatten ++ a :=
    Sec72.flatten_replicate_succ _ _
  have l : (L++a)++(List.replicate 9 a).flatten++R ∈ S := by
    simpa only [joinAt,e,List.append_assoc] using h
  have r : L++(List.replicate 9 a).flatten++(a++R) ∈ S := by
    simpa only [joinAt,f,List.append_assoc] using h
  simpa only [joinAt,z,e,List.append_assoc] using gate _ _ _ _ l r

theorem extend_of_seed (g : Pair.Gate S (ten a)) (h : joinAt a 10 L R ∈ S)
    (seed : ∃ X ∈ S, (List.replicate 11 a).flatten <:+: X) : joinAt a 11 L R ∈ S := by
  obtain ⟨X,hx,F,G,rfl⟩ := seed
  have loop : Pair.Loop S (ten a) a := by
    refine ⟨F,a++G,G,?_,?_⟩
    · rw [Sec72.flatten_replicate_succ] at hx
      simpa only [ten,List.append_assoc] using hx
    · have eq : ten a ++ a = a ++ ten a := by
        rw [ten,← Sec72.flatten_replicate_succ,List.replicate_succ,List.flatten_cons]
      simp only [List.append_assoc]
      rw [← List.append_assoc (ten a),eq,List.append_assoc]
  have z : (List.replicate 11 a).flatten = a ++ ten a := by
    rw [List.replicate_succ,List.flatten_cons,ten]
  simpa only [joinAt,z,S41.pow_one,List.append_assoc] using
    (g.iterate loop (L:=L) (U:=R) (P:=L) (Q:=R) h h 1)


end Burnside253.Paths.Hub
end

-- Burnside253/HubLarge
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A witness in every sufficiently high power class, up to reading
the word backwards with inversions. Each witness respects the unique
short representative whenever it exists. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry Action
open FreeGroup (invRev)
open Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {a : Wd m}

abbrev nextClass (T : TowerFull m n 10 0 (k : ℕ∞)) :=
  (setData T (Step.withRoots T)).toTower.cls (k+1)

end Burnside253.Paths.Hub
end

-- Burnside253/PrefixCut
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Prefix cuts (atri:prefix). Only one product triangle is needed, for
the normal forms of the two factors of the given canonical word. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {A P Q : Wd m}

def TailFree (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (P : Wd m) : Prop :=
  ∃ X V, X <+: P ∧ D.can P = X++V ∧ FreeMod n (setData T D).Rel 10 (k+1) V

namespace Basic
variable (c : Basic T D)
include c

/-- An output suffix of the triangle cannot reach past the original
right factor: its excess would be a trivial subword of a canonical word. -/
private theorem suffix_bound {B : Wd m} (sub : B <:+ P++Q) (out : B <:+ D.can Q) :
    B.length ≤ Q.length := by
  by_contra! lt
  have inner := List.suffix_of_suffix_length_le (List.suffix_append P Q) sub lt.le
  obtain ⟨L,hl⟩ := inner.trans out
  have ne : L ≠ [] := by
    intro nil
    rw [nil,List.nil_append] at hl
    rw [← hl] at out
    exact lt.not_ge out.length_le
  have can := Ind12.can_mem_r T D c.can_ext c.ih1 Q
  apply c.ih9 _ L can (show L <+: D.can Q from ⟨Q,hl⟩).isInfix ne
  let Z := (setData T D).toTower
  have e : Z.cls (k+1) (D.can Q) = Z.cls (k+1) Q :=
    QuotientGroup.eq.mpr ((c.ih8 _ _).mpr (c.ih6 _ can))
  rw [← hl,Z.cls_append] at e
  exact (Z.cls_eq_one_iff _ _).mp (mul_right_cancel (e.trans (one_mul _).symm))

/-- Use the longer of the two common prefixes witnessing freedom
of the two remainders. Both remainders can only shrink. -/
private theorem join_tails (h : TailFree T D P) {X U : Wd m}
    (cut : P = X++U) (sub : X <+: D.can P) (f : FreeMod n (setData T D).Rel 10 (k+1) U) :
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ D.can P = X++V := by
  obtain ⟨Y,V,⟨W,sw⟩,out,fv⟩ := h
  obtain ⟨Z,sz⟩ := sub
  have lu := congrArg List.length (cut.symm.trans sw.symm)
  have lv := congrArg List.length (sz.trans out)
  simp only [List.length_append] at lu lv
  rcases le_total X.length Y.length with le|le
  · have suf : W <:+ U :=
      List.suffix_of_suffix_length_le (show W <:+ P from ⟨Y,sw⟩) ⟨X,cut.symm⟩ (by omega)
    exact ⟨Y,W,V,Ind12.tri_of_common_prefix T D c.can_ext c.ih1 c.ih6 c.ih8
      (f.infix suf.isInfix) fv sw.symm out,sw.symm,out⟩
  · have suf : Z <:+ V :=
      List.suffix_of_suffix_length_le (show Z <:+ D.can P from ⟨X,sz⟩) ⟨Y,out.symm⟩ (by omega)
    exact ⟨X,U,Z,Ind12.tri_of_common_prefix T D c.can_ext c.ih1 c.ih6 c.ih8
      f (fv.infix suf.isInfix) cut sz.symm,cut,sz.symm⟩

theorem prefix_cut_at (ha : P++Q ∈ D.Can) (h : TailFree T D P)
    {d : Dec10 m} (t : d.Holds n 10 0 (setData T D).Rel D.can (k+1) (D.can P) (D.can Q)) :
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ D.can P = X++V := by
  let Z := (setData T D).toTower
  have eq (W : Wd m) : Z.cls (k+1) (D.can W) = Z.cls (k+1) W :=
    QuotientGroup.eq.mpr ((c.ih8 _ _).mpr
      (c.ih6 _ (Ind12.can_mem_r T D c.can_ext c.ih1 W)))
  have can : D.can (D.can P ++ D.can Q) = P++Q := by
    refine ((c.ih8 _ _).mp (QuotientGroup.eq.mp ?_)).trans (c.ih6 _ ha)
    change Z.cls (k+1) (D.can P ++ D.can Q) = Z.cls (k+1) (P++Q)
    rw [Z.cls_append,Z.cls_append,eq,eq]
  obtain ⟨tr,a,b,_,e⟩ := t
  rw [can] at e
  have hb := c.suffix_bound (show d.B' <:+ P++Q from ⟨_,e.symm⟩) ⟨_,b.symm⟩
  have hl := congrArg List.length e
  simp only [List.length_append] at hl
  have left : P <+: d.A' ++ d.D₃ :=
    List.prefix_of_prefix_length_le (List.prefix_append P Q) ⟨_,e.symm⟩ (by
      rw [List.length_append]; omega)
  have common : d.A' <+: D.can P := ⟨_,by rw [a,List.append_assoc]⟩
  rcases le_total P.length d.A'.length with le|le
  · have p := List.prefix_of_prefix_length_le left (List.prefix_append _ _) le
    exact c.join_tails h (List.append_nil P).symm (p.trans common) (Ind12.freeMod_nil_of tr.1)
  · obtain ⟨U,hu⟩ := List.prefix_of_prefix_length_le (List.prefix_append _ _) left le
    obtain ⟨R,hr⟩ := left
    have inside : U <+: d.D₃ := by
      refine ⟨R,List.append_cancel_left (as:=d.A') ?_⟩
      rw [← List.append_assoc,hu,hr]
    exact c.join_tails h hu.symm common (tr.2.2.1.infix inside.isInfix)


variable (tri : ∀ A B, A ∈ D.Can → B ∈ D.Can →
  ∃ d : Dec10 m, d.Holds n 10 0 (setData T D).Rel D.can (k+1) A B)
include tri

theorem prefix_cut (ha : A ∈ D.Can) (sub : P <+: A) (h : TailFree T D P) :
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ D.can P = X++V := by
  obtain ⟨Q,rfl⟩ := sub
  obtain ⟨_,t⟩ := tri _ _ (Ind12.can_mem_r T D c.can_ext c.ih1 P)
    (Ind12.can_mem_r T D c.can_ext c.ih1 Q)
  exact c.prefix_cut_at ha h t

/-- The old IH12 already handles every prefix whose previous normal
form stays canonical. -/
theorem prefix_cut_if (ha : A ∈ D.Can) (sub : P <+: A)
    (h : T.can k P ∉ D.Can → TailFree T D P) :
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ D.can P = X++V := by
  by_cases old : T.can k P ∈ D.Can
  · exact c.prefix_old ha sub old
  · exact c.prefix_cut tri ha sub (h old)

end Basic
end Burnside253.Paths.Hub
end

-- Burnside253/GlueHidden
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Two disjoint separators in the common text between the second
and fifth copies. The tenth power in the old canonical language supplies
a selected root by rk:mark, even when the list of long marks is empty. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {a b Z : Wd m}

/-- The old IH11 is used inside Selection.mark. Neither an extra
minimality hypothesis nor an independently given long power is needed. -/
theorem NewFree.hidden_root (ha : NewFree T a) (hn : 1 ≤ n)
    (old : Z ∈ T.Can k) (sub : ten a <:+: Z) :
    ∃ b, Selection.Root T k b ∧ CycContains a (ten b) ∧ 10*b.length ≤ a.length := by
  have prev : Selection.Fresh T k a := by
    intro j hj
    rw [← setData_rel_of_le T (Burnside253.Step.withRoots T) hj]
    exact ha.2.2 j (by omega)
  have next := ha.2.2 (k+1) le_rfl
  rw [setData_rel_succ] at next
  obtain ⟨b,hb,cyc⟩ := Selection.mark hn le_rfl ha.1 prev next old sub
  exact ⟨b,hb,cyc,by rw [← length_flatten_replicate 10 b]; exact cyc.length_le⟩

/-- Cut at the start of the cyclic occurrence. Two complete copies
of the resulting rotation fit strictly inside three original copies. -/
theorem double_cyclic (pos : 0 < a.length) (hit : CycContains a b) :
    ∃ A B C, (List.replicate 3 a).flatten = A++b++B++b++C ∧
      A.length < a.length ∧ (b++B).length = a.length ∧ 0 < C.length := by
  obtain ⟨z,L,R,e⟩ := hit
  let t := (z+L.length)%a.length
  let D := a.take t
  let E := a.drop t
  have cut : D++E = a := List.take_append_drop ..
  have short : t < a.length := Nat.mod_lt _ pos
  have part : E++D = b++(R++L) := by
    change a.drop ((z+L.length)%a.length) ++ a.take ((z+L.length)%a.length) = _
    rw [← List.rotate_eq_drop_append_take_mod,← List.rotate_rotate,← e,
      List.append_assoc L b R,List.rotate_append_length_eq,List.append_assoc]
  have ld : D.length < a.length := by unfold D;rw [List.length_take];omega
  have total := congrArg List.length cut
  rw [List.length_append] at total
  refine ⟨D,R++L,R++L++E,?_,ld,?_,?_⟩
  · calc
      _ = (D++E)++(D++E)++(D++E) := by
        rw [cut];simp only [List.replicate_succ,List.flatten_cons,List.replicate_zero,
          List.flatten_nil,List.append_nil,List.append_assoc]
      _ = D++(E++D)++(E++D)++E := by simp only [List.append_assoc]
      _ = _ := by rw [part];simp only [List.append_assoc]
  · rw [← part,List.length_append];omega
  · rw [List.length_append];omega

theorem NewFree.hidden_five (ha : NewFree T a) (hn : 1 ≤ n)
    (old : Z ∈ T.Can k) (sub : ten a <:+: Z) :
    ∃ b P Q U, Selection.Root T k b ∧
      (List.replicate 5 a).flatten = P++ten b++Q++ten b++U ∧
      2*a.length ≤ P.length ∧ P.length < 3*a.length ∧
      (P++ten b++Q++ten b).length < 5*a.length ∧ (ten b++Q).length = a.length ∧
      CycContains a (ten b) ∧ 10*b.length ≤ a.length := by
  obtain ⟨b,hb,hit,short⟩ := ha.hidden_root hn old sub
  obtain ⟨A,B,C,e,pre,len,last⟩ := double_cyclic ha.1.length_pos hit
  refine ⟨b,(List.replicate 2 a).flatten++A,B,C,hb,?_,?_,?_,?_,len,hit,short⟩
  · rw [show 5 = 2+3 by decide,flatten_replicate_add,e]
    simp only [List.append_assoc]
  · rw [List.length_append,length_flatten_replicate];omega
  · rw [List.length_append,length_flatten_replicate];omega
  · have le := congrArg List.length e
    simp only [List.length_append,length_flatten_replicate] at le ⊢
    omega

theorem NewFree.hidden_pair (ha : NewFree T a) (hn : 1 ≤ n)
    (old : Z ∈ T.Can k) (sub : ten a <:+: Z) (L R : Wd m) :
    ∃ b P Q U, Selection.Root T k b ∧ joinAt a 10 L R = P++ten b++Q++ten b++U ∧
      L.length+2*a.length ≤ P.length ∧ (P++ten b++Q++ten b).length < L.length+5*a.length ∧
      (ten b++Q).length = a.length := by
  obtain ⟨b,P,Q,U,hb,e,lo,_,hi,len,_⟩ := ha.hidden_five hn old sub
  refine ⟨b,L++P,Q,U++(List.replicate 5 a).flatten++R,hb,?_,?_,?_,len⟩
  · rw [joinAt,show 10=5+5 by decide,flatten_replicate_add]
    conv => lhs; arg 1; arg 2; arg 1; rw [e]
    simp only [List.append_assoc]
  · rw [List.length_append];omega
  · simp only [List.length_append] at hi ⊢
    omega

end Burnside253.Paths.Hub
end
