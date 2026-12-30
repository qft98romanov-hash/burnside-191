module
public import Stage08
public import Stage12
public import Stage13
public import Stage14

@[expose] public section

-- Burnside253/HubSweep
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Sweeping a shared word of offset 83 may cost 42 on the untouched
side. Every turn on this sweep remains visible in any sheet containing
its source, including at the full intermediate offset 125. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State)
open Sweep (Width Flip)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Chain} {w : State → Wd m} {s : State → ℕ → ℕ} {hn : 229 ≤ n}

def LongPath (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) :=
  Relation.ReflTransGen (fun X Y => Strip T D 125 X ∧ Strip T D 125 Y ∧
    ChartWords.LongTurn T D X Y)

namespace Sheet
variable {x : State}

theorem closure125 (h : Sheet T D A w s hn) {Y : Wd m} (hx : Strip T D 125 (w x))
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

theorem source125 (h : Sheet T D A w s hn) {y : State}
    (hx : Width A n 125 x) (f : Flip A 190 x y) : ChartWords.LongTurn T D (w x) (w y) := by
  obtain ⟨i,hi,big,rfl⟩ := f
  obtain ⟨L,U,R,a,S,eq,_,per,u,root,occ,pow,out⟩ := h.turn_at (hx.mono (by omega)) hi
  rw [u,per] at big
  exact ⟨L,U,R,a,S,eq,root,occ,pow,by omega,out⟩

/-- Lift the entire path without specifying any alignment of indices
between the sheet running the sweep and the sheet following it. -/
theorem follow (h : Sheet T D A w s hn) {Y : Wd m}
    (path : LongPath T D (w x) Y) : ∃ y, w y = Y := by
  induction path with
  | refl => exact ⟨x,rfl⟩
  | tail _ e ih =>
    obtain ⟨y,hy⟩ := ih
    rw [← hy] at e
    exact h.closure125 e.1 e.2.2

theorem sweep83 (h : Sheet T D A w s hn) (hx : Strip T D 83 (w x)) :
    ∃ y, Core T D (w y) ∧ LongPath T D (w x) (w y) := by
  obtain ⟨y,hy,path⟩ := Sweep.core_keep_width h.good (by omega) (by decide) (h.reads.width hx)
  refine ⟨y,h.fit y 41 le_rfl hy,?_⟩
  clear hy
  induction path with
  | refl => exact .refl
  | tail _ e ih =>
    exact .tail ih ⟨h.fit _ 125 (by decide) e.1,h.fit _ 125 (by decide) e.2.1,
      h.source125 e.1 e.2.2⟩

end Sheet

theorem LongPath.connected {X Y : Wd m} (hn : 229 ≤ n) (p : LongPath T D X Y) :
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
end

-- Burnside253/InvertTurn
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Reflection of turns, keeping the direction of each move.
The reflected complement is moved to the end of the power, changing
the phase of the reflected root by its length. -/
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

theorem ChartWords.LongTurn.inv {X Y : Wd m} (h : ChartWords.LongTurn T D X Y)
    (sel : D.Rel = Selection.nextRel T k) (hn : 229 ≤ n) :
    ChartWords.LongTurn T D (invRev X) (invRev Y) := by
  obtain ⟨L,U,R,a,S,eq,root,occ,pow,big,out⟩ := h
  obtain ⟨b,e,rb,rev,p,size,o⟩ := invert_data sel (by omega) eq root occ pow out
  exact ⟨_,_,_,b,_,e,rb,rev,p,by rw [size,FreeGroup.invRev_length];exact big,o⟩

theorem FullTurn.inv (h : FullTurn T D c X Y)
    (sel : D.Rel = Selection.nextRel T k) (hn : 1 ≤ n) :
    FullTurn T D c (invRev X) (invRev Y) := by
  obtain ⟨L,U,R,a,S,eq,root,occ,pow,big,out⟩ := h
  obtain ⟨b,e,rb,rev,p,size,o⟩ := invert_data sel hn eq root occ pow out
  exact ⟨_,_,_,b,_,e,rb,rev,p,by rw [size,FreeGroup.invRev_length];exact big,o⟩

theorem Move.inv (h : Move T D q X Y) (sel : D.Rel = Selection.nextRel T k)
    (hn : 110 ≤ n) : Move T D q (invRev X) (invRev Y) :=
  ⟨strip_inv T D hn sel h.1,strip_inv T D hn sel h.2.1,h.2.2.inv sel (by omega)⟩

theorem mirror_move {X Y : Wd m} (sel : D.Rel = Selection.nextRel T k) (hn : 229 ≤ n)
    (h : Move T D 83 X Y) : Move T D 83 (invRev X) (invRev Y) :=
  h.inv sel (by omega)

theorem Connected.inv (h : Connected T D q X Y) (sel : D.Rel = Selection.nextRel T k)
    (hn : 110 ≤ n) : Connected T D q (invRev X) (invRev Y) := by
  induction h with
  | rel a b h => exact .rel _ _ (h.inv sel hn)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

end Burnside253.Paths
end

-- Burnside253/HubPoint
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Guarded travel classes are canonical before the choice of a word. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {X Y Z U V : Wd m}

theorem empty (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 229 ≤ n) :
    Core T D [] := by
  constructor
  · have h := T.toTower.can_mem k le_rfl []
    rwa [T.toTower.can_nil (by omega) le_rfl] at h
  · intro a ha u hu _
    have := hu.length_le
    simp at this
    simp [this]

structure Reduction (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) where
  lower : 229 ≤ n
  selected : D.Rel = Selection.nextRel T k
  proj : Wd m → Wd m
  core : ∀ X, Core T D (proj X)
  path : ∀ X, Strip T D 83 X → LongPath T D X (proj X)

theorem exists_core (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 X) : ∃ Y, Core T D Y ∧ LongPath T D X Y := by
  obtain ⟨g⟩ := Track.build_all hn sel hx (fun _ _ _ => false)
  have hz : Strip T D 83 (g.w zero) := by rw [← g.base];exact hx
  obtain ⟨y,cy,p⟩ := g.sheet.sweep83 hz
  exact ⟨_,cy,Eq.mp (congrArg (fun z => LongPath T D z (g.w y)) g.base.symm) p⟩

noncomputable def reduce (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    Reduction T D := by
  classical
  have h (X : Wd m) : ∃ Y, Core T D Y ∧ (Strip T D 83 X → LongPath T D X Y) := by
    by_cases hx : Strip T D 83 X
    · obtain ⟨Y,hy,p⟩ := exists_core hn sel hx
      exact ⟨Y,hy,fun _ => p⟩
    · exact ⟨[],empty T D hn,fun a => (hx a).elim⟩
  exact ⟨hn,sel,fun X => (h X).choose,fun X => (h X).choose_spec.1,
    fun X => (h X).choose_spec.2⟩

theorem travel_path (path : Travel T D X Y) : Connected T D 83 X Y := by
  induction path with
  | rel _ _ e => exact .rel _ _ e.1
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem mirror_long (sel : D.Rel = Selection.nextRel T k) (hn : 229 ≤ n)
    (path : LongPath T D X Y) : LongPath T D (invRev X) (invRev Y) := by
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih ⟨strip_inv T D (by omega) sel e.1,
      strip_inv T D (by omega) sel e.2.1,e.2.2.inv sel hn⟩

abbrev Point (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) :=
  {q : Set (Wd m) // ∃ X, Core T D X ∧ q = {Y | Travel T D X Y}}

theorem meeting (hx : Strip T D 83 X) (hu : Core T D U) (hv : Core T D V)
    (p : LongPath T D X U) (q : LongPath T D X V)
    (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k) : Travel T D U V := by
  obtain ⟨g⟩ := Track.build_all hn sel hx (fun _ _ _ => false)
  rw [g.base] at p q
  obtain ⟨u,rfl⟩ := g.sheet.follow p
  obtain ⟨v,rfl⟩ := g.sheet.follow q
  exact g.sheet.chart.connect sel (g.sheet.reads.core hu) (g.sheet.reads.core hv)

namespace Reduction
variable (r : Reduction T D)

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
  meeting (widen (p:=41) hx (by decide)) (r.core X) hx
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
  exact r.code_iff.mpr (meeting hx (r.core _) (r.core _) (r.path _ hx)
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
  exact .trans _ _ _ (meeting a (r.core _) b (r.path _ a)
    (mirror_long r.selected hn (r.path _ hx)) hn r.selected) (.symm _ _ (r.retract b))

theorem inverse (hx : Strip T D 83 X) (hy : Strip T D 83 Y) (eq : r.code X = r.code Y) :
    r.code (invRev X) = r.code (invRev Y) :=
  (r.inv_proj hx).trans ((r.same ((travel_path (r.code_iff.mp eq)).inv r.selected
    (le_trans (by decide) r.lower))).trans (r.inv_proj hy).symm)

end Reduction
end Burnside253.Paths.Hub
end

-- Burnside253/LyndonGap
section
-- SPDX-License-Identifier: GPL-3.0-only




namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open GapShield
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {s : Finset ℕ} {F : Roots (Fin m × Bool)}
    {A B O : Config m} {M K : Span}

namespace Marked

theorem bar (h : Marked F A.w r M j) (big : 11 ≤ j) : Bar F A.w r M := by
  have size := h.width
  obtain ⟨x,cx,px,rx,_⟩ := h
  exact Bar.of_long ((Nat.mul_le_mul_right _ big).trans size) cx px rx

section
variable {X Y : Wd m} {I J J' : Span} {a b : ℕ}

theorem pull (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (bar : Bar (nextRoots T hn) Y r M)
    (lt : M.start < J'.start) (big : 45*r ≤ M.width) :
    ∃ K, Bar (nextRoots T hn) X r K ∧ K.start = M.start ∧ K.start < J.start ∧
      M.width < K.width + 21*r ∧ SamePrefix Y X (M.start+r) := by
  have early := bar.order (ed.bars sel hn).2 lt
  obtain ⟨L,U,R,c,S,P,G,Q,ready,corr,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,d,e,py,change,run,hc,_,hd⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  have large := ready.large
  change M.stop < J'.start + J'.width at early
  rw [st',wd'] at early
  obtain ⟨f,old,lo,_,stay,same,cost,take⟩ := change.pull_strict (r:=24) (by decide)
    read cx (by omega) early (by unfold Span.stop;omega) run hc
    (.inr (fun r low high => (Closed.of_maxOcc (nextRoots_ctx T D hn sel) ready.maximal cx r low high).1))
  refine ⟨⟨M.start,f-M.start⟩,Bar.of_long ?_ cx rfl ?_,rfl,lo.trans_eq st.symm,?_,?_⟩
  · dsimp only;omega
  · have stop : (⟨M.start,f-M.start⟩ : Span).stop = f := by unfold Span.stop;dsimp;omega
    rw [stop]; exact old
  · unfold Span.stop at take same
    dsimp only;omega
  · exact fun t ht => (change.same _ (by omega)).symm

theorem unchanged (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (bar : Bar (nextRoots T hn) Y r M)
    (lt : M.start < J'.start) (old : Bar (nextRoots T hn) X r M)
    {v : ℕ} (h : Marked (nextRoots T hn) Y r M v) (ge : 30 ≤ v := by decide) : Marked (nextRoots T hn) X r M v := by
  have early := bar.order (ed.bars sel hn).2 lt
  have size := (Nat.mul_le_mul_right r ge).trans h.width
  apply h.copy_front old rfl _ (by omega) le_rfl
  obtain ⟨L,U,R,c,S,P,G,Q,ready,corr,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,d,e,py,change,run,hc,_,hd⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  change M.stop < J'.start + J'.width at early
  rw [st',wd'] at early
  rw [st'] at lt
  have pos := x.pos
  have cut := change.newCut
  have ov := (read.ordered_overlap run cx change.newCurrent lt early).1
  have ord := read.order
  intro i hi
  apply Eq.symm
  apply change.same
  by_cases small : M.stop ≤ l
  · unfold Span.stop at small;omega
  have bound := change.newSide.bound cx
    (read.restrict (a := max M.start l) (b := min M.stop d) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  unfold Span.stop at *
  omega

theorem pay (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (bar : Bar (nextRoots T hn) Y r M)
    (lt : M.start < J'.start) (old : Bar (nextRoots T hn) X r K)
    (early : K.start < J.start) (same : K.start=M.start)
    (gain : M.width < K.width+21*r) (full : SamePrefix Y X (M.start+r))
    (h : Marked (nextRoots T hn) Y r M (j+20)) (big : 45 ≤ j) :
    Marked (nextRoots T hn) X r K j := by
  have low := h.width
  rw [Nat.add_mul] at low
  have := Nat.mul_le_mul_right r big
  exact h.pay_front old (ed.bars sel hn).2 lt same.symm full
    (ed.gain_left sel old bar early same (by omega)).le

theorem fixed (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) X a I)
    (old : Bar (nextRoots T hn) X r K) (nw : Bar (nextRoots T hn) Y r M)
    (left : K.start < I.start) (right : I.start < J.start)
    (room : 21*a+I.contact J ≤ I.width ∨ Marked (nextRoots T hn) X a I 30) (same : K.start = M.start)
    (full : SamePrefix Y X (M.start+r))
    (h : Marked (nextRoots T hn) Y r M j) : Marked (nextRoots T hn) X r K j := by
  have bar := (Corner.prefix_far ed sel old guard left right room).1
  have eq := (bar.inject nw same).1
  exact h.copy_front old same.symm full (by have := nw.1;omega) (by rw [eq])

end

private theorem adj (hi : On N i) (fresh : i ∉ s) :
    adjacent N (insert i s) j = adjacent N s j + (if i = j ∨ i = j+1 then 1 else 0) := by
  by_cases a : i = j
  · subst i
    simp [adjacent,sideCount,fresh,hi]
    omega
  by_cases b : i = j+1
  · subst i
    simp [adjacent,sideCount,fresh,hi]
  · simp [adjacent,sideCount,a,Ne.symm a,b,Ne.symm b]

def Absent (F : Roots (Fin m × Bool)) (N : ℕ) (s : Finset ℕ) (A : Config m) : Prop :=
  ∀ {j r M}, Gap N A j M → ¬Marked F A.w r M (50+20*adjacent N s j)

theorem next (h : Absent (nextRoots T hn) N s A)
    (va : Valid227 T hn N p s A) (vb : Valid227 T hn N p (insert i s) B)
    (e : Step T D hn N p i A B) (sel : D.Rel = Selection.nextRel T k)
    (hi : On N i) (fresh : i ∉ s) : Absent (nextRoots T hn) N (insert i s) B := by
  intro j r M gap rich45
  have bar := rich45.bar (by omega)
  have big : 45*r ≤ M.width := (Nat.mul_le_mul_right _ (by omega : 45 ≤ 50+20*adjacent N (insert i s) j)).trans rich45.width
  rcases lt_or_ge j i with ji|ij
  · have lt := gap.right i hi ji
    obtain ⟨K,old,same,early,gain,full⟩ := pull sel e.side bar lt big
    have before := old_gap_left va.toOrdered e hi gap ji same early
    apply h (r:=r) before
    rw [adj hi fresh] at rich45
    by_cases near : i = j+1
    · rw [ite_eq_left (Or.inr near),Nat.mul_add,Nat.mul_one,←Nat.add_assoc] at rich45
      exact pay sel e.side bar lt old early same gain full rich45 (by omega)
    rw [ite_eq_right (by omega : ¬(i=j ∨ i=j+1)),Nat.add_zero] at rich45
    have hj : On N (i-1) := ⟨by omega,by have := hi.2;omega⟩
    exact fixed sel e.side (va.bar _ hj) old bar
      (before.right _ hj (by omega)) (va.lt _ _ hj hi (by omega))
      (va.reserve.right_guard va.toOrdered hj hi fresh (by have := hj.1;omega)) same full rich45
  · have right := (reflect_lt (vb.bar _ hi) bar).mpr (gap.left _ hi ij)
    obtain ⟨L,back,same,early,gain,full⟩ :=
      pull sel (e.side.mirror sel) (bar.mirror sel) right big
    let K := L.reflect A.w.length
    have old : Bar (nextRoots T hn) A.w r K := by
      have rev := back.mirror sel
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
      exact rev
    have rev : K.reflect A.w.length = L := by
      have bound := back.bound
      rw [FreeGroup.invRev_length] at bound
      exact Span.refl_twice bound
    have before := old_gap_right va.toOrdered vb.toOrdered e hi gap ij old bar (by rw [rev];exact same)
      (by rw [rev];exact early)
    apply h (r:=r) before
    apply unmirror old (by omega)
    rw [rev]
    have z := rich45.mirror (by omega) (bar.mirror sel)
    rw [adj hi fresh] at z
    by_cases near : i = j
    · rw [ite_eq_left (Or.inl near),Nat.mul_add,Nat.mul_one,←Nat.add_assoc] at z
      exact pay sel (e.side.mirror sel) (bar.mirror sel) right back early same gain full z (by omega)
    rw [ite_eq_right (by omega : ¬(i=j ∨ i=j+1)),Nat.add_zero] at z
    have hj : On N (i+1) := ⟨Nat.succ_pos _,by have := gap.le;omega⟩
    have first := (reflect_lt (va.bar _ hj) old).mpr (before.left _ hj (by omega))
    rw [rev] at first
    have second := (reflect_lt (va.bar _ hi) (va.bar _ hj)).mpr
      (va.lt _ _ hi hj (Nat.lt_succ_self _))
    exact fixed (K:=L) (M:=M.reflect B.w.length) sel (e.side.mirror sel)
      ((va.bar _ hj).mirror sel)
      back (bar.mirror sel) first second (by
        rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ hj).bound]
        exact (va.reserve.left_guard va.toOrdered hj hi fresh rfl).imp id
          (fun c => c.mirror (by decide) ((va.bar _ hj).mirror sel))) same full z

theorem reach (h : Reach227 T D hn N p O s A) (sel : D.Rel = Selection.nextRel T k)
    (initial : Absent (nextRoots T hn) N ∅ O) :
    Absent (nextRoots T hn) N s A := by
  induction h with
  | base _ => exact initial
  | turn past hi fresh va step ih => exact next ih past.valid va step sel hi fresh

end Marked
end Burnside253.Paths.Track
end

-- Burnside253/GapFirst
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Marks which were omitted from the initial registration have a
neighbouring long bar at a distance of at most minus two periods.
It forbids strict growth on that side and persists across a change
on the other side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar span)
open FreeGroup (invRev)
open GapShield
variable {m n k N i j r a b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
    {O : Config m} {A B : Wd m} {I I' J J' M : Span}

namespace Cut49
def BlocksLeft (F : Roots (Fin m × Bool)) (A : Wd m) (r : ℕ) (I : Span) : Prop :=
  ∃ a J, Bar F A a J ∧ J.start < I.start ∧ Marked F A a J 30 ∧ 2*r ≤ J.contact I

def BlocksRight (F : Roots (Fin m × Bool)) (A : Wd m) (r : ℕ) (I : Span) : Prop :=
  ∃ a J, Bar F A a J ∧ I.start < J.start ∧ Marked F A a J 30 ∧ 2*r ≤ I.contact J

private theorem label_mark {v : Square.Label m} (hv : v ∈ Marks.all F.family A) :
    Marked F A v.line.p (span v) 30 := by
  have z : Marked F A v.line.p (span v) 45 := by
    obtain ⟨x,c,eq,rd,h⟩ := ordered_rich hv
    exact ⟨x,c,eq,rd,by rw [← eq]; exact h⟩
  exact z.weaken (d:=15)

theorem omitted (ix : Index F N p O) (gap : Gap N O j I)
    (h : Marked F O.w r I 45) :
    I.width < 51*r ∧ (BlocksLeft F O.w r I ∨ BlocksRight F O.w r I) := by
  have bar := h.bar (by decide)
  have rich45 : Square.Rich F O.w r I := by
    obtain ⟨x,c,rfl,rd,h⟩ := h
    exact ⟨x,c,rfl,rd,h⟩
  obtain ⟨u,hu,rfl,e⟩ := rich45.hit
  change I = span u at e
  subst I
  have miss : ¬ Anchors.Required F O.w u := by
    intro yes
    obtain ⟨i,hi,eq,_⟩ := ix.covers u hu yes
    rcases le_or_gt i j with l|l
    · exact (gap.left _ hi l).ne (congrArg Span.start eq)
    · exact (gap.right _ hi l).ne (congrArg Span.start eq.symm)
  refine ⟨lt_of_not_ge (fun long => miss (.inl (Marked.of_long bar long))),?_⟩
  by_cases hl : Anchors.HighLeft F O.w u
  · obtain ⟨v,hv,lt,heavy⟩ := hl
    exact .inl ⟨_,_,Square.marked_bar hv,lt,label_mark hv,heavy⟩
  have hr : Anchors.HighRight F O.w u := by
    by_contra bad
    exact miss (.inr ⟨hl,bad⟩)
  obtain ⟨v,hv,lt,heavy⟩ := hr
  exact .inr ⟨_,_,Square.marked_bar hv,lt,label_mark hv,heavy⟩

theorem BlocksLeft.mirror (h : BlocksLeft (nextRoots T hn) A r I)
    (sel : D.Rel = Selection.nextRel T k) (bar : Bar (nextRoots T hn) A r I) :
    BlocksRight (nextRoots T hn) (invRev A) r (I.reflect A.length) := by
  obtain ⟨a,J,b,lt,mk,deep⟩ := h
  exact ⟨_,_,b.mirror sel,(reflect_lt b bar).mpr lt,mk.mirror (by decide) (b.mirror sel),
    by rwa [Span.reflect_contact b.bound bar.bound]⟩

theorem BlocksRight.mirror (h : BlocksRight (nextRoots T hn) A r I)
    (sel : D.Rel = Selection.nextRel T k) (bar : Bar (nextRoots T hn) A r I) :
    BlocksLeft (nextRoots T hn) (invRev A) r (I.reflect A.length) := by
  obtain ⟨a,J,b,lt,mk,deep⟩ := h
  exact ⟨_,_,b.mirror sel,(reflect_lt bar b).mpr lt,mk.mirror (by decide) (b.mirror sel),
    by rwa [Span.reflect_contact bar.bound b.bound]⟩

theorem BlocksLeft.preserves (h : BlocksLeft (nextRoots T hn) A r I)
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b A B J J')
    (old : Bar (nextRoots T hn) A r I) (lt : I.start < J.start)
    (mk : Marked (nextRoots T hn) A r I 45) (same : I.start = I'.start) :
    BlocksLeft (nextRoots T hn) B r I' := by
  obtain ⟨a,K,bar,before,hit,deep⟩ := h
  obtain ⟨now,front⟩ := Corner.prefix_far ed sel bar old before lt (.inr (mk.weaken (d:=15)))
  refine ⟨_,_,now,before.trans_eq same,?_,?_⟩
  · exact hit.copy_front now rfl (Marked.take_prefix front.full front.same)
      (by have := hit.width; omega) le_rfl
  · unfold Span.contact at *
    rwa [← same]

theorem BlocksRight.prevents (h : BlocksRight (nextRoots T hn) A r I)
    (mix : PairMix T) (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b A B J J')
    (old : Bar (nextRoots T hn) A r I) (now : Bar (nextRoots T hn) B r I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start)
    (same : I.start = I'.start) (full : SamePrefix B A (I'.start+r)) :
    I'.width ≤ I.width := by
  obtain ⟨a,K,bar,before,hit,deep⟩ := h
  by_contra! gain
  exact deep.not_gt (cross_before mix ed sel old now lt lt' same
    (fun i hi => (full i (by rwa [← same])).symm) gain bar before hit)

end Cut49
end Burnside253.Paths.Track
end

-- Burnside253/Back49
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k p q r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B : Wd m} {I I' J J' Z : Span}

/-- A strict loss implies a short overlap on the output side with every
thirty-period right guard. -/
theorem cross_after (mix : PairMix T) (ed : Square.Side T D q A B J J')
    (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start)
    (same : I.start = I'.start) (full : SamePrefix A B (I.start+p))
    (loss : I'.width < I.width)
    (guard : Bar (nextRoots T hn) B r Z) (next : I'.start < Z.start)
    (marked : Marked (nextRoots T hn) B r Z 30) : I'.contact Z < 2*p := by
  rcases lt_or_ge Z.start J'.start with before|after
  · have copy := (GapShield.protected_marked sel ed guard now next before marked).1
    have eq := (old.inject copy same).1
    rw [eq] at loss
    omega
  have := (cross_two mix ed sel old now lt lt' same full).2
  have := old.pos
  unfold Span.contact Span.stop at *
  omega

end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
variable {m n k p q i j d N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {A B : Wd m} {I I' J J' : Span}
    {O : Config m} {r : ℕ → ℕ} {x : State}

theorem Cut49.BlocksRight.maximal (mix : PairMix T) (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D q A B J J' ∨ Square.Side T D q B A J' J)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start)
    (front : Front p d A B I I' ∨ Front p d B A I' I)
    (h : Cut49.BlocksRight (nextRoots T hn) A p I) : I'.width ≤ I.width := by
  obtain ⟨r,Z,bar,ltz,mark,over⟩ := h
  have same : I.start = I'.start := front.elim Front.same (fun h => h.same.symm)
  have full : A.take (I.start+10*p) = B.take (I'.start+10*p) :=
    front.elim Front.full (fun h => h.full.symm)
  by_contra! bad
  rcases ed with ed|ed
  · exact over.not_gt (cross_before mix ed sel old now lt lt' same
      (Marked.take_prefix full same) bad bar ltz mark)
  exact over.not_gt (cross_after mix ed sel now old lt' lt same.symm
    (Marked.take_prefix full.symm same.symm) bad bar ltz mark)

theorem Cut49.BlocksLeft.maximal (mix : PairMix T) (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D q A B J J' ∨ Square.Side T D q B A J' J)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : J.start < I.start) (lt' : J'.start < I'.start)
    (back : Back p d A B I I' ∨ Back p d B A I' I)
    (h : Cut49.BlocksLeft (nextRoots T hn) A p I) : I'.width ≤ I.width := by
  have bars : Bar (nextRoots T hn) A q J ∧ Bar (nextRoots T hn) B q J' := by
    rcases ed with e|e
    · exact e.bars sel hn
    exact (e.bars sel hn).symm
  exact Cut49.BlocksRight.maximal (I:=I.reflect A.length) (I':=I'.reflect B.length) (J:=J.reflect A.length) (J':=J'.reflect B.length) (d:=d) (q:=q) mix sel (ed.imp (fun e => e.mirror sel) (fun e => e.mirror sel))
    (old.mirror sel) (now.mirror sel) ((Marked.reflect_lt bars.1 old).mpr lt)
    ((Marked.reflect_lt bars.2 now).mpr lt') back (h.mirror sel old)

namespace Cube
variable (g : Cube T D hn N r O)


theorem blocked_bound (mix : PairMix T) (hi : On N i)
    (left : j < i → Cut49.BlocksLeft (nextRoots T hn) (g.v x).w (r i) ((g.v x).s i))
    (right : i < j → Cut49.BlocksRight (nextRoots T hn) (g.v x).w (r i) ((g.v x).s i))
    (ne : i ≠ j) (b : Bool) : g.w (Function.update x j b) i ≤ g.w x i := by
  by_cases hj : On N j
  swap
  · have eq : g.v (Function.update x j b) = g.v x := g.agree fun t ht =>
      Function.update_of_ne (by rintro rfl; contradiction) ..
    unfold w;rw [eq]
  let y := Function.update x j b
  have step : Step T D hn N r j (g.v x) (g.v y) ∨
      Step T D hn N r j (g.v y) (g.v x) ∨ y = x := by
    have e := g.pair hj x
    unfold y
    cases bit : x j <;> cases b
    · exact .inr (.inr (by rw [←bit, Function.update_eq_self]))
    · rw [←bit,Function.update_eq_self] at e; exact .inl e
    · rw [←bit,Function.update_eq_self] at e; exact .inr (.inl e)
    · exact .inr (.inr (by rw [←bit, Function.update_eq_self]))
  change g.w y _ ≤ _
  rcases step with e|e|eq
  · rcases lt_or_gt_of_ne ne with lt|gt
    · exact (right lt).maximal mix g.rules.selected (.inl e.side) ((g.valid x).bar _ hi)
        ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hi hj lt) ((g.valid y).lt _ _ hi hj lt)
        (.inl (e.left _ hi lt))
    exact (left gt).maximal mix g.rules.selected (.inl e.side) ((g.valid x).bar _ hi)
      ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hj hi gt) ((g.valid y).lt _ _ hj hi gt)
      (.inl (e.right _ hi gt))
  · rcases lt_or_gt_of_ne ne with lt|gt
    · exact (right lt).maximal mix g.rules.selected (.inr e.side) ((g.valid x).bar _ hi)
        ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hi hj lt) ((g.valid y).lt _ _ hi hj lt)
        (.inr (e.left _ hi lt))
    exact (left gt).maximal mix g.rules.selected (.inr e.side) ((g.valid x).bar _ hi)
      ((g.valid y).bar _ hi) ((g.valid x).lt _ _ hj hi gt) ((g.valid y).lt _ _ hj hi gt)
      (.inr (e.right _ hi gt))
  rw [eq]


end Cube
end Burnside253.Paths.Track
end

-- Burnside253/GapNear
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The two last costs in a gap cannot both be paid in full by a
45-period reading with an overlap of at least two periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
    {O A B : Config m} {M K : Span} {x : State}

namespace Cut49
variable (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O) (mix : PairMix T)

include g in
theorem initial (none : ∀ i, i ∉ active N x) : g.v x = O := by
  refine Eq.trans ?_ g.start
  apply g.agree
  intro i hi
  exact Bool.eq_false_iff.mpr (fun h => none i (mem_active.mpr ⟨hi,h⟩))

include g ix mix in
theorem after_left (only : ∀ i ∈ active N x, i = j)
    (gap : Gap N (g.v x) j M) (h : Marked (nextRoots T hn) (g.v x).w r M 65) :
    M.width < 72*r ∧ BlocksRight (nextRoots T hn) (g.v x).w r M := by
  have bar := h.bar (by decide)
  have wide := h.width
  by_cases seen : j ∈ active N x
  swap
  · have eq := initial g (x:=x) (fun i hi => seen ((only i hi) ▸ hi))
    rw [eq] at gap h
    have := (omitted ix gap (h.weaken (d:=20))).1
    omega
  obtain ⟨on,bit⟩ := mem_active.mp seen
  let y := Function.update x j false
  have eq : g.v y = O := by
    apply initial
    intro i hi
    rw [show y = Function.update x j false from rfl,active_minus,Finset.mem_erase] at hi
    exact hi.1 (only _ hi.2)
  have e := g.pair on x
  rw [← bit,Function.update_eq_self] at e
  change Step _ _ _ _ _ _ (g.v y) _ at e
  have va := (g.valid y).toOrdered
  rw [eq] at e va
  have sel := g.rules.selected
  have vb := (g.valid x).toOrdered
  have right := (reflect_lt (vb.bar _ on) bar).mpr (gap.left _ on le_rfl)
  have revBar := bar.mirror sel
  have side := e.side.mirror sel
  obtain ⟨L,back,same,early,gain,full⟩ :=
    Marked.pull sel side revBar right (show 45*r ≤ M.width by omega)
  let I := L.reflect O.w.length
  have old : Bar (nextRoots T hn) O.w r I := by
    have rev := back.mirror sel
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
    exact rev
  have rev : I.reflect O.w.length = L := by
    have bound := back.bound
    rw [FreeGroup.invRev_length] at bound
    exact Span.refl_twice bound
  have before := old_gap_right va vb e on gap le_rfl old bar (by rw [rev];exact same)
    (by rw [rev];exact early)
  have mk := Marked.pay (j:=45) sel side revBar right back early same gain full
    (h.mirror (by decide) revBar) (by decide)
  have init : Marked (nextRoots T hn) O.w r I 45 :=
    Marked.unmirror old (by decide) (by rwa [rev])
  obtain ⟨short,block⟩ := omitted ix before init
  change L.width < 51*r at short
  change M.width < L.width+21*r at gain
  refine ⟨by omega,?_⟩
  rcases block with left|rightBlock
  · have stop := left.mirror sel old
    rw [rev] at stop
    have le := stop.prevents mix sel side back revBar early right same full
    change M.width ≤ L.width at le
    omega
  · have left := rightBlock.mirror sel old
    rw [rev] at left
    have still := left.preserves sel side back early mk same
    have last := still.mirror sel revBar
    rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice bar.bound] at last

include g ix mix in
theorem near (only : ∀ i ∈ active N x, i = j ∨ i = j+1)
    (gap : Gap N (g.v x) j M) (h : Marked (nextRoots T hn) (g.v x).w r M 85) : False := by
  have bar := h.bar (by decide)
  have wide := h.width
  by_cases seen : j+1 ∈ active N x
  swap
  · have base : ∀ i ∈ active N x, i = j := by
      intro i hi
      exact (only i hi).resolve_right (fun e => seen (e ▸ hi))
    have := (after_left g ix mix base gap (h.weaken (d:=20))).1
    omega
  obtain ⟨on,bit⟩ := mem_active.mp seen
  let y := Function.update x (j+1) false
  have rest : ∀ i ∈ active N y, i = j := by
    intro i hi
    rw [show y = Function.update x (j+1) false from rfl,active_minus,Finset.mem_erase] at hi
    exact (only _ hi.2).resolve_right hi.1
  have e := g.pair on x
  rw [← bit,Function.update_eq_self] at e
  have sel := g.rules.selected
  have lt := gap.right _ on (Nat.lt_succ_self j)
  obtain ⟨K,old,same,early,gain,full⟩ := Marked.pull sel e.side bar lt (by omega)
  have before := old_gap_left (g.valid y).toOrdered e on gap (Nat.lt_succ_self j) same early
  have mk := Marked.pay (j:=65) sel e.side bar lt old early same gain full h (by decide)
  obtain ⟨short,block⟩ := after_left g ix mix rest before mk
  have le := block.prevents mix sel e.side old bar early lt same full
  omega

end Cut49
end Burnside253.Paths.Track
end

-- Burnside253/Drop49
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! An omitted clean 45-period label has width below 51 periods. A
witness on either side makes a whole row strictly shorter than 72. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Square (Span Bar)
open Descending (State)
variable {m n k i j N H : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {O Y : Config m} {p q : ℕ → ℕ} {x : State}

namespace Cube
variable (g : Cube T D hn N p O)

theorem change_one (hi : On N i) (ne : i ≠ j) (x : State) (b : Bool) :
    g.w (Function.update x j b) i ≤ g.w x i + 21*p i := by
  by_cases hj : On N j
  swap
  · have eq : g.v (Function.update x j b) = g.v x := g.agree fun t ht =>
      Function.update_of_ne (by rintro rfl; contradiction) ..
    unfold w; rw [eq];omega
  have e := g.pair hj x
  have bound : g.w (Function.update x j false) i ≤ g.w (Function.update x j true) i + 21*p i ∧
      g.w (Function.update x j true) i ≤ g.w (Function.update x j false) i + 21*p i := by
    unfold w
    rcases lt_or_gt_of_ne ne with before|after
    · have f := e.left i hi before
      have a := f.gain
      have l := f.loss
      unfold cost at a l
      split at a <;> split at l <;> omega
    · have f := e.right i hi after
      have a := Front.gain f
      have l := Front.loss f
      simp only [cost,Span.width_reflect] at a l
      split at a <;> split at l <;> omega
  cases bit : x j <;> cases b <;> rw [← bit,Function.update_eq_self] at bound <;>
    try rw [← bit,Function.update_eq_self]
  all_goals omega

theorem blocked_row (mix : PairMix T) (hi : On N i)
    (small : g.w x i < 51*p i)
    (block : Cut49.BlocksLeft (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) ∨
             Cut49.BlocksRight (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i))
    (y : State) (same : y i = x i) : g.w y i < 72*p i := by
  have pos := hi.1
  rcases block with left|right
  · let z := Function.update x (i-1) (y (i-1))
    have bound : g.w z i ≤ g.w x i :=
      g.blocked_bound mix hi (fun _ => left) (fun bad => by omega) (by omega) _
    have rest := g.change_one hi (by omega : i ≠ i+1) z (y (i+1))
    have eq : g.w (Function.update z (i+1) (y (i+1))) i = g.w y i := by
      rw [g.reduce hi _,g.reduce hi y]
      simp only [z,Function.update_self,Function.update_of_ne (show i-1 ≠ i+1 by omega),
        Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i ≠ i-1 by omega),same]
    omega
  · let z := Function.update x (i+1) (y (i+1))
    have bound : g.w z i ≤ g.w x i :=
      g.blocked_bound mix hi (fun bad => by omega) (fun _ => right) (by omega) _
    have rest := g.change_one hi (by omega : i ≠ i-1) z (y (i-1))
    have eq : g.w (Function.update z (i-1) (y (i-1))) i = g.w y i := by
      rw [g.reduce hi _,g.reduce hi y]
      simp only [z,Function.update_self,Function.update_of_ne (show i+1 ≠ i-1 by omega),
        Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i ≠ i-1 by omega),same]
    omega

theorem dropped_row (mix : PairMix T) (hi : On N i)
    (f : Cube T D hn H q Y) (iy : Index (nextRoots T hn) H q Y) (word : (g.v x).w = Y.w)
    (avoid : ∀ j, On H j → (Y.s j).start ≠ ((g.v x).s i).start)
    (mark : Marked (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) 45)
    (y : State) (same : y i = x i) : g.w y i < 72*p i := by
  have ord := (f.valid zero).toOrdered
  rw [f.start] at ord
  obtain ⟨j,gap⟩ := ord.gap avoid
  rw [word] at mark
  obtain ⟨small,heavy⟩ := Cut49.omitted iy gap mark
  rw [← word] at heavy
  exact g.blocked_row mix hi small heavy y same
end Cube
#print axioms Cube.dropped_row
end Burnside253.Paths.Track
end

-- Burnside253/Gap89
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The two last costs in a gap cannot both be paid in full by a
45-period reading with an overlap of at least two periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
    {O A B : Config m} {M K : Span} {x : State}

namespace Cut49
variable (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O) (mix : PairMix T)


open Marked
theorem far {s t : Finset ℕ}
    (va : Valid T hn N p s A) (vb : Valid T hn N p t B)
    (e : Step T D hn N p i A B) (sel : D.Rel = Selection.nextRel T k)
    (hi : On N i) (fresh : i ∉ s) (away : i ≠ j ∧ i ≠ j+1)
    (gap : Gap N B j M) (rich45 : Marked (nextRoots T hn) B.w r M 85) :
    ∃ K, Gap N A j K ∧ Marked (nextRoots T hn) A.w r K 85 := by
  have bar := rich45.bar (by decide)
  have big : 45*r ≤ M.width := by have := rich45.width; omega
  rcases lt_or_ge j i with ji|ij
  · have lt := gap.right i hi ji
    obtain ⟨K,old,same,early,gain,full⟩ := pull sel e.side bar lt big
    have before := old_gap_left va.toOrdered e hi gap ji same early
    refine ⟨K,before,?_⟩
    have hj : On N (i-1) := ⟨by omega,by have := hi.2;omega⟩
    exact fixed sel e.side (va.bar _ hj) old bar
      (before.right _ hj (by omega)) (va.lt _ _ hj hi (by omega))
      (va.reserve.right_guard va.toOrdered hj hi fresh (by have := hj.1;omega)) same full rich45
  · have right := (GapShield.reflect_lt (vb.bar _ hi) bar).mpr (gap.left _ hi ij)
    obtain ⟨L,back,same,early,gain,full⟩ :=
      pull sel (e.side.mirror sel) (bar.mirror sel) right big
    let K := L.reflect A.w.length
    have old : Bar (nextRoots T hn) A.w r K := by
      have rev := back.mirror sel
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
      exact rev
    have rev : K.reflect A.w.length = L := by
      have bound := back.bound
      rw [FreeGroup.invRev_length] at bound
      exact Span.refl_twice bound
    have before := old_gap_right va.toOrdered vb.toOrdered e hi gap ij old bar (by rw [rev];exact same)
      (by rw [rev];exact early)
    refine ⟨K,before,?_⟩
    apply unmirror old (by omega)
    rw [rev]
    have z := rich45.mirror (by omega) (bar.mirror sel)
    have hj : On N (i+1) := ⟨Nat.succ_pos _,by have := gap.le;omega⟩
    have first := (GapShield.reflect_lt (va.bar _ hj) old).mpr (before.left _ hj (by omega))
    rw [rev] at first
    have second := (GapShield.reflect_lt (va.bar _ hi) (va.bar _ hj)).mpr
      (va.lt _ _ hi hj (Nat.lt_succ_self _))
    exact fixed (K:=L) (M:=M.reflect B.w.length) sel (e.side.mirror sel)
      ((va.bar _ hj).mirror sel)
      back (bar.mirror sel) first second (by
        rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ hj).bound]
        exact (va.reserve.left_guard va.toOrdered hj hi fresh rfl).imp id
          (fun c => c.mirror (by decide) ((va.bar _ hj).mirror sel))) same full z

end Cut49

theorem Cube.no89 (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (mix : PairMix T) (x : State) {M : Span} (gap : Gap N (g.v x) j M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 85) : False := by
  by_cases existsFar : ∃ i ∈ active N x, i ≠ j ∧ i ≠ j+1
  · obtain ⟨i,mi,away⟩ := existsFar
    obtain ⟨hi,bit⟩ := mem_active.mp mi
    have e := g.pair hi x
    rw [← bit,Function.update_eq_self] at e
    have fresh : i ∉ active N (Function.update x i false) := by simp
    obtain ⟨K,before,old⟩ := Cut49.far (g.valid _) (g.valid x) e g.rules.selected hi fresh away gap h
    exact Cube.no89 g ix mix (Function.update x i false) before old
  · apply Cut49.near g ix mix _ gap h
    intro i hi
    by_contra! bad
    exact existsFar ⟨i,hi,bad⟩
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mi

#print axioms Cube.no89
end Burnside253.Paths.Track
end

-- Burnside253/HeavyProof
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A 45-period reading shielded from all the active turns is either
registered or touches another long reading at one of its two ends. -/
namespace Burnside253.Paths.Track.Cut49
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k r a b d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {X Y : Wd m} {I H J J' K M : Span}

theorem of49 (mk : Marked F X r M 45) : Bar F X r M := by
  have width := mk.width
  obtain ⟨x,c,e,run,_⟩ := mk
  exact Bar.of_long (by omega) c e run

/-- An intervening reading of length at least 45 periods. -/
def Buffer (F : Roots (Fin m × Bool)) (X : Wd m) (M J : Span) : Prop :=
  ∃ a I, Bar F X a I ∧ M.start < I.start ∧ I.start < J.start ∧ 45*a ≤ I.width

def Heavy (F : Roots (Fin m × Bool)) (X : Wd m) (r : ℕ) (M : Span) : Prop :=
  M.width < 51*r ∧ (BlocksLeft F X r M ∨ BlocksRight F X r M)

theorem Buffer.mirror (h : Buffer (nextRoots T hn) X M J)
    (sel : D.Rel = Selection.nextRel T k)
    (m : Bar (nextRoots T hn) X r M) (j : Bar (nextRoots T hn) X b J) :
    Buffer (nextRoots T hn) (invRev X) (J.reflect X.length) (M.reflect X.length) := by
  obtain ⟨_,_,i,l,u,sz⟩ := h
  exact ⟨_,_,i.mirror sel,(reflect_lt i j).mpr u,(reflect_lt m i).mpr l,sz⟩

theorem Heavy.mirror (h : Heavy (nextRoots T hn) X r M)
    (sel : D.Rel = Selection.nextRel T k) (m : Bar (nextRoots T hn) X r M) :
    Heavy (nextRoots T hn) (invRev X) r (M.reflect X.length) :=
  ⟨h.1,h.2.elim (fun l => .inr (l.mirror sel m)) (fun u => .inl (u.mirror sel m))⟩

theorem Buffer.protect (h : Buffer (nextRoots T hn) Y M J')
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b X Y J J')
    (mk : Marked (nextRoots T hn) Y r M 45) :
    Marked (nextRoots T hn) X r M 45 ∧ M.start < J.start := by
  obtain ⟨_,_,i,l,u,sz⟩ := h
  have m := of49 mk
  obtain ⟨old,lt⟩ := protected_front sel ed i m l u (by omega)
  exact ⟨Marked.unchanged sel ed m (l.trans u) old mk,lt⟩

/-- A heavy overlap on the edited side survives across the intervening
reading. Its witness cannot start later than the intervening reading. -/
theorem Buffer.keep (h : Buffer (nextRoots T hn) Y M J')
    (mix : PairMix T) (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (mk : Marked (nextRoots T hn) X r M 45)
    (heavy : Heavy (nextRoots T hn) X r M) : Heavy (nextRoots T hn) Y r M := by
  obtain ⟨d,K,newK,l,u,sz⟩ := h
  obtain ⟨H,oldK,same,lt,gain,full⟩ := Marked.pull sel ed newK u sz
  have order : M.start < H.start := l.trans_eq same.symm
  have oldM := of49 mk
  refine ⟨heavy.1,?_⟩
  rcases heavy.2 with left|right
  · exact .inl (left.preserves sel ed oldM (order.trans lt) mk rfl)
  obtain ⟨a,I,mark,early,tag,deep⟩ := right
  right
  have room : 21*d + H.contact J ≤ H.width := by
    have hit := (oldK.contact (ed.bars sel hn).1 lt).1
    by_cases wide : K.width ≤ H.width
    · omega
    have bound := (cross_two mix ed sel oldK newK lt u same
      (fun i hi => (full _ (by omega)).symm)).1
    unfold Span.contact Span.stop at *
    omega
  rcases lt_trichotomy I.start H.start with ltI|eq|gt
  · obtain ⟨new,front⟩ := Corner.prefix_far ed sel mark oldK ltI lt (.inl room)
    refine ⟨_,_,new,early,?_,deep⟩
    exact tag.copy_front new rfl (Marked.take_prefix front.full front.same)
      (by have := tag.width;omega) le_rfl
  · refine ⟨_,_,newK,l,Marked.of_long newK (by omega),?_⟩
    unfold Span.contact at deep ⊢
    rwa [←same,←eq]
  · have a := (oldM.contact oldK order).2
    have b := (oldK.contact mark gt).1
    have pos := oldM.pos
    unfold Span.contact Span.stop at *
    omega

/-- A guard on the untouched side is unchanged. -/
theorem Buffer.earlier (h : Buffer (nextRoots T hn) Y I M)
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b X Y J J')
    (mk : Marked (nextRoots T hn) Y r M 45) (lt : M.start < J'.start)
    (same : H.start = I.start) :
    Buffer (nextRoots T hn) X H M := by
  obtain ⟨_,_,bar,before,after,sz⟩ := h
  have keep := (protected_marked sel ed (of49 mk) bar after lt
    (mk.weaken (d:=15))).1
  exact ⟨_,_,keep,same.trans_lt before,after,sz⟩

/-- A guard before another registered site is unchanged. -/
theorem Buffer.before (h : Buffer (nextRoots T hn) Y M I)
    (sel : D.Rel = Selection.nextRel T k) (ed : Square.Side T D b X Y J J')
    (mid : Bar (nextRoots T hn) X a K)
    (room : 21*a + K.contact J ≤ K.width ∨ Marked (nextRoots T hn) X a K 30)
    (bound : I.start ≤ K.start) (lt : K.start < J.start)
    (lt' : I.start < J'.start) (same : H.start = I.start) :
    Buffer (nextRoots T hn) X M H := by
  obtain ⟨d,L,bar,before,after,sz⟩ := h
  obtain ⟨R,old,e,_,_,_⟩ := Marked.pull sel ed bar (after.trans lt') sz
  have now := (Corner.prefix_far ed sel old mid ((e.trans_lt after).trans_le bound) lt room).1
  have eq := (now.inject bar e).1
  subst R
  exact ⟨_,_,old,before,after.trans_eq same.symm,sz⟩

end Burnside253.Paths.Track.Cut49
end

-- Burnside253/HeavyRecurse
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Remove the last active site on the right, or the first on the
left. All remaining active sites are still shielded. -/
namespace Burnside253.Paths.Track.Cut49
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N i j r t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {s : Finset ℕ}
    {O A B : Config m} {M K : Span} {x : State}

structure Buffered (F : Roots (Fin m × Bool)) (s : Finset ℕ) (j : ℕ)
    (A : Config m) (M : Span) : Prop where
  left : ∀ i, i ∈ s → i ≤ j → Buffer F A.w (A.s i) M
  right : ∀ i, i ∈ s → j < i → Buffer F A.w M (A.s i)

theorem Buffered.right_step (g : Cube T D hn N p O)
    (buf : Buffered (nextRoots T hn) (active N x) j (g.v x) M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 45)
    (act : i ∈ active N x) (last : ∀ u ∈ active N x, u ≤ i) (lt : j < i)
    (e : Step T D hn N p i (g.v (Function.update x i false)) (g.v x)) :
    Buffered (nextRoots T hn) (active N (Function.update x i false)) j
      (g.v (Function.update x i false)) M := by
  have sel := g.rules.selected
  have hi := (mem_active.mp act).1
  have vb := g.valid x
  have va := g.valid (Function.update x i false)
  have post : M.start < ((g.v x).s i).start := by
    obtain ⟨_,_,_,l,u,_⟩ := buf.right i act lt
    exact l.trans u
  constructor
  · intro u hu l
    rw [active_minus,Finset.mem_erase] at hu
    have on := (mem_active.mp hu.2).1
    exact (buf.left u hu.2 l).earlier sel e.side h post (e.left u on (by omega)).same
  · intro u hu l
    rw [active_minus,Finset.mem_erase] at hu
    have ui := (last u hu.2).lt_of_ne hu.1
    have on := (mem_active.mp hu.2).1
    have near : On N (i-1) := ⟨by have := on.1;omega,by have := hi.2;omega⟩
    have ne : i-1 < i := by omega
    have mid := va.bar _ near
    have room := va.reserve.right_guard va.toOrdered near hi (by simp) (by omega)
    have le : ((g.v x).s u).start ≤ ((g.v (Function.update x i false)).s (i-1)).start := by
      rw [(e.left _ near ne).same]
      rcases (show u ≤ i-1 by omega).eq_or_lt with rfl|lt
      · exact le_rfl
      exact (vb.lt _ _ on near lt).le
    exact (buf.right u hu.2 l).before sel e.side mid room le
      (va.lt _ _ near hi ne) (vb.lt _ _ on hi ui) (e.left _ on ui).same

theorem Buffered.left_step (g : Cube T D hn N p O)
    (buf : Buffered (nextRoots T hn) (active N x) j (g.v x) M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 45)
    (act : i ∈ active N x) (first : ∀ u ∈ active N x, i ≤ u)
    (only : ∀ u ∈ active N x, u ≤ j)
    (e : Step T D hn N p i (g.v (Function.update x i false)) (g.v x))
    (back : Bar (nextRoots T hn) (g.v (Function.update x i false)).w r K)
    (same : K.reflect (g.v (Function.update x i false)).w.length =
      M.reflect (g.v x).w.length) :
    Buffered (nextRoots T hn) (active N (Function.update x i false)) j
      (g.v (Function.update x i false)) K := by
  have sel := g.rules.selected
  have hi := (mem_active.mp act).1
  have vb := g.valid x
  have va := g.valid (Function.update x i false)
  constructor
  swap
  · intro u hu l
    rw [active_minus,Finset.mem_erase] at hu
    exact (l.not_ge (only _ hu.2)).elim
  intro u hu l
  rw [active_minus,Finset.mem_erase] at hu
  have iu := (first u hu.2).lt_of_ne hu.1.symm
  have on := (mem_active.mp hu.2).1
  have near : On N (i+1) := ⟨Nat.succ_pos _,by have := on.2;omega⟩
  have mid := (va.bar _ near).mirror sel
  have room := va.reserve.left_guard va.toOrdered near hi (by simp) rfl
  have room' : 21*p (i+1) + (((g.v (Function.update x i false)).s (i+1)).reflect
      (g.v (Function.update x i false)).w.length).contact
      (((g.v (Function.update x i false)).s i).reflect
      (g.v (Function.update x i false)).w.length) ≤ ((g.v (Function.update x i false)).s (i+1)).width ∨
      Marked (nextRoots T hn) (invRev (g.v (Function.update x i false)).w)
        (p (i+1)) (((g.v (Function.update x i false)).s (i+1)).reflect
          (g.v (Function.update x i false)).w.length) 30 := by
    rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ near).bound]
    exact room.imp id (fun c => c.mirror (by decide) mid)
  have le : (((g.v x).s u).reflect (g.v x).w.length).start ≤
      (((g.v (Function.update x i false)).s (i+1)).reflect
        (g.v (Function.update x i false)).w.length).start := by
    rw [Front.same (e.right _ near (by omega))]
    rcases (show i+1 ≤ u by omega).eq_or_lt with rfl|lt
    · exact le_rfl
    exact ((reflect_lt (vb.bar _ near) (vb.bar _ on)).mpr (vb.lt _ _ near on lt)).le
  have prev := (buf.left u hu.2 l).mirror sel (vb.bar _ on) (h.bar (by decide))
  have old := prev.before sel (e.side.mirror sel) mid room' le
    ((reflect_lt (va.bar _ hi) (va.bar _ near)).mpr (va.lt _ _ hi near (Nat.lt_succ_self _)))
    ((reflect_lt (vb.bar _ hi) (vb.bar _ on)).mpr (vb.lt _ _ hi on iu))
    (Front.same (e.right _ on iu))
  rw [←same] at old
  have recover := old.mirror sel (back.mirror sel) ((va.bar _ on).mirror sel)
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice back.bound,
    Span.refl_twice (va.bar _ on).bound] at recover

end Burnside253.Paths.Track.Cut49
end

-- Burnside253/HeavyGap
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Track.Cut49
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N i j r t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {s : Finset ℕ}
    {O A B : Config m} {M K : Span}

theorem buffered_heavy (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (mix : PairMix T) (x : State) {M : Span} (gap : Gap N (g.v x) j M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 45)
    (buf : Buffered (nextRoots T hn) (active N x) j (g.v x) M) :
    Heavy (nextRoots T hn) (g.v x).w r M := by
  by_cases ex : (active N x).Nonempty
  swap
  · have eq := initial g (x:=x) (fun t hit => ex ⟨t,hit⟩)
    rw [eq] at gap h ⊢
    exact omitted ix gap h
  have sel := g.rules.selected
  have vb := g.valid x
  let u := (active N x).max' ex
  have last : ∀ i ∈ active N x, i ≤ u := fun i hit => (active N x).le_max' i hit
  by_cases right : j < u
  · have act : u ∈ active N x := (active N x).max'_mem ex
    obtain ⟨hi,bit⟩ := mem_active.mp act
    have e := g.pair hi x
    rw [←bit,Function.update_eq_self] at e
    have shield := buf.right _ act right
    obtain ⟨old,lt⟩ := shield.protect sel e.side h
    have before := old_gap_left (g.valid _).toOrdered e hi gap right rfl lt
    have buffers := buf.right_step g h act last right e
    have prev := buffered_heavy g ix mix (Function.update x u false) before old buffers
    exact shield.keep mix sel e.side old prev
  let t := (active N x).min' ex
  have act : t ∈ active N x := (active N x).min'_mem ex
  have first : ∀ i ∈ active N x, t ≤ i := fun i hit => (active N x).min'_le i hit
  have only : ∀ i ∈ active N x, i ≤ j := fun i hit => (last i hit).trans (le_of_not_gt right)
  obtain ⟨hi,bit⟩ := mem_active.mp act
  let y := Function.update x t false
  have e := g.pair hi x
  rw [←bit,Function.update_eq_self] at e
  have va := g.valid y
  have nw := of49 h
  have shield := (buf.left _ act (only _ act)).mirror sel (vb.bar _ hi) nw
  obtain ⟨old,lt⟩ := shield.protect sel (e.side.mirror sel)
    (h.mirror (by decide) (nw.mirror sel))
  let L := M.reflect (g.v x).w.length
  let K := L.reflect (g.v y).w.length
  have back : Bar (nextRoots T hn) (g.v y).w r K := by
    have rev := (of49 old).mirror sel
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
    exact rev
  have rev : K.reflect (g.v y).w.length = L := by
    have bound := (of49 old).bound
    rw [FreeGroup.invRev_length] at bound
    exact Span.refl_twice bound
  have before := old_gap_right va.toOrdered vb.toOrdered e hi gap (only _ act)
    back nw (congrArg Span.start rev) (by rw [rev];exact lt)
  have buffers := buf.left_step g h act first only e back rev
  have mark : Marked (nextRoots T hn) (g.v y).w r K 45 :=
    Marked.unmirror back (by decide) (by rw [rev];exact old)
  have prev := (buffered_heavy g ix mix y before mark buffers).mirror sel back
  rw [rev] at prev
  have now := (shield.keep mix sel (e.side.mirror sel) old prev).mirror sel (nw.mirror sel)
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice nw.bound] at now
termination_by (active N x).card
decreasing_by
  all_goals rw [active_minus]; exact Finset.card_erase_lt_of_mem act

#print axioms buffered_heavy
end Burnside253.Paths.Track.Cut49
end

-- Burnside253/OneBank
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A 45-period reading shielded from all the active turns is either
registered or touches another long reading at one of its two ends. -/
namespace Burnside253.Paths.Track.Cut49
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k r a b d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {X Y : Wd m} {I H J J' K M : Span}

theorem Buffer.keepRight (h : Buffer (nextRoots T hn) Y M J')
    (mix : PairMix T) (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (mk : Marked (nextRoots T hn) X r M 45)
    (right : BlocksRight (nextRoots T hn) X r M) : BlocksRight (nextRoots T hn) Y r M := by
  obtain ⟨d,K,newK,l,u,sz⟩ := h
  obtain ⟨H,oldK,same,lt,gain,full⟩ := Marked.pull sel ed newK u sz
  have order : M.start < H.start := l.trans_eq same.symm
  have oldM := of49 mk
  obtain ⟨a,I,mark,early,tag,deep⟩ := right
  have room : 21*d + H.contact J ≤ H.width := by
    have hit := (oldK.contact (ed.bars sel hn).1 lt).1
    by_cases wide : K.width ≤ H.width
    · omega
    have bound := (cross_two mix ed sel oldK newK lt u same
      (fun i hi => (full _ (by omega)).symm)).1
    unfold Span.contact Span.stop at *
    omega
  rcases lt_trichotomy I.start H.start with ltI|eq|gt
  · obtain ⟨new,front⟩ := Corner.prefix_far ed sel mark oldK ltI lt (.inl room)
    refine ⟨_,_,new,early,?_,deep⟩
    exact tag.copy_front new rfl (Marked.take_prefix front.full front.same)
      (by have := tag.width;omega) le_rfl
  · refine ⟨_,_,newK,l,Marked.of_long newK (by omega),?_⟩
    unfold Span.contact at deep ⊢
    rwa [←same,←eq]
  · have a := (oldM.contact oldK order).2
    have b := (oldK.contact mark gt).1
    have pos := oldM.pos
    unfold Span.contact Span.stop at *
    omega

variable {N i j t : ℕ} {p : ℕ → ℕ} {O : Config m} {x : State}
def RightGuard (F : Roots (Fin m × Bool)) (s : Finset ℕ) (j : ℕ) (A : Config m) (M : Span) :=
  ∀ i, i ∈ s → j < i → Buffer F A.w M (A.s i)
def LeftGuard (F : Roots (Fin m × Bool)) (s : Finset ℕ) (j : ℕ) (A : Config m) (M : Span) :=
  ∀ i, i ∈ s → i ≤ j → Buffer F A.w (A.s i) M
theorem RightGuard.right_step (g : Cube T D hn N p O)
    (buf : RightGuard (nextRoots T hn) (active N x) j (g.v x) M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 45)
    (act : i ∈ active N x) (last : ∀ u ∈ active N x, u ≤ i) (lt : j < i)
    (e : Step T D hn N p i (g.v (Function.update x i false)) (g.v x)) :
    RightGuard (nextRoots T hn) (active N (Function.update x i false)) j
      (g.v (Function.update x i false)) M := by
  have sel := g.rules.selected
  have hi := (mem_active.mp act).1
  have vb := g.valid x
  have va := g.valid (Function.update x i false)
  intro u hu l
  rw [active_minus,Finset.mem_erase] at hu
  have ui := (last u hu.2).lt_of_ne hu.1
  have on := (mem_active.mp hu.2).1
  have near : On N (i-1) := ⟨by have := on.1;omega,by have := hi.2;omega⟩
  have ne : i-1 < i := by omega
  have mid := va.bar _ near
  have room := va.reserve.right_guard va.toOrdered near hi (by simp) (by omega)
  have le : ((g.v x).s u).start ≤ ((g.v (Function.update x i false)).s (i-1)).start := by
    rw [(e.left _ near ne).same]
    rcases (show u ≤ i-1 by omega).eq_or_lt with rfl|lt
    · exact le_rfl
    exact (vb.lt _ _ on near lt).le
  exact (buf u hu.2 l).before sel e.side mid room le
    (va.lt _ _ near hi ne) (vb.lt _ _ on hi ui) (e.left _ on ui).same

theorem LeftGuard.left_step (g : Cube T D hn N p O)
    (buf : LeftGuard (nextRoots T hn) (active N x) j (g.v x) M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 45)
    (act : i ∈ active N x) (first : ∀ u ∈ active N x, i ≤ u)
    (e : Step T D hn N p i (g.v (Function.update x i false)) (g.v x))
    (back : Bar (nextRoots T hn) (g.v (Function.update x i false)).w r K)
    (same : K.reflect (g.v (Function.update x i false)).w.length =
      M.reflect (g.v x).w.length) :
    LeftGuard (nextRoots T hn) (active N (Function.update x i false)) j
      (g.v (Function.update x i false)) K := by
  have sel := g.rules.selected
  have hi := (mem_active.mp act).1
  have vb := g.valid x
  have va := g.valid (Function.update x i false)
  intro u hu l
  rw [active_minus,Finset.mem_erase] at hu
  have iu := (first u hu.2).lt_of_ne hu.1.symm
  have on := (mem_active.mp hu.2).1
  have near : On N (i+1) := ⟨Nat.succ_pos _,by have := on.2;omega⟩
  have mid := (va.bar _ near).mirror sel
  have room := va.reserve.left_guard va.toOrdered near hi (by simp) rfl
  have room' : 21*p (i+1) + (((g.v (Function.update x i false)).s (i+1)).reflect
      (g.v (Function.update x i false)).w.length).contact
      (((g.v (Function.update x i false)).s i).reflect
      (g.v (Function.update x i false)).w.length) ≤ ((g.v (Function.update x i false)).s (i+1)).width ∨
      Marked (nextRoots T hn) (invRev (g.v (Function.update x i false)).w)
        (p (i+1)) (((g.v (Function.update x i false)).s (i+1)).reflect
          (g.v (Function.update x i false)).w.length) 30 := by
    rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ near).bound]
    exact room.imp id (fun c => c.mirror (by decide) mid)
  have le : (((g.v x).s u).reflect (g.v x).w.length).start ≤
      (((g.v (Function.update x i false)).s (i+1)).reflect
        (g.v (Function.update x i false)).w.length).start := by
    rw [Front.same (e.right _ near (by omega))]
    rcases (show i+1 ≤ u by omega).eq_or_lt with rfl|lt
    · exact le_rfl
    exact ((reflect_lt (vb.bar _ near) (vb.bar _ on)).mpr (vb.lt _ _ near on lt)).le
  have prev := (buf u hu.2 l).mirror sel (vb.bar _ on) (h.bar (by decide))
  have old := prev.before sel (e.side.mirror sel) mid room' le
    ((reflect_lt (va.bar _ hi) (va.bar _ near)).mpr (va.lt _ _ hi near (Nat.lt_succ_self _)))
    ((reflect_lt (vb.bar _ hi) (vb.bar _ on)).mpr (vb.lt _ _ hi on iu))
    (Front.same (e.right _ on iu))
  rw [←same] at old
  have recover := old.mirror sel (back.mirror sel) ((va.bar _ on).mirror sel)
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice back.bound,
    Span.refl_twice (va.bar _ on).bound] at recover


variable (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O) (mix : PairMix T)
include g ix mix
theorem after_right (only : ∀ i ∈ active N x, i = j+1)
    (gap : Gap N (g.v x) j M) (h : Marked (nextRoots T hn) (g.v x).w r M 65) :
    BlocksLeft (nextRoots T hn) (g.v x).w r M := by
  have bar := h.bar (by decide)
  have wide := h.width
  by_cases seen : j+1 ∈ active N x
  swap
  · have eq := initial g (x:=x) (fun i hi => seen ((only i hi) ▸ hi))
    rw [eq] at gap h
    have := (omitted ix gap (h.weaken (d:=20))).1
    omega
  obtain ⟨on,bit⟩ := mem_active.mp seen
  let y := Function.update x (j+1) false
  have eq : g.v y = O := by
    apply initial
    intro i hi
    rw [show y = Function.update x (j+1) false from rfl,active_minus,Finset.mem_erase] at hi
    exact hi.1 (only _ hi.2)
  have e := g.pair on x
  rw [← bit,Function.update_eq_self] at e
  change Step _ _ _ _ _ _ (g.v y) _ at e
  have va := (g.valid y).toOrdered
  rw [eq] at e va
  have sel := g.rules.selected
  have lt := gap.right _ on (Nat.lt_succ_self j)
  obtain ⟨K,old,same,early,gain,full⟩ := Marked.pull sel e.side bar lt (by omega)
  have before := old_gap_left va e on gap (Nat.lt_succ_self j) same early
  have mk := Marked.pay (j:=45) sel e.side bar lt old early same gain full h (by decide)
  obtain ⟨short,block⟩ := omitted ix before mk
  rcases block with left|right
  · exact left.preserves sel e.side old early mk same
  have le := right.prevents mix sel e.side old bar early lt same full
  omega

theorem unguarded_right (x : State) {M : Span} (gap : Gap N (g.v x) j M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 65)
    (only : ∀ i ∈ active N x, j < i) :
    BlocksLeft (nextRoots T hn) (g.v x).w r M := by
  by_cases far : ∃ i ∈ active N x, j+1 < i
  swap
  · apply after_right g ix mix _ gap h
    intro i act
    have := only _ act
    by_contra bad
    exact far ⟨i,act,by omega⟩
  obtain ⟨i,mi,ji⟩ := far
  obtain ⟨hi,bit⟩ := mem_active.mp mi
  have e := g.pair hi x
  rw [←bit,Function.update_eq_self] at e
  let y := Function.update x i false
  have va := g.valid y
  have sel := g.rules.selected
  have bar := h.bar (by decide)
  have lt := gap.right _ hi (by omega)
  obtain ⟨K,old,same,early,gain,full⟩ := Marked.pull sel e.side bar lt (by have := h.width;omega)
  have before := old_gap_left va.toOrdered e hi gap (by omega) same early
  have hj : On N (i-1) := ⟨by omega,by have := hi.2;omega⟩
  have mk := Marked.fixed sel e.side (va.bar _ hj) old bar
    (before.right _ hj (by omega)) (va.lt _ _ hj hi (by omega))
    (va.reserve.right_guard va.toOrdered hj hi (by simp [y]) (by omega)) same full h
  have block := unguarded_right y before mk (by
    intro t hit
    rw [show y = Function.update x i false from rfl,active_minus,Finset.mem_erase] at hit
    exact only _ hit.2)
  exact block.preserves sel e.side old early (mk.weaken (d:=20)) same
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mi

theorem unguarded_left (x : State) {M : Span} (gap : Gap N (g.v x) j M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 65)
    (only : ∀ i ∈ active N x, i ≤ j) :
    BlocksRight (nextRoots T hn) (g.v x).w r M := by
  by_cases far : ∃ i ∈ active N x, i < j
  swap
  · refine (after_left g ix mix ?_ gap h).2
    intro i act
    have := only _ act
    by_contra bad
    exact far ⟨i,act,by omega⟩
  obtain ⟨i,mi,ij⟩ := far
  obtain ⟨hi,bit⟩ := mem_active.mp mi
  have e := g.pair hi x
  rw [←bit,Function.update_eq_self] at e
  let y := Function.update x i false
  have va := g.valid y
  have vb := g.valid x
  have fresh : i ∉ active N y := by simp [y]
  have sel := g.rules.selected
  have bar := h.bar (by decide)
  have big : 45*r ≤ M.width := by have := h.width;omega
  have right := (GapShield.reflect_lt (vb.bar _ hi) bar).mpr (gap.left _ hi ij.le)
  obtain ⟨L,back,same,early,gain,full⟩ :=
    Marked.pull sel (e.side.mirror sel) (bar.mirror sel) right big
  let K := L.reflect (g.v y).w.length
  have old : Bar (nextRoots T hn) (g.v y).w r K := by
    have rev := back.mirror sel
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
    exact rev
  have rev : K.reflect (g.v y).w.length = L := by
    have bound := back.bound
    rw [FreeGroup.invRev_length] at bound
    exact Span.refl_twice bound
  have before := old_gap_right va.toOrdered vb.toOrdered e hi gap ij.le old bar (by rw [rev];exact same)
    (by rw [rev];exact early)
  have z := h.mirror (by omega) (bar.mirror sel)
  have hj : On N (i+1) := ⟨Nat.succ_pos _,by have := gap.le;omega⟩
  have first := (GapShield.reflect_lt (va.bar _ hj) old).mpr (before.left _ hj (by omega))
  rw [rev] at first
  have second := (GapShield.reflect_lt (va.bar _ hi) (va.bar _ hj)).mpr
    (va.lt _ _ hi hj (Nat.lt_succ_self _))
  have mark := Marked.fixed (K:=L) (M:=M.reflect (g.v x).w.length) sel (e.side.mirror sel)
    ((va.bar _ hj).mirror sel)
    back (bar.mirror sel) first second (by
      rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ hj).bound]
      exact (va.reserve.left_guard va.toOrdered hj hi fresh rfl).imp id
        (fun c => c.mirror (by decide) ((va.bar _ hj).mirror sel))) same full z


  have mk : Marked (nextRoots T hn) (g.v y).w r K 65 :=
    Marked.unmirror old (by decide) (by rw [rev];exact mark)
  have block := unguarded_left y before mk (by
    intro t hit
    rw [show y = Function.update x i false from rfl,active_minus,Finset.mem_erase] at hit
    exact only _ hit.2)
  have blk := block.mirror sel old
  rw [rev] at blk
  have keep := blk.preserves sel (e.side.mirror sel) back early (mark.weaken (d:=20)) same
  have ans := keep.mirror sel (bar.mirror sel)
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice bar.bound] at ans
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mi
end Burnside253.Paths.Track.Cut49
end

-- Burnside253/OneBlock
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! A long reading guarded on one side has a blocker there. -/
namespace Burnside253.Paths.Track.Cut49
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m}

theorem right_block (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (mix : PairMix T) (x : State) {M : Span} (gap : Gap N (g.v x) j M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 65)
    (buf : RightGuard (nextRoots T hn) (active N x) j (g.v x) M) :
    BlocksRight (nextRoots T hn) (g.v x).w r M := by
  by_cases ex : ∃ i ∈ active N x, j < i
  swap
  · apply unguarded_left g ix mix x gap h
    exact fun i act => le_of_not_gt (fun lt => ex ⟨i,act,lt⟩)
  obtain ⟨i,mi,ji⟩ := ex
  have non : (active N x).Nonempty := ⟨i,mi⟩
  let u := (active N x).max' non
  have last : ∀ i ∈ active N x, i ≤ u := fun i hit => (active N x).le_max' i hit
  have right := ji.trans_le (last i mi)
  have act : u ∈ active N x := (active N x).max'_mem non
  obtain ⟨hi,bit⟩ := mem_active.mp act
  have e := g.pair hi x
  rw [←bit,Function.update_eq_self] at e
  have shield := buf u act right
  have narrow : Marked (nextRoots T hn) (g.v x).w r M 45 := h.weaken (d:=20)
  have sel := g.rules.selected
  obtain ⟨old,lt⟩ := shield.protect sel e.side narrow
  have before := old_gap_left (g.valid _).toOrdered e hi gap right rfl lt
  have buffers := buf.right_step g narrow act last right e
  have big := Marked.unchanged sel e.side (of49 narrow) (gap.right _ hi right) (of49 old) h
  have prev := right_block g ix mix (Function.update x u false) before big buffers
  exact shield.keepRight mix sel e.side old prev
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem act

theorem left_block (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (mix : PairMix T) (x : State) {M : Span} (gap : Gap N (g.v x) j M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 65)
    (buf : LeftGuard (nextRoots T hn) (active N x) j (g.v x) M) :
    BlocksLeft (nextRoots T hn) (g.v x).w r M := by
  by_cases ex : ∃ i ∈ active N x, i ≤ j
  swap
  · apply unguarded_right g ix mix x gap h
    exact fun i act => lt_of_not_ge (fun lt => ex ⟨i,act,lt⟩)
  obtain ⟨i,mi,ij⟩ := ex
  have non : (active N x).Nonempty := ⟨i,mi⟩
  let t := (active N x).min' non
  have act : t ∈ active N x := (active N x).min'_mem non
  have first : ∀ i ∈ active N x, t ≤ i := fun i hit => (active N x).min'_le i hit
  have tj := (first _ mi).trans ij
  obtain ⟨hi,bit⟩ := mem_active.mp act
  let y := Function.update x t false
  have e := g.pair hi x
  rw [←bit,Function.update_eq_self] at e
  have va := g.valid y
  have vb := g.valid x
  have sel := g.rules.selected
  have narrow : Marked (nextRoots T hn) (g.v x).w r M 45 := h.weaken (d:=20)
  have nw := of49 narrow
  have shield := (buf t act tj).mirror sel (vb.bar _ hi) nw
  obtain ⟨old,lt⟩ := shield.protect sel (e.side.mirror sel)
    (narrow.mirror (by decide) (nw.mirror sel))
  let L := M.reflect (g.v x).w.length
  let K := L.reflect (g.v y).w.length
  have back : Bar (nextRoots T hn) (g.v y).w r K := by
    have rev := (of49 old).mirror sel
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
    exact rev
  have rev : K.reflect (g.v y).w.length = L := by
    have bound := (of49 old).bound
    rw [FreeGroup.invRev_length] at bound
    exact Span.refl_twice bound
  have before := old_gap_right va.toOrdered vb.toOrdered e hi gap tj
    back nw (congrArg Span.start rev) (by rw [rev];exact lt)
  have buffers := buf.left_step g narrow act first e back rev
  have wide := Marked.unchanged sel (e.side.mirror sel) (nw.mirror sel)
    ((reflect_lt (vb.bar _ hi) nw).mpr (gap.left _ hi tj))
    (of49 old) (h.mirror (by decide) (nw.mirror sel))
  have mark : Marked (nextRoots T hn) (g.v y).w r K 65 :=
    Marked.unmirror back (by decide) (by rw [rev];exact wide)
  have prev := (left_block g ix mix y before mark buffers).mirror sel back
  rw [rev] at prev
  have now := (shield.keepRight mix sel (e.side.mirror sel) old prev).mirror sel (nw.mirror sel)
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice nw.bound] at now
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem act

#print axioms right_block
#print axioms left_block
end Burnside253.Paths.Track.Cut49
end

-- Burnside253/Pin
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! # Sites appearing after a single turn

The turned site is still long, hence appears in the new complete list.
Turning that site back restores the old word. Every new unmatched site
is then short, and in fact can only be a neighbour of the inverse turn. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
open Square (Bar Span)
variable {m n k N M i j a t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B Y Z O : Config m} {p q : ℕ → ℕ}

namespace Pin

/-- Locate the complete span, including its period, in another list. -/
theorem locate {I : Span} {d : ℕ} (idx : Index F M q Y) (ord : Ordered F M q Y)
    (bar : Bar F Y.w d I) (big : 52*d ≤ I.width) :
    ∃ t, On M t ∧ I = Y.s t ∧ d = q t := by
  obtain ⟨u,hit,pu,su⟩ := bar.hit big
  obtain ⟨t,ht,st,_⟩ := idx.locate hit (.inl (by
    rw [Anchors.Full,pu]
    change I = Square.span u at su
    rw [←su]
    exact Marked.of_long bar (by omega)))
  exact ⟨t,ht,bar.inject (ord.bar _ ht) (by rw [su];exact st.symm)⟩

/-- Locate the complete span, including its period, in another list. -/
theorem locate51_bar {I : Span} {d : ℕ} (idx : Index F M q Y) (ord : Ordered F M q Y)
    (bar : Bar F Y.w d I) (big : 51*d ≤ I.width) :
    ∃ t, On M t ∧ I = Y.s t ∧ d = q t := by
  have mark : Marked F Y.w d I 45 := Marked.of_long bar (by omega)
  have rich45 : Square.Rich F Y.w d I := by
    obtain ⟨x,c,rfl,r,m⟩ := mark
    exact ⟨x,c,rfl,r,m⟩
  obtain ⟨u,hit,pu,su⟩ := rich45.hit
  obtain ⟨t,ht,st,_⟩ := idx.locate hit (.inl (by
    rw [Anchors.Full,pu]
    change I = Square.span u at su
    rw [←su]
    exact Marked.of_long bar (by omega)))
  exact ⟨t,ht,bar.inject (ord.bar _ ht) (by rw [su];exact st.symm)⟩

/-- Track the same site forward and backward, without assuming a match
between the two entire lists. The distance to the appropriate outer end
is preserved on each side of the turn. -/
theorem carry (go : Step T D hn N p i A B) (back : Step T D hn M q t Y Z)
    (ai : Ordered (nextRoots T hn) N p A) (bi : Ordered (nextRoots T hn) N p B)
    (yi : Ordered (nextRoots T hn) M q Y) (zi : Ordered (nextRoots T hn) M q Z)
    (wa : A.w = Z.w) (wb : B.w = Y.w)
    (ca : A.s i = Z.s t) (cb : B.s i = Y.s t)
    (hi : On N i) (ht : On M t) (ha : On N a) (hj : On M j)
    (orig : A.s a = Z.s j) : B.s a = Y.s j := by
  have bar := bi.bar a ha
  rw [wb] at bar
  rcases lt_trichotomy a i with lt|eq|gt
  · have cmp := ai.lt _ _ ha hi lt
    rw [orig,ca] at cmp
    have jt : j < t := by
      rcases lt_trichotomy j t with h|rfl|h
      · exact h
      · exact (lt_irrefl _ cmp).elim
      exact ((zi.lt _ _ ht hj h).not_ge cmp.le).elim
    apply (bar.inject (yi.bar j hj) _).1
    rw [← (go.left a ha lt).same,orig,← (back.left j hj jt).same]
  · subst a
    have jt : j = t := by
      rw [ca] at orig
      rcases lt_trichotomy j t with h|h|h
      · have c := zi.lt _ _ hj ht h
        rw [orig] at c
        exact (lt_irrefl _ c).elim
      · exact h
      have c := zi.lt _ _ ht hj h
      rw [orig] at c
      exact (lt_irrefl _ c).elim
    rw [jt,cb]
  have cmp := ai.lt _ _ hi ha gt
  rw [orig,ca] at cmp
  have tj : t < j := by
    rcases lt_trichotomy t j with h|rfl|h
    · exact h
    · exact (lt_irrefl _ cmp).elim
    exact ((zi.lt _ _ hj ht h).not_ge cmp.le).elim
  have e : A.w.length-(A.s a).stop = B.w.length-(B.s a).stop :=
    Front.same (go.right a ha gt)
  have d : Y.w.length-(Y.s j).stop = Z.w.length-(Z.s j).stop :=
    Front.same (back.right j hj tj)
  rw [wb,wa,orig] at e
  exact bar.ends (yi.bar j hj) (e.symm.trans d.symm)

end Pin

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D hn M q Y)

include g in
theorem pin_start : Ordered (nextRoots T hn) N p O := by
  have h := (g.valid zero).toOrdered
  rw [g.start] at h
  exact h

theorem pin_step (hi : On N i) :
    Step T D hn N p i O (g.v (patch i false true false)) := by
  have h := g.next (x:=zero) hi rfl
  have eq : Function.update zero i true = patch i false true false := by
    funext a
    by_cases e : a = i <;> simp [patch,zero,e]
  rw [eq,g.start] at h
  exact h

theorem pin_large (hi : On N i) :
    51*p i ≤ g.w (patch i false true false) i := by
  have pos := hi.1
  have h := (g.valid (patch i false true false)).turned i hi (mem_active.mpr ⟨hi,by simp [patch]⟩)
  simpa [w,debt,mem_active,patch,show i-1 ≠ i by omega] using h

/-- One inverse edge works simultaneously for all sites of the new
index. A site is matched when its width at the other end of
this edge reaches the threshold. -/
theorem pin_inverse (ix : Index (nextRoots T hn) N p O)
    (iy : Index (nextRoots T hn) M q Y) (hi : On N i)
    (word : (g.v (patch i false true false)).w = Y.w) :
    ∃ t, On M t ∧ (g.v (patch i false true false)).s i = Y.s t ∧ p i = q t ∧
      O.w = (f.v (patch t false true false)).w ∧
      O.s i = (f.v (patch t false true false)).s t ∧
      ∀ j, On M j →
        52*q j ≤ f.w (patch t false true false) j →
          ∃ a, On N a ∧ ((g.v (patch i false true false)).s a).start = (Y.s j).start := by
  have go := g.pin_step hi
  have bg := (g.valid (patch i false true false)).toOrdered
  have bar := bg.bar _ hi
  rw [word] at bar
  obtain ⟨t,ht,matchY,period⟩ := Pin.locate51_bar iy f.pin_start bar (g.pin_large hi)
  have back := f.pin_step ht
  have zf := (f.valid (patch t false true false)).toOrdered
  have side := go.side
  rw [word,matchY,period] at side
  obtain ⟨word',matchO⟩ := Transport.undo_side side back.side g.rules.selected
  refine ⟨t,ht,matchY,period,word',matchO,?_⟩
  intro j hj
  · intro big
    have other := zf.bar _ hj
    rw [← word'] at other
    obtain ⟨a,ha,same,_⟩ := Pin.locate ix g.pin_start other big
    have moved := Pin.carry go back g.pin_start bg f.pin_start zf word' word
      matchO matchY hi ht ha hj same.symm
    exact ⟨a,ha,by rw [moved]⟩

theorem pin (ix : Index (nextRoots T hn) N p O)
    (iy : Index (nextRoots T hn) M q Y) (hi : On N i)
    (word : (g.v (patch i false true false)).w = Y.w) (hj : On M j)
    (miss : ∀ a, On N a → ((g.v (patch i false true false)).s a).start ≠ (Y.s j).start) :
    ∃ z : State, z j = false ∧ f.w z j < 52*q j := by
  obtain ⟨t,ht,matchY,_,_,_,eq⟩ := g.pin_inverse f ix iy hi word
  have small : f.w (patch t false true false) j < 52*q j := by
    by_contra! big
    obtain ⟨a,ha,st⟩ := eq j hj big
    exact miss _ ha st
  have ne : j ≠ t := by
    rintro rfl
    exact miss i hi (congrArg Span.start matchY)
  exact ⟨_,by simp [patch,ne],small⟩

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/RichStable
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! When a turn preserves both the length and the exterior, it also
preserves the phase test, even for intervals shorter than 52 periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar Rich)
open FreeGroup (invRev)
variable {m n k N i j t d q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I J : Span} {O X : Config m} {s : Finset ℕ}

theorem Front.rich_same (h : Front q d A B I J) (a : Rich F A q I)
    (b : Bar F B q J) (w : I.width = J.width) : Rich F B q J := by
  have st := h.same
  have eq := h.full
  rw [←st] at eq
  have wide := a.width
  obtain ⟨x,_,px,rx,r⟩ := a
  obtain ⟨_,y,c,py,ry⟩ := b
  have same : Match x y I.start q := by
    intro i l u
    have hi : i < I.start+10*q := by omega
    have pre : A[i]? = B[i]? := by
      have z := congrArg (fun v => v[i]?) eq
      simpa only [List.getElem?_take_of_lt hi] using z
    exact Option.some.inj ((rx.at_pos i l (by unfold Span.stop;omega)).symm.trans
      (pre.trans (ry.at_pos i (by omega) (by unfold Span.stop;omega))))
  have ex := eq_of_one same (px.trans py.symm) px.le
  exact ⟨y,c,py,ry,by rw [←ex,← Span.eq st w];exact r⟩

theorem Back.rich_same (h : Back q d A B I J) (a : Rich (nextRoots T hn) A q I)
    (b : Bar (nextRoots T hn) B q J) (w : I.width = J.width) :
    Rich (nextRoots T hn) B q J := by
  have r := rich_mirror (Front.rich_same h (rich_mirror a)
    (b.mirror (D:=Burnside253.Step.withRoots T) rfl) w)
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice b.bound] at r

theorem Reach.rich_untouched (h : Reach T D hn N p O s X) (ix : Index (nextRoots T hn) N p O)
    (hi : On N i) (off : ∀ j ∈ s, j+1 < i ∨ i+1 < j) :
    Rich (nextRoots T hn) X.w (p i) (X.s i) := by
  induction h with
  | base valid => exact ix.rich45 hi
  | @turn s A B j prev hj fresh valid move ih =>
    have old := ih (fun t ht => off t (Finset.mem_insert_of_mem ht))
    rcases off j (Finset.mem_insert_self j s) with lt|lt
    · have f := move.right i hi (by omega)
      apply Back.rich_same f old (valid.bar _ hi)
      have g := Front.gain f
      have l := Front.loss f
      simp only [Span.width_reflect,cost,ne_of_lt lt,↓reduceIte] at g l
      omega
    · have f := move.left i hi (by omega)
      apply f.rich_same old (valid.bar _ hi)
      have g := f.gain
      have l := f.loss
      simp only [cost,ne_of_lt lt,↓reduceIte] at g l
      omega

theorem Cube.rich_unmoved (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    {x : Descending.State} (hi : On N i) (left : i-1 ∉ active N x)
    (right : i+1 ∉ active N x) : Rich (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) := by
  by_cases on : i ∈ active N x
  · have low := (g.valid x).turned i hi on
    simp only [debt,ite_eq_right left,ite_eq_right right,Nat.add_zero] at low
    have mark : g.mark x i 45 := Marked.of_long ((g.valid x).bar _ hi) (by omega)
    obtain ⟨z,c,per,r,m⟩ := mark
    exact ⟨z,c,per,r,by rw [←per] at m; exact m⟩
  apply (g.reach x).rich_untouched ix hi
  intro j hj
  have l : i-1 ≠ j := fun e => left (e.symm ▸ hj)
  have r : i+1 ≠ j := fun e => right (e.symm ▸ hj)
  have c : i ≠ j := fun e => on (e.symm ▸ hj)
  omega

end Burnside253.Paths.Track
end

-- Burnside253/ViewShield
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A tenth power between the last two images in an arbitrary cube
state protects the full 52 periods of the last image. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
variable {m n k d r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {P Q b A B : Wd m} {I J K : Span} {hn : 1 ≤ n}

/-- A bar preceding a separator in the output persists in the input,
including its right blocker. The separator need not be in the input. -/
theorem Square.Side.output_keep_before (ed : Square.Side T D d A B I J)
    (sel : D.Rel = Selection.nextRel T k)
    (e : B = P++ten b++Q) (hb : Selection.Root T k b)
    (endp : (P++ten b).length ≤ J.start)
    (bar : Bar (nextRoots T hn) B r K) (before : K.stop ≤ P.length) :
    Bar (nextRoots T hn) A r K := by
  obtain ⟨L,W,R,a,S,X,G,Y,w,f,_,rfl,rfl,_,st',_⟩ := ed
  obtain ⟨_,_,l,_,_,_,ch,_,lo,_⟩ := w.left_change_plus sel f
  have safe : P.length < l := by
    obtain ⟨u,h⟩ := (frac_iff hb.prim P (ten b) Q).mp ⟨10,List.infix_refl _⟩
    rw [← e] at h
    rw [List.length_append,st'] at endp
    by_contra! cut
    have cur : (nextRoots T w.pos).family.current (lineOf b hb.prim u) := ⟨b,hb,u,rfl⟩
    have impossible := ch.newSide.bound cur h cut (endp.trans lo)
    rw [ten,length_flatten_replicate] at impossible
    exact (lt_irrefl _) impossible
  obtain ⟨⟨wide,closed⟩,x,cx,per,run⟩ := bar
  have protect : Closed (nextRoots T hn) (L++W++R) K.start K.stop := by
    intro y i j cy read lo hi
    have ord := run.order
    have le : l ≤ (X++G++Y).length := ch.newCut.trans (ch.newRead.order.trans ch.newRead.bound)
    have cp := (read.restrict (a:=i) (b:=min j l) le_rfl (by omega) (min_le_left ..)).copy
      ch.same (min_le_right ..) le
    have := closed cy cp lo (by omega)
    omega
  exact ⟨⟨wide,protect⟩,x,cx,per,run.copy (fun i lt => (ch.same i lt).symm)
    (before.trans_lt safe) (ch.oldCut.trans (ch.old.order.trans ch.old.bound))⟩

namespace Track
variable {N i j : ℕ} {p : ℕ → ℕ} {O C Z : Config m}

/-- Reflect the forward side. Its output cut now protects the entire
right-hand image from the separator onwards. -/
theorem Step.output_shield (ed : Step T D hn N p j C Z)
    (sel : D.Rel = Selection.nextRel T k)
    (old : Ordered (nextRoots T hn) N p C) (out : Ordered (nextRoots T hn) N p Z)
    (hi : On N i) (lt : j < i)
    (e : Z.w = P++ten b++Q) (hb : Selection.Root T k b)
    (before : (Z.s j).stop ≤ P.length) (after : (P++ten b).length ≤ (Z.s i).start) :
    ((C.s i).reflect C.w.length) = ((Z.s i).reflect Z.w.length) := by
  have eq : invRev Z.w = invRev Q ++ ten (invRev b) ++ invRev P := by
    simp only [e,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have target := out.bar _ hi
  have survived := (ed.side.mirror sel).output_keep_before sel eq (hb.inverse le_rfl)
    (by simp only [Span.reflect,e,List.length_append,FreeGroup.invRev_length,ten,
          length_flatten_replicate];omega)
    (target.mirror sel) (by
      rw [Span.end_refl target.bound,e,List.length_append,FreeGroup.invRev_length]
      omega)
  exact (((old.bar _ hi).mirror sel).inject survived (ed.right _ hi lt).same).1

namespace Cube
variable (g : Cube T D hn N p O) {x : Descending.State}

/-- The penultimate turn can be undone without any loss at the final
site. No conditions on the other bits, including the last bit. -/
theorem view_shield (ix : Index (nextRoots T hn) N p O) (last : On N N) (hj : On N j) (near : j+1 = N)
    (e : (g.v x).w = P++ten b++Q) (hb : Selection.Root T k b)
    (before : ((g.v x).s j).stop ≤ P.length)
    (after : (P++ten b).length ≤ ((g.v x).s N).start) :
    Square.Rich (nextRoots T hn) (g.v x).w (p N) ((g.v x).s N) := by
  have full (y : Descending.State) (off : y j = false) :
      Square.Rich (nextRoots T hn) (g.v y).w (p N) ((g.v y).s N) := by
    have left : N-1 ∉ active N y := by rw [show N-1=j by omega];simp [off]
    have right : N+1 ∉ active N y := fun h => by have := (mem_active.mp h).1.2;omega
    exact g.rich_unmoved ix last left right
  cases bit : x j with
  | false => exact full x bit
  | true =>
    have ed := g.pair hj x
    rw [← bit,Function.update_eq_self] at ed
    have shield := ed.output_shield g.rules.selected (g.valid _).toOrdered (g.valid x).toOrdered
      last (by omega) e hb before after
    have width := congrArg Span.width shield
    simp only [Span.width_reflect] at width
    exact Back.rich_same (ed.right _ last (by omega)) (full _ (Function.update_self ..)) ((g.valid x).bar _ last) width

end Cube
end Track
end Burnside253.Paths
end
