module
public import Stage32
public import Stage36
public import Stage40
public import Stage41
public import Stage42
public import Stage43

@[expose] public section

-- Burnside253/SideFaceClipBound
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Each clip contains at most one complete mark. Between the two clips
at most one additional mark survives, since the beginnings of two such
marks would provide a clear pair of separators. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
variable {m n k c d s b e i j l r t u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {P Q a F G W X U Z : Wd m}

theorem GridSlice.soft_clip (sl : GridSlice Z Y.w c s d)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W) (eq : Y.w = F++ten W++G)
    (hi : d ≤ F.length+10*W.length)
    (left : c ≤ b) (right : e ≤ d) (mk : Marks.marked (nextRoots T one).family Z l r)
    (start : l ≤ s+(b-c)) (endp : s+(e-c) ≤ r) :
    (mark.sheet F.length).whole b e ≤ 1 := by
  let H := mark.sheet F.length
  change H.whole b e ≤ 1
  by_contra! two
  unfold Grid.whole at two
  have first := ((H.contains_iff (a:=b) (b:=e) (i:=H.starts b)).mpr
    ⟨le_rfl,by omega⟩).2.1
  have last := ((H.contains_iff (a:=b) (b:=e) (i:=H.starts b+1)).mpr
    ⟨by omega,by omega⟩).2.2
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  exact sl.soft_blocked mark hw eq hi (left.trans first) (last.trans right)
    data.current data.run.toReads
    (start.trans (Nat.add_le_add_left (Nat.sub_le_sub_right first _) _))
    ((Nat.add_le_add_left (Nat.sub_le_sub_right last _) _).trans endp)

theorem GridSlice.soft_either (sl : GridSlice O.w Y.w c s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-c) ≤ U.length)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W) (eq : Y.w = F++ten W++G)
    (hi : d ≤ F.length+10*W.length)
    (left : c ≤ b) (right : e ≤ d) (mk : eitherMark (nextRoots T one) O.w X l r)
    (start : l ≤ s+(b-c)) (endp : s+(e-c) ≤ r) :
    (mark.sheet F.length).whole b e ≤ 1 := by
  rcases mk with m|m
  · exact sl.soft_clip mark hw eq hi left right m start endp
  have back := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src sl.order le_rfl fit
  exact back.soft_clip mark hw eq hi left right m start endp

theorem GridSlice.soft_separator (sl : GridSlice O.w Y.w c s d)
    (mark : CyclicMark T one W a P Q i) (eq : Y.w = F++ten W++G)
    (hi : d ≤ F.length+10*W.length)
    (left : c ≤ (mark.sheet F.length).lo j) (right : (mark.sheet F.length).hi j ≤ d) :
    ∃ x, (nextRoots T one).family.current x ∧ x.p = a.length ∧
      Reads O.w x (s+((mark.sheet F.length).lo j-c))
        (s+((mark.sheet F.length).lo j-c)+10*x.p) := by
  have bound : F.length+i+j*W.length+P.length ≤ F.length+10*W.length := right.trans hi
  obtain ⟨y,cy,len,rd⟩ := mark.mark_gate (r:=j) eq bound
  change Reads Y.w y ((mark.sheet F.length).lo j)
    ((mark.sheet F.length).lo j+10*a.length) at rd
  change (mark.sheet F.length).lo j+10*a.length = (mark.sheet F.length).lo j+10*y.p at len
  have width : 10*a.length ≤ (mark.sheet F.length).width := mark.start
  unfold Grid.hi at right
  obtain ⟨x,cx,px,rx⟩ := sl.flip.transfer cy rd left (by omega)
  rw [show s+((mark.sheet F.length).lo j+10*a.length-c)=
    s+((mark.sheet F.length).lo j-c)+10*x.p by omega] at rx
  exact ⟨x,cx,by omega,rx⟩

namespace ArmClips
variable (clips : ArmClips (nextRoots T one) O.w X c s d b e)
    (sl : GridSlice O.w Y.w c s d)
    (mark : CyclicMark T one W a P Q i) (eq : Y.w = F++ten W++G)
    (hi : d ≤ F.length+10*W.length)
include clips sl mark eq hi

theorem edges (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-c) ≤ U.length)
    (hw : Primitive W) :
    (mark.sheet F.length).whole c b ≤ 1 ∧ (mark.sheet F.length).whole e d ≤ 1 := by
  constructor
  · rcases clips.out.1.eq_or_lt with rfl|lt
    · rw [Grid.empty];omega
    obtain ⟨l,r,mk,start,endp⟩ := clips.left lt
    exact sl.soft_either pre src fit mark hw eq hi le_rfl clips.out.2 mk (by omega) endp
  · rcases clips.inn.2.eq_or_lt with rfl|lt
    · rw [Grid.empty];omega
    obtain ⟨l,r,mk,start,endp⟩ := clips.right lt
    exact sl.soft_either pre src fit mark hw eq hi clips.inn.1 le_rfl mk start endp

theorem middle (pair : PairClear (nextRoots T one) O.w s (s+(d-c))
    (eitherMark (nextRoots T one) O.w X)) :
    (mark.sheet F.length).whole b e ≤ 1 := by
  let H := mark.sheet F.length
  change H.whole b e ≤ 1
  by_contra! two
  unfold Grid.whole at two
  obtain ⟨_,l₁,r₁⟩ := (H.contains_iff (a:=b) (b:=e) (i:=H.starts b)).mpr
    ⟨le_rfl,by omega⟩
  obtain ⟨_,l₂,r₂⟩ := (H.contains_iff (a:=b) (b:=e) (i:=H.starts b+1)).mpr
    ⟨by omega,by omega⟩
  obtain ⟨x,cx,px,rx⟩ := sl.soft_separator mark eq hi (clips.out.1.trans l₁) (r₁.trans clips.inn.2)
  obtain ⟨y,cy,py,ry⟩ := sl.soft_separator mark eq hi (clips.out.1.trans l₂) (r₂.trans clips.inn.2)
  change Reads O.w x (s+(H.lo (H.starts b)-c)) (s+(H.lo (H.starts b)-c)+10*x.p) at rx
  change Reads O.w y (s+(H.lo (H.starts b+1)-c)) (s+(H.lo (H.starts b+1)-c)+10*y.p) at ry
  have wide : 10*a.length ≤ H.width := mark.start
  have adj := next_cell H (H.starts b)
  have cb := clips.out.1
  have ed := clips.inn.2
  have pos := x.pos
  unfold Grid.hi at adj r₂
  obtain ⟨u,v,mk,early,late⟩ := pair x y _ _ cx cy (by omega) (by omega) (by omega) rx ry
  rcases clips.cover (by omega) _ _ mk with l|r <;> omega

end ArmClips
end Burnside253.Paths.Track
end

-- Burnside253/SideFaceClipCount
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Equality in the clipped capacity estimates. A nonempty inner clip
realizes its maximum on an actual mark. With no inner clip, equality
leaves the last complete mark untouched in both lists. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k c d s b e i j N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {P Q a F G W X U Z : Wd m} {H : Grid}

structure ClipCount (D : Roots (Fin m × Bool)) (O X : Wd m)
    (c s d b e : ℕ) (H : Grid) : Prop where
  outer : H.whole c b ≤ 1
  inner : H.whole e d ≤ 1
  middle : H.whole b e ≤ 1
  four : H.whole c d ≤ H.whole c b + 4
  two : e = d → H.whole c d ≤ H.whole c b + 2
  tightFour : H.whole c d = H.whole c b + 4 →
    H.lo (H.ends d-2) < e ∧ e < H.hi (H.ends d-2) ∧ e ≤ H.lo (H.ends d-1) ∧
    ∃ i j, eitherMark D O X i j ∧ i ≤ s+(e-c) ∧ s+(d-c) ≤ j
  tightTwo : e = d → H.whole c d = H.whole c b + 2 →
    ∀ i j, eitherMark D O X i j →
      j ≤ s+(H.lo (H.ends d-1)-c) ∨ s+(H.hi (H.ends d-1)-c) ≤ i

theorem ArmClips.count (clips : ArmClips D O.w X c s d b e)
    (outer : H.whole c b ≤ 1)
    (inner : H.whole e d ≤ 1)
    (middle : H.whole b e ≤ 1) : ClipCount D O.w X c s d b e H := by
  have front := H.one_cut c b d
  have back := H.one_cut b e d
  have cb := clips.out.1
  have bd := clips.out.2
  have ce := clips.inn.1
  have ed := clips.inn.2
  refine ⟨outer,inner,middle,by omega,?_,?_,?_⟩
  · intro empty
    rw [empty] at middle
    omega
  · intro tight
    have one : H.whole e d = 1 := by omega
    have ed' : e < d := by
      rcases ed.eq_or_lt with eq|lt
      · rw [eq,Grid.empty] at one;omega
      exact lt
    have split : H.Split b e d := by
      have be : b ≤ e := by
        by_contra! bad
        have := H.starts_mono bad.le
        unfold Grid.whole at *
        omega
      exact (H.cut_eq be ed).mp (by omega)
    have through := H.split_iff.mp split
    have idx : H.ends e = H.ends d-2 := by
      unfold Grid.whole at one
      have := H.starts_le_ends_add_one e
      omega
    have lt : H.ends d-2 < H.starts e := by omega
    obtain ⟨ok,left⟩ := H.starts_spec.mp lt
    have right : e < H.hi (H.ends d-2) := by
      by_contra! bad
      have := H.ends_spec.mpr ⟨ok,bad⟩
      omega
    have last : e ≤ H.lo (H.ends d-1) :=
      ((H.contains_iff (a:=e) (b:=d) (i:=H.ends d-1)).mpr
        (by unfold Grid.whole at one;constructor <;> omega)).2.1
    exact ⟨left,right,last,clips.right ed'⟩
  · intro empty tight i j mk
    have place : H.starts b ≤ H.ends d-1 := by
      have := H.starts_le_ends_add_one b
      unfold Grid.whole at tight
      omega
    have interval := (H.contains_iff (a:=b) (b:=d) (i:=H.ends d-1)).mpr
      ⟨place,by unfold Grid.whole at tight;omega⟩
    have separate : b < e := by
      have := H.pos
      unfold Grid.hi at interval
      omega
    rcases clips.cover separate _ _ mk with start|stop
    · exact .inl (start.trans (Nat.add_le_add_left (Nat.sub_le_sub_right interval.2.1 c) _))
    exact .inr (le_trans (Nat.add_le_add_left (Nat.sub_le_sub_right
      (interval.2.2.trans empty.ge) c) s) stop)

/-- The hypotheses are local to this arm. The mark relation is the union
of the two actual lists. -/
theorem GridSlice.clipped (sl : GridSlice O.w Y.w c s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-c) ≤ U.length)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W)
    (pair : PairClear (nextRoots T one) O.w s (s+(d-c))
      (eitherMark (nextRoots T one) O.w X)) :
    ∃ b e, ArmClips (nextRoots T one) O.w X c s d b e ∧
      ClipCount (nextRoots T one) O.w X c s d b e (mark.sheet F.length) := by
  obtain ⟨b,e,clips⟩ := sl.arm_clips pre src fit stream eq lo hi
  obtain ⟨out,inn⟩ := clips.edges sl mark eq hi pre src fit hw
  exact ⟨b,e,clips,clips.count out inn (clips.middle sl mark eq hi pair)⟩

theorem Records.clipped [Burnside253.Paths.Hub.Stable T] {p : ℕ → ℕ} {g : Cube T (withRoots T) one N p O} {A : Chain}
    (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ t, live A t → (entry A t).tie = g.priority listCode t)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (on : j ∈ active N (Incoming.solve A n)) (early : (O.s j).start ≤ s)
    (sl : GridSlice O.w Y.w c s d) (fit : s+(d-c) ≤ U.length)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W) :
    ∃ b e, ArmClips (nextRoots T one) O.w X c s d b e ∧
      ClipCount (nextRoots T one) O.w X c s d b e (mark.sheet F.length) := by
  have clear := h.clear_left ix tg fixed pre src on early
  exact sl.clipped pre src fit stream eq lo hi mark hw
    (fun y z a b cy cz l m r => clear y z a b cy cz l m (r.trans fit))

end Burnside253.Paths.Track
end

-- Burnside253/SideFaceClipReader
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A clipped arm that realizes a nontrivial inner trim gives a reader
of the input or of the fixed operand. The external trim is a literal
terminal reading and participates in the two-end estimate. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Windows.Terminal (endOK)
variable {m n k c d s b e i j l r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {P Q a F G W X U Z : Wd m}

private theorem outer_read (sl : GridSlice Z Y.w c s d)
    (mk : Marks.marked D.family Z l r) (lo : l ≤ s) (hi : s+(b-c) ≤ r)
    (cb : c ≤ b) (bd : b ≤ d) :
    ∃ y, D.family.current y ∧ Reads Y.w y c b := by
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  have rd := data.run.toReads.restrict lo (by omega) hi
  obtain ⟨y,cy,_,read⟩ := sl.transfer data.current rd le_rfl (by omega)
  rw [Nat.sub_self,Nat.add_zero,Nat.add_sub_cancel_left,Nat.add_sub_of_le cb] at read
  exact ⟨y,cy,read⟩

theorem ArmClips.outer_reading (clips : ArmClips D O.w X c s d b e)
    (sl : GridSlice O.w Y.w c s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-c) ≤ U.length) (vis : c < b) :
    ∃ y, D.family.current y ∧ Reads Y.w y c b := by
  obtain ⟨u,v,mk,early,late⟩ := clips.left vis
  rcases mk with m|m
  · exact outer_read sl m early late clips.out.1 clips.out.2
  have sub := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src sl.order le_rfl fit
  exact outer_read sub m early late clips.out.1 clips.out.2

theorem ArmClips.terminal (clips : ArmClips (nextRoots T one) O.w X F.length s d b e)
    (sl : GridSlice O.w Y.w F.length s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-F.length) ≤ U.length)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W) (eq : Y.w = F++ten W++G)
    (hi : d ≤ F.length+10*W.length) :
    endOK i W.length P.length a.length (b-F.length) := by
  rcases clips.out.1.eq_or_lt with h|lt
  · intro bad
    have := mark.mark_pos
    omega
  obtain ⟨y,cy,rd⟩ := clips.outer_reading sl pre src fit lt
  exact mark.leftOK hw eq y cy _ (clips.out.2.trans hi) rd

private theorem inner_read (sl : GridSlice Z Y.w c s d)
    (mk : Marks.marked (nextRoots T one).family Z l r) (lo : s < l) (hi : l < U.length)
    (fit : U.length = s+(d-c)) (endp : U.length ≤ r)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (low : F.length ≤ c) (high : d ≤ F.length+10*W.length) :
    ArmReader T one Z U := by
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  have rd := data.run.toReads.restrict (a:=z.start) (b:=U.length) le_rfl hi.le endp
  obtain ⟨y,cy,py,read⟩ := sl.transfer data.current rd lo.le fit.le
  have order := sl.order
  have bound := stream_short (c:=12) st.short eq cy read (by omega) (by omega)
  have beyond := sl.clean_remainder st eq low high data lo.le fit.le endp
  exact ⟨_,_,_,data.current,data.run.toReads,hi,by omega,.inl beyond.le,by have := data.long;omega⟩

theorem ArmClips.reader (clips : ArmClips (nextRoots T one) O.w X c s d b e)
    (sl : GridSlice O.w Y.w c s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : U.length = s+(d-c))
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (low : F.length ≤ c) (high : d ≤ F.length+10*W.length)
    (notAll : b < d) (inner : e < d) :
    ArmReader T one O.w U ∨ ArmReader T one X U := by
  obtain ⟨u,v,mk,early,late⟩ := clips.right inner
  have ce := clips.inn.1
  have strong : s < u := lt_of_not_ge (fun le =>
    notAll.ne (clips.early _ _ mk le (by have := clips.out.1;omega)))
  rcases mk with m|m
  · exact .inl (inner_read sl m strong (by omega) fit (fit.le.trans late) st eq low high)
  have sub := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src sl.order le_rfl fit.ge
  exact .inr (inner_read sub m strong (by omega) fit (fit.le.trans late) st eq low high)

/-- In the absence of both kinds of reader, the two-cell estimate holds
even if a single site covers the entire arm. -/
theorem ClipCount.no_reader {mark : CyclicMark T one W a P Q i} (count : ClipCount (nextRoots T one) O.w X c s d b e
      (mark.sheet F.length))
    (clips : ArmClips (nextRoots T one) O.w X c s d b e)
    (sl : GridSlice O.w Y.w c s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : U.length = s+(d-c))
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (low : F.length ≤ c) (high : d ≤ F.length+10*W.length)
    (old : ¬ArmReader T one O.w U) (fixed : ¬ArmReader T one X U) :
    (mark.sheet F.length).whole c d ≤ (mark.sheet F.length).whole c b + 2 := by
  rcases clips.out.2.eq_or_lt with h|lt
  · rw [h];omega
  rcases clips.inn.2.eq_or_lt with h|le
  · exact count.two h
  exact ((clips.reader sl pre src fit st eq low high lt le).elim old fixed).elim

end Burnside253.Paths.Track
end

-- Burnside253/SideFaceClipEnds
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Terminal contributions of the two arms can be computed in their
own orientations without changing either grid or the chosen phase. -/
namespace Burnside253.Windows.Terminal
variable {q q' h v w ρ b e : ℕ}

theorem first_only (pos : 0 < w) (fit : w ≤ v) (big : 10*ρ ≤ w)
    (side : endOK h v w ρ (b-q))
    (yes : 0 < (grid q h v w pos fit).whole q b) :
    h+w < v+2*ρ ∧ (grid q h v w pos fit).whole q b ≤ 1 := by
  let H := grid q h v w pos fit
  change 0 < H.whole q b at yes
  have first := (H.ends_spec.mp (show 0 < H.ends b by unfold Grid.whole at yes;omega)).2
  change q+h+0*v+w ≤ b at first
  obtain ⟨edge,len⟩ := side (by omega)
  refine ⟨edge,?_⟩
  change H.whole q b ≤ 1
  by_contra! bad
  have second := (H.ends_spec.mp (show 1 < H.ends b by unfold Grid.whole at bad;omega)).2
  change q+h+1*v+w ≤ b at second
  omega

theorem opposite_ends (phase : h < v) (pos : 0 < w) (fit : w ≤ v) (big : 10*ρ ≤ w)
    (left : endOK h v w ρ (b-q)) (right : endOK (back h v w) v w ρ (e-q')) :
    (grid q h v w pos fit).whole q b +
      (grid q' (back h v w) v w pos fit).whole q' e ≤ 1 + delta h v w := by
  by_cases lo : 0 < (grid q h v w pos fit).whole q b
  · obtain ⟨hl,cl⟩ := first_only pos fit big left lo
    by_cases ro : 0 < (grid q' (back h v w) v w pos fit).whole q' e
    · obtain ⟨hr,cr⟩ := first_only pos fit big right ro
      by_cases nine : delta h v w = 0
      · have := partial_sum phase pos fit nine
        omega
      omega
    omega
  by_cases ro : 0 < (grid q' (back h v w) v w pos fit).whole q' e
  · have := first_only pos fit big right ro
    omega
  omega
end Burnside253.Windows.Terminal

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Windows.Terminal (endOK)
open FreeGroup (invRev)
variable {m n k b e r t i u v s s' d d' : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O O' Y Y' : Config m} {P Q a F G W X U X' V : Wd m}

/-- Both sides may be active flanks, exterior clips, or empty. -/
theorem Hub.CyclicMark.end_sum (mark : CyclicMark T one W a P Q i)
    (left : endOK i W.length P.length a.length (b-r))
    (right : endOK (Terminal.back i W.length P.length) (invRev W).length
      (invRev P).length (invRev a).length (e-t)) :
    (mark.sheet r).whole r b + (mark.rev.sheet t).whole t e ≤
      1 + Terminal.delta i W.length P.length := by
  simp only [FreeGroup.invRev_length] at right
  have both := Terminal.opposite_ends mark.phase mark.mark_pos mark.mark_fit mark.start left right
  simpa only [CyclicMark.sheet,Terminal.grid,FreeGroup.invRev_length] using both

theorem Track.ArmClips.end_sum
    (left : ArmClips (nextRoots T one) O.w X F.length s d b u)
    (right : ArmClips (nextRoots T one) O'.w X' (invRev G).length s' d' e v)
    (sl : GridSlice O.w Y.w F.length s d)
    (sr : GridSlice O'.w Y'.w (invRev G).length s' d')
    (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-F.length) ≤ U.length)
    (pre' : V <+: X') (src' : V <+: O'.w) (fit' : s'+(d'-(invRev G).length) ≤ V.length)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W)
    (eq : Y.w = F++ten W++G) (rev : Y'.w = invRev Y.w)
    (hi : d ≤ F.length+10*W.length) (hi' : d' ≤ G.length+10*W.length) :
    (mark.sheet F.length).whole F.length b +
      (mark.rev.sheet (invRev G).length).whole (invRev G).length e ≤
      1 + Terminal.delta i W.length P.length := by
  have word : Y'.w = invRev G++ten (invRev W)++invRev F := by
    simp only [rev,eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  exact mark.end_sum (left.terminal sl pre src fit mark hw eq hi)
    (right.terminal sr pre' src' fit' mark.rev (S41.primitive_invRev hw) word
      (by rwa [FreeGroup.invRev_length,FreeGroup.invRev_length]))

end Burnside253.Paths
end

-- Burnside253/SoftRawShield
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A right boundary consisting of a triangle side and a tracked
maximal image cuts off every reading that starts to its left. In
particular this applies to partial readings without maximality. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k l r t s c R p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {F G W A : Wd m} {x : Line (Fin m × Bool)} {I : Span}

/-- Stopping at a maximal bar costs strictly less than eleven periods
of the entering line. The two periods need not be equal. -/
theorem raw_overlap (bar : Bar D A p I) (cx : D.family.current x)
    (rd : Reads A x l r) (early : l < I.start) : r < I.start+11*x.p := by
  obtain ⟨large,y,cy,rfl,run⟩ := bar
  by_contra! long
  have ne : x ≠ y := by
    rintro rfl
    exact run.left (I.start-1) (by omega) (rd.at_pos _ (by omega) (by have := x.pos;omega))
  have agree := rd.common run.toReads (l:=I.start) (r:=min r I.stop)
    early.le le_rfl (min_le_left _ _) (min_le_right _ _)
  have one := (overlap cx cy ne agree).1
  have two := (overlap cy cx ne.symm agree.symm).1
  have past : r < I.stop := by
    by_contra! bad
    exact early.ne (large.2 cx rd early.le bad).1
  rw [min_eq_left past.le] at one
  omega

/-- A single endpoint costs at most ten periods on the absorbed side
and eleven in the overlap, with both bounds strict. -/
theorem Far.stop (far : Far T one A t) (cx : (nextRoots T one).family.current x)
    (rd : Reads A x l r) (early : l < t) : r < t+21*x.p := by
  obtain ⟨I,q,bar,le,side⟩ := far
  have overlap' := raw_overlap bar cx rd (early.trans_le le)
  obtain ⟨y,cy,per,back⟩ := reverse_read cx rd
  have fit := rd.bound
  by_cases short : r < t
  · omega
  have mid := back.restrict (a:=A.length-min I.start r) (b:=A.length-t)
    (by omega) (by omega) (by omega)
  have length := side.bound cy mid (by omega) le_rfl
  omega

/-- A stream reading followed by a real right boundary is strictly
shorter than 33 periods from its starting position in the copy. -/
theorem GridSlice.raw_bound (sl : GridSlice O.w Y.w c s R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (low : F.length ≤ c) (hi : R ≤ F.length+10*W.length)
    (far : Far T one O.w (s+(R-c)))
    (cx : (nextRoots T one).family.current x) (rd : Reads O.w x l r)
    (left : s ≤ l) (right : l < s+(R-c)) : r < l+33*x.p := by
  have past := far.stop cx rd right
  let a := min r (s+(R-c))
  have part := rd.restrict (a:=l) (b:=a) le_rfl (le_min rd.order right.le) (min_le_left _ _)
  obtain ⟨y,cy,per,ry⟩ := sl.transfer cx part left (min_le_right _ _)
  have order := sl.order
  have length := stream_short (c:=12) st.short eq cy ry (by omega) (by unfold a;omega)
  unfold a at length
  omega

/-- The other case is an exposed copy up to the end of the window.
Any long mark starting inside the copy must cross that end. -/
theorem GridSlice.raw_exit (sl : GridSlice O.w Y.w c s R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (low : F.length ≤ c) (hi : R ≤ F.length+10*W.length)
    (mk : Marks.marked (nextRoots T one).family O.w l r) (start : s ≤ l) :
    s+(R-c) < r := by
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  by_contra! stop
  obtain ⟨y,cy,per,read⟩ := sl.transfer data.current data.run.toReads start stop
  have := sl.order
  have length := stream_short (c:=12) st.short eq cy read (by omega) (by omega)
  have := data.long
  omega

end Burnside253.Paths.Track
end

-- Burnside253/SoftRawExclude
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A clip in the original word cannot reach the inner edge of an arm
with two marks. Both physical positions of the far end are allowed. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k i j s d R b e l r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {F G W a P Q X U : Wd m}

/-- When the entire window is copied, three further complete marks
remain after the inner edge of an arm containing at most five. -/
theorem ClipCount.behind {mark : CyclicMark T one W a P Q i}
    (count : ClipCount (nextRoots T one) O.w X F.length s d b e (mark.sheet F.length)) :
    3 ≤ (mark.sheet F.length).whole d (F.length+10*W.length) := by
  have four := count.four
  have one := count.outer
  have sum := (mark.sheet F.length).one_cut F.length d (F.length+10*W.length)
  have total : (mark.sheet F.length).whole F.length (F.length+10*W.length) =
      9 + Terminal.delta i W.length P.length :=
    Terminal.total mark.phase mark.mark_pos mark.mark_fit
  omega

/-- Stronger than forbidding an inner clip: no old mark even starts
on the specified arm (including its outer endpoint). -/
theorem ClipCount.no_start {mark : CyclicMark T one W a P Q i}
    (count : ClipCount (nextRoots T one) O.w X F.length s d b e (mark.sheet F.length))
    (sl : GridSlice O.w Y.w F.length s R)
    (fit : U.length = s+(d-F.length)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G) (hw : Primitive W)
    (hi : R ≤ F.length+10*W.length)
    (far : R=F.length+10*W.length ∨ Far T one O.w (s+(R-F.length)))
    (mk : Marks.marked (nextRoots T one).family O.w l r)
    (start : s ≤ l) (early : l < U.length) : False := by
  rcases far with window|wall
  · have late := sl.raw_exit st eq le_rfl hi mk start
    have small := sl.soft_clip mark hw eq hi (b:=d) (e:=R)
      (by omega) le_rfl mk (by omega) late.le
    rw [window] at small
    have := count.behind
    omega
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  have small := sl.raw_bound st eq le_rfl hi wall data.current data.run.toReads start (by omega)
  have := data.long
  omega

/-- A mark crossing the arm from the outside would contain both
whole cells. Equality of its right endpoint with the edge is forbidden. -/
theorem ClipCount.exclude {mark : CyclicMark T one W a P Q i}
    (count : ClipCount (nextRoots T one) O.w X F.length s d b e (mark.sheet F.length))
    (sl : GridSlice O.w Y.w F.length s R)
    (fit : U.length = s+(d-F.length)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G) (hw : Primitive W)
    (hi : R ≤ F.length+10*W.length)
    (far : R=F.length+10*W.length ∨ Far T one O.w (s+(R-F.length)))
    (two : 2 ≤ (mark.sheet F.length).whole F.length d)
    (mk : Marks.marked (nextRoots T one).family O.w l r)
    (early : l < U.length) : r < U.length := by
  by_contra! endp
  rcases le_total l s with before|start
  · have small := sl.soft_clip mark hw eq hi le_rfl le mk
      (before.trans (Nat.le_add_right _ _)) (fit.ge.trans endp)
    omega
  exact count.no_start sl fit le st eq hw hi far mk start early

/-- Inside the common arm a reader on the operand has less than twelve
periods before the edge. Its full mark necessarily extends past it. -/
theorem GridSlice.raw_reader (sl : GridSlice O.w Y.w F.length s R)
    (pre : U <+: X) (src : U <+: O.w)
    (fit : U.length = s+(d-F.length)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (hi : R ≤ F.length+10*W.length)
    (mk : Marks.marked (nextRoots T one).family X l r)
    (start : s ≤ l) (early : l < U.length) (endp : U.length ≤ r) :
    U.length < r ∧ ArmReader T one X U := by
  have sub := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src (by omega : F.length ≤ d) le fit.ge
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  have rd := data.run.toReads.restrict (a:=z.start) (b:=U.length) le_rfl early.le endp
  obtain ⟨y,cy,py,read⟩ := sub.transfer data.current rd start fit.le
  have bound := stream_short (c:=12) st.short eq cy read (by omega) (by omega)
  have long := data.long
  have beyond := sub.clean_remainder st eq le_rfl (le.trans hi) data start fit.le endp
  exact ⟨by omega,_,_,_,data.current,data.run.toReads,early,by omega,.inl beyond.le,by omega⟩

end Burnside253.Paths.Track
end

-- Burnside253/SoftRaw
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Raw edge of a clipped arm. At two whole cells the inner clip
can only come from the operand. At capacity it starts in the
penultimate cell and runs strictly past the inherited prefix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k c d s b e i j R N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {P Q a F G W X U Z : Wd m} {H : Grid}

/-- Positions of cells are output positions. An input mark originating
at output position e starts at position s + (e - c) in the operand. -/
structure RawClip (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (O X U : Wd m) (c s d b e : ℕ) (H : Grid) : Prop where
  noStart : ∀ l r, Marks.marked (nextRoots T one).family O l r →
    s ≤ l → l < U.length → False
  exclude : 2 ≤ H.whole c d → ∀ l r, Marks.marked (nextRoots T one).family O l r →
    l < U.length → r < U.length
  inner : 2 ≤ H.whole c d → e < d →
    ∃ r, Marks.marked (nextRoots T one).family X (s+(e-c)) r ∧
      U.length < r ∧ ArmReader T one X U
  quiet : ¬ArmReader T one X U → 2 ≤ H.whole c d → e=d
  two : ¬ArmReader T one X U → H.whole c d ≤ H.whole c b+2
  tightTwo : ¬ArmReader T one X U → H.whole c d = H.whole c b + 2 →
    ∀ l r, eitherMark (nextRoots T one) O X l r →
      r ≤ s+(H.lo (H.ends d-1)-c) ∨ s+(H.hi (H.ends d-1)-c) ≤ l
  tightFour : H.whole c d = H.whole c b + 4 →
    H.lo (H.ends d-2) < e ∧ e < H.hi (H.ends d-2) ∧ e ≤ H.lo (H.ends d-1) ∧
    ∃ r, Marks.marked (nextRoots T one).family X (s+(e-c)) r ∧
      U.length < r ∧ ArmReader T one X U

theorem ClipCount.raw {mark : CyclicMark T one W a P Q i}
    (count : ClipCount (nextRoots T one) O.w X F.length s d b e (mark.sheet F.length))
    (clips : ArmClips (nextRoots T one) O.w X F.length s d b e)
    (sl : GridSlice O.w Y.w F.length s R) (pre : U <+: X) (src : U <+: O.w)
    (fit : U.length = s+(d-F.length)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G) (hw : Primitive W)
    (hi : R ≤ F.length+10*W.length)
    (far : R=F.length+10*W.length ∨ Far T one O.w (s+(R-F.length))) :
    RawClip T one O.w X U F.length s d b e (mark.sheet F.length) := by
  have inner (two : 2 ≤ (mark.sheet F.length).whole F.length d) (inn : e < d) :
      ∃ r, Marks.marked (nextRoots T one).family X (s+(e-F.length)) r ∧
        U.length < r ∧ ArmReader T one X U := by
    have strict : F.length < e := by
      rcases clips.inn.1.eq_or_lt with h|lt
      · have := count.inner
        rw [←h] at this
        omega
      exact lt
    obtain ⟨u,v,mk,early,late⟩ := clips.right inn
    have exactStart : u = s+(e-F.length) :=
      le_antisymm early (le_of_not_gt (fun bad => strict.ne' (clips.late _ _ mk late bad)))
    subst u
    have before : s+(e-F.length) < U.length := by omega
    rcases mk with old|operand
    · have lt := count.exclude sl fit le st eq hw hi far two old before
      omega
    exact ⟨v,operand,sl.raw_reader pre src fit le st eq hi operand (Nat.le_add_right _ _)
      before (fit.le.trans late)⟩
  have quiet (no : ¬ArmReader T one X U)
      (two : 2 ≤ (mark.sheet F.length).whole F.length d) : e = d := by
    rcases clips.inn.2.eq_or_lt with h|lt
    · exact h
    obtain ⟨_,_,_,reader⟩ := inner two lt
    exact False.elim (no reader)
  refine ⟨fun _ _ => count.no_start sl fit le st eq hw hi far,
    fun h _ _ => count.exclude sl fit le st eq hw hi far h,
    inner,quiet,?_,?_,?_⟩
  · intro no
    by_cases two : 2 ≤ (mark.sheet F.length).whole F.length d
    · exact count.two (quiet no two)
    omega
  · intro no tight
    exact count.tightTwo (quiet no (by omega)) tight
  · intro tight
    obtain ⟨h₁,h₂,h₃,_⟩ := count.tightFour tight
    have ed : e < d := by
      rcases clips.inn.2.eq_or_lt with h|lt
      · have := count.two h
        omega
      exact lt
    exact ⟨h₁,h₂,h₃,inner (by omega) ed⟩

/-- The arm and its extension to the opposite visible limit are
measured from a common point, and retain the same old coordinate. -/
theorem GridSlice.raw_cut (sl : GridSlice X Z c s R) (lo : c ≤ d) (le : d ≤ R) :
    GridSlice X Z c s d :=
  ⟨lo,le.trans sl.bound,(Nat.add_le_add_left (Nat.sub_le_sub_right le c) _).trans sl.oldBound,
    fun t lt => sl.copy t (lt.trans_le (Nat.sub_le_sub_right le c))⟩

theorem Records.raw [Burnside253.Paths.Hub.Stable T] {p : ℕ → ℕ} {g : Cube T (withRoots T) one N p O} {A : Chain}
    (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ t, live A t → (entry A t).tie = g.priority listCode t)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (on : j ∈ active N (Incoming.solve A n)) (early : (O.s j).start ≤ s)
    (sl : GridSlice O.w Y.w F.length s R) (fit : U.length = s+(d-F.length))
    (lo : F.length ≤ d) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W)
    (hi : R ≤ F.length+10*W.length)
    (far : R=F.length+10*W.length ∨ Far T one O.w (s+(R-F.length))) :
    ∃ b e, ArmClips (nextRoots T one) O.w X F.length s d b e ∧
      ClipCount (nextRoots T one) O.w X F.length s d b e (mark.sheet F.length) ∧
      RawClip T one O.w X U F.length s d b e (mark.sheet F.length) := by
  have stream : Stream32 T one W := by
    intro a root P pw pa long mark
    have := st root pw pa
    omega
  obtain ⟨b,e,clips,count⟩ := h.clipped ix tg fixed pre src on early (sl.raw_cut lo le)
    fit.ge stream eq le_rfl (le.trans hi) mark hw
  exact ⟨b,e,clips,count,count.raw clips sl pre src fit le st eq hw hi far⟩

end Burnside253.Paths.Track
end

-- Burnside253/SoftOne
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! A visible inherited arm followed by a complete mark. The source
coordinates are s through s+(d-c). If the far endpoint is not protected,
three complete marks in the visible middle suffice. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)

variable {m n k i j c d s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m}
    {X Z W F G P Q U M V a x y E L R b D J K : Wd m}

def OneWindow (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (U M V : Wd m) : Prop :=
  ∃ (O Y : Config m) (c s d : ℕ) (F W G a P Q : Wd m) (i : ℕ)
    (mark : CyclicMark T one W a P Q i),
      GridSlice O.w Y.w c s d ∧ O.w=U++M++V ∧ Y.w=F++ten W++G ∧
      Primitive W ∧ Stream12 T one W ∧ F.length ≤ c ∧ d ≤ F.length+10*W.length ∧
      s ≤ U.length ∧ s+(d-c) ≤ U.length+M.length ∧
      1 ≤ (mark.sheet F.length).whole (c+(U.length-s)) d ∧
      (Far T one O.w (s+(d-c)) ∨ 3 ≤ (mark.sheet F.length).whole (c+(U.length-s)) d)

theorem OneWindow.nonfree (h : OneWindow T one U M V) :
    ¬ Sec72.Free (nextRoots T one).set 10 M := by
  obtain ⟨O,Y,c,s,d,F,W,G,a,P,Q,i,mark,sl,word,eq,_,_,_,_,start,stop,num,_⟩ := h
  let H := mark.sheet F.length
  let z := c+(U.length-s)
  change 1 ≤ H.whole z d at num
  unfold Grid.whole at num
  obtain ⟨ok,early,late⟩ := (H.contains_iff (a:=z) (b:=d) (i:=H.starts z)).mpr ⟨le_rfl,by omega⟩
  intro free
  have endp := sl.free_piece mark eq word free ok ((Nat.le_add_right _ _).trans early) late
    (show U.length ≤ s+(H.lo (H.starts z)-c) by unfold z at early ⊢; omega)
  change U.length+M.length < s+(H.hi (H.starts z)-c) at endp
  omega

/-- If the periodic middle has not ended at the far endpoint then
three marks rule out the unguarded case. The first mark leaves the
near free side, the other two would lie on the same periodic line. -/
theorem OneWindow.periodic (h : OneWindow T one U M V)
    (mid : M = D++J++K) (free : Sec72.Free (nextRoots T one).set 10 D)
    (root : Selection.Root T k b) (fr : FracPower b J) :
    J.length < 33*b.length := by
  obtain ⟨O,Y,c,s,d,F,W,G,a,P,Q,i,mark,sl,word,eq,hw,st,lo,hi,start,_,num,edge⟩ := h
  let H := mark.sheet F.length
  let z := c+(U.length-s)
  let t := H.starts z
  change 1 ≤ H.whole z d at num
  have many : t < H.ends d := by unfold t;unfold Grid.whole at num;omega
  have le : z ≤ H.lo t := ((H.contains_iff (a:=z) (b:=d) (i:=t)).mpr ⟨le_rfl,many⟩).2.1
  have cz : c ≤ z := Nat.le_add_right _ _
  have wd : O.w = U++D++(J++K++V) := by simp only [word,mid,List.append_assoc]
  have first := sl.free_piece mark eq wd free (H.ends_spec.mp many).1 (cz.trans le)
    (H.ends_spec.mp many).2 (show U.length ≤ s+(H.lo t-c) by unfold z at le;omega)
  change U.length+D.length < s+(H.hi t-c) at first
  have wj : O.w = (U++D)++J++(K++V) := by simp only [word,mid,List.append_assoc]
  obtain ⟨v,rd⟩ := (frac_iff root.prim (U++D) J (K++V)).mp fr
  rw [←wj,List.length_append] at rd
  have cx : (nextRoots T one).family.current (lineOf b root.prim v) := ⟨_,root,v,rfl⟩
  have visible : U.length+D.length < s+(d-c) := by
    have := (H.ends_spec.mp many).2
    omega
  by_cases full : U.length+D.length+J.length ≤ s+(d-c)
  · obtain ⟨l,cl,per,read⟩ := sl.transfer cx rd (by omega) full
    have order := sl.order
    have short := stream_short (c:=12) st.short eq cl read (by omega) (by omega)
    change l.p = b.length at per
    have := root.prim.length_pos
    omega
  rcases edge with far|three
  · have stop := sl.raw_bound st eq lo hi far cx rd (by omega) visible
    change U.length+D.length+J.length < U.length+D.length+33*b.length at stop
    omega
  change 3 ≤ H.whole z d at three
  have room : t+2 < H.ends d := by unfold t;unfold Grid.whole at three;omega
  have nxt := next_cell H t
  have len : H.lo t ≤ H.hi t := Nat.le_add_right _ _
  have cp := (H.ends_spec.mp room).2
  exact (sl.soft_blocked (j:=t+1) mark hw eq hi ((cz.trans le).trans (len.trans nxt)) cp
    cx rd (by change U.length+D.length ≤ s+(H.lo (t+1)-c); omega)
    (by change s+(H.hi (t+2)-c) ≤ _;omega)).elim

end Burnside253.Paths.Track
end

-- Burnside253/SoftRawDonor
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A common witness for the two kinds of donating arm. The donor
is an actual maximal mark, including its phase in the fixed operand.
It starts strictly inside the penultimate mark of the arm. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Cube (patch)
variable {m n k c d l r π b e i j R N σ z : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : RankData m}
    {P Q a F G W X U Z : Wd m} {H : Grid}

def Donor (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X U : Wd m) (c π d : ℕ) (H : Grid) : Prop :=
  2 ≤ H.whole c d ∧ U.length = π+(d-c) ∧
    ∃ u ∈ Marks.all (nextRoots T one).family X,
      π+(H.lo (H.ends d-2)-c) < u.start ∧ u.start < π+(H.hi (H.ends d-2)-c) ∧
      u.start < U.length ∧ U.length < u.start+12*u.line.p ∧ U.length+34*u.line.p < u.stop

theorem Donor.reader (donor : Donor T one X U c π d H) : ArmReader T one X U := by
  obtain ⟨_,_,u,hit,_,_,start,short,more⟩ := donor
  have h := Marks.mem_iff.mp hit
  exact ⟨_,_,_,h.current,h.run.toReads,start,short,.inl more.le,by have := h.long;omega⟩

/-- The entire final cell and the rest of the inherited prefix
are on the actual donor line, with more than 34 periods beyond. -/
theorem Donor.last (donor : Donor T one X U c π d H) :
    ∃ u ∈ Marks.all (nextRoots T one).family X,
      π+(H.lo (H.ends d-2)-c) < u.start ∧ u.start < π+(H.hi (H.ends d-2)-c) ∧
      u.start < π+(H.lo (H.ends d-1)-c) ∧ π+(H.hi (H.ends d-1)-c) ≤ U.length ∧
      U.length < u.start+12*u.line.p ∧ U.length + 34*u.line.p < u.stop := by
  obtain ⟨num,fit,u,hit,l,r,_,short,more⟩ := donor
  unfold Grid.whole at num
  have adj := next_cell H (H.ends d-2)
  rw [show H.ends d-2+1=H.ends d-1 by omega] at adj
  have endp := (H.ends_spec.mp (show H.ends d-1 < H.ends d by omega)).2
  have := (Marks.mem_iff.mp hit).long
  exact ⟨u,hit,l,r,by omega,by omega,short,by omega⟩

/-- The left edge of the actual mark cannot cover the two final
cells, including their entire intervening gap. -/
theorem GridSlice.forced_donor {mark : CyclicMark T one W a P Q i}
    (sl : GridSlice O.w Y.w c π R)
    (pre : U <+: X) (src : U <+: O.w) (fit : U.length = π+(d-c)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G) (hw : Primitive W)
    (lo : F.length ≤ c) (hi : R ≤ F.length+10*W.length)
    (two : 2 ≤ (mark.sheet F.length).whole c d)
    (mk : Marks.marked (nextRoots T one).family X l r)
    (early : l < π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d-2)-c))
    (late : U.length ≤ r) : Donor T one X U c π d (mark.sheet F.length) := by
  let H := mark.sheet F.length
  refine ⟨two,fit,?_⟩
  change 2 ≤ H.whole c d at two
  change l < π+(H.hi (H.ends d-2)-c) at early
  unfold Grid.whole at two
  obtain ⟨_,low,high⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.ends d-2)).mpr
    ⟨by omega,by omega⟩
  have upper := (H.ends_spec.mp (show H.ends d-2+1 < H.ends d by omega)).2
  have cd : c ≤ d := low.trans ((Nat.le_add_right ..).trans high)
  have sub := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src cd le fit.ge
  obtain ⟨u,hit,rfl,rfl⟩ := mk
  have data := Marks.mem_iff.mp hit
  have after : π+(H.lo (H.ends d-2)-c) < u.start := by
    by_contra! bad
    exact sub.soft_blocked (j:=H.ends d-2) mark hw eq (le.trans hi) low upper
      data.current data.run.toReads bad (by change π+(H.hi (H.ends d-2+1)-c) ≤ u.stop;omega)
  have before : u.start < U.length := by omega
  have part := data.run.toReads.restrict le_rfl before.le late
  obtain ⟨y,cy,py,read⟩ := sub.transfer data.current part (by omega) fit.le
  have := stream_short (c:=12) st.short eq cy read (by omega) (by omega)
  have more := sub.clean_remainder st eq lo (le.trans hi) data (by omega) fit.le late
  exact ⟨u,hit,after,early,before,by omega,more⟩

theorem RawClip.donor {mark : CyclicMark T one W a P Q i}
    (raw : RawClip T one O.w X U F.length π d b e (mark.sheet F.length))
    (sl : GridSlice O.w Y.w F.length π R) (pre : U <+: X) (src : U <+: O.w)
    (fit : U.length = π+(d-F.length)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G) (hw : Primitive W)
    (hi : R ≤ F.length+10*W.length)
    (sum : (mark.sheet F.length).whole F.length d = (mark.sheet F.length).whole F.length b + 4) :
    Donor T one X U F.length π d (mark.sheet F.length) := by
  obtain ⟨low,high,_,r,hit,late,_⟩ := raw.tightFour sum
  have base : F.length ≤ (mark.sheet F.length).lo ((mark.sheet F.length).ends d-2) := by
    change F.length ≤ F.length+i+_ * W.length
    omega
  exact sl.forced_donor (mark:=mark) pre src fit le st eq hw le_rfl hi (by omega)
    hit (by omega) late.le

theorem LeftFace.empty_side (face : LeftFace T one O Y z σ c π R)
    (mark : CyclicMark T one W a P Q i) (eq : Y.w = F++ten W++G)
    (hi : R ≤ F.length+10*W.length) :
    (mark.sheet F.length).whole σ c = 0 := by
  let H := mark.sheet F.length
  change H.whole σ c = 0
  unfold Grid.whole
  by_contra! ne
  obtain ⟨_,start,stop⟩ := (H.contains_iff (a:=σ) (b:=c) (i:=H.starts σ)).mpr
    ⟨le_rfl,by omega⟩
  have gate : ClearGate (nextRoots T one) Y.w (H.lo (H.starts σ)) (H.lo (H.starts σ)+10*a.length) :=
    mark.mark_gate (r:=H.starts σ) eq (stop.trans (face.order.trans hi))
  obtain ⟨x,cx,len,rd⟩ := gate
  have wide : H.lo (H.starts σ)+10*a.length ≤ H.hi (H.starts σ) :=
    Nat.add_le_add_left mark.start _
  have small := face.output.bound cx rd start (wide.trans stop)
  omega

theorem Records.full_donor [Burnside253.Paths.Hub.Stable T] {p : ℕ → ℕ} {g : Cube T D one N p O} {A : Chain}
    (h : Records g A) (ix : Index (nextRoots T one) N p O) [fw : Directed ix]
    (tg : ∀ t, live A t → (entry A t).tie = g.priority listCode t)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (bit : z ∈ active N (Incoming.solve A n))
    (face : LeftFace T one O Y z σ c π R)
    (single : SingleFace T one O (g.v (patch z false true false)) z π)
    (fit : U.length = π+(d-c)) (le : d ≤ R)
    (st : Stream12 T one W) (eq : Y.w = F++ten W++G)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W)
    (lo : F.length ≤ c) (hi : R ≤ F.length+10*W.length)
    (num : 4 ≤ (mark.sheet F.length).whole c R)
    (sum : (mark.sheet F.length).ends d = (mark.sheet F.length).ends σ + 4) :
    Donor T one X U c π d (mark.sheet F.length) := by
  let H := mark.sheet F.length
  have stream : Stream32 T one W := by
    intro a root P pw pa long mark
    have := st root pw pa
    omega
  have two : 2 ≤ H.whole c d := by
    have none : H.whole σ c = 0 := face.empty_side mark eq hi
    have := H.starts_le_ends_add_one σ
    have := H.starts_le_ends_add_one c
    change H.ends d = H.ends σ + 4 at sum
    unfold Grid.whole at *
    omega
  have base : H.starts c ≤ H.ends d-2 := by unfold Grid.whole at two;omega
  have endp := (H.ends_spec.mp (show H.starts c < H.ends d by unfold Grid.whole at two;omega)).2
  have first := (mark.pin_before (π:=π) (by change 1 ≤ H.whole c d;omega :
    1 ≤ (mark.sheet F.length).whole c d)).2
  change mark.pinEnd F.length c π ≤ π+(H.hi (H.starts c)-c) at first
  have enough : mark.pinEnd F.length c π ≤ U.length := by omega
  obtain ⟨M,q,O',B,f,iy,ew,hf,tf,front,test⟩ := front_fixed one fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  rw [word] at pre ⊢
  obtain ⟨on,early,late⟩ := h.soft_reader ix tg src bit face single stream eq lo hi mark hw
    num hf iy tf test pre enough
  obtain ⟨u,hit,span,_⟩ := iy.label on
  have mk : Marks.marked (nextRoots T one).family O'.w (O'.s (z+1)).start
      (O'.s (z+1)).stop := by
    rw [span]
    exact ⟨u,hit,rfl,(Nat.add_sub_of_le (Marks.mem_iff.mp hit).run.order).symm⟩
  have monotone : H.hi (H.starts c) ≤ H.hi (H.ends d-2) :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right H.step base) _) _
  apply face.slice.forced_donor (mark:=mark) pre src fit le st eq hw lo hi two mk
  · exact early.trans_le (first.trans (Nat.add_le_add_left (Nat.sub_le_sub_right monotone c) _))
  exact (late (by omega)).le

end Burnside253.Paths.Track
end

-- Burnside253/SoftOneCost
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! The deficit bound is symmetric in the two visible directions.
It applies to all decompositions of the same prepared middle. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {X Z W P Q U M V a x y E b D J K : Wd m}

private theorem inv_side (free : Sec72.Free (nextRoots T one).set 10 K) :
    Sec72.Free (nextRoots T one).set 10 (invRev K) :=
  S72.free_invRev (Rt:=(nextRoots T one).set) (fun _ h => (show Selection.Root T k _ from h).inverse le_rfl) free

theorem OneWindow.other_nonfree (h : OneWindow T one (invRev V) (invRev M) (invRev U)) :
    ¬ Sec72.Free (nextRoots T one).set 10 M :=
  fun f => h.nonfree (inv_side f)

theorem OneWindow.other_periodic (h : OneWindow T one (invRev V) (invRev M) (invRev U))
    (mid : M=D++J++K) (free : Sec72.Free (nextRoots T one).set 10 K)
    (root : Selection.Root T k b) (fr : FracPower b J) :
    J.length < 33*b.length := by
  have len := h.periodic (D:=invRev K) (K:=invRev D)
    (by simp only [mid,FreeGroup.invRev_append,List.append_assoc])
    (inv_side free) (root.inverse le_rfl) (fracPower_invRev fr)
  rwa [FreeGroup.invRev_length,FreeGroup.invRev_length] at len

theorem SoftParts.cost_one (parts : SoftParts T P W Q a U M V) (rt : Selection.Root T k a)
    (display : OneWindow T one U M V ∨ OneWindow T one (invRev V) (invRev M) (invRev U)) :
    n*a.length < W.length+53*a.length := by
  have pos := rt.prim.length_pos
  rcases parts with ⟨_,_,eq,_⟩ | ⟨_,_,_,d,J,_,_,e,_,cut,mid,head⟩ | ⟨_,_,_,_,_,_,_,_,size,_⟩
  · rw [eq,List.length_append,length_flatten_replicate];omega
  · rcases head with ⟨fr,cost⟩|⟨_,cost⟩
    · have bound : J.length < 33*(invRev a).length := by
        rcases display with h|h
        · exact h.periodic mid (soft_side ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩)
            (rt.inverse le_rfl) fr
        exact h.other_periodic mid (soft_side ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩)
          (rt.inverse le_rfl) fr
      rw [FreeGroup.invRev_length] at bound
      omega
    omega
  omega

/-- Quantitative form of the shoulder lengths.
At n ≥ 234 each is strictly longer than eleven periods. -/
theorem SoftParts.wide_one (parts : SoftParts T P (x++E++y) Q a U M V)
    (lb : 234 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (px : P++x <+: X) (yq : y++Q <:+ Z) (mid : Fits (roots (withRoots T) n) 62 E)
    (rt : Selection.Root T k a) (fu : FracPower a (x++E++y))
    (display : OneWindow T one U M V ∨ OneWindow T one (invRev V) (invRev M) (invRev U)) :
    11*a.length < x.length ∧ 11*a.length < y.length := by
  have size := parts.cost_one rt display
  have fl := (TailChart.fixed_strip (by omega) left).2.infix px.isInfix
  have fr := (TailChart.fixed_strip (by omega) right).2.infix yq.isInfix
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
  constructor <;> omega

/- A single visible arm suffices to exclude readers at either end.
The middle may extend beyond the visible copy in the input. -/

end Burnside253.Paths.Track
end

-- Burnside253/SoftRawListGap
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Local bounds for the interval before a returning occurrence.
The argument can spend up to 39 periods on the gap. The intended
costs are 10+12+10 on a full arm and 12+10 on a clipped arm. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
variable {m n k c s t u K J i N d R : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ}
    {O Y : Config m} {F G W L U a S V B P X : Wd m} {E : Roots (Fin m × Bool)}

def ReturnGap (E : Roots (Fin m × Bool)) (X : Wd m) (s t K : ℕ) : Prop :=
  ∀ x, E.family.current x → ∀ l r, Reads X x l r → s ≤ l → r ≤ t → r ≤ l + K*x.p

theorem ReturnGap.side (h : Geometry.Side E.family X s t) : ReturnGap E X s t 10 :=
  fun _ cx _ _ rd le hi => (h.bound cx rd le hi).le

theorem ReturnGap.append (left : ReturnGap E X s t K) (right : ReturnGap E X t u J) :
    ReturnGap E X s u (K+J) := by
  intro x cx l r rd low high
  rw [Nat.add_mul]
  rcases le_total r t with stop|after
  · have := left x cx l r rd low stop
    omega
  rcases le_total t l with start|before
  · have := right x cx l r rd start high
    omega
  have := left x cx l t (rd.restrict le_rfl before after) low le_rfl
  have := right x cx t r (rd.restrict before after le_rfl) le_rfl high
  omega

theorem ReturnGap.mono (h : ReturnGap E X s t K) (le : s ≤ u) (hi : d ≤ t) (cost : K ≤ J) :
    ReturnGap E X u d J := by
  intro x cx l r rd lo high
  exact (h x cx l r rd (le.trans lo) (high.trans hi)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ cost) _)

theorem GridSlice.return_gap (sl : GridSlice O.w Y.w c s R)
    (pre : U <+: X) (src : U <+: O.w) (fit : U.length=s+(d-c)) (le : d ≤ R)
    (st : Stream12 T hn W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : R ≤ F.length+10*W.length) :
    ReturnGap (nextRoots T hn) X s U.length 12 := by
  intro x cx l r rd low high
  by_cases cd : c ≤ d
  · have sub := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) pre src cd le fit.ge
    obtain ⟨y,cy,per,read⟩ := sub.transfer cx rd low (high.trans fit.le)
    have := stream_short (c:=12) st.short eq cy read (by omega) (by omega)
    omega
  omega

/-- Every reading starting before the returning occurrence loses
at most eleven periods beyond the end of the gap. -/
theorem ReturnGap.short (gap : ReturnGap E X s t K) (cost : K ≤ 34)
    {J : Span} {p : ℕ} (bar : Bar E X p J) (pos : t = J.start)
    {x : Line (Fin m × Bool)} {l r : ℕ}
    (cx : E.family.current x) (rd : Reads X x l r) (start : l < t) :
    r < max s l + 45*x.p := by
  have bound := raw_overlap bar cx rd (start.trans_eq pos)
  have posx := x.pos
  by_cases lo : max s l ≤ min r t
  · have sub := rd.restrict (le_max_right _ _) lo (min_le_left _ _)
    have := gap x cx _ _ sub (le_max_left _ _) (min_le_right _ _)
    have := Nat.mul_le_mul_right x.p cost
    omega
  have := x.pos
  omega

theorem ReturnGap.short32 (gap : ReturnGap E X s t K) (cost : K ≤ 32)
    {J : Span} {p : ℕ} (bar : Bar E X p J) (pos : t = J.start)
    {x : Line (Fin m × Bool)} {l r : ℕ}
    (cx : E.family.current x) (rd : Reads X x l r) (start : l < t) :
    r < max s l + 43*x.p := by
  have bound := raw_overlap bar cx rd (start.trans_eq pos)
  have posx := x.pos
  by_cases lo : max s l ≤ min r t
  · have sub := rd.restrict (le_max_right _ _) lo (min_le_left _ _)
    have := gap x cx _ _ sub (le_max_left _ _) (min_le_right _ _)
    have := Nat.mul_le_mul_right x.p cost
    omega
  have := x.pos
  omega

theorem ready_gate {A : Wd m} (h : Ready T D L U A a S) : ten a <+: U :=
  S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
    ⟨S,h.eq⟩ (by rw [ten,length_flatten_replicate];have := h.large;omega)

theorem ready_bar {A : Wd m} (h : Ready T D L U A a S)
    (sel : D.Rel = Selection.nextRel T k) (init : O.w = L++U++A) :
    Bar (nextRoots T hn) O.w a.length ⟨L.length,U.length⟩ := by
  obtain ⟨x,cx,per,rd⟩ := run_of_maxOcc (nextRoots_ctx T D hn sel) h.maximal
    ((at_root sel hn).mpr h.root) ⟨n,(show U <+: _ from ⟨S,h.eq⟩).isInfix⟩
  rw [init]
  exact ⟨⟨h.large,Closed.of_maxOcc (nextRoots_ctx T D hn sel) h.maximal⟩,x,cx,per,rd⟩

theorem ready_after {A : Wd m} (h : Ready T D L U A a S)
    (sel : D.Rel = Selection.nextRel T k) (init : O.w=L++U++A)
    (long : 21*a.length ≤ U.length)
    (ord : Ordered (nextRoots T hn) N p O) (on : On N i)
    (late : L.length < (O.s i).start) : (L++ten a).length ≤ (O.s i).start := by
  have bar := ready_bar (hn:=hn) h sel init
  have touch := (bar.contact (ord.bar _ on) late).1
  change L.length + U.length - (O.s i).start < 11*a.length at touch
  rw [List.length_append,ten,length_flatten_replicate]
  omega

end Burnside253.Paths.Track
end

-- Burnside253/SoftRawList
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! The comparison with the next member of the fixed list.
A full arm needs only the last bit. For a clipped arm the
conclusion covers every earlier turn, even at a rising period. -/
namespace Burnside253.Incoming
open Descending Adaptive Paths
variable {A B : Chain} {n : ℤ} {i j : ℕ}

/-- A known zero at the right boundary suffices for descent through
the rest of the prefix, regardless of the next period. -/
theorem before_return (hj : live A j) (last : solve A n j = false)
    (test : ∀ t, 0 < t → t < j → step A n zero t = false)
    (lo : 0 < i) (hi : i ≤ j) : solve A n i = false := by
  refine descending (A:=A) (P:=fun t => t ≤ j → solve A n t = false) ?_ i
    ⟨lo,hi.trans hj.2⟩ hi
  intro t ht ih le
  rcases le.eq_or_lt with rfl|lt
  · exact last
  have agree (d : Bool) : allow A n (solve A n) t d = allow A n zero t d := by
    funext b
    unfold allow
    split
    · rfl
    next sound =>
      split
      next larger =>
        have on : live A (next t d) := of_not_not (fun miss => sound (.inl miss))
        have within : next t d ≤ j := by cases d <;> simp [next] <;> omega
        rw [ih _ on larger within]
        rfl
      · rfl
  rw [solve_eq,← test t ht.1 lt]
  unfold step
  rw [agree,agree]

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

theorem ReturnPair.clipped_flat_pi (pair : ReturnPair g f i L.length)
    (h : Ready T D' L U R a S) (init : O'.w=L++U++R)
    (long : 21*a.length ≤ U.length)
    (rt : Selection.Root T k b) (gate : P++ten b <+: L)
    (early : (O'.s i).stop ≤ P.length)
    {π : ℕ}
    (late : On N' (i+1) → π ≤ (O'.s (i+1)).start)
    (gap : ReturnGap (nextRoots T hn) O'.w π L.length K)
    (cost : K ≤ 34) (l s : Bool) :
    f.w (patch i l s false) i = f.w (patch i l s true) i := by
  by_cases on : On N' (i+1)
  swap
  · unfold Cube.w;rw [f.flatR on]
  rcases lt_trichotomy (O'.s (i+1)).start L.length with lt|hit|gt
  · obtain ⟨_,x,cx,per,run⟩ := f.pin_start.bar _ on
    have small := gap.short cost (ready_bar h f.rules.selected init) rfl cx run.toReads lt
    rw [max_eq_right (late on),per] at small
    have wide : 45*p' (i+1) ≤ (O'.s (i+1)).width := by
      have bound := (f.valid zero).low _ on
      simpa [f.start,active_zero,debt] using bound
    unfold Span.stop at small
    omega
  · exact pair.flat on hit l s
  obtain ⟨C,hc⟩ := gate
  obtain ⟨Z,hz⟩ := ready_gate h
  have eq : O'.w=P++ten b++C++ten a++(Z++R) := by
    rw [hc,init,←hz];simp only [List.append_assoc]
  exact f.barrier_flat pair.on' eq rt h.root early (fun _ =>
    hc.symm ▸ ready_after h f.rules.selected init long f.pin_start on gt) l s

theorem ReturnPair.clipped_flat (pair : ReturnPair g f i L.length)
    (h : Ready T D' L U R a S) (init : O'.w=L++U++R)
    (long : 21*a.length ≤ U.length)
    (rt : Selection.Root T k b) (gate : P++ten b <+: L)
    (early : (O'.s i).stop ≤ P.length)
    (late : On N' (i+1) → (P++ten b).length ≤ (O'.s (i+1)).start)
    (gap : ReturnGap (nextRoots T hn) O'.w (P++ten b).length L.length K)
    (cost : K ≤ 34) (l s : Bool) :
    f.w (patch i l s false) i = f.w (patch i l s true) i := by
  exact pair.clipped_flat_pi h init long rt gate early late gap cost l s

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

theorem return_clipped_pi
    (rt : Selection.Root T k b) (gate : P++ten b <+: L)
    (early : (O'.s i).stop ≤ P.length)
    {π : ℕ}
    (late : On N' (i+1) → π ≤ (O'.s (i+1)).start)
    (gap : ReturnGap (nextRoots T hn) O'.w π L.length K)
    (cost : K ≤ 34) (lo : 0 < j) (hi : j ≤ i) : Incoming.solve A n j = false := by
  obtain ⟨_,_,_,e,e',stop⟩ := pair.pre
  have pref := h.prefix_match hf ix iy e e' pair.on stop tg tf
  obtain ⟨col,tie,tags⟩ := g.return_tag_column f pair code
  have flatB := pair.clipped_flat_pi ready init long rt gate early late gap cost
  have table : (entry A i).F = (entry B i).F := by
    funext l s r
    rw [h.reading _ pref.lastA,hf.reading _ pref.lastB]
    cases r
    · rw [col]
    rw [←flatA,←flatB,col]
  have flatZ : flat (site A i true) := by
    intro l s
    change (entry A i).F l s false = (entry A i).F l s true
    rw [h.reading _ pref.lastA,h.reading _ pref.lastA,flatA]
  have last : Incoming.solve A n i = false := by
    refine h.last_from_columns hf pref fixed col tags flatZ ?_ ?_
    · intro l r _
      cases r
      · rfl
      rw [hf.reading _ pref.lastB,hf.reading _ pref.lastB,flatB]
    intro left right other
    rw [tg _ pref.lastA,tf _ pref.lastB,tie]
    rfl
  have paid : (Incoming.paySite A i true).F = (Incoming.paySite B i true).F := by
    have flatR : flat (site B i true) := by
      simpa only [flat,site,↓reduceIte,←table] using flatZ
    funext l s r
    have col0 := h.paid_col hf pref col tags l s
    cases r
    · exact col0
    exact ((Incoming.paid_of_flat flatZ) l s).symm.trans
      (col0.trans (Incoming.paid_of_flat flatR l s))
  refine Incoming.before_return pref.lastA last ?_ lo hi
  intro t pos lt
  exact (pref.flat_head table paid flatZ pos lt).same.trans (fixed t (pref.liveB pos lt.le))

theorem return_clipped
    (rt : Selection.Root T k b) (gate : P++ten b <+: L)
    (early : (O'.s i).stop ≤ P.length)
    (late : On N' (i+1) → (P++ten b).length ≤ (O'.s (i+1)).start)
    (gap : ReturnGap (nextRoots T hn) O'.w (P++ten b).length L.length K)
    (cost : K ≤ 34) (lo : 0 < j) (hi : j ≤ i) : Incoming.solve A n j = false := by
  exact h.return_clipped_pi hf ix iy tg tf fixed pair ready init long flatA rt gate early late gap cost lo hi

end Records
end Burnside253.Paths.Track
end

-- Burnside253/DonorPhaseBase
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A full cell rotated to the end of the inherited arm.  We use
the suffix of the actual word U as the invariant under changing the
cyclic phase.  Coordinates of the two copies may be different. -/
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

/-- The part up to the inherited cut, with at least two whole
cells and a final split strictly through the following cell. -/
structure DonorSlice (mark : CyclicMark T one W a P Q i)
    (U R F G : Wd m) (c π d : ℕ) : Prop where
  sl : GridSlice U R c π d
  eq : R = F++ten W++G
  hw : Primitive W
  lo : F.length ≤ c
  hi : d ≤ F.length+10*W.length
  fit : U.length = π+(d-c)
  two : 2 ≤ (mark.sheet F.length).whole c d
  split : (mark.sheet F.length).lo ((mark.sheet F.length).ends d) < d ∧
    d < (mark.sheet F.length).hi ((mark.sheet F.length).ends d)

namespace DonorSlice
variable (h : DonorSlice mark U R F G c π d)
include h
local notation "H₀" => mark.sheet F.length

theorem intervals :
    let t := (H₀).ends d-1
    c ≤ (H₀).lo t ∧ (H₀).lo t+W.length < d ∧
      d < (H₀).lo t + W.length + P.length := by
  have two := h.two
  unfold Grid.whole at two
  let j := (H₀).ends d-1
  have more : (H₀).ends d = j+1 := by unfold j;omega
  have first := ((H₀).contains_iff (i:=j) (a:=c) (b:=d)).mpr ⟨by omega,by omega⟩
  have shift : (H₀).lo ((H₀).ends d) = (H₀).lo j+W.length := by
    rw [more]
    change F.length+i+(j+1)*W.length=F.length+i+j*W.length+W.length
    rw [Nat.succ_mul]; omega
  have sp := h.split
  rw [Grid.hi,shift] at sp
  exact ⟨first.2.1,sp⟩

/-- The old prefix and the actual tenfold output agree on the arm. -/
theorem letter (lo : c ≤ j) (hi : j+t < d) :
    U[π+(j-c)+t]? = pw W (t+(j-F.length)) := by
  have := h.lo
  have := h.hi
  rw [Nat.add_assoc,h.sl.copy _ (by omega),h.eq,
    show c+(j-c+t)=F.length+(t+(j-F.length)) by omega,
    at_middle _ _ _ (by rw [ten,length_flatten_replicate];omega),
    ten,Sec72.getElem?_pow (by omega)]

theorem last_rotation : W.rotate (d-W.length-F.length) <:+ U := by
  obtain ⟨lo,wide,_⟩ := h.intervals
  have fit := h.fit
  have text : U.drop (U.length-W.length) = W.rotate (d-W.length-F.length) := by
    apply List.ext_getElem?
    intro t
    by_cases lt : t < W.length
    · rw [List.getElem?_drop,
        show U.length-W.length = π+(d-W.length-c) by omega,
        h.letter (j:=d-W.length) (by omega) (by omega),
        ←pw_of_lt (w:=W.rotate _) (i:=t) (by rw [List.length_rotate];omega),Sec72.pw_rotate]
    rw [List.getElem?_eq_none (by rw [List.length_drop];omega),
      List.getElem?_eq_none (by rw [List.length_rotate];omega)]
  rw [←text]
  exact List.drop_suffix _ _

/-- A grid with whole-period cells cannot have the cell itself as
the suffix at a strictly internal cut. -/
theorem not_last (nil : Q=[]) : ¬P <:+ U := by
  intro suffixP
  have size : W.length=P.length := by simpa [nil] using mark.length_eq
  have same : W.rotate i = W.rotate (d-W.length-F.length) := by
    obtain ⟨A,ea⟩ := List.suffix_of_suffix_length_le suffixP h.last_rotation
      (by rw [List.length_rotate,size])
    have len := congrArg List.length ea
    rw [List.length_append,List.length_rotate,size] at len
    have empty := List.length_eq_zero_iff.mp (show A.length = 0 by omega)
    rw [mark.word,nil,List.append_nil,←ea,empty,List.nil_append]
  let j := (H₀).ends d-1
  obtain ⟨lo,wide,endp⟩ := h.intervals
  let δ := d-((H₀).lo j+W.length)
  change (H₀).lo j+W.length < d at wide
  change d < (H₀).lo j+W.length+P.length at endp
  apply h.hw.minimal_period_shift i δ (by unfold δ;omega) (by unfold δ;omega)
  intro t
  have pwEq := congrArg (fun w : Wd m => pw w t) same
  change pw (W.rotate i) t = pw (W.rotate (d-W.length-F.length)) t at pwEq
  have loc : (H₀).lo j = F.length+i+j*W.length := rfl
  rw [Sec72.pw_rotate,Sec72.pw_rotate,
    show t+(d-W.length-F.length)=i+(t+δ)+j*W.length by unfold δ;omega,
    periodic_add_mul (pw_add_length W),Nat.add_comm t i] at pwEq
  exact pwEq.symm

end DonorSlice

end Burnside253.Paths.Track
end

-- Burnside253/DonorPhaseShift
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Equality of periods rules out a blocker after the last complete
mark.  Its length is therefore one full copy of W.  Move this copy
until its end is the inherited cut, still inside the donor reading. -/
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


namespace DonorSlice
variable (h : DonorSlice mark U R F G c π d)
    (pre : U <+: X)
    (hit : u ∈ Marks.all (nextRoots T one).family X)
    (early : u.start ≤ π+((mark.sheet F.length).lo ((mark.sheet F.length).ends d-1)-c))
    (late : U.length ≤ u.stop)
include h pre hit early late

/-- The donor reads all letters of the previous full rotation,
including the first letter following the mark if such a letter exists. -/
theorem read_rotation :
    ∃ y : Line (Fin m × Bool), y.p = u.line.p ∧
      ∀ t, t < W.length → (W.rotate i)[t]? = some (y.letter t) := by
  let j := (mark.sheet F.length).ends d-1
  let l := (mark.sheet F.length).lo j
  have loc : l = F.length+i+j*W.length := rfl
  obtain ⟨lo,wide,_⟩ := h.intervals
  change c ≤ l at lo
  change l+W.length < d at wide
  change u.start ≤ π+(l-c) at early
  have data := Marks.mem_iff.mp hit
  obtain ⟨y,_,per,aligned⟩ := (nextRoots T one).translate data.current (π+(l-c)) 0
  refine ⟨y,per,?_⟩
  intro t ht
  have := h.fit
  have inU : π+(l-c)+t < U.length := by omega
  have lit : U[π+(l-c)+t]? = X[π+(l-c)+t]? := by
    obtain ⟨K,e⟩ := pre
    rw [←e,List.getElem?_append_left inU]
  have read := data.run.at_pos (π+(l-c)+t) (by omega) (by omega)
  rw [←lit,h.letter lo (by omega),show t+(l-F.length)=t+i+j*W.length by omega,
    periodic_add_mul (pw_add_length W),←Sec72.pw_rotate,
    pw_of_lt (show t < (W.rotate i).length by rwa [List.length_rotate]),Nat.add_assoc] at read
  rw [←Nat.zero_add t,aligned,zero_add]
  rwa [←Nat.add_assoc] at read

/-- With equal periods the two lines coincide. If the cyclic
remainder were nonempty, maximality would fail at its first letter. -/
theorem no_blocker (per : u.line.p = a.length) : Q=[] := by
  obtain ⟨y,py,text⟩ := h.read_rotation pre hit early late
  have pa := (nextRoots T one).primitive _ mark.root
  obtain ⟨r,rd⟩ := mark.power.letters
  let v := lineOf a pa r
  have len := mark.length_eq
  have eq : y = v := by
    apply Geometry.eq_of_one (s:=0) (n:=P.length) _ (py.trans per)
      (by have := mark.start;omega)
    intro t _ ht
    have e := text t (by omega)
    rw [mark.word,List.getElem?_append_left (by omega),rd _ (by omega),←lineOf_pw pa] at e
    exact (Option.some.inj e).symm
  rw [eq] at text
  cases ne : Q with
  | nil => rfl
  | cons x K =>
    apply False.elim
    apply mark.right _ _ ne
    apply fracPower_of_letters pa.length_pos (ρ:=r)
    intro t lt
    rw [ne,List.length_cons] at len
    have read := text t (by rw [List.length_append,List.length_singleton] at lt;omega)
    unfold v at read
    rw [lineOf_pw,mark.word,ne,←List.singleton_append,←List.append_assoc,
      List.getElem?_append_left lt] at read
    exact read

/-- The final rotation is read by a selected root of the donor's
period. This step does not require the periods to be equal. -/
theorem read_suffix :
    ∃ v ∈ (nextRoots T one).set, v.length=u.line.p ∧
      FracPower v (W.rotate (d-W.length-F.length)) := by
  obtain ⟨lo,wide,_⟩ := h.intervals
  have fit := h.fit
  let B := W.rotate (d-W.length-F.length)
  have sz : B.length=W.length := List.length_rotate _ _
  obtain ⟨A,eq⟩ := h.last_rotation
  have len : A.length+W.length=U.length := by
    have := congrArg List.length eq
    rwa [List.length_append,List.length_rotate] at this
  obtain ⟨K,eq'⟩ := pre
  have word : X=A++B++K := by rw [←eq',←eq]
  have data := Marks.mem_iff.mp hit
  obtain ⟨v,hv,r,line⟩ := data.current
  refine ⟨v,hv,by rw [line];rfl,?_⟩
  apply (frac_iff ((nextRoots T one).primitive _ hv) A B K).mpr
  refine ⟨r,?_⟩
  rw [←word,←line]
  exact data.run.restrict (by omega) (by omega) (by omega)

theorem resample (per : u.line.p=a.length) :
    ∃ v B j, CyclicMark T one W v B [] j ∧ B <:+ U ∧ v.length=u.line.p := by
  have nil := h.no_blocker pre hit early late per
  have size : W.length=P.length := by simpa [nil] using mark.length_eq
  obtain ⟨v,hv,period,fr⟩ := h.read_suffix pre hit early late
  refine ⟨v,_,(d-W.length-F.length)%W.length,?_,h.last_rotation,period⟩
  exact ⟨hv,Nat.mod_lt _ h.hw.length_pos,by rw [List.rotate_mod,List.append_nil],fr,
    by rw [List.length_rotate,size,period,per];exact mark.start,
    by rw [List.length_rotate,size,period,per];exact mark.stop,
    by simp,by simp⟩
end DonorSlice

end Burnside253.Paths.Track
end

-- Burnside253/SideBound
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Quantitative estimates at the last turned mark on the left. -/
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

theorem Records.face_bound [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T hn) N p O) [fw : Directed ix]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (bit : i ∈ active N (Incoming.solve A n))
    (face : LeftFace T hn O Y i σ c₀ π d)
    (single : SingleFace T hn O (g.v (patch i false true false)) i π)
    (stream : Stream32 T hn W) (eq : Y.w = F++ten W++G)
    (pos : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (left : c₀ ≤ F.length+r+2*W.length)
    (right : F.length+r+7*W.length ≤ d) (hi : d ≤ F.length+10*W.length)
    (offset : π+(F.length+r+2*W.length) = s+c₀) :
    U.length < s+2*W.length ∧ (GridGuard T hn X U → U.length < s+W.length) := by
  let idx := shifts F W r pos
  have cells : Cells Y.w (W.rotate r) idx := by rw [eq];exact nine_shifts F G W pos phase
  by_cases lo : F.length ≤ c₀
  · have start : idx.starts c₀ ≤ 2 := by
      by_contra! bad
      have lt : F.length+r+2*W.length < c₀ := (idx.starts_spec.mp bad).2
      omega
    have finish : 6 < idx.ends d := idx.ends_spec.mpr
      ⟨show 6 < 9 by decide,show F.length+r+6*W.length+W.length ≤ d by omega⟩
    have num : 3 ≤ idx.whole c₀ d := by unfold Grid.whole;omega
    have cap := h.full_two ix tg fixed pre src bit face stream eq lo hi cells rigid num
    have end₁ : π+(idx.hi (idx.starts c₀)-c₀) ≤ s+W.length := by
      change π+(F.length+r+idx.starts c₀*W.length+W.length-c₀) ≤ _
      have := Nat.mul_le_mul_right W.length start
      omega
    have end₂ : π+(idx.hi (idx.starts c₀+1)-c₀) ≤ s+2*W.length := by
      change π+(F.length+r+(idx.starts c₀+1)*W.length+W.length-c₀) ≤ _
      have := Nat.mul_le_mul_right W.length (show idx.starts c₀+1 ≤ 3 by omega)
      omega
    refine ⟨by omega,?_⟩
    intro guard
    by_contra! long
    have avoid := guard.avoid face.slice src stream eq lo hi (by omega) (end₁.trans long)
    have cap' := h.full_one ix tg fixed pre src bit face stream eq lo hi cells rigid num single avoid
    omega
  let l := F.length+r
  let t := π+(l-c₀)
  have off : t+2*W.length=s := by unfold t l;omega
  have early : (O.s i).start ≤ t := by
    have := face.old
    unfold Square.Span.stop at this
    unfold t
    omega
  have sl : GridSlice O.w Y.w l t d := face.slice.crop (by unfold l;omega) (by unfold l;omega)
  have bound : l+4*W.length ≤ d := by unfold l;omega
  have low : F.length ≤ l := by unfold l;omega
  have cap : U.length < s+2*W.length := by
    by_contra! long
    obtain ⟨arm,pair⟩ := h.copy_left (l:=l) (r:=l+4*W.length) ix tg fixed pre src bit
      early (by omega) (bound.trans face.bound) (fun u hu => (sl.copy u (by omega)).symm)
      (Stream32.to53 stream) eq low (bound.trans hi)
    have weak := cells.four rigid (bound.trans face.bound) arm pair
    have first : idx.starts l ≤ 0 := by
      by_contra! bad
      have lt : F.length+r+0*W.length < l := (idx.starts_spec.mp bad).2
      unfold l at lt
      omega
    have finish : 3 < idx.ends (l+4*W.length) := idx.ends_spec.mpr
      ⟨show 3 < 9 by decide,show l+3*W.length+W.length ≤ l+4*W.length by omega⟩
    unfold Grid.whole at weak
    omega
  refine ⟨cap,?_⟩
  intro guard
  by_contra! fit
  exact sl.three_guard pre src guard stream eq low hi (by omega)
    (h.clear_left ix tg fixed pre src bit early) cells rigid
    (show l+0*W.length = l by omega)
    (show l+3*W.length+W.length ≤ d by omega) (show 3 < 9 by decide)
    (show t+(l+2*W.length+W.length-l) ≤ U.length by omega)

end Burnside253.Paths.Track
end

-- Burnside253/SideLeft
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Conversion of the bound on a single face to a bound on an operand. -/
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

theorem Records.directed_left [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T hn) N p O) [fw : Directed ix]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream32 T hn W) (eq : (g.v (Incoming.solve A n)).w = F++ten W++G)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (pos : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (cp : StrongCopy g (Incoming.solve A n) j (F.length+r+2*W.length) (5*W.length) s)
    (early : ∀ i ∈ active N (Incoming.solve A n), i ≤ j →
      ((g.v (Incoming.solve A n)).s i).stop < F.length+r+W.length)
    (late : ∀ i ∈ active N (Incoming.solve A n), j < i →
      F.length+r+8*W.length < ((g.v (Incoming.solve A n)).s i).start) :
    U.length < s+2*W.length ∧ (GridGuard T hn X U → U.length < s+W.length) := by
  let S := active N (Incoming.solve A n)
  let B := S.filter (· ≤ j)
  by_cases exists' : B.Nonempty
  · let i := B.max' exists'
    obtain ⟨bit,ij⟩ := Finset.mem_filter.mp (B.max'_mem exists')
    have last : ∀ u ∈ S, u ≤ j → u ≤ i :=
      fun u hu le => Finset.le_max' _ u (Finset.mem_filter.mpr ⟨hu,le⟩)
    let Y := g.v (Incoming.solve A n)
    have len : Y.w.length = F.length+10*W.length+G.length := by
      rw [show Y.w = _ from eq,List.length_append,List.length_append,ten,length_flatten_replicate]
    have cells : Cells Y.w (W.rotate r) (shifts F W r pos) := by
      rw [show Y.w = _ from eq];exact nine_shifts F G W pos phase
    obtain ⟨x,a,cx,la,ha,ra⟩ := cells.pin rigid (i:=1) (by simp [shifts])
      (by simp only [Grid.hi,Grid.lo,shifts];omega)
    obtain ⟨y,b,cy,lb,hb,rb⟩ := cells.pin rigid (i:=7) (by simp [shifts])
      (by simp only [Grid.hi,Grid.lo,shifts];omega)
    simp only [Grid.hi,Grid.lo,shifts] at la ha lb hb
    have first : ClearGate (nextRoots T hn) Y.w a (a+10*x.p) := ⟨x,cx,rfl,ra⟩
    have second : ClearGate (nextRoots T hn) Y.w b (b+10*y.p) := ⟨y,cy,rfl,rb⟩
    have left : (Y.s i).stop ≤ a := (early i bit ij).le.trans (by omega)
    have right : ∀ u ∈ S, i < u → b+10*y.p ≤ (Y.s u).start := by
      intro u hu iu
      exact le_trans (by omega) (late u hu (lt_of_not_ge (fun le => iu.not_ge (last _ hu le)))).le
    obtain ⟨σ,c,π,face,cut,exact₀,offset⟩ :=
      cp.left_face bit first second left (by omega) right ij last
    have := y.pos
    exact h.face_bound ix tg fixed pre src bit face exact₀.single stream eq pos phase rigid
      (by omega) (by omega) (by omega) offset
  have miss : ∀ i ∈ S, j < i :=
    fun i hi => lt_of_not_ge (fun le => exists' ⟨i,Finset.mem_filter.mpr ⟨hi,le⟩⟩)
  have small := cp.toClearCopy.no_previous miss src ml (by omega)
  have := cp.first miss
  exact ⟨by omega,fun _ => by omega⟩

theorem Records.side_left [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream32 T hn W) (eq : (g.v (Incoming.solve A n)).w = F++ten W++G)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (pos : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (cp : StrongCopy g (Incoming.solve A n) j (F.length+r+2*W.length) (5*W.length) s)
    (early : ∀ i ∈ active N (Incoming.solve A n), i ≤ j →
      ((g.v (Incoming.solve A n)).s i).stop < F.length+r+W.length)
    (late : ∀ i ∈ active N (Incoming.solve A n), j < i →
      F.length+r+8*W.length < ((g.v (Incoming.solve A n)).s i).start) :
    U.length < s+2*W.length ∧ (GridGuard T hn X U → U.length < s+W.length) := by
  obtain ⟨M,q,H,B,u,iy,word,hf,tf,front,v,_,out,copy,pairs⟩ := h.redirect ix tg cp
  rw [←word] at src
  rw [←out] at eq ml
  refine hf.directed_left iy tf fixed pre src stream eq ml pos phase rigid copy ?_ ?_
  · intro l hl le
    obtain ⟨a,ha,order,same⟩ := pairs l hl
    rw [←same]
    exact early _ ha (order.mpr le)
  intro l hl lt
  obtain ⟨a,ha,order,same⟩ := pairs l hl
  rw [←same]
  exact late _ ha (by omega)

end Burnside253.Paths.Track
end

-- Burnside253/SideRight
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Simultaneous bounds for the two fixed operands. Reversing the
entire diagram also reverses the phase and the two partial states. -/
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

theorem reverse_stream (st : Stream32 T hn W) : Stream32 T hn (invRev W) := by
  intro b root P pw pa long mark
  have sel : Selection.Root T k b := root
  have rev := fracPower_invRev pw
  rw [FreeGroup.invRev_invRev] at rev
  have short := st (sel.inverse le_rfl) rev (fracPower_invRev pa)
  apply short (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];exact long)
  have bar : Bar (nextRoots T hn) P b.length ⟨0,P.length⟩ := by
    obtain ⟨x,cx,px,r,_⟩ := mark
    exact Bar.of_long (by dsimp;omega) cx px r
  have mir := mark.mirror (by decide) (bar.mirror (D:=withRoots T) rfl)
  simpa only [FreeGroup.invRev_length,Span.reflect,Span.stop,zero_add,tsub_self] using mir

theorem reverse_rigid (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r)) :
    Rigid (nextRoots T hn) ((invRev W).rotate (W.length-r)) := by
  have rev : (invRev W).rotate (W.length-r) = invRev (W.rotate r) := by
    rw [List.rotate_eq_drop_append_take phase,FreeGroup.invRev_append]
    have split : invRev W = invRev (W.drop r) ++ invRev (W.take r) := by
      rw [←FreeGroup.invRev_append,List.take_append_drop]
    have size : W.length-r = (invRev (W.drop r)).length := by
      rw [FreeGroup.invRev_length,List.length_drop]
    rw [split,size,List.rotate_append_length_eq]
  rw [rev]
  constructor
  · obtain ⟨b,hb,P,Q,eq⟩ := rigid.separator
    have sel : Selection.Root T k b := hb
    refine ⟨_,sel.inverse le_rfl,invRev Q,invRev P,?_⟩
    simp only [←eq,FreeGroup.invRev_append,S41.invRev_pow,List.append_assoc]
  intro b hb rd
  have sel : Selection.Root T k b := hb
  have pw := fracPower_invRev rd
  rw [FreeGroup.invRev_invRev] at pw
  exact rigid.blocked _ (sel.inverse le_rfl) pw

end Burnside253.Paths.Track
end

-- Burnside253/SideHandover
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! Transport the literal end of a single turn into the fixed word. -/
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

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

theorem kept_exact (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++U) (e' : O'.w = P++ten b++U')
    (hb : Selection.Root T k b)
    (before : (O.s i).stop ≤ P.length) (span : O.s i = O'.s i)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (s : Bool) (op : (g.v (patch i false s false)).w = V++ten b++U) :
    (g.v (patch i false s false)).s i = (f.v (patch i false s false)).s i ∧
      (f.v (patch i false s false)).w = V++ten b++U' := by
  refine ⟨(g.kept_single f hi hi' e e' hb before span phase pr s ⟨_,op⟩).1,?_⟩
  let x := patch i false s false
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
  exact oq

theorem handover (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++U) (e' : O'.w = P++ten b++U')
    (hb : Selection.Root T k b) (span : O.s i = O'.s i) (per : p i = p' i)
    (before : π ≤ P.length)
    (face : SingleFace T hn O (g.v (patch i false true false)) i π) :
    SingleFace T hn O' (f.v (patch i false true false)) i π := by
  have face' := face
  obtain ⟨q,l,r,old,_,cut,bound,in₀,stop,short,drop,side,ext⟩ := face
  let x := patch i false true false
  let L := (g.v x).w.take r
  have len : L.length = r := by unfold L;rw [List.length_take,min_eq_left bound]
  have large := (g.pin_start.bar _ hi).1
  have left : (O.s i).start+p i ≤ P.length := by unfold Span.stop at old;omega
  have phase : O.phase p i = O'.phase p' i := by
    simp only [Config.phase,e,e',←span,←per,List.take_drop,List.append_assoc,
      List.take_append_of_le_length left]
  have pr : cv (O.pre i) = cv (O'.pre i) := by
    have low : (O.s i).start ≤ P.length := by omega
    simp only [Config.pre,e,e',←span,List.append_assoc,List.take_append_of_le_length low]
  have kept : (g.v x).w = (L++P.drop π)++ten b++U := by
    have eq : (g.v x).w = L++O.w.drop π := by rw [←drop];exact (List.take_append_drop _ _).symm
    rw [eq,e,List.drop_append_of_le_length (by rw [List.length_append];omega),
      List.drop_append_of_le_length before]
    simp only [List.append_assoc]
  obtain ⟨same,word⟩ :=
    g.kept_exact f hi hi' e e' hb (old.trans before) span phase pr true kept
  obtain ⟨Y',wy,le⟩ := g.single_barrier hi e hb (old.trans before) true
  rw [List.append_cancel_right (wy.symm.trans kept)] at le
  have lim : r ≤ (L++P.drop π++ten b).length := by simp only [List.length_append];omega
  have letters (a : ℕ) (lt : a < (L++P.drop π++ten b).length) :
      (g.v x).w[a]? = (f.v x).w[a]? := by
    rw [kept,word,List.getElem?_append_left lt,List.getElem?_append_left lt]
  refine ⟨q,l,r,by rw [←span];exact old,by rw [e',List.length_append,List.length_append];omega,
    cut,by rw [word,List.length_append];omega,by rw [←same];exact in₀,by rw [←same];exact stop,
    by rw [←same];exact short,?_,?_,?_⟩
  · rw [word,e']
    simp only [List.append_assoc]
    rw [←len,List.drop_left,List.drop_append_of_le_length before]
  · exact face_side side (by omega) (fun j hj => letters _ (by omega))
  rw [←same]
  exact face_side ext (by omega) (fun j hj => letters _ (by omega))

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/SideAllowed
section
-- SPDX-License-Identifier: GPL-3.0-only

/-! A selected last turn forces an admissible second bit on the fixed side. -/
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


theorem Records.allowed_next (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) N' p' O')
    [Forward ix (P++ten b).length] [Forward iy (P++ten b).length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (fixed : Incoming.ZeroTest B n) (hi : On N i)
    (e : O.w = P++ten b++Q++ten c++U) (e' : O'.w = P++ten b++U')
    (hb : Selection.Root T k b) (hc : Selection.Root T k c)
    (before : (O.s i).stop ≤ P.length)
    (after : On N (i+1) → (P++ten b++Q++ten c).length ≤ (O.s (i+1)).start)
    (kept : ∃ V, (g.v (patch i false true false)).w = V++ten b++(Q++ten c++U))
    (win : Incoming.solve A n i = true) : Incoming.allow B n zero i true true = true := by
  by_contra no
  suffices off : Incoming.solve A n i = false from Bool.noConfusion (off.symm.trans win)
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
    exact g.kept_tag_column f hi on ex e' hb kept before mks listCode
  refine h.last_from_columns hf pref fixed data.1 data.2.2 ?_ ?_ ?_
  · intro l s
    change (entry A i).F l s false = (entry A i).F l s true
    rw [h.reading _ pref.lastA,h.reading _ pref.lastA,g.barrier_flat hi e hb hc before after]
  · intro l r _
    cases r
    · rfl
    contradiction
  · intro L R S
    rw [tg _ pref.lastA,tf _ pref.lastB,data.2.1]
    rfl

end Burnside253.Paths.Track
end
