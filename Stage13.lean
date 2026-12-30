module
public import CyclicBase
public import Stage07
public import Stage08
public import Stage10
public import Stage11
public import Stage12

@[expose] public section

-- Burnside253/VertexPeriod
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Shifting a marked position by one copy of a repeated word.
The word statements require no canonicality or primitivity assumption.
The identity of prefix classes holds in the old group at every rank. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind Geometry Windows
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k q z d j r N : ℕ} {L a U W : Wd m}
    {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}

/-- The prefix of length z+|a| in the block is a copy of a followed by
the same z-letter prefix that occurs at the start of the block. -/
theorem block_prefix (U : Wd m) (h : z+a.length ≤ q*a.length) :
    ((List.replicate q a).flatten++U).take (z+a.length) =
      a ++ ((List.replicate q a).flatten++U).take z := by
  cases q with
  | zero =>
    simp only [Nat.zero_mul] at h
    have e : a = [] := List.length_eq_zero_iff.mp (by omega)
    simp [e]
  | succ q =>
    rw [Nat.succ_mul] at h
    have small : z ≤ (List.replicate q a).flatten.length := by
      rw [length_flatten_replicate]; omega
    conv => lhs; rw [S71d.pow_succ_eq,List.append_assoc,Nat.add_comm z a.length,
      List.take_length_add_append,List.take_append_of_le_length small]
    rw [S71d.pow_succ_eq',List.append_assoc,List.take_append_of_le_length small]

/-- Every window contained in both translates reads the same word. -/
theorem block_window (e : W = L++(List.replicate q a).flatten++U)
    (h : z+a.length+d ≤ q*a.length) :
    (W.drop (L.length+z)).take d = (W.drop (L.length+(z+a.length))).take d := by
  have f := congrArg (List.drop (a.length+z))
    (block_prefix (z:=z+d) (a:=a) (q:=q) U (by omega))
  rw [List.drop_take,List.drop_length_add_append,List.drop_take,
      show z+d+a.length-(a.length+z) = d by omega,
      show z+d-z = d by omega] at f
  rw [e,List.append_assoc,List.drop_length_add_append,List.drop_length_add_append,
    Nat.add_comm z a.length]
  exact f.symm

theorem block_letter (e : W = L++(List.replicate q a).flatten++U)
    (h : z+a.length < q*a.length) :
    W[L.length+z]? = W[L.length+(z+a.length)]? := by
  have eq := congrArg List.head? (block_window (d:=1) e h)
  simpa only [List.head?_take,List.head?_drop,ite_eq_right (by decide : 1 ≠ 0)] using eq

/-- The prefix class acquires the conjugate of the period, on the left. -/
theorem block_class (T : TowerFull m n 10 0 (k : ℕ∞))
    (e : W = L++(List.replicate q a).flatten++U)
    (h : z+a.length ≤ q*a.length) :
    T.toTower.cls k (W.take (L.length+(z+a.length))) =
      T.toTower.cls k (L++a++invRev L) * T.toTower.cls k (W.take (L.length+z)) := by
  rw [e,List.append_assoc,List.take_length_add_append,List.take_length_add_append,
    block_prefix U h]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

theorem Config.vertex_period (O : Config m) (T : TowerFull m n 10 0 (k : ℕ∞))
    (e : O.w = L++(List.replicate q a).flatten++U)
    (s : (O.s j).start = L.length+z)
    (s' : (O.s (j+r)).start = L.length+(z+a.length))
    (hp : p j = p (j+r)) (b : z+a.length+p j ≤ q*a.length) :
    (O.w.drop (O.s j).start).take (p j) = (O.w.drop (O.s (j+r)).start).take (p (j+r)) ∧
    T.toTower.cls k (O.w.take (O.s (j+r)).start) =
      T.toTower.cls k (L++a++invRev L) * T.toTower.cls k (O.w.take (O.s j).start) := by
  rw [s,s',← hp]
  exact ⟨block_window e b,block_class T e (by omega)⟩

/-- Bars with the same period and the same letters through the first
right boundary must end together. It is enough to compare the letter
at the boundary with the one a period before it. -/
private theorem width_le {I J : Span} {t : ℕ}
    (hi : Bar F W t I) (hj : Bar F W t J)
    (copy : ∀ x, x ≤ min I.width J.width → W[I.start+x]? = W[J.start+x]?) :
    J.width ≤ I.width := by
  by_contra! bad
  have tp := hi.pos
  obtain ⟨li,u,_,pu,ri⟩ := hi
  obtain ⟨_,v,_,pv,rj⟩ := hj
  let x := I.width-t
  have xlt : x < I.width := by unfold x; omega
  have ueq : u.letter I.stop = u.letter (I.start+x) := by
    rw [show I.stop = I.start+x+u.p by unfold Span.stop x; omega,u.periodic]
  have veq : v.letter (J.start+I.width) = v.letter (J.start+x) := by
    rw [show J.start+I.width = J.start+x+v.p by unfold x; omega,v.periodic]
  apply ri.right
  calc
    W[I.stop]? = W[J.start+I.width]? := copy I.width (by omega)
    _ = some (v.letter (J.start+I.width)) := rj.at_pos _ (by omega) (by unfold Span.stop;omega)
    _ = some (v.letter (J.start+x)) := by rw [veq]
    _ = W[J.start+x]? := (rj.at_pos _ (by omega) (by unfold Span.stop;omega)).symm
    _ = W[I.start+x]? := (copy x (by omega)).symm
    _ = some (u.letter (I.start+x)) := ri.at_pos _ (by omega) (by unfold Span.stop;omega)
    _ = some (u.letter I.stop) := by rw [ueq]

/-- If a period shift keeps the first right boundary in the block,
the entire marked reading has the same length in both positions. -/
theorem Ordered.period_width {O : Config m} (ord : Ordered F N p O)
    (hj : On N j) (hj' : On N (j+r))
    (e : O.w = L++(List.replicate q a).flatten++U)
    (s : (O.s j).start = L.length+z)
    (s' : (O.s (j+r)).start = L.length+(z+a.length))
    (hp : p j = p (j+r))
    (b : z+a.length+min (O.s j).width (O.s (j+r)).width < q*a.length) :
    (O.s j).width = (O.s (j+r)).width := by
  have bar := ord.bar j hj
  have bar' := ord.bar (j+r) hj'
  rw [← hp] at bar'
  have copy (x : ℕ) (h : x ≤ min (O.s j).width (O.s (j+r)).width) :
      O.w[(O.s j).start+x]? = O.w[(O.s (j+r)).start+x]? := by
    rw [s,s',Nat.add_assoc,Nat.add_assoc,
      show z+a.length+x = z+x+a.length by omega]
    exact block_letter e (by omega)
  exact le_antisymm (width_le bar' bar (fun x h => (copy x (by omega)).symm))
    (width_le bar bar' copy)

/-- The full mark and both neighbouring letters repeat when the
second mark is strictly in the block and the first has a left margin.
The width equality is a conclusion, not an input. -/
theorem Ordered.period_mark {O : Config m} (ord : Ordered F N p O)
    (hj : On N j) (hj' : On N (j+r))
    (e : O.w = L++(List.replicate q a).flatten++U)
    (s : (O.s j).start = L.length+z)
    (s' : (O.s (j+r)).start = L.length+(z+a.length))
    (hp : p j = p (j+r)) (left : 0 < z)
    (b : z+a.length+(O.s (j+r)).width < q*a.length) :
    (O.s j).width = (O.s (j+r)).width ∧
    (O.w.drop (O.s j).start).take (O.s j).width =
      (O.w.drop (O.s (j+r)).start).take (O.s (j+r)).width ∧
    O.w[(O.s j).start-1]? = O.w[(O.s (j+r)).start-1]? ∧
    O.w[(O.s j).stop]? = O.w[(O.s (j+r)).stop]? := by
  have eq := ord.period_width hj hj' e s s' hp (by omega)
  refine ⟨eq,?_,?_,?_⟩
  · rw [s,s',eq]
    exact block_window e b.le
  · rw [s,s',show L.length+z-1 = L.length+(z-1) by omega,
      show L.length+(z+a.length)-1 = L.length+(z-1+a.length) by omega]
    exact block_letter e (by omega)
  · rw [Span.stop,Span.stop,s,s',eq,Nat.add_assoc,Nat.add_assoc,
      show z+a.length+(O.s (j+r)).width = z+(O.s (j+r)).width+a.length by omega]
    exact block_letter e (by omega)

end Burnside253.Paths.Track
end

-- Burnside253/VertexCycle
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Check translation of positions and bits only on one finite interval.
The initial word may have arbitrary left and right contexts. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (State)
variable {m n k N i j r q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {x : State} {O A B : Config m} {L a U : Wd m}
local notation "cv" => T.toTower.cls k

structure Repeat (N : ℕ) (O : Config m) (p : ℕ → ℕ) (x : State)
    (i r : ℕ) (L a : Wd m) : Prop where
  first : 0 < i
  gap : 0 < r
  last : i+10*r ≤ N
  block : ∃ q U, O.w = L++(List.replicate q a).flatten++U ∧
    ∀ j, i ≤ j → j ≤ i+9*r → ∃ d, (O.s j).start = L.length+d ∧
      (O.s (j+r)).start = L.length+(d+a.length) ∧ d+a.length+p j ≤ q*a.length
  periods : ∀ j, i ≤ j → j ≤ i+9*r → p j = p (j+r)
  bits : ∀ j, i ≤ j → j ≤ i+9*r → x j = x (j+r)

namespace Repeat
variable (h : Repeat N O p x i r L a)
include h

theorem valid (lo : i ≤ j) (hi : j ≤ i+10*r) : On N j :=
  ⟨lt_of_lt_of_le h.first lo,le_trans hi h.last⟩

theorem data (lo : i ≤ j) (hi : j ≤ i+9*r) :
    O.phase p j = O.phase p (j+r) ∧
    cv (O.pre (j+r)) = cv (L++a++invRev L) * cv (O.pre j) := by
  obtain ⟨_,_,w,f⟩ := h.block
  obtain ⟨_,l,r,b⟩ := f j lo hi
  exact O.vertex_period T w l r (h.periods j lo hi) b

theorem same (T : TowerFull m n 10 0 (k : ℕ∞)) (j : ℕ) (hj : j ≤ 10) :
    O.phase p (i+j*r) = O.phase p i ∧ x (i+j*r) = x i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have le := Nat.add_le_add_left (Nat.mul_le_mul_right r (by omega : j ≤ 9)) i
    rw [Nat.succ_mul,← Nat.add_assoc,← (h.data (T:=T) (Nat.le_add_right _ _) le).1,
      ← h.bits _ (Nat.le_add_right _ _) le]
    exact ih (by omega)

theorem displace (g : Cube T D hn N p O) (j : ℕ) (hj : j ≤ 10) :
    g.corr x (i+j*r) * cv (O.pre (i+j*r)) =
    (g.corr x (i+r) * cv (L++a++invRev L) * (g.corr x i)⁻¹)^j *
      (g.corr x i * cv (O.pre i)) := by
  refine ten_displacements (g.corr x) (fun t => cv (O.pre t))
    (cv (L++a++invRev L)) i r ?_ ?_ j hj
  · intro t lo hi
    obtain ⟨phase,e⟩ := h.data (T:=T) lo hi.le
    rw [g.corr_next _ (h.valid (by omega : i ≤ t+r) (by omega)),
      g.corr_next _ (h.valid lo (by omega)),e,← phase,← h.bits _ lo hi.le]
    exact jump_translate _ _ _ _
  · intro t ht
    exact (h.data (T:=T) (Nat.le_add_right _ _)
      (Nat.add_le_add_left (Nat.mul_le_mul_right r ht) i)).2
end Repeat
end Burnside253.Paths.Track
end

-- Burnside253/VertexList
section
-- SPDX-License-Identifier: GPL-3.0-only






/-! A single interior band forces the *whole* indexed list between its
copies to repeat. The translated blockers preserve maximality in both
directions. Completeness of the list then excludes skipped indices. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c Geometry Windows
open Square (Span Label span)
open LocalGeometry
open Descending (State)
variable {m n k q z i j r N K : ℕ} {L a U : Wd m} {O : Config m}
    {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}

namespace Index
variable (ix : Index F N p O)
include ix

theorem le_start (hi : On N i) (hj : On N j) :
    i ≤ j ↔ (O.s i).start ≤ (O.s j).start := by
  constructor
  · intro h
    rcases h.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (ix.strict hi hj lt).1.le
  · exact fun h => Nat.le_of_not_gt (fun lt => h.not_gt (ix.strict hj hi lt).1)

theorem le_stop (hi : On N i) (hj : On N j) (le : i ≤ j) :
    (O.s i).stop ≤ (O.s j).stop := by
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (ix.strict hi hj lt).2.le

omit ix in
private theorem copy_letter {s : ℕ}
    (e : O.w = L++(List.replicate q a).flatten++U)
    (l : L.length ≤ s) (b : s+a.length < L.length+q*a.length) :
    O.w[s]? = O.w[s+a.length]? := by
  have h := block_letter (z:=s-L.length) e (by omega)
  rw [show L.length+(s-L.length)=s by omega,
      show L.length+(s-L.length+a.length)=s+a.length by omega] at h
  exact h

omit ix in
theorem block_shift (e : O.w = L++(List.replicate q a).flatten++U) (pos : 0 < q) :
    LetterBlock O.w O.w L.length (L.length+a.length) (q*a.length-a.length) := by
  have len : L.length+q*a.length ≤ O.w.length := by
    rw [e,List.length_append,List.length_append,length_flatten_replicate]; omega
  have room := Nat.le_mul_of_pos_left a.length pos
  refine ⟨by omega,by omega,?_⟩
  intro i j l r same
  rw [show j=i+a.length by omega]
  exact copy_letter e l (by omega)

theorem slide {b c d g h : ℕ} (core : ix.Core) (bl : LetterBlock O.w O.w b c d)
    (hi : On N i) (left : b < (O.s i).start) (right : (O.s i).stop < b+d)
    (guard : 51*p i ≤ (O.s i).width ∨
      On N g ∧ On N h ∧ c < (O.s g).start ∧ (O.s h).stop < c+d ∧
      (O.s g).start+b < (O.s i).start+c ∧ (O.s i).start+c < (O.s h).start+b) :
    ∃ j, On N j ∧ (O.s i).start+c = (O.s j).start+b ∧
      (O.s i).width = (O.s j).width ∧ p j = p i := by
  let J : Span := ⟨(O.s i).start+c-b,(O.s i).width⟩
  have pos : (O.s i).start+c = J.start+b := by simp only [J];omega
  have found := ix.bounded_transfer ix core bl hi left right pos rfl (by
    rcases guard with big|⟨og,oh,l,r,x,y⟩
    · exact .inl big
    exact .inr ⟨⟨_,_,ix.rich45 og,l,by omega⟩,⟨_,_,ix.rich45 oh,by omega,r⟩⟩)
  obtain ⟨j,on,eq,w⟩ := found
  exact ⟨j,on,by rw [eq]; exact pos,by rw [eq],w⟩

end Index

/-- An order-preserving translation between two intervals of indices is
an index shift. The reverse implication prevents gaps in the image. -/
theorem shift_indices {f : ℕ → ℕ} {i b c d v : ℕ}
    (ib : i ≤ b) (cd : c ≤ d)
    (ord : ∀ x y, i ≤ x → x ≤ d → i ≤ y → y ≤ d → (x ≤ y ↔ f x ≤ f y))
    (first : f b = f i+v)
    (fwd : ∀ j, i ≤ j → j ≤ c → ∃ t, b ≤ t ∧ t ≤ d ∧ f t = f j+v)
    (back : ∀ t, b ≤ t → t ≤ d → ∃ j, i ≤ j ∧ j ≤ c ∧ f t = f j+v)
    {j : ℕ} (lo : i ≤ j) (hi : j ≤ c) :
    b ≤ j+(b-i) ∧ j+(b-i) ≤ d ∧ f (j+(b-i)) = f j+v := by
  induction j,lo using Nat.le_induction with
  | base =>
    have := fwd i le_rfl hi
    obtain ⟨t,bl,dl,_⟩ := this
    rw [Nat.add_sub_of_le ib]
    exact ⟨le_rfl,bl.trans dl,first⟩
  | succ j lo ih =>
    obtain ⟨pl,pr,prev⟩ := ih (by omega)
    obtain ⟨t,tl,tr,next⟩ := fwd (j+1) (by omega) hi
    have increase := ord (j+1) j (by omega) (by omega) lo (by omega)
    have order := ord t (j+(b-i)) (by omega) tr (by omega) pr
    have tpos : j+(b-i) < t := by omega
    have teq : t = j+1+(b-i) := by
      by_contra! bad
      obtain ⟨x,xl,xr,mid⟩ := back (j+(b-i)+1) (by omega) (by omega)
      have h₁ := ord (j+(b-i)+1) (j+(b-i)) (by omega) (by omega) (by omega) pr
      have h₂ := ord t (j+(b-i)+1) (by omega) tr (by omega) (by omega)
      have h₃ := ord x j xl (by omega) lo (by omega)
      have h₄ := ord (j+1) x (by omega) (by omega) xl (by omega)
      omega
    rw [← teq]
    exact ⟨tl,tr,next⟩

/-- Identify the index of an arbitrary copy using the shift between
consecutive periods. -/
private theorem count_steps {u : ℕ} {f : ℕ → ℕ} {i c d v r : ℕ} (ic : i ≤ c) (cd : c ≤ d)
    (ord : ∀ x y, i ≤ x → x ≤ d → i ≤ y → y ≤ d → (x ≤ y ↔ f x ≤ f y))
    (last : f c = f i+u*v)
    (step : ∀ j, i ≤ j → j ≤ c → j+r ≤ d ∧ f (j+r) = f j+v) :
    i+u*r = c := by
  have walk (t : ℕ) (ht : t ≤ u) : i+t*r ≤ c ∧ f (i+t*r) = f i + t*v := by
    induction t with
    | zero => simpa using ic
    | succ t ih =>
      obtain ⟨bound,eq⟩ := ih (by omega)
      obtain ⟨bound',eq'⟩ := step _ (Nat.le_add_right _ _) bound
      have le := Nat.mul_le_mul_right v ht
      rw [Nat.succ_mul] at le
      rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc (f i),eq',eq]
      exact ⟨(ord _ c (by omega) bound' ic cd).mpr (by omega),rfl⟩
  obtain ⟨le,eq⟩ := walk u le_rfl
  exact le_antisymm le ((ord c _ ic cd (by omega) (by omega)).mpr (le_of_eq (last.trans eq.symm)))

/-- List data before the Boolean state has been chosen. In addition to
the phase translations we retain equality of the full marked widths
and strict margins for both blocking letters. -/
structure LongList (N : ℕ) (O : Config m) (p : ℕ → ℕ) (i r : ℕ) (L a : Wd m)
    (q K u : ℕ) : Prop where
  first : 0 < i
  gap : 0 < r
  last : i+(u+1)*r ≤ N
  left : L.length < (O.s i).start
  near : (O.s i).start ≤ L.length+a.length
  right : (O.s (i+(u+1)*r)).stop < L.length+q*a.length
  long : K*p i ≤ (O.s i).width
  block : ∀ j, i ≤ j → j ≤ i+u*r → ∃ d, (O.s j).start = L.length+d ∧
    (O.s (j+r)).start = L.length+(d+a.length) ∧ d+a.length+p j ≤ q*a.length
  periods : ∀ j, i ≤ j → j ≤ i+u*r → p j = p (j+r)
  widths : ∀ j, i ≤ j → j ≤ i+u*r → (O.s j).width = (O.s (j+r)).width

/-- Ten shifts, for the witness construction. -/
abbrev ListRepeat (N : ℕ) (O : Config m) (p : ℕ → ℕ) (i r : ℕ) (L a : Wd m)
    (q K : ℕ) := LongList N O p i r L a q K 9

theorem ListRepeat.with_bits {x : State} (h : ListRepeat N O p i r L a q K)
    (e : O.w = L++(List.replicate q a).flatten++U)
    (bits : ∀ j, i ≤ j → j ≤ i+9*r → x j = x (j+r)) : Repeat N O p x i r L a :=
  ⟨h.first,h.gap,h.last,⟨q,U,e,h.block⟩,h.periods,bits⟩

namespace Index
variable (ix : Index F N p O)
include ix

/-- A band supplies anchors at translates 0, 1, u and u+1. Order of
both endpoints keeps every intermediate mark and its translate strictly
inside the block. No bound on the outside contexts or the other marks
is needed. -/
theorem long_list {u : ℕ} (core : ix.Core) (hk : 51 ≤ K) (e : O.w = L++(List.replicate q a).flatten++U)
    (hq : u+4 ≤ q) (band : Pair.Band F O.w L.length a.length K q) :
    ∃ i r, LongList N O p i r L a q K u := by
  obtain ⟨s,t,w,phase,sl,sr,pos,big,short,hit⟩ := band
  have anchor (x : ℕ) (hx : x ≤ u+1) :
      ∃ j, On N j ∧ (O.s j).start = s+x*a.length ∧
        (O.s j).stop = s+x*a.length+t ∧ p j = w := by
    obtain ⟨u,hu,st,en,per,_⟩ := hit x (by omega)
    obtain ⟨j,on,st',en',per'⟩ := ix.locate51 hu (by
      rw [st,en,per]
      have := (Nat.mul_le_mul_right w hk).trans big
      omega)
    exact ⟨j,on,st'.trans st,en'.trans en,per'.trans per⟩
  obtain ⟨i,oi,si,ei,pi⟩ := anchor 0 (by omega)
  obtain ⟨b,ob,sb,eb,pb⟩ := anchor 1 (by omega)
  obtain ⟨c,oc,sc,ec,pc⟩ := anchor u (by omega)
  obtain ⟨d,od,sd,ed,pd⟩ := anchor (u+1) le_rfl
  simp only [Nat.zero_mul,one_mul,Nat.add_zero] at si ei sb eb
  rw [Nat.succ_mul] at sd ed
  have width : (O.s i).width = t := by unfold Span.stop at ei;omega
  have right : (O.s d).stop < L.length+q*a.length := by
    have h := Nat.mul_le_mul_right a.length hq
    rw [Nat.add_mul] at h
    have k := ix.width_lower oi
    rw [pi,width] at k
    omega
  have ib : i < b := Nat.lt_of_not_ge fun bad => by
    have := (ix.le_start ob oi).mp bad
    omega
  have ic := (ix.le_start oi oc).mpr (by omega)
  have cd := (ix.le_start oc od).mpr (by omega)
  let f := fun x => (O.s x).start
  have between (j : ℕ) (lo : i ≤ j) (hi : j ≤ d) : On N j :=
    ⟨lt_of_lt_of_le oi.1 lo,le_trans hi od.2⟩
  have ord : ∀ x y, i ≤ x → x ≤ d → i ≤ y → y ≤ d → (x ≤ y ↔ f x ≤ f y) :=
    fun _ _ xl xr yl yr => ix.le_start (between _ xl xr) (between _ yl yr)
  have bl := block_shift e (by omega)
  have cover := Nat.le_mul_of_pos_left a.length (by omega : 0 < q)
  have spanLong := (Nat.mul_le_mul_right w hk).trans big
  have move (j : ℕ) (lo : i ≤ j) (hi : j ≤ c) :
      ∃ y, On N y ∧ (O.s y).start = (O.s j).start+a.length ∧
        (O.s y).width = (O.s j).width ∧ p y = p j := by
    have oj := between j lo (hi.trans cd)
    have l := (ix.le_start oi oj).mp lo
    have r := ix.le_stop oj oc hi
    obtain ⟨y,oy,sy,wy,py⟩ := ix.slide (g:=b) (h:=d) core bl oj (by omega) (by omega) (by
      by_cases a₁ : i = j
      · subst j;left;omega
      by_cases a₂ : j = c
      · subst j;left;unfold Span.stop at ec;omega
      have lt := (ix.strict oi oj (by omega)).1
      have gt := (ix.strict oj oc (by omega)).1
      exact .inr ⟨ob,od,by omega,by omega,by omega,by omega⟩)
    exact ⟨y,oy,by omega,wy.symm,py⟩
  have fwd : ∀ j, i ≤ j → j ≤ c → ∃ y, b ≤ y ∧ y ≤ d ∧ f y = f j+a.length := by
    intro j lo hi
    have oj := between j lo (hi.trans cd)
    have l := (ix.le_start oi oj).mp lo
    have r := (ix.le_start oj oc).mp hi
    obtain ⟨y,oy,sy,_,_⟩ := move j lo hi
    exact ⟨y,(ix.le_start ob oy).mpr (by omega),(ix.le_start oy od).mpr (by omega),sy⟩
  have back : ∀ y, b ≤ y → y ≤ d → ∃ j, i ≤ j ∧ j ≤ c ∧ f y = f j+a.length := by
    intro y lo hi
    have oy := between y (ib.le.trans lo) hi
    have l := (ix.le_start ob oy).mp lo
    have r := (ix.le_start oy od).mp hi
    have stop := ix.le_stop oy od hi
    obtain ⟨j,oj,eq,_,_⟩ := ix.slide (g:=i) (h:=c) core bl.symm oy (by omega) (by omega) (by
      by_cases a₁ : b = y
      · subst y;left;unfold Span.stop at eb;omega
      by_cases a₂ : y = d
      · subst y;left;unfold Span.stop at ed;omega
      have lt := (ix.strict ob oy (by omega)).1
      have gt := (ix.strict oy od (by omega)).1
      exact .inr ⟨oi,oc,by omega,by omega,by omega,by omega⟩)
    have sj : (O.s j).start+a.length = (O.s y).start := by omega
    exact ⟨j,(ix.le_start oi oj).mpr (by omega),(ix.le_start oj oc).mpr (by omega),sj.symm⟩
  let r := b-i
  have step (j : ℕ) (lo : i ≤ j) (hi : j ≤ c) :
      j+r ≤ d ∧ f (j+r) = f j+a.length :=
    (shift_indices ib.le cd ord (v:=a.length) (by unfold f;omega) fwd back lo hi).2
  have penultimate : i+u*r = c := count_steps ic cd ord (v:=a.length) (by unfold f;omega) step
  have last : i+(u+1)*r ≤ d := by
    rw [Nat.succ_mul]
    have := (step c ic le_rfl).1
    omega
  have lastStop := ix.le_stop (between _ (Nat.le_add_right _ _) last) od last
  have data (j : ℕ) (lo : i ≤ j) (hi : j ≤ i+u*r) :
      (O.s (j+r)).width = (O.s j).width ∧ p (j+r) = p j := by
    rw [penultimate] at hi
    obtain ⟨y,oy,sy,wy,py⟩ := move j lo hi
    obtain ⟨hr,eq⟩ := step j lo hi
    have on := between (j+r) (by omega) hr
    have same : (O.s y).start = (O.s (j+r)).start := sy.trans eq.symm
    have : y = j+r := le_antisymm ((ix.le_start oy on).mpr same.le)
      ((ix.le_start on oy).mpr same.ge)
    subst y
    exact ⟨wy,py⟩
  refine ⟨i,r,oi.1,by unfold r;omega,last.trans od.2,by omega,by omega,by omega,
    by rw [pi,width];exact big,?_,fun j l h => (data j l h).2.symm,
    fun j l h => (data j l h).1.symm⟩
  intro j lo hi
  rw [penultimate] at hi
  have oj := between j lo (hi.trans cd)
  have l := (ix.le_start oi oj).mp lo
  have stop := ix.le_stop oj oc hi
  have length := ix.width_lower oj
  have sj : (O.s (j+r)).start = (O.s j).start+a.length := (step j lo hi).2
  unfold Span.stop at stop ec
  exact ⟨(O.s j).start-L.length,by omega,by omega,by omega⟩

/-- A framed block suffices without a bound on the outer word.
The root set may come from any tower extending the old ranks. -/
theorem long_frame (core : ix.Core) {u : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
    (e : O.w = L++(List.replicate q a).flatten++U)
    (eq : F.set = Rt T (k+1)) (hq : u+4 ≤ q) (hk : 52 ≤ K)
    (pa : Primitive a) (frame : Pair.Frame T k K a) :
    ∃ i r, LongList N O p i r L a q K u := by
  apply ix.long_list core (by omega) e hq
  rw [e]
  exact frame.band eq (by omega) hk pa

end Index

namespace LongList
variable {u : ℕ} (h : LongList N O p i r L a q K u)
include h

theorem valid (lo : i ≤ j) (hi : j ≤ i+(u+1)*r) : On N j :=
  ⟨lt_of_lt_of_le h.first lo,hi.trans h.last⟩

theorem inside (ix : Index F N p O) (lo : i ≤ j) (hi : j ≤ i+(u+1)*r) :
    L.length < (O.s j).start ∧ (O.s j).stop < L.length+q*a.length := by
  have oj := h.valid lo hi
  have live := h.valid (j:=i) le_rfl (by omega)
  have last := h.valid (j:=i+(u+1)*r) (by omega) le_rfl
  exact ⟨h.left.trans_le ((ix.le_start live oj).mp lo),
    (ix.le_stop oj last hi).trans_lt h.right⟩

theorem shift (lo : i ≤ j) (hi : j ≤ i+u*r) :
    (O.s (j+r)).start = (O.s j).start+a.length ∧
    (O.s (j+r)).stop = (O.s j).stop+a.length := by
  obtain ⟨d,s,t,_⟩ := h.block j lo hi
  have w := h.widths j lo hi
  unfold Span.stop
  omega

/-- Translate a whole window from the blocking letter just before j
through the blocking letter just after b. This includes the gaps
between marks, irrespective of how large these gaps are. -/
theorem window (ix : Index F N p O) (e : O.w = L++(List.replicate q a).flatten++U)
    {b : ℕ} (lo : i ≤ j) (mid : j ≤ b) (hi : b ≤ i+u*r) :
    (O.w.drop ((O.s j).start-1)).take ((O.s b).stop+1-((O.s j).start-1)) =
    (O.w.drop ((O.s (j+r)).start-1)).take ((O.s (b+r)).stop+1-((O.s (j+r)).start-1)) := by
  have top : (u+1)*r = u*r+r := Nat.succ_mul u r
  have l := (h.inside ix lo (by omega)).1
  have r' := (h.inside ix (j:=b+r) (by omega) (by omega)).2
  have sj := (h.shift lo (mid.trans hi)).1
  have sb := (h.shift (lo.trans mid) hi).2
  let d := (O.s j).start-1-L.length
  let w := (O.s b).stop+1-((O.s j).start-1)
  have eq := block_window (z:=d) (d:=w) e (by
    have le := (ix.le_start (h.valid lo (by omega)) (h.valid (lo.trans mid) (by omega))).mp mid
    unfold Span.stop at sb r'
    unfold d w Span.stop
    omega)
  rw [show L.length+d = (O.s j).start-1 by unfold d;omega,
    show L.length+(d+a.length) = (O.s (j+r)).start-1 by unfold d;omega] at eq
  rw [show (O.s (b+r)).stop+1-((O.s (j+r)).start-1) = w by unfold w;omega]
  exact eq
end LongList

#print axioms Index.long_frame
end Burnside253.Paths.Track
end

-- Burnside253/ViewCopy
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Translate a maximal reading inside a literal power. The two
strict margins let us copy the two blocking letters as well. No
threshold beyond the definition of a bar is needed. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m d h : ℕ} {D : Roots (Fin m × Bool)} {I : Span} {Y F a G : Wd m}

private theorem shifted_letter (w : Y = F++(List.replicate h a).flatten++G)
    (j : ℕ) (lo : F.length ≤ j) (hi : j+a.length < F.length+h*a.length) :
    Y[j]? = Y[j+a.length]? := by
  have eq := Track.block_letter (z:=j-F.length) w (by omega)
  rw [show F.length+(j-F.length)=j by omega,
      show F.length+(j-F.length+a.length)=j+a.length by omega] at eq
  exact eq

theorem Bar.previous_power (bar : Bar D Y d I) (w : Y = F++(List.replicate h a).flatten++G)
    (start : F.length+a.length < I.start) (stop : I.stop < F.length+h*a.length) :
    ∃ J, Bar D Y d J ∧ J.start+a.length = I.start ∧ J.width = I.width := by
  obtain ⟨⟨long,closed⟩,x,cx,px,run⟩ := bar
  obtain ⟨y,cy,py,align⟩ := D.translate cx a.length 0
  have phase (u : ℕ) : y.letter u = x.letter (u+a.length) := by
    simpa only [Nat.zero_add,Nat.add_comm a.length] using align u
  let J : Span := ⟨I.start-a.length,I.width⟩
  have st : J.start+a.length = I.start := Nat.sub_add_cancel (by omega)
  have en : J.stop+a.length = I.stop := by
    unfold Span.stop
    rw [Nat.add_right_comm,st]
  have bound := run.bound
  have endp : F.length+h*a.length ≤ Y.length := by
    rw [w,List.length_append,List.length_append,length_flatten_replicate]
    omega
  have ord := run.order
  have protect : Closed D Y J.start J.stop := by
    intro z l r cz rd lo hi
    let u := max l (J.start-1)
    let v := min r (J.stop+1)
    obtain ⟨z',cz',_,al⟩ := D.translate cz 0 a.length
    have tr : Reads Y z' (u+a.length) (v+a.length) := by
      unfold u v
      refine ⟨by omega,by omega,?_⟩
      intro j lj hj
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a.length ≤ j by omega)
      rw [al,Nat.zero_add,Nat.add_comm a.length k,← shifted_letter w k (by omega) (by omega)]
      exact rd.at_pos _ (by omega) (by omega)
    have := closed cz' tr (by unfold u;omega) (by unfold v;omega)
    unfold u v at this
    omega
  refine ⟨J,⟨⟨long,protect⟩,y,cy,py.trans px,⟨⟨Nat.le_add_right _ _,by omega,?_⟩,?_,?_⟩⟩,st,rfl⟩
  · intro j hj he
    rw [shifted_letter w j (by omega) (by omega),phase]
    exact run.at_pos _ (by omega) (by omega)
  · intro j hj
    rw [shifted_letter w j (by omega) (by unfold Span.stop at stop;omega),phase]
    exact run.left _ (by omega)
  · rw [shifted_letter w J.stop (by have := run.order;omega) (by omega),phase,en]
    exact run.right

/-- Shift forward under the symmetric strict margins. -/
theorem Bar.next_power (bar : Bar D Y d I) (w : Y = F++(List.replicate h a).flatten++G)
    (start : F.length < I.start) (stop : I.stop+a.length < F.length+h*a.length) :
    ∃ J, Bar D Y d J ∧ J.start = I.start+a.length ∧ J.width = I.width := by
  obtain ⟨⟨long,closed⟩,x,cx,px,run⟩ := bar
  obtain ⟨y,cy,py,align⟩ := D.translate cx 0 a.length
  have phase (u : ℕ) : y.letter (u+a.length) = x.letter u := by
    simpa only [Nat.zero_add,Nat.add_comm a.length] using align u
  have bound : F.length+h*a.length ≤ Y.length := by
    rw [w,List.length_append,List.length_append,length_flatten_replicate]
    omega
  let J : Span := ⟨I.start+a.length,I.width⟩
  have st : J.start = I.start+a.length := rfl
  have en : J.stop = I.stop+a.length := by
    unfold Span.stop
    rw [st,Nat.add_right_comm]
  have ord := run.order
  have protect : Closed D Y J.start J.stop := by
    intro z l r cz rd lo hi
    let u := max l (J.start-1)
    let v := min r (J.stop+1)
    obtain ⟨z',cz',_,al⟩ := D.translate cz a.length 0
    have tr : Reads Y z' (u-a.length) (v-a.length) := by
      unfold u v
      refine ⟨by omega,by omega,?_⟩
      intro j lj hj
      have eq : z'.letter j = z.letter (j+a.length) := by
        simpa only [Nat.zero_add,Nat.add_comm a.length] using al j
      rw [shifted_letter w j (by omega) (by omega),eq]
      exact rd.at_pos _ (by omega) (by omega)
    have := closed cz' tr (by unfold u;omega) (by unfold v;omega)
    unfold u v at this
    omega
  refine ⟨J,⟨⟨long,protect⟩,y,cy,py.trans px,⟨⟨Nat.le_add_right _ _,by omega,?_⟩,?_,?_⟩⟩,st,rfl⟩
  · intro j hj he
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show a.length ≤ j by omega)
    rw [Nat.add_comm a.length u,←shifted_letter w u (by omega) (by omega),phase]
    exact run.at_pos _ (by omega) (by omega)
  · intro j hj
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show a.length ≤ j by omega)
    rw [Nat.add_comm a.length u,←shifted_letter w u (by omega) (by omega),phase]
    exact run.left _ (by omega)
  · rw [en,←shifted_letter w I.stop (by omega) stop,phase]
    exact run.right

theorem Bar.previous (bar : Bar D Y d I) (w : Y = F++ten a++G)
    (start : F.length+a.length < I.start) (stop : I.stop < F.length+10*a.length) :
    ∃ J, Bar D Y d J ∧ J.start+a.length = I.start ∧ J.width = I.width :=
  bar.previous_power (h:=10) w start stop

end Burnside253.Paths.Square
end

-- Burnside253/ViewRight
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The suffix to the right of the last tracked bar. A separator in
the output protects the suffix in the input. Use the new triangle side
of a forward turn, so there is no width condition for an inverse turn. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Span)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {P Q b A B : Wd m} {I J : Span}

namespace Square.Side

/-- The separator is in the output. It cannot fit inside the new
triangle side, hence its first letter lies in the common prefix. -/
theorem output_prefix (ed : Square.Side T D d A B I J)
    (sel : D.Rel = Selection.nextRel T k)
    (e : B = P++ten b++Q) (hb : Selection.Root T k b)
    (endp : (P++ten b).length ≤ J.start) :
    A.take P.length = P ∧ P.length < I.start := by
  obtain ⟨L,W,R,a,S,X,G,Y,w,f,_,rfl,rfl,st,st',_⟩ := ed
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
  refine ⟨?_,by rw [st];exact safe.trans_le ch.oldCut⟩
  apply List.ext_getElem?
  intro j
  by_cases hj : j < P.length
  · rw [List.getElem?_take_of_lt hj,ch.same _ (hj.trans safe),e,List.append_assoc,
      List.getElem?_append_left hj]
  · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
      List.getElem?_eq_none (by omega)]

end Square.Side

namespace Track
variable {N i : ℕ} {p : ℕ → ℕ} {hn : 1 ≤ n} {O Z : Config m}
    {s : Finset ℕ}

/-- When all performed turns are to the left, the suffix and the
last ten periods of the bar agree in reversed coordinates. -/
theorem Reach.suffix11 (h : Reach T D hn N p O s Z) (hi : On N i)
    (before : ∀ j ∈ s, j < i) :
    O.w.length - (O.s i).stop = Z.w.length - (Z.s i).stop ∧
      (invRev O.w).take (O.w.length - (O.s i).stop + 10*p i) =
      (invRev Z.w).take (Z.w.length - (Z.s i).stop + 10*p i) := by
  induction h with
  | base _ => exact ⟨rfl,rfl⟩
  | @turn t C E j past _ fresh _ step ih =>
    have lt := before j (Finset.mem_insert_self _ _)
    obtain ⟨same,keep⟩ := ih (fun q hq => before q (Finset.mem_insert_of_mem hq))
    have edge := step.right i hi lt
    have copy := Front.take11 edge (past.valid.rightRoom hi fresh lt)
    exact ⟨same.trans (Front.same edge),keep.trans copy⟩

/-- Transport a known final segment back past turns on the left. -/
theorem Reach.recover_tail (h : Reach T D hn N p O s Z) (hi : On N i)
    (before : ∀ j ∈ s, j < i)
    (copy : (invRev Z.w).take (invRev Q).length = invRev Q)
    (room : (invRev Q).length < Z.w.length - (Z.s i).stop) :
    ∃ V, O.w = V++Q ∧ (O.s i).stop < V.length := by
  obtain ⟨pos,keep⟩ := h.suffix11 hi before
  have eq := congrArg (List.take (invRev Q).length) keep
  simp only [List.take_take,pos,Nat.min_eq_left
    (show (invRev Q).length ≤ Z.w.length - (Z.s i).stop + 10*p i by omega),copy] at eq
  obtain ⟨W,e⟩ := (show invRev Q <+: invRev O.w from
    ⟨(invRev O.w).drop (invRev Q).length,by
      have split := List.take_append_drop (invRev Q).length (invRev O.w)
      rw [eq] at split
      exact split⟩)
  have out : O.w = invRev W ++ Q := by
    simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append] using
      congrArg invRev e.symm
  refine ⟨_,out,?_⟩
  rw [FreeGroup.invRev_length] at room
  rw [out,List.length_append] at pos
  omega

/-- Put the rightmost possible switch last. Only the new side of
this switch is needed, regardless of the width of its image. -/
theorem Reach.view_right (h : Reach T D hn N p O s Z)
    (rules : Rules T D hn N p) (hi : On N i) (last : ∀ j ∈ s, j ≤ i)
    (e : Z.w = P++ten b++Q) (hb : Selection.Root T k b)
    (bound : (Z.s i).stop ≤ P.length) :
    ∃ V, O.w = V++Q ∧ (O.s i).stop < V.length := by
  have eq : invRev Z.w = invRev Q ++ ten (invRev b) ++ invRev P := by
    simp only [e,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have room : (invRev Q++ten (invRev b)).length ≤ Z.w.length - (Z.s i).stop := by
    simp only [e,List.length_append,FreeGroup.invRev_length,ten,length_flatten_replicate]
    omega
  by_cases bit : i ∈ s
  · obtain ⟨C,prev,step⟩ := h.pop rules bit
    obtain ⟨copy,lt⟩ := (step.side.mirror rules.selected).output_prefix rules.selected
      eq (hb.inverse le_rfl) room
    refine prev.recover_tail hi ?_ copy lt
    intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (last j mem) ne
  · refine h.recover_tail hi ?_ ?_ ?_
    · intro j hj
      exact lt_of_le_of_ne (last j hj) (by rintro rfl;contradiction)
    · rw [eq,List.append_assoc,List.take_left]
    · rw [List.length_append,ten_size] at room
      have := hb.prim.length_pos
      omega

namespace Cube
variable (g : Cube T D hn N p O) {x : Descending.State}

theorem view_right (last : On N N) (e : (g.v x).w = P++ten b++Q)
    (hb : Selection.Root T k b) (bound : ((g.v x).s N).stop ≤ P.length) :
    ∃ V, O.w = V++Q ∧ (O.s N).stop < V.length :=
  (g.reach x).view_right g.rules last (fun _ mem => (mem_active.mp mem).1.2) e hb bound

end Cube
end Track
end Burnside253.Paths
end

-- Burnside253/TransportClass
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A normalized turn acts on the old class of a selected interval.
Its phase and the anchor in the new reading are evaluated relative
to the left boundary, so the ambient prefixes may differ. -/
namespace Burnside253.Paths.Track.Transport
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k s t u s' t' u' q d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B C E M : Wd m} {D : RankData m} {I J : Span}
local notation "cv" => T.toTower.cls k

/-- Equality of old classes between the corresponding cuts suffices
for literal equality, including overlapping gates. -/
theorem Gates.copy (g : Gates T A B s t u) (h : Gates T C E s' t' u')
    (su : s ≤ u) (st' : s' ≤ t') (su' : s' ≤ u')
    (can : B ∈ T.Can k) (can' : C ∈ T.Can k) (out : E ∈ T.Can k)
    (same : part A s t = part C s' t')
    (cls : cv (part B s u) = cv (part E s' u')) :
    part B s u = part E s' u' := by
  obtain ⟨X,hx,xa,xb⟩ := g.left
  obtain ⟨Y,hy,ya,yb⟩ := g.right
  rw [same] at xa ya
  have cb : B.take s ++ part B s u ++ B.drop u ∈ T.Can k := by rw [join _ su];exact can
  have cc : C.take s' ++ part C s' t' ++ C.drop t' ∈ T.Can k := by rw [join _ st'];exact can'
  have mix := splice hx hy xa xb ya yb cc cb
  rw [h.pre,h.suf] at mix
  have ans : E.take s' ++ part B s u ++ E.drop u' = E.take s' ++ part E s' u' ++ E.drop u' := by
    apply Bridge.can_eq mix (by rw [join _ su'];exact out)
    simp only [T.toTower.cls_append,cls]
  exact List.append_cancel_left (List.append_cancel_right ans)

/-- The signed action of turning the mark starting at offset d. -/
def action (T : TowerFull m n 10 0 (k : ℕ∞)) (M : Wd m) (q d : ℕ) :=
  let P := T.toTower.cls k (M.take d)
  let a := (M.drop d).take q
  P * (T.toTower.cls k (List.replicate n a).flatten)⁻¹ * P⁻¹ * T.toTower.cls k M

/-- The class at the tenth copy in the unreduced complement. -/
def anchor (T : TowerFull m n 10 0 (k : ℕ∞)) (M : Wd m) (q d : ℕ) :=
  T.toTower.cls k (M.take d) * T.toTower.cls k (ten (invRev ((M.drop d).take q)))

theorem effect (edge : Square.Side T D q A B I J)
    (sel : D.Rel = Selection.nextRel T k)
    (pr : A.take s = B.take s) (sf : A.drop t = B.drop u)
    (li : s ≤ I.start) (ri : I.start+q ≤ t)
    (lj : s ≤ J.start) (rj : J.stop ≤ u) :
    cv (part B s u) = action T (part A s t) q (I.start-s) ∧
      ∃ z, J.start ≤ s+z ∧ s+z+q ≤ J.stop ∧
        cv ((part B s u).take z) = anchor T (part A s t) q (I.start-s) := by
  obtain ⟨L,U,R,a,S,X,G,Y,h,g,per,old,out,st,st',wd,wd'⟩ := edge
  have start : A.take I.start = L := by rw [old,st,List.append_assoc,List.take_left]
  have phase : (A.drop I.start).take q = a := by
    have first := S41.pow_prefix_pow a (show 1 ≤ n from h.pos)
    rw [S41.pow_one] at first
    have big := h.large
    have sub : a <+: U := List.prefix_of_prefix_length_le first ⟨S,h.eq⟩ (by omega)
    rw [old,st,per,List.append_assoc,List.drop_left,List.take_append_of_le_length (by omega)]
    exact (List.prefix_iff_eq_take.mp sub).symm
  rw [take_eq A li (by omega : I.start ≤ t)] at start
  rw [phase_eq A li ri] at phase
  have stp : s ≤ t := by omega
  have sup : s ≤ u := by unfold Span.stop at rj;omega
  constructor
  · have turn : cv B = (cv L * (cv (U++S))⁻¹ * (cv L)⁻¹) * cv A := by
      rw [out,← g.result,old,Diamond.leftClass T L U R S]
    rw [h.eq,← start] at turn
    have oldc : cv A = cv (A.take s) * cv (part A s t) * cv (A.drop t) := by
      rw [← T.toTower.cls_append,← T.toTower.cls_append,join _ stp]
    have newc : cv B = cv (A.take s) * cv (part B s u) * cv (A.drop t) := by
      rw [pr,sf,← T.toTower.cls_append,← T.toTower.cls_append,join _ sup]
    rw [oldc,newc,T.toTower.cls_append] at turn
    apply mul_left_cancel (a:=cv (A.take s))
    apply mul_right_cancel (b:=cv (A.drop t))
    rw [turn]
    unfold action
    rw [phase]
    group
  obtain ⟨P,Q,b,l,r,eq⟩ := h.anchor sel g
  have cut : B.take P.length = P := by rw [out,b,List.append_assoc,List.take_left]
  unfold Span.stop at rj ⊢
  rw [take_eq B (by omega : s ≤ P.length) (by omega : P.length ≤ u),← pr] at cut
  have cls := (T.toTower.cls_eq_iff le_rfl).mpr eq
  rw [← cut,← start,T.toTower.cls_append,T.toTower.cls_append,T.toTower.cls_append,
    mul_assoc] at cls
  refine ⟨P.length-s,by omega,by omega,?_⟩
  unfold anchor
  rw [phase]
  exact mul_left_cancel cls

end Burnside253.Paths.Track.Transport
end

-- Burnside253/TransportBar
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Restrict a bar to a literal interval containing it and compare
its two coordinates relative to the start of that interval. -/
namespace Burnside253.Paths.Track.Transport
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k s t u s' t' u' q d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B C E : Wd m} {D : RankData m} {I J K M : Span}
    {F : Roots (Fin m × Bool)}
local notation "cv" => T.toTower.cls k

/-- Span in coordinates of the subword. -/
def atCut (s : ℕ) (I : Span) : Span := ⟨I.start-s,I.width⟩

@[simp] theorem cut_start : (atCut s I).start = I.start-s := rfl
@[simp] theorem cut_width : (atCut s I).width = I.width := rfl

theorem cut_stop (lo : s ≤ I.start) : (atCut s I).stop = I.stop-s := by
  simp only [Span.stop,cut_start,cut_width];omega

/-- A maximal reading stays maximal on restriction, including when
one or both blocking letters lie outside the interval. -/
theorem within (h : Bar F A q I) (lo : s ≤ I.start) (hi : I.stop ≤ t) :
    Bar F (part A s t) q (atCut s I) := by
  obtain ⟨big,x,c,px,r⟩ := h
  obtain ⟨y,cy,py,letters⟩ := F.translate c s 0
  simp only [Nat.zero_add] at letters
  have copy (j : ℕ) (b : s+j < t) : (part A s t)[j]? = A[s+j]? := by
    rw [part,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  have ord := r.order
  have bound := r.bound
  have cl : Closed F (part A s t) (atCut s I).start (atCut s I).stop := by
    rw [cut_start,cut_stop lo]
    intro z i j cz rd le ge
    obtain ⟨u,cu,_,tr⟩ := F.translate cz 0 s
    simp only [Nat.zero_add] at tr
    have lift : Reads A u (s+i) (s+j) := by
      have := rd.order
      have bd := rd.bound
      rw [part,List.length_take,List.length_drop] at bd
      refine ⟨by omega,by omega,?_⟩
      intro b low high
      obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ b by omega)
      rw [← copy _ (by omega), tr]
      exact rd.at_pos _ (by omega) (by omega)
    have := big.2 cu lift (by omega) (by omega)
    omega
  refine ⟨⟨big.1,cl⟩,y,cy,py.trans px,?_⟩
  rw [cut_start,cut_stop lo]
  refine ⟨⟨by omega,by rw [part,List.length_take,List.length_drop];omega,?_⟩,?_,?_⟩
  · intro j a b
    rw [copy j (by omega),letters]
    exact r.at_pos _ (by omega) (by omega)
  · intro j a
    rw [copy j (by omega),letters]
    exact r.left _ (by omega)
  rcases hi.eq_or_lt with eq|lt
  · rw [List.getElem?_eq_none (by rw [part,List.length_take];omega)]
    simp
  rw [copy _ (by omega),letters,Nat.add_sub_of_le (by omega)]
  exact r.right

theorem same_bar (a : Bar F A q I) (b : Bar F B q J)
    (la : s ≤ I.start) (ra : I.stop ≤ t)
    (lb : s' ≤ J.start) (rb : J.stop ≤ t')
    (eq : part A s t = part B s' t')
    (ha : I.start ≤ s+d) (ka : s+d+q ≤ I.stop)
    (hb : J.start ≤ s'+d) (kb : s'+d+q ≤ J.stop) :
    atCut s I = atCut s' J := by
  have localA := within a la ra
  rw [eq] at localA
  apply Bridge.common localA (within b lb rb) (a:=d)
  · rw [cut_start]; omega
  · rw [cut_stop la]; omega
  · rw [cut_start]; omega
  · rw [cut_stop lb]; omega

/-- A pair of actual turns in unrelated words. The selected interval
has two retained gates in each word. Equality of the relative starting
position and period determines the normalized output interval and the
whole new maximal reading. -/
theorem turn (left : Square.Side T D q A B I J) (right : Square.Side T D q C E K M)
    (sel : D.Rel = Selection.nextRel T k)
    (g : Gates T A B s t u) (h : Gates T C E s' t' u')
    (li : s ≤ I.start) (ri : I.stop ≤ t)
    (lj : s ≤ J.start) (rj : J.stop ≤ u)
    (lk : s' ≤ K.start) (rk : K.stop ≤ t')
    (lm : s' ≤ M.start) (rm : M.stop ≤ u')
    (bound : u ≤ B.length)
    (same : part A s t = part C s' t')
    (start : I.start-s = K.start-s') :
    part B s u = part E s' u' ∧ atCut s J = atCut s' M := by
  have hn : 1 ≤ n := by obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := left;exact r.pos
  obtain ⟨a,b⟩ := left.bars sel hn
  obtain ⟨c,e⟩ := right.bars sel hn
  obtain ⟨one,z,lz,rz,cz⟩ := effect left sel g.pre g.suf li
    (by have := a.1;unfold Span.stop at ri;omega) lj rj
  obtain ⟨two,y,ly,ry,cy⟩ := effect right sel h.pre h.suf lk
    (by have := c.1;unfold Span.stop at rk;omega) lm rm
  rw [same,start] at one cz
  have su : s ≤ u := by unfold Span.stop at rj;omega
  have st' : s' ≤ t' := by unfold Span.stop at rk;omega
  have su' : s' ≤ u' := by unfold Span.stop at rm;omega
  have src : C ∈ T.Can k := by
    obtain ⟨_,_,_,_,_,_,_,_,r,_,_,rfl,_⟩ := right
    exact r.can
  have same' := g.copy h su st' su' left.can src right.can same (one.trans two.symm)
  rw [← same'] at cy
  have sz : z ≤ u-s := by omega
  have sy : y ≤ u-s := by
    have q := congrArg List.length same'
    rw [size bound,part,List.length_take,List.length_drop] at q
    have := e.bound
    omega
  have eq := prefixes left.can su bound sz sy (cz.trans cy.symm)
  subst y
  exact ⟨same',same_bar b e lj rj lm rm same' lz rz ly ry⟩

end Burnside253.Paths.Track.Transport
end

-- Burnside253/Transport
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # Transport of a turn between two tracks

The tracks may have different numbers of marks and different period
tables. Only the interior span that is turned has to have equal periods
and equal relative starts. The outputs agree letter by letter from the
start of the left mark to the end of the right mark. -/
namespace Burnside253.Paths.Track.Transport
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k N N' l r j i l' r' j' i' : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B C E : Config m} {D : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {s s' : Finset ℕ} {F : Roots (Fin m × Bool)}

def sectionWord (A : Config m) (l r : ℕ) : Wd m :=
  part A.w (A.s l).start (A.s r).stop

def Same (A C : Config m) (l r l' r' : ℕ) : Prop :=
  sectionWord A l r = sectionWord C l' r'

def slot (A : Config m) (l i : ℕ) := atCut (A.s l).start (A.s i)

/-- One step strictly inside a pair of marks. The 11-period margins
at the outer marks follow from the debt inequality. -/
structure Pass (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) (s : Finset ℕ) (l j r : ℕ) (A B : Config m) : Prop where
  before : Valid T hn N p s A
  after : Ordered (nextRoots T hn) N p B
  move : Step T D hn N p j A B
  lo : On N l
  hi : On N r
  lt : l < j
  gt : j < r
  fresh : j ∉ s

theorem inside (o : Ordered F N p A) (lo : On N l) (hi : On N r)
    (li : l ≤ i) (ir : i ≤ r) :
    (A.s l).start ≤ (A.s i).start ∧ (A.s i).stop ≤ (A.s r).stop := by
  have on : On N i := by unfold On at *;omega
  constructor
  · rcases li.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (o.lt _ _ lo on lt).le
  · rcases ir.eq_or_lt with rfl|lt
    · exact le_rfl
    exact ((o.bar _ on).order (o.bar _ hi) (o.lt _ _ on hi lt)).le

theorem local_bar (o : Ordered F N p A) (lo : On N l) (hi : On N r)
    (li : l ≤ i) (ir : i ≤ r) :
    Bar F (sectionWord A l r) (p i) (slot A l i) := by
  obtain ⟨x,y⟩ := inside o lo hi li ir
  exact within (o.bar i (by unfold On at *;omega)) x y

namespace Pass
variable (e : Pass T D hn N p s l j r A B)
include e

theorem present (li : l ≤ i) (ir : i ≤ r) : On N i :=
  ⟨lt_of_lt_of_le e.lo.1 li,ir.trans e.hi.2⟩

theorem current : On N j := e.present e.lt.le e.gt.le

theorem guarded (sel : D.Rel = Selection.nextRel T k) :
    Gates T A.w B.w (A.s l).start (A.s r).stop (B.s r).stop := by
  have bv := e.before
  have av := e.after
  exact gates sel (bv.bar _ e.lo) (bv.bar _ e.hi) (av.bar _ e.lo) (av.bar _ e.hi)
    (bv.lt _ _ e.lo e.hi (e.lt.trans e.gt)) (av.lt _ _ e.lo e.hi (e.lt.trans e.gt))
    (e.move.left _ e.lo e.lt) (e.move.right _ e.hi e.gt)
    (bv.leftRoom e.lo e.fresh e.lt) (bv.rightRoom e.hi e.fresh e.gt)

theorem front : (A.s l).start = (B.s l).start := (e.move.left _ e.lo e.lt).same

theorem left (li : l ≤ i) (lt : i < j) :
    (slot A l i).start = (slot B l i).start := by
  have st := (e.move.left _ (e.present li (lt.trans e.gt).le) lt).same
  simp only [slot,cut_start,e.front,st]

theorem right (gt : j < i) (ir : i ≤ r) :
    (sectionWord A l r).length-(slot A l i).stop =
      (sectionWord B l r).length-(slot B l i).stop := by
  have li := (e.lt.trans gt).le
  have hi := e.present li ir
  have u := (e.before.bar _ hi).bound
  have v := (e.after.bar _ hi).bound
  have a := (e.before.bar _ e.hi).bound
  have b := (e.after.bar _ e.hi).bound
  have x : A.w.length-(A.s i).stop = B.w.length-(B.s i).stop :=
    Front.same (e.move.right _ hi gt)
  have y : A.w.length-(A.s r).stop = B.w.length-(B.s r).stop :=
    Front.same (e.move.right _ e.hi e.gt)
  obtain ⟨la,ra⟩ := inside e.before.toOrdered e.lo e.hi li ir
  obtain ⟨lb,rb⟩ := inside e.after e.lo e.hi li ir
  rw [sectionWord,sectionWord,size a,size b,slot,slot,cut_stop la,cut_stop lb]
  unfold Span.stop at *
  omega

end Pass

/-- Equality of the two raw windows is propagated by the actual
normalized turn, together with the whole new centre span. -/
theorem step (a : Pass T D hn N p s l j r A B) (b : Pass T D hn N' p' s' l' j' r' C E)
    (sel : D.Rel = Selection.nextRel T k) (same : Same A C l r l' r')
    (period : p j = p' j') (start : (slot A l j).start = (slot C l' j').start) :
    Same B E l r l' r' ∧ slot B l j = slot E l' j' := by
  obtain ⟨li,ri⟩ := inside a.before.toOrdered a.lo a.hi a.lt.le a.gt.le
  obtain ⟨lj,rj⟩ := inside a.after a.lo a.hi a.lt.le a.gt.le
  obtain ⟨lk,rk⟩ := inside b.before.toOrdered b.lo b.hi b.lt.le b.gt.le
  obtain ⟨lm,rm⟩ := inside b.after b.lo b.hi b.lt.le b.gt.le
  rw [← a.front] at lj
  rw [← b.front] at lm
  have right := b.move.side
  rw [← period] at right
  unfold Same sectionWord slot
  rw [← a.front,← b.front]
  exact turn a.move.side right sel (a.guarded sel) (b.guarded sel)
    li ri lj rj lk rk lm rm (a.after.bar _ a.hi).bound same start

/-- Carry *every* other corresponding mark, including both endpoint
marks, through that same turn. The one conserved coordinate fixes
the other by maximality on the shared subword. -/
theorem carry (a : Pass T D hn N p s l j r A B) (b : Pass T D hn N' p' s' l' j' r' C E)
    (same : Same A C l r l' r') (out : Same B E l r l' r')
    (li : l ≤ i) (ir : i ≤ r) (li' : l' ≤ i') (ir' : i' ≤ r')
    (ord : i < j ∧ i' < j' ∨ j < i ∧ j' < i') (old : slot A l i = slot C l' i') :
    slot B l i = slot E l' i' := by
  have ba := local_bar a.after a.lo a.hi li ir
  have bb := local_bar b.after b.lo b.hi li' ir'
  unfold Same at same out
  rw [out] at ba
  rcases ord with ⟨low,low'⟩|⟨high,high'⟩
  · exact (ba.inject bb (by rw [← a.left li low,← b.left li' low',old])).1
  apply ba.ends bb
  conv => lhs; rw [← out,← a.right high ir,same,old]
  rw [b.right high' ir']

end Burnside253.Paths.Track.Transport
end

-- Burnside253/TransportReverse
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # Transport through a reverse step

When the new image has room for a reverse turn, its reverse anchor
is inside the old span. This identifies the old span, including both
maximal endpoints, even when intermediate words leave the strip. -/
namespace Burnside253.Paths.Track.Transport
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a c L U R S X G Y H W Z K : Wd m}
local notation "cv" => T.toTower.cls k

/-- The forward anchor gives the offset K on the inverse image.
The extra upper bound for a reverse turn ensures room for exactly
the needed offset on the original reading. -/
theorem return_cut (h : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    (g : Corresponds T D L R S X G Y) (room : G.length+31*a.length ≤ n*a.length+2 ∨ 30*a.length ≤ U.length) :
    ∃ K, K ++ ten (invRev a) <+: G ∧ K.length < 20*a.length ∧
      K.length+10*a.length ≤ U.length ∧ cv (X++K) = cv (L++ten (invRev a)) := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',F,H,cut,hp,hq,rfl⟩ := g
  obtain ⟨hd,he,lf,lh,lv,_⟩ := h.margins sel cut hp hq hm
  have size := congrArg List.length h.eq
  have invsize := congrArg List.length cut.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size invsize room
  have len : 20*a.length ≤ d₂.length+V.length := by
    have := h.room
    have := h.root.prim.length_pos
    omega
  have long : 20 ≤ n := by
    by_contra! hn
    have := Nat.mul_le_mul_right a.length (show n ≤ 19 by omega)
    have := h.root.prim.length_pos
    omega
  have base : (d₂++V) <+: (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,cut.hv]
    exact ⟨e₁++invRev U,by simp only [List.append_assoc]⟩
  let b := ten (invRev a)
  have lb : b.length = 10*a.length := ten_size a
  have twice : b++b <+: (List.replicate n (invRev a)).flatten := by
    rw [show b++b = (List.replicate (10+10) (invRev a)).flatten by rw [flatten_replicate_add];rfl]
    exact S41.pow_prefix_pow _ long
  have pre : b++b <+: d₂++V :=
    List.prefix_of_prefix_length_le twice base (by simp only [List.length_append,lb];omega)
  have init : d₂ <+: b := List.prefix_of_prefix_length_le
    (List.prefix_append _ V) ((List.prefix_append _ b).trans pre) (by omega)
  obtain ⟨C,hC⟩ := init
  obtain ⟨E,hE⟩ := pre
  have hv : C++b++E = V := by
    have aux : d₂++(C++b++E) = d₂++V := calc
      _ = (d₂++C)++b++E := by simp only [List.append_assoc]
      _ = _ := by rw [hC,hE]
    exact List.append_cancel_left aux
  have lc := congrArg List.length hC
  rw [List.length_append,lb] at lc
  have p := h.root.prim.length_pos
  refine ⟨F++C,⟨E++H,?_⟩,by rw [List.length_append];omega,by rw [List.length_append];omega,?_⟩
  · change F++C++b++_ = _
    rw [← hv];simp only [List.append_assoc]
  · change _ = cv (L++b)
    have eq : T.can k (X++(F++C)) = T.can k (L++b) := by
      rw [← List.append_assoc,← hp,cut.hL,← hC,← setData_can_of_le T D le_rfl]
      apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
      have tr := (setData T D).toTower.triAt_cls (i:=k) cut.triD
      simp only [(setData T D).toTower.cls_append,← tr,mul_assoc]
    exact (T.toTower.cls_eq_iff le_rfl).mpr eq

private theorem slide (pc : c.length = a.length)
    (occ : K ++ ten (invRev a) <+: G)
    (power : G++W = (List.replicate n c).flatten) :
    invRev K ++ ten (invRev c) = ten a ++ invRev K := by
  have left : K ++ ten (invRev a) <+: (List.replicate (10+n) c).flatten :=
    (occ.trans (show G <+: _ from ⟨W,power⟩)).trans (S41.pow_prefix_pow c (by omega))
  have right : ten c ++ K <+: (List.replicate (10+n) c).flatten := by
    obtain ⟨E,e⟩ := occ
    refine ⟨ten (invRev a) ++ E ++ W,?_⟩
    rw [flatten_replicate_add 10 n c,← power,← e]
    simp only [ten,List.append_assoc]
  have len : (ten c ++ K).length = (K ++ ten (invRev a)).length := by
    rw [List.length_append,List.length_append,ten_size]
    unfold ten
    rw [length_flatten_replicate,pc];omega
  have eq := (List.prefix_of_prefix_length_le right left len.le).eq_of_length len
  simpa only [ten,FreeGroup.invRev_append,S41.invRev_pow,FreeGroup.invRev_invRev] using
    congrArg invRev eq

private theorem back_occ (pc : c.length = a.length)
    (pow : U++S = (List.replicate n a).flatten)
    (small : K.length < 20*a.length) (len : K.length+10*a.length ≤ U.length)
    (eq : invRev K ++ ten (invRev c) = ten a ++ invRev K) :
    invRev K ++ ten (invRev c) <+: U := by
  have two : invRev K <+: ten a ++ ten a ++ invRev K := by
    refine ⟨ten (invRev c) ++ ten (invRev c),?_⟩
    rw [← List.append_assoc,eq,List.append_assoc,eq,List.append_assoc]
  have cut : invRev K <+: ten a ++ ten a := by
    apply List.prefix_of_prefix_length_le two (List.prefix_append _ _)
    rw [FreeGroup.invRev_length,List.length_append]
    unfold ten;rw [length_flatten_replicate];omega
  have pre : invRev K ++ ten (invRev c) <+: (List.replicate 30 a).flatten := by
    rw [eq,show 30 = 10+(10+10) by decide,flatten_replicate_add,flatten_replicate_add 10 10 a]
    obtain ⟨V,hv⟩ := cut
    exact ⟨V,by rw [List.append_assoc,hv];rfl⟩
  apply List.prefix_of_prefix_length_le
    (pre.trans (S41.pow_prefix_pow _ (by omega : 30 ≤ 30+n)))
    ((show U <+: _ from ⟨S,pow⟩).trans (S41.pow_prefix_pow _ (by omega)))
  rw [List.length_append,FreeGroup.invRev_length,ten_size,pc]
  exact len


theorem back_anchor (h : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    (g : Corresponds T D L R S X G Y) (pow : G++W = (List.replicate n c).flatten)
    (room : G.length+31*a.length ≤ n*a.length+2 ∨ 30*a.length ≤ U.length)
    (pc : c.length = a.length) :
    ∃ K, K ++ ten (invRev c) <+: U ∧ T.can k (L++K) = T.can k (X++ten (invRev c)) := by
  obtain ⟨P,occ,small,len,cls⟩ := return_cut h sel g room
  have eq := slide pc occ pow
  refine ⟨invRev P,back_occ pc h.eq small len eq,?_⟩
  apply (T.toTower.cls_eq_iff le_rfl).mp
  have rel := congrArg (T.toTower.cls k) eq
  have inv : ten (invRev a) = invRev (ten a) := (S41.invRev_pow ..).symm
  rw [inv,T.toTower.cls_append,T.toTower.cls_append,T.toTower.cls_invRev] at cls
  rw [T.toTower.cls_append,T.toTower.cls_append] at rel
  calc
    _ = cv L * (cv (ten a))⁻¹ * (cv (ten a) * cv (invRev P)) := by
      rw [T.toTower.cls_append];group
    _ = _ := by rw [← cls,← rel,T.toTower.cls_invRev,T.toTower.cls_append];group

/-- Two opposite turns at a marked interval give literal equality
of both the words and the original spans. -/
theorem undo_side {A B C : Wd m} {I J M : Span}
    (e : Square.Side T D q A B I J) (f : Square.Side T D q B C J M)
    (sel : D.Rel = Selection.nextRel T k) : A = C ∧ I = M := by
  have hn : 1 ≤ n := by obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := e;exact h.pos
  have ba := (e.bars sel hn).1
  have bc := (f.bars sel hn).2
  obtain ⟨L,U,R,a,S,X,G,Y,h,g,qa,rfl,rfl,li,lj,wi,wj⟩ := e
  obtain ⟨X',G',Y',c,W,H,V,Z,b,d,qc,eq,rfl,lj',lm,wj',wm⟩ := f
  rw [List.append_assoc,List.append_assoc] at eq
  obtain ⟨rfl,rest⟩ := List.append_inj eq (by omega)
  obtain ⟨rfl,rfl⟩ := List.append_inj rest (by omega)
  have room := b.room
  have pc : c.length = a.length := by omega
  rw [pc] at room
  have back : L++U++R = H++V++Z := by
    have pos := h.root.prim.length_pos
    obtain ⟨c',W',rt,_,pow,out⟩ := h.reverse_at sel g (by omega)
    have e := coincident b.root rt ⟨W,b.eq⟩ ⟨W',pow⟩ (by rw [pc]; exact (h.cost sel g).2.2.1)
    subst c'
    have w := List.append_cancel_left (b.eq.trans pow.symm)
    subst W'
    exact out.symm.trans d.result
  obtain ⟨K,⟨F,hf⟩,hc⟩ := back_anchor h sel g b.eq (.inl room) pc
  obtain ⟨P,Q,pow,lo,hi,hp⟩ := b.anchor sel d
  have label := b.root.inverse le_rfl
  have cut : Marker T k (ten (invRev c)) := ⟨_,label.prim,label.red,label.fresh,rfl⟩
  have old : L++U++R = L++K++ten (invRev c)++(F++R) := by
    rw [← hf];simp only [List.append_assoc]
  have v := h.can
  have w : H++V++Z ∈ T.Can k := back ▸ h.can
  rw [old] at v ba
  rw [pow] at w bc
  have equal := fixed_prefix T le_rfl cut v w (hc.trans hp.symm)
  subst P
  have len := congrArg List.length hf
  simp only [List.length_append,ten_size] at len
  have st := ba.shared bc (by rw [ten_size];omega) (by rw [List.length_append];omega)
    (by rw [List.length_append,Span.stop];omega) (by omega) (by unfold Span.stop;omega)
  rw [← old,back,pow] at ba
  exact ⟨back,(ba.inject bc st).1⟩


end Burnside253.Paths.Track.Transport

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows

variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n}

theorem Step.undo (e : Step T D hn N p i A B) (f : Step T D hn N p i B C)
    (sel : D.Rel = Selection.nextRel T k)
    (a : Ordered (nextRoots T hn) N p A) (c : Ordered (nextRoots T hn) N p C) :
    A = C := by
  obtain ⟨word,center⟩ := Transport.undo_side e.side f.side sel
  apply a.ext c word
  intro j hj
  rcases lt_trichotomy j i with lt|rfl|gt
  · exact a.by_start c word hj ((e.left j hj lt).same.trans (f.left j hj lt).same)
  · exact center
  · exact a.by_end c word hj ((Front.same (e.right j hj gt)).trans (Front.same (f.right j hj gt)))

end Burnside253.Paths.Track
end

-- Burnside253/SharpBase
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The two-copy test is expressed at the level of words so that it
can be assumed before constructing charts and their comparison maps.
It is definitionally equivalent to Paths.Hub.Mix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m n k : ℕ}

def PairMix (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ {a Z L R P Q : Wd m}, Primitive a → CycRed a → Selection.Fresh T k a →
    Z ∈ T.Can k → ten a <:+: Z →
    L++(List.replicate 2 a).flatten++R ∈ T.Can k →
    P++(List.replicate 2 a).flatten++Q ∈ T.Can k →
    FreeGroup.mk (L++(List.replicate 2 a).flatten++Q) ∉ relN T.Rel k

end Burnside253.Paths.Track
end

-- Burnside253/SharpMix
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! At a turn, the common prefix cannot carry two fresh periods through
the start of either intervening occurrence. The old canonical product
can be prolonged by one complete relator using IH11. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i f : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {b K F G A B C L U R a S X V Y P Q : Wd m}
local notation "cv" => T.toTower.cls k

theorem collision (mix : PairMix T) (hb : Selection.Root T k b) (pos : 1 ≤ n)
    (fk : FracPower b K) (lk : 2*b.length ≤ K.length)
    (c1 : F++K++G ∈ T.Can k) (c2 : L++K++R ∈ T.Can k)
    (eq : cv (L++K++R) * cv F = cv L) : False := by
  obtain ⟨j,M,e⟩ := S44.rot_pow_prefix (k:=2) hb.prim.length_pos fk lk
  have r := hb.rotate pos le_rfl j
  obtain ⟨Z,cz,hz⟩ := r.short pos
  have one : F++(List.replicate 2 (b.rotate j)).flatten++(M++G) ∈ T.Can k := by
    rw [←e] at c1
    simpa only [List.append_assoc] using c1
  have two : L++(List.replicate 2 (b.rotate j)).flatten++(M++R) ∈ T.Can k := by
    rw [←e] at c2
    simpa only [List.append_assoc] using c2
  apply mix r.prim r.red r.fresh cz hz one two
  apply (T.toTower.cls_eq_one_iff _ _).mp
  rw [←List.append_assoc,List.append_assoc F _ M,e]
  rw [List.append_assoc L K R,T.toTower.cls_append,mul_assoc] at eq
  have gone : cv (K++R) * cv F = 1 := mul_left_cancel (a:=cv L) (by rwa [mul_one])
  rw [List.append_assoc,T.toTower.cls_append]
  exact mul_left_cancel (a:=cv (K++R)) (by rw [←mul_assoc,gone,one_mul,mul_one])

theorem prefix_collision (mix : PairMix T) (ca : A ∈ T.Can k)
    (cf : F++G++R ∈ T.Can k) (eq : cv A * cv F = cv X)
    {x : Line (Fin m × Bool)} (cx : (nextRoots T hn).family.current x)
    (same : SamePrefix A (X++G++Y) f) (run : Reads (X++G++Y) x i f)
    (early : i ≤ X.length) (late : X.length+2*x.p ≤ f) (big : 2*x.p ≤ G.length) :
    False := by
  obtain ⟨b,hb,t,rfl⟩ := cx
  change X.length+2*b.length ≤ f at late
  change 2*b.length ≤ G.length at big
  let K := G.take (2*b.length)
  have size : K.length = 2*b.length := by rw [List.length_take,Nat.min_eq_left big]
  have read : Reads (X++K++(G.drop (2*b.length)++Y))
      (lineOf b ((nextRoots T hn).primitive _ hb) t) i f := by
    unfold K
    simpa only [List.append_assoc,←List.append_assoc (G.take (2*b.length)),
      List.take_append_drop] using run
  have fk : FracPower b K := (frac_iff ((nextRoots T hn).primitive _ hb) X K _).mpr
    ⟨t,read.restrict early (by omega) (by omega)⟩
  have pre : X++K <+: X++G++Y :=
    ⟨G.drop (2*b.length)++Y,by
      unfold K
      rw [←List.append_assoc,List.append_assoc X,List.take_append_drop]⟩
  have old : X++K <+: A := by
    have kept : (X++G++Y).take f = A.take f := by
      apply List.ext_getElem?
      intro u
      by_cases lt : u < f
      · rw [List.getElem?_take_of_lt lt,List.getElem?_take_of_lt lt,same u lt]
      · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
          List.getElem?_eq_none (by rw [List.length_take];omega)]
    have pref : X++K <+: (X++G++Y).take f :=
      List.prefix_of_prefix_length_le pre (List.take_prefix ..)
        (by rw [List.length_take,List.length_append,List.length_append,List.length_append];omega)
    rw [kept] at pref
    exact pref.trans (List.take_prefix ..)
  obtain ⟨C,e⟩ := old
  rw [←e] at ca eq
  have c1 : F++K++(G.drop (2*b.length)++R) ∈ T.Can k := by
    unfold K
    rw [←List.append_assoc,List.append_assoc F,List.take_append_drop]
    exact cf
  exact collision mix hb hn fk size.ge c1 ca eq

end Burnside253.Paths.Track
end

-- Burnside253/SharpWitness
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Opposite continuations across a type-two turn. The prolonged
source relator accommodates both overhangs of the new reading. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a L U R S X Y P V Q A B G L' d₁ d₂ d₃ e₁ e₂ e₃ R' : Wd m}
local notation "cv" => T.toTower.cls k

private theorem augmented_for_turn (h : Ready T D L U R a S) :
    L++(List.replicate n a).flatten++U++R ∈ T.Can k := by
  obtain ⟨H,eq⟩ : ten a <+: U := S44b.prefix_pow_comparable
    (List.prefix_refl (List.replicate 10 a).flatten) ⟨S,h.eq⟩
    (by rw [ten,length_flatten_replicate];have := h.large;omega)
  have old : L++ten a++(H++R) ∈ T.Can k := by
    have mem := h.can
    rw [←eq] at mem
    simpa only [List.append_assoc] using mem
  have ext := T.ih11 k le_rfl a L (H++R) L (H++R) h.root.prim h.root.red h.root.fresh
    old old (n+10) (by omega)
  rw [flatten_replicate_add] at ext
  rw [←eq]
  simpa only [ten,List.append_assoc] using ext

private theorem splice_for_turn (hn : 1 ≤ n) (ha : Selection.Root T k a)
    (fr : FracPower a V) (long : 10*a.length ≤ V.length)
    (left : P++V++A ∈ T.Can k) (right : Q++V++B ∈ T.Can k) : P++V++B ∈ T.Can k := by
  obtain ⟨j,M,e⟩ := S44.rot_pow_prefix (k:=10) ha.prim.length_pos fr long
  have b := ha.rotate hn le_rfl j
  rw [← e] at left right ⊢
  simp only [List.append_assoc] at left right ⊢
  simpa only [List.append_assoc] using T.ih11 k le_rfl (a.rotate j) P (M++A) Q (M++B)
    b.prim b.red b.fresh (by rw [List.append_assoc];exact left)
    (by rw [List.append_assoc];exact right) 10 le_rfl

theorem witness_pair (h : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    (corr : Corresponds T D L R S X G Y) :
    (∃ F H, F++G++H ∈ T.Can k ∧ cv (L++U++R) * cv F = cv X) ∧
    (∃ F H, F++U++H ∈ T.Can k ∧ cv (X++G++Y) * cv F = cv L) := by
  have cb : X++G++Y ∈ T.Can k := by
    rw [←corr.result];exact T.toTower.can_mem _ le_rfl _
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := corr
  obtain ⟨_,_,lenP,lenQ,big,fr⟩ := h.margins sel cut hp hq hm
  have root := h.root.inverse le_rfl
  have base : d₂++V++(e₁++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← List.append_assoc,←cut.hv,←FreeGroup.invRev_append,h.eq,S41.invRev_pow]
  have extension : (List.replicate n a).flatten = U++invRev e₁++invRev V++invRev d₂ := by
    have eq := congrArg invRev base
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,S41.invRev_pow,
      List.append_assoc] at eq
    simpa only [List.append_assoc] using eq.symm
  have tri : cv d₁ * cv d₂ = cv d₃ := by
    rw [←T.toTower.cls_append]
    apply (T.toTower.cls_eq_iff le_rfl).mpr
    rw [←setData_can_of_le T D le_rfl]
    apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
    rw [Tower.cls_append]
    exact (setData T D).toTower.triAt_cls (i:=k) cut.triD
  have initial : cv (X++P) = cv L * cv d₂ := by
    rw [←hp,cut.hL,T.toTower.cls_append,←tri,←mul_assoc,T.toTower.cls_append]
  constructor
  · obtain ⟨N,pre,post,_,_⟩ := Burnside253.Paths.align h.pos root root base
      (by rw [FreeGroup.invRev_length];omega) fr
    have large := h.large
    have suf : invRev U <:+ (List.replicate n (invRev a)).flatten :=
      ⟨invRev S,by rw [←FreeGroup.invRev_append,h.eq,S41.invRev_pow]⟩
    have pu : P <:+ invRev U++d₂ := by
      have higher {W : Wd m} {t : ℕ} (s : W <:+ (List.replicate t (invRev a)).flatten)
          (le : t ≤ N+n) :
          W++d₂ <:+ (List.replicate (N+n) (invRev a)).flatten++d₂ := by
        obtain ⟨Z,e⟩ := s.trans (TowerFull.pow_suffix_le le)
        exact ⟨Z,by rw [←List.append_assoc,e]⟩
      exact List.suffix_of_suffix_length_le
        (pre.trans (higher (List.suffix_refl _) (by omega)))
        (higher suf (by omega)) (by rw [List.length_append,FreeGroup.invRev_length];omega)
    have qu : Q <+: e₁++invRev U :=
      List.prefix_of_prefix_length_le post (List.prefix_append ..)
        (by rw [List.length_append,FreeGroup.invRev_length];omega)
    obtain ⟨W,ew⟩ := pu
    obtain ⟨Z,ez⟩ := qu
    refine ⟨invRev R++W,Z++invRev L,?_,?_⟩
    · have aug := T.invRev_mem_can le_rfl (augmented_for_turn h)
      rw [FreeGroup.invRev_append,FreeGroup.invRev_append,FreeGroup.invRev_append,
        S41.invRev_pow,←base] at aug
      have tgt : invRev R++(invRev U++d₂)++V++(e₁++invRev U)++invRev L ∈ T.Can k := by
        simpa only [List.append_assoc] using aug
      rw [←ew,←ez] at tgt
      simpa only [List.append_assoc] using tgt
    · apply mul_right_cancel (b:=cv P)
      rw [mul_assoc,←T.toTower.cls_append,List.append_assoc _ W P,ew,
        ←T.toTower.cls_append k X P,initial]
      simp only [T.toTower.cls_append,T.toTower.cls_invRev]
      group
  · have period : FracPower a (invRev V) :=
      ⟨n,U++invRev e₁,invRev d₂,extension.symm⟩
    have fst : invRev Y++invRev Q++invRev V++(invRev P++invRev X) ∈ T.Can k := by
      simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl cb
    have snd : L++U++invRev e₁++invRev V++(invRev d₂++U++R) ∈ T.Can k := by
      have aug := augmented_for_turn h
      rw [extension] at aug
      simpa only [List.append_assoc] using aug
    have both := splice_for_turn h.pos h.root period
      (by rw [FreeGroup.invRev_length];omega) fst snd
    refine ⟨invRev Y++invRev Q++invRev V++invRev d₂,R,?_,?_⟩
    · simpa only [List.append_assoc] using both
    · rw [←List.append_assoc X (P++V) Q,←List.append_assoc X P V]
      simp only [T.toTower.cls_append,T.toTower.cls_invRev] at initial ⊢
      rw [initial]
      group

end Burnside253.Paths.Track
end

-- Burnside253/SharpTwo
section
-- SPDX-License-Identifier: GPL-3.0-only





set_option linter.unusedSectionVars false


/-! For a fixed left endpoint compare the shorter of the two readings
with both versions of the right neighbour. The overlap in either
comparison is strictly shorter than two periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k p q r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B : Wd m} {I I' J J' Z : Span}

theorem cross_two (mix : PairMix T) (ed : Square.Side T D q A B J J')
    (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start)
    (same : I.start = I'.start) (full : SamePrefix A B (I.start+p)) :
    min I.stop I'.stop < J.start + 2*p ∧ min I.stop I'.stop < J'.start + 2*p := by
  have early := old.order (ed.bars sel hn).1 lt
  have later := now.order (ed.bars sel hn).2 lt'
  obtain ⟨before,x,cx,rfl,rx⟩ := old
  obtain ⟨after,y,cy,py,ry⟩ := now
  have eq : x = y := by
    apply eq_of_one (s:=I.start) (n:=x.p) _ py.symm le_rfl
    intro i l u
    apply Option.some.inj
    rw [←rx.at_pos _ l (by unfold Span.stop;omega),full i u,
      ry.at_pos _ (by omega) (by unfold Span.stop;omega)]
  subst y
  let w := min I.stop I'.stop
  have shared : SamePrefix A B w := by
    intro t h
    by_cases low : t < I.start
    · exact full t (by omega)
    rw [rx.at_pos t (by omega) (by unfold w at h;omega),
      ry.at_pos t (by omega) (by unfold w at h;omega)]
  have read := rx.restrict (a:=I.start) (b:=w) le_rfl
    (by unfold w Span.stop;omega) (min_le_left ..)
  have read' := ry.restrict (a:=I'.start) (b:=w) le_rfl
    (by unfold w Span.stop;omega) (min_le_right ..)
  obtain ⟨L,U,R,a,S,X,G,Y,h,corr,_,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨⟨F,H,cF,eF⟩,⟨P,Q,cP,eP⟩⟩ := witness_pair h sel corr
  have cb : X++G++Y ∈ T.Can k := by
    rw [←corr.result];exact T.toTower.can_mem _ le_rfl _
  change I.stop < J.start+J.width at early
  change I'.stop < J'.start+J'.width at later
  rw [st,wd] at early
  rw [st',wd'] at later
  rw [st] at lt
  rw [st'] at lt'
  rw [st,st']
  constructor
  · by_contra! bad
    exact prefix_collision mix cb cP eP cx (fun t u => (shared t u).symm)
      read lt.le bad (by omega)
  · by_contra! bad
    exact prefix_collision mix h.can cF eF cx shared read' lt'.le bad (by omega)

/-- A strict gain implies a short overlap on the input side with every
thirty-period right guard. -/
theorem cross_before (mix : PairMix T) (ed : Square.Side T D q A B J J')
    (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start)
    (same : I.start = I'.start) (full : SamePrefix A B (I.start+p))
    (gain : I.width < I'.width)
    (guard : Bar (nextRoots T hn) A r Z) (next : I.start < Z.start)
    (marked : Marked (nextRoots T hn) A r Z 30) : I.contact Z < 2*p := by
  rcases lt_or_ge Z.start J.start with before|after
  · have copy := (Corner.prefix_far ed sel old guard next before (.inr marked)).1
    have eq := (copy.inject now same).1
    rw [eq] at gain
    omega
  have := (cross_two mix ed sel old now lt lt' same full).1
  have := old.pos
  unfold Span.contact Span.stop at *
  omega

end Burnside253.Paths.Track
end

-- Burnside253/HiddenCut
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A separator with 45 periods, or two separators with 25 periods
each, leaves a separator after either adjacent turn. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k p q r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B : Wd m} {I I' J J' H K H' : Span}

namespace Hidden

/-- The contact at the far side of a guard may use at most four
periods once the guard has less than 31 periods remaining. -/
def Buffer (p : ℕ) (H I : Span) : Prop :=
  31*p ≤ H.width ∨ (24*p ≤ H.width ∧ (I.contact H + 21*p ≤ H.width ∨ H.contact I + 21*p ≤ H.width))

theorem Buffer.reflect {v : ℕ} (h : Buffer p H I) (ha : H.stop ≤ v) (hb : I.stop ≤ v) :
    Buffer p (H.reflect v) (I.reflect v) := by
  unfold Buffer
  rw [Span.width_reflect,Span.reflect_contact ha hb,Span.reflect_contact hb ha]
  unfold Buffer at h
  tauto

theorem Buffer.unreflect {v : ℕ} (h : Buffer p (H.reflect v) (I.reflect v))
    (ha : H.stop ≤ v) (hb : I.stop ≤ v) : Buffer p H I := by
  unfold Buffer at h
  rw [Span.width_reflect,Span.reflect_contact ha hb,Span.reflect_contact hb ha] at h
  unfold Buffer
  tauto

theorem cut (ed : Square.Side T D r A B J J') (sel : D.Rel = Selection.nextRel T k)
    (middle : Bar (nextRoots T hn) A p H) (ord : H.start < J.start)
    (wide : 24*p ≤ H.width) : ∃ l, SamePrefix A B l ∧
      H.stop < l + 10*p + H.contact J := by
  have last := middle.order (ed.bars sel hn).1 ord
  have contact := (middle.contact (ed.bars sel hn).1 ord).1
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := middle
  refine ⟨l,change.same,?_⟩
  have cut := change.oldCut
  have pos := x.pos
  unfold Span.contact at contact ⊢
  rw [st] at contact ord ⊢
  by_cases early : H.stop < l
  · omega
  have side := change.oldSide.bound cx
    (read.restrict (a:=max H.start l) (b:=min H.stop L.length)
      (by omega) (by unfold Span.stop at *;omega) (by omega)) (by omega) (by omega)
  simp only [Span.stop] at side contact ⊢; omega

private theorem compare_run {l : ℕ} (pref : SamePrefix A B l)
    (old : Bar (nextRoots T hn) A p H) (now : Bar (nextRoots T hn) B p H')
    (same : H.start = H'.start) (room : H.start+p ≤ l) :
    min H.stop l ≤ H'.stop ∧ (H.stop < l → H'.stop = H.stop) := by
  obtain ⟨⟨wide,_⟩,x,cx,rfl,rx⟩ := old
  obtain ⟨⟨wide',_⟩,y,cy,py,ry⟩ := now
  have eq : x = y := by
    apply eq_of_one (s:=H.start) (n:=x.p) _ py.symm le_rfl
    intro i lo hi
    apply Option.some.inj
    rw [←rx.at_pos _ lo (by unfold Span.stop;omega),pref i (by omega),
        ry.at_pos _ (by omega) (by unfold Span.stop;omega)]
  subst y
  have hi : min H.stop l ≤ H'.stop := by
    by_contra! bad
    exact ry.right ((pref _ (by omega)).symm.trans (rx.at_pos _ (by unfold Span.stop;omega) (by omega)))
  refine ⟨hi,?_⟩
  intro e
  by_contra! bad
  exact rx.right ((pref _ e).trans (ry.at_pos _ (by unfold Span.stop;omega) (by omega)))

theorem keep (ed : Square.Side T D r A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A s I) (now : Bar (nextRoots T hn) B s I')
    (same : I.start = I'.start) (middle : Bar (nextRoots T hn) A p H)
    (lt : I.start < H.start) (ord : H.start < J.start)
    (room : Buffer p H I) : I.width = I'.width := by
  rcases room with full|⟨wide,small⟩
  · have copy := (Corner.prefix_far ed sel old middle lt ord (.inr (Marked.of_long middle full))).1
    rw [(copy.inject now same).1]
  have right := (middle.contact (ed.bars sel hn).1 ord).1
  obtain ⟨l,pref,bound⟩ := cut ed sel middle ord wide
  have low : I.stop < l := by
    rcases small with le|le <;> simp only [Span.contact,Span.stop] at le right bound ⊢ <;> omega
  have := (compare_run pref old now same (by have := old.large;unfold Span.stop at low;omega)).2 low
  unfold Span.stop at this
  omega

/-- If a second 25-period separator lies to the right, no more than
one period of the first separator can be cut away. -/
theorem two_keep (ed : Square.Side T D r A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p H) (now : Bar (nextRoots T hn) B p H')
    (same : H.start = H'.start) (first : 25*p ≤ H.width)
    (second : Bar (nextRoots T hn) A q K) (wide : 25*q ≤ K.width)
    (lt : H.start < K.start) (ord : K.start < J.start) :
    24*p ≤ H'.width := by
  have cross := small_sum old second lt
  have right := (second.contact (ed.bars sel hn).1 ord).1
  obtain ⟨l,pref,bound⟩ := cut ed sel second ord (by omega)
  have low : H.stop ≤ l+p := by
    simp only [Span.contact,Span.stop] at cross right bound ⊢
    omega
  have := (compare_run pref old now same (by unfold Span.stop at low;omega)).1
  unfold Span.stop at low this
  omega

def Sufficient (F : Roots (Fin m × Bool)) (A : Wd m) (p : ℕ) (H J : Span) : Prop :=
  45*p ≤ H.width ∨ (25*p ≤ H.width ∧
    ∃ q K, Bar F A q K ∧ H.start < K.start ∧ K.start < J.start ∧ 25*q ≤ K.width)

theorem carry (mix : PairMix T) (ed : Square.Side T D r A B J J')
    (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p H) (lt : H.start < J.start)
    (room : Sufficient (nextRoots T hn) A p H J) :
    ∃ H', Bar (nextRoots T hn) B p H' ∧ H'.start = H.start ∧ H'.start < J'.start ∧
      Buffer p H' J' := by
  have pos := old.pos
  have wide : 25*p ≤ H.width := room.elim (by omega) And.left
  have good : 21*p + H.contact J ≤ H.width := by
    rcases room with w|⟨_,q,K,k,l,r,v⟩
    · have := (old.contact (ed.bars sel hn).1 lt).1
      omega
    have u := (old.contact k l).2
    have t := (k.contact (ed.bars sel hn).1 r).1
    unfold Span.contact Span.stop at u t ⊢
    omega
  obtain ⟨H',now,front,next,_⟩ := Corner.passLeft (d:=21*p) ed sel old lt (.inl ⟨rfl,.inl good⟩)
  refine ⟨H',now,front.same.symm,next,?_⟩
  by_cases full : 31*p ≤ H'.width
  · exact .inl full
  have same := front.same
  have minw : 24*p ≤ H'.width := by
    rcases room with w|⟨_,q,K,k,l,r,v⟩
    · have := front.loss
      omega
    have := two_keep ed sel old now same wide k v l r
    omega
  
  have small : H'.contact J' + 21*p ≤ H'.width := by
    have := (cross_two mix ed sel old now lt next same (Marked.take_prefix front.full same)).2
    unfold Span.contact
    unfold Span.stop at *
    omega
  exact .inr ⟨minw,.inr small⟩

end Hidden
end Burnside253.Paths.Track
end

-- Burnside253/CubeFirst
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Every turn strictly to the right of a fixed index preserves
the prefix through its first 30 periods. Only the immediate neighbour
can spend any of the initial marked interval. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O A : Config m} {s : Finset ℕ}

theorem Reach.first32 (h : Reach T D hn N p O s A) (hi : On N i)
    (past : ∀ j ∈ s, i < j) :
    (A.s i).start = (O.s i).start ∧ 25*p i ≤ (A.s i).width ∧
    A.w.take ((O.s i).start+25*p i) = O.w.take ((O.s i).start+25*p i) := by
  induction h with
  | base valid =>
    have low := valid.low _ hi
    simp [debt] at low
    exact ⟨rfl,by omega,rfl⟩
  | @turn s A B j prev hj fresh valid move ih =>
    have lt := past j (Finset.mem_insert_self j s)
    have keep := move.left i hi lt
    have earlier : ∀ t ∈ s, i < t := fun t ht => past t (Finset.mem_insert_of_mem ht)
    obtain ⟨st,wide,pref⟩ := ih earlier
    have wide' : 25*p i ≤ (B.s i).width := by
      have no : i-1 ∉ insert j s := fun h => by have := past _ h;omega
      by_cases pos : 0 < i
      · have ok := valid.beside hi no (Or.inr (show i-1+1=i by omega))
        exact ok
      exact (pos hi.1).elim
    have bound : (O.s i).start+25*p i ≤ (A.s i).stop - ((A.s i).width-(B.s i).width) := by
      unfold Square.Span.stop
      omega
    have stable := congrArg (List.take ((O.s i).start+25*p i))
      (Bridge.keep_actual (prev.valid.bar _ hi) (valid.bar _ hi) keep).symm
    simp only [List.take_take,Nat.min_eq_left bound] at stable
    exact ⟨keep.same.symm.trans st,wide',stable.trans pref⟩

namespace Cube
variable (g : Cube T D hn N p O)

theorem first32 (hi : On N i) (x : State) (past : ∀ j ∈ active N x, i < j) :
    ((g.v x).s i).start = (O.s i).start ∧ 25*p i ≤ g.w x i ∧
    (g.v x).w.take ((O.s i).start+25*p i) = O.w.take ((O.s i).start+25*p i) :=
  (g.reach x).first32 hi past

theorem fixed_prefix (hi : On N i) (x : State) (off : x i = false)
    (before : ∀ j, On N j → j < i → x j = false) :
    O.w.take (((g.v x).s i).start + 25*p i) =
      (g.v x).w.take (((g.v x).s i).start + 25*p i) := by
  have past : ∀ j ∈ active N x, i < j := by
    intro j hj
    obtain ⟨on,yes⟩ := mem_active.mp hj
    rcases lt_trichotomy j i with lt|eq|gt
    · rw [before j on lt] at yes
      contradiction
    · rw [eq,off] at yes
      contradiction
    · exact gt
  obtain ⟨st,_,pref⟩ := g.first32 hi x past
  rw [st,pref]

end Cube
end Burnside253.Paths.Track
end

-- Burnside253/NearKeep
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A tenth power entirely before the first switched site protects
at least its first letter, including after all later switches. -/
namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {P Q b : Wd m} {p : ℕ → ℕ} {O : Config m}

theorem near_protect (g : Cube T D hn N p O) {x : Descending.State}
    (hi : On N i) (bit : x i = true) (before : ∀ j, On N j → j < i → x j = false)
    (eq : O.w = P++ten b++Q) (hb : Selection.Root T k b)
    (le : (P++ten b).length ≤ (O.s i).start) :
    ∃ W, W <+: O.w ∧ W <+: (g.v x).w ∧ P.length < W.length := by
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

  change Square.Side T D (p i) (g.v y).w (g.v x).w ((g.v y).s i) ((g.v x).s i) at side
  obtain ⟨L,U,R,a,S,X,G,Y,w,f,_,old,out,start,_⟩ := side
  obtain ⟨_,_,l,_,_,_,ch,_⟩ := w.left_change g.rules.selected f
  rw [old] at pre
  have copy : SamePrefix O.w (L++U++R) (O.s i).start := by
    intro j hj
    have small : j < (O.s i).start+25*p i := by omega
    rw [← List.getElem?_take_of_lt small,← pre,List.getElem?_take_of_lt small]
  rw [List.length_append,ten,length_flatten_replicate] at le
  have safe : P.length < l := by
    by_contra! cut
    obtain ⟨u,read⟩ := (frac_iff hb.prim P (ten b) Q).mp ⟨10,List.infix_refl _⟩
    have cur : (nextRoots T hn).family.current (lineOf b hb.prim u) := ⟨b,hb,u,rfl⟩
    apply ch.oldSide _ cur P.length P.length cut (by change P.length+10*b.length ≤ L.length;omega)
    intro j hj
    change j < 10*b.length at hj
    rw [← copy _ (by omega),eq]
    exact read.at_pos _ (by omega) (by rw [ten,length_flatten_replicate];omega)
  have pos := hb.prim.length_pos
  have shared : O.w.take (P.length+1) = (g.v x).w.take (P.length+1) := by
    rw [out]
    apply List.ext_getElem?
    intro j
    by_cases hj : j < P.length+1
    · rw [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj,
        copy _ (by omega),ch.same _ (by omega)]
    · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
        List.getElem?_eq_none (by rw [List.length_take];omega)]
  refine ⟨O.w.take (P.length+1),List.take_prefix _ _,by rw [shared];exact List.take_prefix _ _,?_⟩
  rw [List.length_take,eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  omega

end Burnside253.Paths.Track.Cube
end
