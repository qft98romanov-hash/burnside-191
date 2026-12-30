module
public import Stage07
public import Stage08
public import Stage10

@[expose] public section

-- Burnside253/TrackStepCarry
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Actual images of all bars on either side of one turn.
Only the adjacent bar is required to have 32 periods. Its unchanged
part protects every bar beyond it, including both blockers. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)

variable {m n k p q r d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B : Wd m} {I J J' M : Span} {hn : 1 ≤ n}

private theorem common_take {α : Type} {w v : List α} {l t : ℕ}
    (h : SamePrefix w v l) (le : t ≤ l) : w.take t = v.take t := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < t
  · rw [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj]
    exact h j (hj.trans_le le)
  · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
      List.getElem?_eq_none (by rw [List.length_take];omega)]

/-- The part of the left bar outside the loss budget is literally unchanged. -/
theorem prefix_near (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (ord : I.start < J.start)
    (big : 32*p ≤ I.width) :
    A.take (I.stop-21*p) = B.take (I.stop-21*p) := by
  have early := old.order (ed.bars sel hn).1 ord
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  rw [st] at ord
  change I.stop < J.start + J.width at early
  rw [st,wd] at early
  have bound := (change.old_cost read cx ord early (Nat.add_le_add_left big _)).2
  exact common_take change.same (by omega)

/-- A 32-period bar separates the current bar from the turn. -/
theorem prefix_far (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (middle : Bar (nextRoots T hn) A r M)
    (lt : I.start < M.start) (ord : M.start < J.start) (big : 31*r ≤ M.width) :
    Bar (nextRoots T hn) B p I ∧ Front p 0 A B I I ∧ I.start < J'.start := by
  have joint := old.contacts (j:=21) middle (ed.bars sel hn).1 lt ord (by omega)
  have first := old.order middle lt
  have early := middle.order (ed.bars sel hn).1 ord
  have after := (ed.bars sel hn).2
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,central,hc,_,length⟩ := ready.left_change_plus sel corr
  obtain ⟨large,u,cu,rfl,f⟩ := old
  obtain ⟨_,x,cx,rfl,read⟩ := middle
  rw [st] at ord
  change M.stop < J.start + J.width at early
  rw [st,wd] at early
  have cut := change.oldCut
  have bound : I.stop < l := by
    by_contra! bad
    have side := change.oldSide.bound cx
      (read.restrict (a:=max M.start l) (b:=min M.stop L.length)
        (by omega) (max_le (le_min read.order (by omega)) (le_min (by omega) (by omega))) (by omega)) (by omega) (by omega)
    unfold Span.contact at joint
    rw [st] at joint
    unfold Span.stop at *
    omega
  have newer := change.newCut
  have cp := change.newRead.order
  have copy := f.copy change.same bound (by have := change.newRead.bound;omega)
  have cl : Closed (nextRoots T hn) (X++G++Y) I.start I.stop := by
    intro v b d cv rd le ge
    have := change.oldCut
    have := change.old.bound
    have := change.old.order
    have rev : SamePrefix (X++G++Y) (L++U++R) l := fun i hi => (change.same i hi).symm
    have pre := (rd.restrict (a:=b) (b:=min d l) le_rfl
      (by have := f.order;omega) (by omega)).copy rev (by omega) (by omega)
    have := large.2 cv pre le (by omega)
    omega
  have size := large.1
  have bar : Bar (nextRoots T hn) (X++G++Y) u.p I := ⟨⟨size,cl⟩,u,cu,rfl,copy⟩
  refine ⟨bar,⟨rfl,le_rfl,le_rfl,common_take change.same (by omega),
    common_take change.same (by unfold Span.stop at *;omega)⟩,?_⟩
  have final : I.stop < J'.stop := by unfold Span.stop at *;omega
  rcases lt_trichotomy I.start J'.start with a|a|a
  · exact a
  · rw [(bar.inject after a).1] at final;omega
  · have := after.order bar a;omega

/-- Either the adjacent bar itself is long, or a long intermediate
bar allows a zero budget. Even in the second case the equality
alternative of `Neighbors` holds. -/
theorem passLeft (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (lt : I.start < J.start)
    (budget : (d = 21*p ∧ 32*p ≤ I.width) ∨
      (d = 0 ∧ ∃ r M, Bar (nextRoots T hn) A r M ∧
        I.start < M.start ∧ M.start < J.start ∧ 31*r ≤ M.width)) :
    ∃ K, Bar (nextRoots T hn) B p K ∧ Front p d A B I K ∧ K.start < J'.start ∧
      Neighbors T D hn p q I.width K.width := by
  rcases budget with ⟨rfl,big⟩|⟨rfl,r,M,middle,first,second,big⟩
  · obtain ⟨K,bar,same,ord,loss,gain,near⟩ := ed.carry sel old lt big
    have fl := prefix_near ed sel old lt big
    refine ⟨K,bar,⟨same,loss.le,gain.le,fl,?_⟩,ord,near⟩
    rw [←same]
    have le : I.start+10*p ≤ I.stop-21*p := by unfold Span.stop;omega
    simpa only [List.take_take,Nat.min_eq_left le] using congrArg (List.take (I.start+10*p)) fl
  · obtain ⟨bar,front,ord⟩ := prefix_far ed sel old middle first second big
    exact ⟨I,bar,front,ord,.inl rfl⟩

private theorem mirror_lt (left : Bar (nextRoots T hn) A p I)
    (right : Bar (nextRoots T hn) A q J) (lt : I.start < J.start) :
    (J.reflect A.length).start < (I.reflect A.length).start := by
  have := left.order right lt
  have := right.bound
  simp only [Span.reflect]; omega

/-- Apply the same argument to the reflected word, including reflection
of the intermediate bar when present. -/
theorem passRight (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (lt : J.start < I.start)
    (budget : (d = 21*p ∧ 32*p ≤ I.width) ∨
      (d = 0 ∧ ∃ r M, Bar (nextRoots T hn) A r M ∧
        J.start < M.start ∧ M.start < I.start ∧ 31*r ≤ M.width)) :
    ∃ K, Bar (nextRoots T hn) B p K ∧ Back p d A B I K ∧ J'.start < K.start ∧
      Neighbors T D hn p q I.width K.width := by
  obtain ⟨before,after⟩ := ed.bars sel hn
  have prev := passLeft (d:=d) (ed.mirror sel) sel (old.mirror sel) (mirror_lt before old lt)
  obtain ⟨M,bar,front,ord,near⟩ := prev (by
    rcases budget with h|⟨e,r,P,mid,one,two,big⟩
    · exact .inl h
    · exact .inr ⟨e,r,_,mid.mirror sel,mirror_lt mid old two,mirror_lt before mid one,big⟩)
  have back := bar.mirror sel
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at back
  have e := bar.order (after.mirror sel) ord
  have bound := bar.bound
  rw [FreeGroup.invRev_length] at bound
  refine ⟨M.reflect B.length,back,?_,?_,near⟩
  · unfold Back
    rw [Span.refl_twice bound]
    exact front
  · rw [Span.end_refl after.bound] at e
    simp only [Span.reflect]; omega

end Burnside253.Paths.Track
end

-- Burnside253/CornerStep
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k p q d j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I J K : Span}

namespace Marked
theorem payBound (h : Marked F A p I (j+d)) (now : Bar F B p K) (same : I.start = K.start)
    (full : SamePrefix A B (I.start+p)) (size : p ≤ I.width)
    (len : I.width ≤ K.width+d*p) : Marked F B p K j := by
  obtain ⟨x,cx,rfl,rx,a,lo,hi,clean⟩ := h
  obtain ⟨_,y,cy,py,ry⟩ := now
  have eq : x = y := by
    apply eq_of_one (s:=I.start) (n:=x.p) _ py.symm le_rfl
    intro i l u
    apply Option.some.inj
    rw [←rx.at_pos _ l (by unfold Span.stop;omega),full i u,
      ry.at_pos _ (by omega) (by unfold Span.stop;omega)]
  subst y
  rw [Nat.add_mul] at hi
  unfold Span.stop at hi
  exact ⟨x,cy,py,ry,a,by omega,by unfold Span.stop;omega,clean⟩
end Marked
end Burnside253.Paths.Track

/-! The contact invariant is preserved under every ordered step. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B : Config m} {p : ℕ → ℕ} {s : Finset ℕ}

/-- A turn away from the seam translates both of its endpoints by
the same amount. The actual contact is therefore unchanged. -/
theorem Step.stable_touch (ed : Step T D hn N p i A B)
    (old : Ordered (nextRoots T hn) N p A) (now : Ordered (nextRoots T hn) N p B)
    (ne : j ≠ i) (ne' : j+1 ≠ i) : touch N A j = touch N B j := by
  unfold touch
  split
  swap
  · rfl
  next pair =>
    obtain ⟨hj,hj'⟩ := pair
    rcases lt_or_gt_of_ne ne with lo|hi
    · have u := ed.left _ hj lo
      have a := u.same
      have b := (ed.left _ hj' (by omega)).same
      have c := u.loss
      have d := u.gain
      rw [cost,ite_eq_right ne'] at c d
      unfold Span.contact Span.stop
      omega
    · have u := ed.right _ hj' (by omega)
      have a := Front.same (ed.right _ hj hi)
      have b := Front.same u
      have c := Front.loss u
      have d := Front.gain u
      rw [cost,ite_eq_right (by omega : i+1 ≠ j+1),Span.width_reflect,Span.width_reflect] at c d
      have := (old.bar _ hj).bound
      have := (old.bar _ hj').bound
      have := (now.bar _ hj).bound
      have := (now.bar _ hj').bound
      simp only [Span.reflect,Span.contact,Span.stop] at *
      omega

theorem Step.width_balance (ed : Step T D hn N p i A B) (fresh : i ∉ s)
    (hj : On N j) (ne : j ≠ i) :
    (A.s j).width + debt s j (p j) ≤ (B.s j).width + debt (insert i s) j (p j) ∧
    (B.s j).width + debt s j (p j) ≤ (A.s j).width + debt (insert i s) j (p j) := by
  rw [debt_charge fresh hj.1]
  rcases lt_or_gt_of_ne ne with l|r
  · have f := ed.left j hj l
    have := f.loss
    have := f.gain
    omega
  · have f := ed.right j hj r
    have loss := Front.loss f
    have gain := Front.gain f
    simp only [Span.width_reflect] at loss gain
    omega

theorem Reserve.left_need (h : Reserve n N p s A) (hj : On N j) (hi : On N i)
    (fresh : i ∉ s) (near : i+1 = j) :
    20*p j + (A.s i).contact (A.s j) ≤ (A.s j).width := by
  have lo := h.keep j hj
  have eq : j-1 = i := by omega
  have f := touch_left (A:=A) hj (show On N (j-1) from eq.symm ▸ hi)
  rw [eq] at f
  rw [remaining,eq,ite_eq_right fresh,f] at lo
  have := charge_ge (p j) ((A.s i).contact (A.s j))
  split_ifs at lo <;> omega

theorem Reserve.right_need (h : Reserve n N p s A) (hj : On N j) (hi : On N i)
    (fresh : i ∉ s) (near : j+1 = i) :
    20*p j + (A.s j).contact (A.s i) ≤ (A.s j).width := by
  have lo := h.keep j hj
  have f := touch_right (A:=A) hj (show On N (j+1) from near.symm ▸ hi)
  rw [near] at f
  rw [remaining,near,ite_eq_right fresh,f] at lo
  have := charge_ge (p j) ((A.s j).contact (A.s i))
  split_ifs at lo <;> omega

private theorem Reserve.other_step (h : Reserve n N p s A)
    (sel : D.Rel = Selection.nextRel T k)
    (old : Ordered (nextRoots T hn) N p A) (now : Ordered (nextRoots T hn) N p B)
    (hi : On N i) (fresh : i ∉ s) (ed : Step T D hn N p i A B)
    (hj : On N j) (ne : j ≠ i) :
    (if j ∈ s then 11*p j else 10*p j) + remaining N B (insert i s) j (p j) ≤ (B.s j).width ∧
    (j ∉ s → (B.s j).width + 72*p j ≤ n*p j + spent N B (insert i s) j (p j) + allowance N p j) := by
  have low := h.keep j hj
  have high := h.high j hj
  have pos := hj.1
  by_cases left : j-1 = i
  · have near : i+1=j := by omega
    have keep := ed.stable_touch old now ne (show j+1 ≠ i by omega)
    have hl : On N (j-1) := left.symm ▸ hi
    have c := touch_left (A:=A) hj hl
    have c' := touch_left (A:=B) hj hl
    rw [left] at c c'
    have same : A.w.length-(A.s j).stop = B.w.length-(B.s j).stop :=
      Front.same (ed.right j hj (by omega))
    have loss := ed.side.loss_right sel (old.bar _ hj) (now.bar _ hj) same
      (h.left_need hj hi fresh near)
    simp only [remaining,spent,Finset.mem_insert,ne,left,show j+1 ≠ i by omega,false_or,
      true_or,ite_true,ite_eq_right fresh,c,c',keep] at low high ⊢
    have := charge_ge (p j) ((A.s i).contact (A.s j))
    refine ⟨by split_ifs at low ⊢ <;> omega,?_⟩
    intro nj
    have gain := ed.side.gain_right_paid sel (old.bar _ hj) (now.bar _ hj)
      (old.lt _ _ hi hj (by omega)) same (.inr (h.left_need hj hi fresh near))
    have := high nj
    omega
  by_cases right : j+1 = i
  · have keep := ed.stable_touch old now left (show j-1+1 ≠ i by omega)
    have hr : On N (j+1) := right.symm ▸ hi
    have c := touch_right (A:=A) hj hr
    have c' := touch_right (A:=B) hj hr
    rw [right] at c c'
    have same := (ed.left j hj (by omega)).same
    have loss := ed.side.loss_left sel (old.bar _ hj) (now.bar _ hj) same
      (h.right_need hj hi fresh right)
    simp only [remaining,spent,Finset.mem_insert,ne,right,left,false_or,true_or,ite_true,
      ite_eq_right fresh,c,c',keep] at low high ⊢
    have := charge_ge (p j) ((A.s j).contact (A.s i))
    refine ⟨by split_ifs at low ⊢ <;> omega,?_⟩
    intro nj
    have gain := ed.side.gain_left_paid sel (old.bar _ hj) (now.bar _ hj)
      (old.lt _ _ hj hi (by omega)) same (.inr (h.right_need hj hi fresh right))
    have := high nj
    omega
  have keep₁ := ed.stable_touch old now left (show j-1+1 ≠ i by omega)
  have keep₂ := ed.stable_touch old now ne right
  have eq := ed.width_balance fresh hj ne
  simp only [debt,Finset.mem_insert,left,right,false_or] at eq
  have width : (B.s j).width = (A.s j).width := by omega
  simp only [remaining,spent,Finset.mem_insert,ne,left,right,false_or,keep₁,keep₂,width] at low high ⊢
  exact ⟨low,high⟩

theorem Reserve.clean_after (h : Reserve n N p s A)
    (sel : D.Rel = Selection.nextRel T k)
    (old : Ordered (nextRoots T hn) N p A) (now : Ordered (nextRoots T hn) N p B)
    (hi : On N i) (fresh : i ∉ s) (ed : Step T D hn N p i A B)
    (hj : On N j) (nj : j ∉ insert i s) :
    Marked (nextRoots T hn) B.w (p j) (B.s j) (due N B (insert i s) j (p j)) := by
  rw [Finset.mem_insert,not_or] at nj
  have mark := h.stamp j hj nj.2 _ old
  have pos := hj.1
  have prev := old.bar j hj
  have curr := now.bar j hj
  have far (l : j-1 ≠ i) (r : j+1 ≠ i) :
      due N A s j (p j) = due N B (insert i s) j (p j) := by
    have t := ed.stable_touch old now l (show j-1+1 ≠ i by omega)
    have u := ed.stable_touch old now nj.1 r
    simp [due,unpaid,Discount,Finset.mem_insert,nj.1,l,r,t,u]
  rcases lt_or_gt_of_ne nj.1 with l|r
  · have f := ed.left j hj l
    have pre := Marked.take_prefix f.full f.same
    by_cases near : j+1 = i
    · have loss := ed.side.loss_left sel prev curr f.same (h.right_need hj hi fresh near)
      have stable := ed.stable_touch old now (show j-1 ≠ i by omega) (show j-1+1 ≠ i by omega)
      have choice : due N A s j (p j) = due N B (insert i s) j (p j) + 20 ∨
          (due N A s j (p j) = due N B (insert i s) j (p j) + 15 ∧ touch N A j ≤ 2*p j) := by
        by_cases l : j-1 ∈ s <;> by_cases d : touch N B (j-1) ≤ 2*p j <;>
          by_cases c : touch N A j ≤ 2*p j <;>
          simp [due,unpaid,Discount,near,fresh,l,show j-1 ≠ i by omega,stable,d,c]
      rcases choice with eq|⟨eq,small⟩
      swap
      · have c := touch_right (A:=A) hj (show On N (j+1) from near.symm ▸ hi)
        rw [near] at c
        rw [eq] at mark
        exact mark.payBound (d:=15) curr f.same pre (by have := prev.large;omega) (by omega)
      rw [eq] at mark
      exact mark.pay_front curr (old.bar i hi) (old.lt _ _ hj hi l) f.same pre loss.le
    rw [far (by omega) near] at mark
    have loss := f.loss
    rw [cost, ite_eq_right near] at loss
    exact mark.copy_front curr f.same pre (by have := prev.large;omega) (by omega)
  · have f := ed.right j hj r
    have pre := Marked.take_prefix (Front.full f) (Front.same f)
    have mark' := mark.mirror (by unfold due unpaid; split_ifs <;> omega) (prev.mirror sel)
    apply Marked.unmirror curr (by unfold due unpaid; split_ifs <;> omega)
    by_cases near : i+1 = j
    · have loss := ed.side.loss_right sel prev curr (Front.same f) (h.left_need hj hi fresh near)
      have eqi : j-1 = i := by omega
      have stable := ed.stable_touch old now (show j ≠ i by omega) (show j+1 ≠ i by omega)
      have choice : due N A s j (p j) = due N B (insert i s) j (p j) + 20 ∨
          (due N A s j (p j) = due N B (insert i s) j (p j) + 15 ∧ touch N A i ≤ 2*p j) := by
        by_cases l : j+1 ∈ s <;> by_cases d : touch N B j ≤ 2*p j <;>
          by_cases c : touch N A i ≤ 2*p j <;>
          simp [due,unpaid,Discount,eqi,fresh,l,show j+1 ≠ i by omega,stable,d,c]
      rcases choice with eq|⟨eq,small⟩
      swap
      · have c := touch_left (A:=A) hj (show On N (j-1) from eqi.symm ▸ hi)
        rw [eqi] at c
        rw [eq] at mark'
        exact mark'.payBound (d:=15) (curr.mirror sel) (Front.same f) pre
          (by rw [Span.width_reflect];have := prev.large;omega)
          (by simp only [Span.width_reflect];omega)
      rw [eq] at mark'
      apply mark'.pay_front (curr.mirror sel) ((old.bar i hi).mirror sel)
        ((Marked.reflect_lt (old.bar i hi) prev).mpr (old.lt _ _ hi hj r)) (Front.same f) pre
      rw [Square.Span.reflect_contact (old.bar i hi).bound prev.bound]
      exact loss.le
    rw [far (by omega) (by omega)] at mark'
    have loss := Front.loss f
    rw [cost,ite_eq_right near] at loss
    exact mark'.copy_front (curr.mirror sel) (Front.same f) pre
      (by rw [Span.width_reflect];have := prev.large;omega) (by omega)

theorem Reserve.after (h : Reserve n N p s A) (sel : D.Rel = Selection.nextRel T k)
    (old : Ordered (nextRoots T hn) N p A) (now : Ordered (nextRoots T hn) N p B)
    (hi : On N i) (fresh : i ∉ s) (ed : Step T D hn N p i A B)
    (pay : 51*p i + 2 ≤ (B.s i).width + debt s i (p i) + edgeCredit N i (p i)) :
    Reserve n N p (insert i s) B := by
  constructor
  · intro j hj
    by_cases eq : j=i
    · subst j
      have := h.high i hi fresh
      have := old.spent_le (s:=s) hi
      have := (ed.side.cost sel).1
      rw [ite_eq_left (Finset.mem_insert_self i s),ite_eq_left (Finset.mem_insert_self i s),debt_charge fresh hi.1]
      omega
    have low := h.low j hj
    have balance := (ed.width_balance fresh hj eq).1
    simp only [Finset.mem_insert,eq,false_or]
    exact low.trans (Nat.add_le_add_right balance _)
  · intro j hj no
    rw [Finset.mem_insert,not_or] at no
    exact (h.other_step sel old now hi fresh ed hj no.1).2 no.2
  · intro j hj
    by_cases eq : j=i
    · subst j
      rw [if_pos (Finset.mem_insert_self _ _)]
      exact h.center_keep sel old now hi fresh ed.side pay
    simp only [Finset.mem_insert,eq,false_or]
    exact (h.other_step sel old now hi fresh ed hj eq).1
  · intro j hj nj F ord
    exact (h.clean_after sel old now hi fresh ed hj nj).reroot (ord.bar j hj)

  · intro j mj
    rcases Finset.mem_insert.mp mj with rfl|old
    · exact hi
    · exact h.inside _ old

end Burnside253.Paths.Track
end

-- Burnside253/CornerCarry
section
-- SPDX-License-Identifier: GPL-3.0-only
-- Strengthening of TrackStepCarry via the measured contacts.


namespace Burnside253.Paths.Track.Corner
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k p q r d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B : Wd m} {I J J' M : Span} {hn : 1 ≤ n}

private theorem CornerCarry_common_take {α : Type} {w v : List α} {l t : ℕ}
    (h : SamePrefix w v l) (le : t ≤ l) : w.take t = v.take t := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < t
  · rw [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj]
    exact h j (hj.trans_le le)
  · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
      List.getElem?_eq_none (by rw [List.length_take];omega)]

/-- Keep a clean interval of ten periods before the old cut.
The ordinary numerical bound gives it on a turned site. On an
unturned site the certificate at the two clean endpoints supplies it. -/
private theorem kept {S : Roots (Fin m × Bool)} {x y z : Line (Fin m × Bool)}
    {a b l c d : ℕ} (h : LeftChange S.family A B y z a b l c d)
    (g : Run A x I.start I.stop) (hx : S.family.current x)
    (before : I.start < a) (after : I.stop < b)
    (room : 21*x.p+(I.stop-a) ≤ I.width ∨ Marked S A x.p I 30) :
    20*x.p+(I.stop-a) ≤ I.width ∧
      ∃ u, I.start ≤ u ∧ u+10*x.p < min I.stop l ∧ x.clean u := by
  have pos := x.pos
  have sum : I.stop = I.start+I.width := rfl
  have cut := h.oldCut
  rcases room with room|mark
  · refine ⟨by omega,?_⟩
    obtain ⟨u,s,v,clean⟩ := x.exists_clean_at I.start
    refine ⟨u,s,?_,clean⟩
    by_cases early : I.stop < l
    · omega
    have side := h.oldSide.bound hx
      (g.restrict (a:=max I.start l) (b:=min I.stop a) (by omega) (by omega) (by omega))
      (by omega) (by omega)
    omega
  obtain ⟨v,_,pv,rv,u,lo,hi,clean⟩ := mark
  have eq := eq_of_one (g.common rv.toReads (l:=I.start) (r:=I.start+x.p)
    le_rfl le_rfl (by omega) (by omega)) pv.symm (by omega)
  subst v
  have base : u+20*x.p < a := by
    by_cases inter : a ≤ I.stop
    · have mt := g.common h.old.toReads (l:=a) (r:=I.stop) before.le le_rfl le_rfl after.le
      have ck := (x.clean_mul u 30).mpr clean
      have := mt.clean_right hx h.oldCurrent (g.distinct h.old before after inter) (by omega) ck
      omega
    omega
  refine ⟨by omega,u,lo,?_,clean⟩
  by_cases early : I.stop < l
  · omega
  have side := h.oldSide.bound hx
    (g.restrict (a:=max I.start l) (b:=min I.stop a) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  omega

theorem adjacent (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (lt : I.start < J.start)
    (room : 21*p+I.contact J ≤ I.width ∨ Marked (nextRoots T hn) A p I 30) :
    ∃ K, Bar (nextRoots T hn) B p K ∧ Front p (21*p) A B I K ∧ K.start < J'.start ∧
      Neighbors T D hn p q I.width K.width := by
  have early := old.order (ed.bars sel hn).1 lt
  have touch := (old.contact (ed.bars sel hn).1 lt).1
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,rfl,rfl,rfl,st,st',wd,_⟩ := ed
  obtain ⟨y,z,l,c,d,_,change,run,hc,_,hd⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  unfold Span.contact at room touch
  rw [st] at lt room touch
  change I.stop < J.start + J.width at early
  rw [st,wd] at early
  obtain ⟨paid,u,lo,hi,clean⟩ := kept change read cx lt early room
  have exactRoom : I.start+20*x.p+(I.stop-L.length) ≤ I.stop := by
    unfold Span.stop at *;omega
  obtain ⟨f,carried,stay,loss,gain,boundF,part⟩ := change.precise_carry read cx exactRoom
  let K : Span := ⟨I.start,f-I.start⟩
  have stop : K.stop = f := by simp only [K,Span.stop];omega
  have bar : Bar (nextRoots T hn) (X++G++Y) x.p K := by
    refine Bar.of_clean cx rfl ?_ lo ?_ clean
    · rw [stop];exact carried
    · rw [stop];omega
  have order : K.start < J'.start := by
    rw [st']
    by_contra! bad
    have := bar.protected change.newCurrent run.toReads bad (by omega)
    omega
  have bound := (change.precise_cut read cx exactRoom).2
  have keep := CornerCarry_common_take change.same (by omega : I.stop-21*x.p ≤ l)
  unfold Span.stop at loss gain touch
  refine ⟨K,bar,⟨rfl,by dsimp only [K];omega,by dsimp only [K];omega,keep,?_⟩,order,?_⟩
  · exact CornerCarry_common_take change.same (by omega)
  refine .inr ⟨L,U,R,a,S,X,G,Y,x,I.start,I.stop,f,ready,corr,rfl,cx,rfl,read,lt,early,
    .inr exactRoom,carried,.inl ⟨?_,?_⟩⟩
  · unfold Span.stop;omega
  · dsimp only [K];omega

theorem prefix_far (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (middle : Bar (nextRoots T hn) A r M)
    (lt : I.start < M.start) (ord : M.start < J.start)
    (room : 21*r+M.contact J ≤ M.width ∨ Marked (nextRoots T hn) A r M 30) :
    Bar (nextRoots T hn) B p I ∧ Front p 0 A B I I := by
  have first := old.order middle lt
  have last := middle.order (ed.bars sel hn).1 ord
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change sel corr
  obtain ⟨large,u,cu,rfl,f⟩ := old
  obtain ⟨_,x,cx,rfl,read⟩ := middle
  unfold Span.contact at room
  change M.stop < J.start+J.width at last
  rw [st,wd] at last
  rw [st] at room ord
  obtain ⟨_,v,lo,hi,clean⟩ := kept change read cx ord last room
  have bound : I.stop < l := by
    by_cases inter : M.start ≤ I.stop
    · have mt := read.common f.toReads (l:=M.start) (r:=I.stop) le_rfl lt.le first.le le_rfl
      have := mt.clean_left cx cu (f.distinct read lt first inter).symm lo clean
      omega
    omega
  have := change.newRead.bound
  have := change.newRead.order
  have := change.newCut
  have copy := f.copy change.same bound (by omega)
  have cl : Closed (nextRoots T hn) (X++G++Y) I.start I.stop := by
    intro v b d cv rd le ge
    have := change.oldCut
    have := change.old.bound
    have := change.old.order
    have rev : SamePrefix (X++G++Y) (L++U++R) l := fun i hi => (change.same i hi).symm
    have pre := (rd.restrict (a:=b) (b:=min d l) le_rfl
      (by have := f.order;omega) (by omega)).copy rev (by omega) (by omega)
    have := large.2 cv pre le (by omega)
    omega
  have size := large.1
  exact ⟨⟨⟨size,cl⟩,u,cu,rfl,copy⟩,rfl,le_rfl,le_rfl,CornerCarry_common_take change.same (by omega),
    CornerCarry_common_take change.same (by unfold Span.stop at *;omega)⟩

/-- Either the adjacent bar itself is long, or a long intermediate
bar allows a zero budget. Even in the second case the equality
alternative of `Neighbors` holds. -/
theorem passLeft (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (lt : I.start < J.start)
    (budget : (d = 21*p ∧ (21*p+I.contact J ≤ I.width ∨ Marked (nextRoots T hn) A p I 30)) ∨
      (d = 0 ∧ ∃ r M, Bar (nextRoots T hn) A r M ∧
        I.start < M.start ∧ M.start < J.start ∧ (21*r+M.contact J ≤ M.width ∨ Marked (nextRoots T hn) A r M 30))) :
    ∃ K, Bar (nextRoots T hn) B p K ∧ Front p d A B I K ∧ K.start < J'.start ∧
      Neighbors T D hn p q I.width K.width := by
  rcases budget with ⟨rfl,room⟩|⟨rfl,r,M,middle,first,second,room⟩
  · exact adjacent ed sel old lt room
  · obtain ⟨bar,front⟩ := prefix_far ed sel old middle first second room
    obtain ⟨K,_,near,ord,_⟩ := adjacent ed sel middle second room
    have same := near.same
    exact ⟨I,bar,front,first.trans (same ▸ ord),.inl rfl⟩

private theorem CornerCarry_mirror_lt (left : Bar (nextRoots T hn) A p I)
    (right : Bar (nextRoots T hn) A q J) (lt : I.start < J.start) :
    (J.reflect A.length).start < (I.reflect A.length).start := by
  have := left.order right lt
  have := right.bound
  simp only [Span.reflect]; omega

/-- Apply the same argument to the reflected word, including reflection
of the intermediate bar when present. -/
theorem passRight (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (lt : J.start < I.start)
    (budget : (d = 21*p ∧ (21*p+J.contact I ≤ I.width ∨ Marked (nextRoots T hn) A p I 30)) ∨
      (d = 0 ∧ ∃ r M, Bar (nextRoots T hn) A r M ∧
        J.start < M.start ∧ M.start < I.start ∧ (21*r+J.contact M ≤ M.width ∨ Marked (nextRoots T hn) A r M 30))) :
    ∃ K, Bar (nextRoots T hn) B p K ∧ Back p d A B I K ∧ J'.start < K.start ∧
      Neighbors T D hn p q I.width K.width := by
  obtain ⟨before,after⟩ := ed.bars sel hn
  have prev := passLeft (d:=d) (ed.mirror sel) sel (old.mirror sel) (CornerCarry_mirror_lt before old lt)
  obtain ⟨M,bar,front,ord,near⟩ := prev (by
    rcases budget with ⟨e,room⟩|⟨e,r,P,mid,one,two,room⟩
    · refine .inl ⟨e,?_⟩
      rw [Span.reflect_contact before.bound old.bound]
      exact room.imp id (fun c => c.mirror (by decide) (old.mirror sel))
    · refine .inr ⟨e,r,_,mid.mirror sel,CornerCarry_mirror_lt mid old two,CornerCarry_mirror_lt before mid one,?_⟩
      rw [Span.reflect_contact before.bound mid.bound]
      exact room.imp id (fun c => c.mirror (by decide) (mid.mirror sel)))
  have back := bar.mirror sel
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at back
  have e := bar.order (after.mirror sel) ord
  have bound := bar.bound
  rw [FreeGroup.invRev_length] at bound
  refine ⟨M.reflect B.length,back,?_,?_,near⟩
  · unfold Back
    rw [Span.refl_twice bound]
    exact front
  · rw [Span.end_refl after.bound] at e
    simp only [Span.reflect]; omega

end Burnside253.Paths.Track.Corner
end

-- Burnside253/TrackBridge
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A marked reading strictly between two turns gives a literal splice in
the old canonical language. It also fixes the position of that reading
on the two opposite sides of the square. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n}

namespace Bridge
variable {U V W Z : Wd m} {I J K : Span} {q d e : ℕ}

/-- A fixed phased line agrees up to the shorter of the two actual lengths. -/
theorem keep_actual {F : Roots (Fin m × Bool)} (a : Bar F U q I) (b : Bar F V q J)
    (f : Front q d U V I J) :
    U.take (I.stop - (I.width - J.width)) = V.take (I.stop - (I.width - J.width)) := by
  have st := f.same
  have eq := f.full
  rw [←st] at eq
  have pre (i : ℕ) (hi : i < I.start+10*q) : U[i]? = V[i]? := by
    have h := congrArg (fun v => v[i]?) eq
    simpa only [List.getElem?_take_of_lt hi] using h
  obtain ⟨l,x,_,px,rx⟩ := a
  obtain ⟨r,y,_,py,ry⟩ := b
  have same : Match x y I.start q := by
    intro i h k
    exact Option.some.inj ((rx.at_pos i h (by unfold Span.stop;omega)).symm.trans
      ((pre i (by omega)).trans (ry.at_pos i (by omega) (by unfold Span.stop;omega))))
  have ex := eq_of_one same (px.trans py.symm) px.le
  subst y
  apply List.ext_getElem?
  intro i
  by_cases hi : i < I.stop - (I.width-J.width)
  · rw [List.getElem?_take_of_lt hi,List.getElem?_take_of_lt hi]
    by_cases inside : i < I.start+10*q
    · exact pre i inside
    exact (rx.at_pos i (by omega) (by omega)).trans
      (ry.at_pos i (by omega) (by unfold Span.stop at hi ⊢;omega)).symm
  · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
        List.getElem?_eq_none (by rw [List.length_take];omega)]

/-- The common segment after deleting the two possible losses contains
ten literal powers of an old-rank fresh root, starting at the left cut. -/
theorem block (bar : Bar (nextRoots T hn) U q I)
    (large : d + e + 10*q ≤ I.width) :
    ∃ L b R : Wd m, Selection.Root T k b ∧ b.length = q ∧ L.length = I.start + d ∧
      U = L ++ (List.replicate 10 b).flatten ++ R := by
  obtain ⟨_,x,⟨c,hc,r,rfl⟩,px,run⟩ := bar
  change Selection.Root T k c at hc
  change c.length = q at px
  let a := I.start + d
  let L := U.take a
  let M := (U.drop a).take (10*q)
  let R := (U.drop a).drop (10*q)
  have room : a+10*q ≤ I.stop := by unfold a Span.stop;omega
  have bound := run.bound
  have hL : L.length = a := by unfold L;rw [List.length_take,Nat.min_eq_left (by omega)]
  have hM : M.length = 10*q := by
    unfold M
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  have hU : U = L ++ M ++ R := by
    unfold L M R
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have frac : FracPower c M := by
    apply (frac_iff hc.prim L M R).mpr
    refine ⟨r,?_⟩
    rw [← hU,hL,hM]
    exact run.restrict (by unfold a;omega) (by omega) room
  obtain ⟨z,hz⟩ := Sec72.eq_rotate_pow_of_frac (k:=10) frac (by rw [hM,px])
  exact ⟨L,c.rotate z,R,hc.rotate hn le_rfl z,by rw [List.length_rotate,px],hL,by rw [← hz,hU]⟩

private theorem keep_prefix {P : Wd m} (keep : U.take d = V.take d) (sub : P <+: U)
    (len : P.length ≤ d) : P <+: V := by
  apply List.prefix_iff_eq_take.mpr
  have eq := congrArg (List.take P.length) keep
  simp only [List.take_take,Nat.min_eq_left len] at eq
  exact (List.prefix_iff_eq_take.mp sub).trans eq

/-- The middle block is completely unaffected on both surviving sides. -/
theorem cut (bar : Bar (nextRoots T hn) U q I)
    (v : Bar (nextRoots T hn) V q J) (w : Bar (nextRoots T hn) W q K)
    (back : Back q d U V I J) (front : Front q e U W I K)
    (large : (I.width-J.width)+(I.width-K.width)+10*q ≤ I.width) :
    ∃ L H b R S : Wd m, Selection.Root T k b ∧
      U = L ++ ten b ++ R ∧ V = H ++ ten b ++ R ∧ W = L ++ ten b ++ S := by
  obtain ⟨L,b,R,root,size,atL,word⟩ := block bar large
  change U = L ++ ten b ++ R at word
  have len : (ten b).length = 10*q := by rw [ten,length_flatten_replicate,size]
  obtain ⟨S,hS⟩ := keep_prefix (keep_actual bar w front)
    (show L ++ ten b <+: U by rw [word];exact List.prefix_append _ _)
    (by rw [List.length_append,atL,len,Span.stop];omega)
  have suf : ten b ++ R <:+ U := ⟨L,by rw [← List.append_assoc,← word]⟩
  have rev := keep_actual (bar.mirror (D:=Burnside253.Step.withRoots T) rfl)
    (v.mirror (D:=Burnside253.Step.withRoots T) rfl) back
  simp only [Span.width_reflect] at rev
  rw [Span.end_refl bar.bound] at rev
  obtain ⟨H,hH⟩ := keep_prefix rev (prefix_invRev_of_suffix suf)
    (by rw [FreeGroup.invRev_length,word,List.length_append,List.length_append,
      List.length_append,atL];omega)
  have v := congrArg invRev hH
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev,
    ← List.append_assoc] at v
  exact ⟨L,invRev H,b,R,S,root,word,v.symm,hS.symm⟩

theorem can_eq (hu : U ∈ T.Can k) (hv : V ∈ T.Can k)
    (h : T.toTower.cls k U = T.toTower.cls k V) : U = V := by
  have eq := (T.toTower.cls_eq_iff le_rfl).mp h
  rw [T.ih6 k le_rfl _ hu,T.ih6 k le_rfl _ hv] at eq
  exact eq

/-- IH11 at the old rank certifies the fourth corner, without
normalizing the splice again. -/
theorem length (bar : Bar (nextRoots T hn) U q I)
    (v : Bar (nextRoots T hn) V q J) (w : Bar (nextRoots T hn) W q K)
    (back : Back q d U V I J) (front : Front q e U W I K)
    (large : (I.width-J.width)+(I.width-K.width)+10*q ≤ I.width)
    (hv : V ∈ T.Can k) (hw : W ∈ T.Can k) (hz : Z ∈ T.Can k)
    (ex : T.toTower.cls k Z = T.toTower.cls k V * (T.toTower.cls k U)⁻¹ * T.toTower.cls k W) :
    Z.length + U.length = V.length + W.length := by
  obtain ⟨L,H,b,R,S,root,hu,ev,ew⟩ := cut bar v w back front large
  rw [ev] at hv
  rw [ew] at hw
  have fixed : H ++ ten b ++ S ∈ T.Can k :=
    T.ih11 k le_rfl b H R L S root.prim root.red root.fresh hv hw 10 le_rfl
  have ez : Z = H ++ ten b ++ S := by
    apply can_eq hz fixed
    rw [ex,ev,hu,ew]
    simp only [T.toTower.cls_append]
    group
  rw [ez,hu,ev,ew]
  simp only [List.length_append]
  omega


/-- In a fixed word the same period on an entire period of overlap
forces equality, including both maximal endpoints. -/
theorem common {F : Roots (Fin m × Bool)} (u : Bar F U q I) (v : Bar F U q J)
    {a : ℕ} (il : I.start ≤ a) (ir : a+q ≤ I.stop)
    (jl : J.start ≤ a) (jr : a+q ≤ J.stop) : I = J := by
  have pos := u.pos
  obtain ⟨_,x,_,px,rx⟩ := u
  obtain ⟨_,y,_,py,ry⟩ := v
  have matchxy := rx.common ry.toReads il jl ir jr
  have eq := eq_of_one matchxy (px.trans py.symm) (by omega)
  subst y
  obtain ⟨ss,ee⟩ := rx.coincide ry (by omega) (by omega)
  exact Span.eq ss.symm (by unfold Span.stop at ee;omega)

/-- Once the word lengths are known, the four outer coordinates and
the loss bounds leave a common period in the two resulting marks. -/
theorem mark {F : Roots (Fin m × Bool)} {L M : Span}
    (u : Bar F U q I) (v : Bar F V q J) (w : Bar F W q K)
    (x : Bar F Z q L) (y : Bar F Z q M)
    (back : Back q d U V I J) (front : Front q e U W I K)
    (front' : Front q e V Z J L) (back' : Back q d W Z K M)
    (large : d + e + q ≤ I.width)
    (len : Z.length + U.length = V.length + W.length) :
    L = M ∧ L.width + I.width = J.width + K.width := by
  have a := u.bound
  have b := v.bound
  have c := w.bound
  have f := y.bound
  obtain ⟨s₁,l₁,_,_⟩ := back
  obtain ⟨s₂,l₂,_,_⟩ := front
  obtain ⟨s₃,l₃,_,_⟩ := front'
  obtain ⟨s₄,l₄,_,_⟩ := back'
  simp only [Span.reflect,Span.stop] at a b c f s₁ l₁ s₄ l₄
  have same := common x y (a:=J.stop - (I.width - d))
    (by unfold Span.stop;omega) (by unfold Span.stop;omega)
    (by unfold Span.stop;omega) (by unfold Span.stop;omega)
  exact ⟨same,by subst M;omega⟩

/-- The two costs to be paid and all losses already paid together
amount to at most 42 periods, including the case t ∈ s. -/
theorem room {s : Finset ℕ} {w : ℕ}
    (low : 45*q ≤ w + debt s t q) (ni : i ∉ s) (nj : j ∉ s) :
    cost i t q + cost t j q + 3*q ≤ w := by
  have left : cost i t q + (if t-1 ∈ s then 21*q else 0) ≤ 21*q := by
    unfold cost
    split
    · next h => rw [show t-1=i by omega,ite_eq_right ni];omega
    · split <;> omega
  have right : cost t j q + (if t+1 ∈ s then 21*q else 0) ≤ 21*q := by
    unfold cost
    split
    · next h => rw [h,ite_eq_right nj];omega
    · split <;> omega
  unfold debt at low
  omega
theorem actual_room {A B C : Config m} {p : ℕ → ℕ} {s : Finset ℕ}
    (ha : Reserve n N p s A) (ord : Ordered (nextRoots T hn) N p A)
    (ob : Ordered (nextRoots T hn) N p B) (oc : Ordered (nextRoots T hn) N p C)
    (sel : D.Rel = Selection.nextRel T k)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (hi : On N i) (hj : On N j) (ni : i ∉ s) (nj : j ∉ s) (ht : On N t)
    (it : i < t) (tj : t < j) :
    ((A.s t).width-(B.s t).width)+((A.s t).width-(C.s t).width)+10*p t ≤ (A.s t).width := by
  have back := l.right t ht it
  have front := r.left t ht tj
  have left : (A.s t).width-(B.s t).width ≤
      (if t-1 ∈ s then 0 else 10*p t+(if t ∈ s then touch N A (t-1) else charge (p t) (touch N A (t-1)))) := by
    by_cases near : i+1 = t
    · have eq : t-1=i := by omega
      have loss := l.side.loss_right sel (ord.bar t ht) (ob.bar t ht) (Front.same back)
        (ha.left_need ht hi ni near)
      rw [touch_left ht (eq.symm ▸ hi),eq,if_neg ni]
      have := charge_ge (p t) ((A.s i).contact (A.s t))
      split <;> omega
    have loss := Front.loss back
    simp only [cost,if_neg near,Span.width_reflect] at loss
    omega
  have right : (A.s t).width-(C.s t).width ≤
      (if t+1 ∈ s then 0 else 10*p t+(if t ∈ s then touch N A t else charge (p t) (touch N A t))) := by
    by_cases near : t+1 = j
    · have loss := r.side.loss_left sel (ord.bar t ht) (oc.bar t ht) front.same
        (ha.right_need ht hj nj near)
      rw [touch_right ht (near.symm ▸ hj),near,if_neg nj]
      have := charge_ge (p t) ((A.s t).contact (A.s j))
      split <;> omega
    have loss := front.loss
    simp only [cost,if_neg near] at loss
    omega
  have keep := ha.keep t ht
  unfold remaining at keep
  by_cases active : t ∈ s <;> simp only [active,ite_true,ite_false] at keep left right <;> omega
end Bridge

variable {A B C X Y : Config m} {p : ℕ → ℕ}

/-- Commutation at a mark lying strictly between the two turns.
As well as the mark itself we recover the exact change of its width. -/
theorem bridge_of_class {s : Finset ℕ}
    (ha : Valid T hn N p s A) (hb : Valid T hn N p (insert i s) B)
    (hc : Valid T hn N p (insert j s) C)
    (hx : Valid T hn N p (insert j (insert i s)) X)
    (hy : Valid T hn N p (insert i (insert j s)) Y)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (_hi : On N i) (_hj : On N j) (ni : i ∉ s) (nj : j ∉ s)
    (hr : On N t) (it : i < t) (tj : t < j)
    (ex : T.toTower.cls k X.w = T.toTower.cls k B.w *
      (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k C.w)
    (ey : T.toTower.cls k Y.w = T.toTower.cls k X.w) :
    X.w = Y.w ∧ X.s t = Y.s t ∧
      (X.s t).width + (A.s t).width = (B.s t).width + (C.s t).width := by
  have same := Bridge.can_eq hy.can hx.can ey
  have large := Bridge.room (ha.low t hr) ni nj
  have back := l.right t hr it
  have front := r.left t hr tj
  have bounds := Bridge.actual_room ha.reserve ha.toOrdered hb.toOrdered hc.toOrdered sel l r
    _hi _hj ni nj hr it tj
  have len := Bridge.length (ha.bar t hr) (hb.bar t hr) (hc.bar t hr) back front bounds hb.can hc.can hx.can ex
  have out := hy.bar t hr
  have back' := l'.right t hr it
  rw [same] at out back'
  exact ⟨same.symm,Bridge.mark (ha.bar t hr) (hb.bar t hr) (hc.bar t hr)
    (hx.bar t hr) out back front (r'.left t hr tj) back' (by omega) len⟩

end Burnside253.Paths.Track
end

-- Burnside253/CornerAdvance
section
-- SPDX-License-Identifier: GPL-3.0-only
-- Ordered extension adapted from TrackStep to the contact invariant.



/-! At exponent 227, every unturned index still admits a turn, and an
arbitrary choice of its corresponding side extends to the entire list. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)

variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {W : Wd m} {U : Span}

structure Basic227 (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (N : ℕ)
    (p : ℕ → ℕ) (s : Finset ℕ) (A : Config m) : Prop
    extends Ordered (nextRoots T hn) N p A where
  can : A.w ∈ T.Can k
  reserve : Reserve n N p s A

theorem Reserve.left_guard {s : Finset ℕ} (h : Reserve n N p s A) (ord : Ordered (nextRoots T hn) N p A) (hj : On N j) (hi : On N i)
    (fresh : i ∉ s) (near : i+1 = j) :
    21*p j + (A.s i).contact (A.s j) ≤ (A.s j).width ∨ Marked (nextRoots T hn) A.w (p j) (A.s j) 30 := by
  by_cases own : j ∈ s
  swap
  · by_cases room : 21*p j + (A.s i).contact (A.s j) ≤ (A.s j).width
    · exact .inl room
    right
    have m := h.stamp j hj own _ ord
    have eq : j-1=i := by omega
    have f := touch_left (A:=A) hj (show On N (j-1) from eq.symm ▸ hi)
    rw [eq] at f
    have wide := h.fresh_beside hj own fresh (by omega)
    have big : ¬touch N A i ≤ 2*p j := by omega
    have ge : 30 ≤ due N A s j (p j) := by
      by_cases opposite : j+1 ∈ s <;>
        simp [due,unpaid,Discount,eq,fresh,big,opposite] <;> split <;> omega
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ge
    rw [hd] at m
    exact m.weaken
  left
  have lo := h.keep j hj
  rw [if_pos own] at lo
  have eq : j-1 = i := by omega
  have f := touch_left (A:=A) hj (show On N (j-1) from eq.symm ▸ hi)
  rw [eq] at f
  rw [remaining,eq,ite_eq_right fresh,f] at lo; simp only [ite_eq_left own] at lo
  omega

theorem Reserve.right_guard {s : Finset ℕ} (h : Reserve n N p s A) (ord : Ordered (nextRoots T hn) N p A) (hj : On N j) (hi : On N i)
    (fresh : i ∉ s) (near : j+1 = i) :
    21*p j + (A.s j).contact (A.s i) ≤ (A.s j).width ∨ Marked (nextRoots T hn) A.w (p j) (A.s j) 30 := by
  by_cases own : j ∈ s
  swap
  · by_cases room : 21*p j + (A.s j).contact (A.s i) ≤ (A.s j).width
    · exact .inl room
    right
    have m := h.stamp j hj own _ ord
    have f := touch_right (A:=A) hj (show On N (j+1) from near.symm ▸ hi)
    rw [near] at f
    have wide := h.fresh_beside hj own fresh (by omega)
    have big : ¬touch N A j ≤ 2*p j := by omega
    have ge : 30 ≤ due N A s j (p j) := by
      by_cases opposite : j-1 ∈ s <;>
        simp [due,unpaid,Discount,near,fresh,big,opposite] <;> split <;> omega
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ge
    rw [hd] at m
    exact m.weaken
  left
  have lo := h.keep j hj
  rw [if_pos own] at lo
  have f := touch_right (A:=A) hj (show On N (j+1) from near.symm ▸ hi)
  rw [near] at f
  rw [remaining,near,ite_eq_right fresh,f] at lo; simp only [ite_eq_left own] at lo
  omega

private structure Image (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hn : 1 ≤ n) (N : ℕ) (p : ℕ → ℕ) (i : ℕ) (A : Config m) (W : Wd m)
    (U : Span) (j : ℕ) (K : Span) : Prop where
  bar : On N j → Bar (nextRoots T hn) W (p j) K
  off : ¬On N j → K = ⟨0,0⟩
  center : j = i → K = U
  front : On N j → j < i →
    Front (p j) (cost j i (p j)) A.w W (A.s j) K ∧ K.start < U.start
  back : On N j → i < j →
    Back (p j) (cost i j (p j)) A.w W (A.s j) K ∧ U.start < K.start
  near : On N j → j+1 = i ∨ i+1 = j →
    Neighbors T D hn (p j) (p i) (A.s j).width K.width

private theorem image_exists {s : Finset ℕ} (h : Basic227 T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s)
    (ed : Square.Side T D (p i) A.w W (A.s i) U) (j : ℕ) :
    ∃ K, Image T D hn N p i A W U j K := by
  by_cases hj : On N j
  · rcases lt_trichotomy j i with lt|e|gt
    · obtain ⟨K,bar,move,ord,near⟩ :=
        Corner.passLeft (d:=cost j i (p j)) ed sel (h.bar j hj) (h.lt j i hj hi lt) (by
          by_cases adjacent : j+1 = i
          · exact .inl ⟨by simp [cost,adjacent],
              h.reserve.right_guard h.toOrdered hj hi no adjacent⟩
          · have hm : On N (i-1) := by unfold On at *; omega
            exact .inr ⟨by simp [cost,adjacent],_,_,h.bar _ hm,
              h.lt _ _ hj hm (by omega),h.lt _ _ hm hi (by omega),
              
              h.reserve.right_guard h.toOrdered hm hi no (by omega)⟩)
      exact ⟨K,fun _ => bar,fun nh => (nh hj).elim,by omega,
        fun _ _ => ⟨move,ord⟩,by omega,fun _ _ => near⟩
    · subst j
      exact ⟨U,fun _ => (ed.bars sel hn).2,fun nh => (nh hj).elim,fun _ => rfl,
        by omega,by omega,by omega⟩
    · obtain ⟨K,bar,move,ord,near⟩ :=
        Corner.passRight (d:=cost i j (p j)) ed sel (h.bar j hj) (h.lt i j hi hj gt) (by
          by_cases adjacent : i+1 = j
          · exact .inl ⟨by simp [cost,adjacent],
              h.reserve.left_guard h.toOrdered hj hi no adjacent⟩
          · have hm : On N (i+1) := by unfold On at *; omega
            exact .inr ⟨by simp [cost,adjacent],_,_,h.bar _ hm,
              h.lt _ _ hi hm (by omega),h.lt _ _ hm hj (by omega),
              h.reserve.left_guard h.toOrdered hm hi no rfl⟩)
      exact ⟨K,fun _ => bar,fun nh => (nh hj).elim,by omega,
        by omega,fun _ _ => ⟨move,ord⟩,fun _ _ => near⟩
  · have ne : j ≠ i := by rintro rfl; contradiction
    exact ⟨⟨0,0⟩,fun y => (hj y).elim,fun _ => rfl,fun e => (ne e).elim,
      fun y => (hj y).elim,fun y => (hj y).elim,fun y => (hj y).elim⟩

/-- On the right of the turn the fixed coordinates are distances from
the end. Strict order of those coordinates forces strict order of starts. -/
private theorem back_order {F : Roots (Fin m × Bool)} {V : Wd m} {I J K M : Span}
    {a b d e : ℕ} (old : Bar F V a I) (old' : Bar F V b J)
    (now : Bar F W a K) (now' : Bar F W b M) (lt : I.start < J.start)
    (left : Back a d V W I K) (right : Back b e V W J M) : K.start < M.start := by
  have s : V.length-I.stop = W.length-K.stop := Front.same left
  have t : V.length-J.stop = W.length-M.stop := Front.same right
  have := old.order old' lt
  have := old'.bound
  have ord : K.stop < M.stop := by omega
  rcases lt_trichotomy K.start M.start with l|eq|r
  · exact l
  · have := (now.inject now' eq).1
    subst M; omega
  · have := now'.order now r
    omega

private theorem image_order {f : ℕ → Span} (ord : Ordered (nextRoots T hn) N p A)
    (images : ∀ j, Image T D hn N p i A W U j (f j)) :
    Ordered (nextRoots T hn) N p ⟨W,f⟩ := by
  refine ⟨fun j => (images j).bar,?_,fun j => (images j).off⟩
  intro j l hj hl jl
  change (f j).start < (f l).start
  have prev := ord.lt j l hj hl jl
  rcases lt_trichotomy j i with low|e|high
  · obtain ⟨front,one⟩ := (images j).front hj low
    rcases lt_trichotomy l i with ll|e|lr
    · rw [← front.same,← ((images l).front hl ll).1.same]
      exact prev
    · rw [(images l).center e]
      exact one
    · exact one.trans ((images l).back hl lr).2
  · rw [(images j).center e]
    exact ((images l).back hl (by omega)).2
  · exact back_order (ord.bar j hj) (ord.bar l hl) ((images j).bar hj) ((images l).bar hl)
      prev ((images j).back hj high).1 ((images l).back hl (by omega)).1

/-- Realize a specified side of the track, carrying all remaining places. -/
theorem Basic227.raw_side {s : Finset ℕ} (h : Basic227 T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s)
    (ed : Square.Side T D (p i) A.w W (A.s i) U) :
    ∃ B, Ordered (nextRoots T hn) N p B ∧ Step T D hn N p i A B ∧ B.w = W ∧ B.s i = U := by
  choose f images using image_exists h sel hi no ed
  have center := (images i).center rfl
  have step : Step T D hn N p i A ⟨W,f⟩ := by
    refine ⟨?_,fun j hj lt => ((images j).front hj lt).1,
      fun j hj gt => ((images j).back hj gt).1,fun j => (images j).near⟩
    change Square.Side T D (p i) A.w W (A.s i) (f i)
    rw [center]; exact ed
  have ord := image_order h.toOrdered images
  exact ⟨⟨W,f⟩,ord,step,rfl,center⟩

/-- Every available index can be turned, independently of the number
of bars, their periods, and the order of the previous turns. -/
theorem Basic227.raw {s : Finset ℕ} (h : Basic227 T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s) :
    ∃ B, Ordered (nextRoots T hn) N p B ∧ Step T D hn N p i A B := by
  have room := h.reserve.turn_room h.toOrdered hi no
  obtain ⟨W,U,ed⟩ := (h.bar i hi).turn sel h.can (by omega)
  obtain ⟨B,hb,step,_⟩ := h.raw_side sel hi no ed
  exact ⟨B,hb,step⟩

structure Valid227 (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (N : ℕ)
    (p : ℕ → ℕ) (s : Finset ℕ) (A : Config m) : Prop
    extends Ordered (nextRoots T hn) N p A where
  can : A.w ∈ T.Can k
  reserve : Reserve n N p s A
  future : Future T hn N p s A (edge N p)

variable {s : Finset ℕ} {B C X Y : Config m}

theorem Valid227.basic (v : Valid227 T hn N p s A) : Basic227 T hn N p s A :=
  ⟨v.toOrdered,v.can,v.reserve⟩

theorem Future.toEdge (h : Future T hn N p s A (fun _ => 0)) :
    Future T hn N p s A (edge N p) := by
  intro D sel j B hi no step ord
  have := h sel hi no step ord
  simp only [Nat.add_zero] at this
  omega

theorem Basic227.after (h : Basic227 T hn N p s A) (sel : D.Rel = Selection.nextRel T k)
    (hi : On N i) (no : i ∉ s) (ed : Step T D hn N p i A B)
    (ord : Ordered (nextRoots T hn) N p B) (hF : Future T hn N p s A (edge N p)) :
    Basic227 T hn N p (insert i s) B :=
  ⟨ord,ed.side.can,h.reserve.after sel h.toOrdered ord hi no ed (hF sel hi no ed ord)⟩

theorem Step.exterior {D' : RankData m}
    (l : Step T D hn N p i A B) (r : Step T D' hn N p j A C)
    (r' : Step T D' hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (sel' : D'.Rel = Selection.nextRel T k) (hi : On N i) (hj : On N j)
    (lt : i < j) :
    X.w = Y.w ∧
    T.toTower.cls k X.w = T.toTower.cls k B.w * (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k C.w ∧
    (B.s i).start = (Y.s i).start ∧ C.w.length-(C.s j).stop = X.w.length-(X.s j).stop := by
  have f := r.left i hi lt
  have b := l.right j hj lt
  unfold Back at b
  have fp := f.full
  have bp := b.full
  have ex := multiplier (r.side.mirror sel') (r'.side.mirror sel') b.same bp
  simp only [T.toTower.cls_invRev,inv_inv] at ex
  have ex' := congrArg Inv.inv ex
  simp only [mul_inv_rev,inv_inv] at ex'
  rw [← mul_assoc] at ex'
  have ey := multiplier l.side l'.side f.same fp
  have w := (T.toTower.cls_eq_iff le_rfl).mp (ex'.trans ey.symm)
  rw [T.ih6 k le_rfl _ r'.side.can,T.ih6 k le_rfl _ l'.side.can] at w
  exact ⟨w,ex',l.side.fixed_start10 l'.side sel f.same fp,
    (r.side.mirror sel').fixed_start10 (r'.side.mirror sel') sel' b.same bp⟩


/-- Move the tested turn to the beginning of the square. Only its
exterior coordinate is needed, so no middle-site induction occurs. -/
theorem Future.after {c : ℕ → ℕ} (h : Future T hn N p s A c)
    (v : Valid227 T hn N p s A) (sel : D.Rel = Selection.nextRel T k)
    (hi : On N i) (no : i ∉ s) (ed : Step T D hn N p i A B)
    (_ord : Ordered (nextRoots T hn) N p B) :
    Future T hn N p (insert i s) B c := by
  intro D' sel' j X hj fresh test ordX
  rw [Finset.mem_insert,not_or] at fresh
  obtain ⟨ne,nj⟩ := fresh
  obtain ⟨C,ordC,first⟩ := v.basic.raw sel' hj nj
  have bound := h sel' hj nj first ordC
  have vh := v.basic.after sel' hj nj first ordC v.future
  obtain ⟨Y,ordY,last⟩ := vh.raw sel hi (by simp [Ne.symm ne,no])
  have eq : X.s j = Y.s j := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · obtain ⟨eq,_,front,_⟩ := Step.exterior first ed last test sel' sel hj hi lt
      exact (ordY.by_start ordX eq hj ((last.left j hj lt).same.symm.trans front)).symm
    · obtain ⟨eq,_,_,back⟩ := Step.exterior ed first test last sel sel' hi hj lt
      exact ordX.by_end ordY eq hj (back.symm.trans (Front.same (last.right j hj lt)))
  rw [eq]
  have bal := (last.width_balance no hj ne).1
  omega

/-- Realize a specified turn while propagating all future tests. -/
theorem Valid227.advance_side (h : Valid227 T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s)
    (ed : Square.Side T D (p i) A.w W (A.s i) U) :
    ∃ B, Valid227 T hn N p (insert i s) B ∧ Step T D hn N p i A B ∧ B.w = W ∧ B.s i = U := by
  obtain ⟨B,ord,t,w,u⟩ := h.basic.raw_side sel hi no ed
  have v := h.basic.after sel hi no t ord h.future
  exact ⟨B,⟨ord,v.can,v.reserve,Future.after h.future h sel hi no t ord⟩,t,w,u⟩

/-- Every available index can be turned, independently of the number
of bars, their periods, and the order of the previous turns. -/
theorem Valid227.advance {s : Finset ℕ} (h : Valid227 T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s) :
    ∃ B, Valid227 T hn N p (insert i s) B ∧ Step T D hn N p i A B := by
  have room := h.reserve.turn_room h.toOrdered hi no
  obtain ⟨W,U,ed⟩ := (h.bar i hi).turn sel h.can (by omega)
  obtain ⟨B,hb,step,_⟩ := h.advance_side sel hi no ed
  exact ⟨B,hb,step⟩

end Burnside253.Paths.Track
end

-- Burnside253/TrackStepBudget
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Accounting for one new turn. Each neighbour contributes its budget
exactly once. At the turned place the lower bound follows from its old
upper bound and the cost of a turn. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)

variable {m n k i j N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {s : Finset ℕ}

theorem Valid.turn_room (h : Valid T hn N p s A) (hi : On N i) (no : i ∉ s) :
    (A.s i).width + 31*p i ≤ n*p i + 2 := by
  have := h.reserve.turn_room h.toOrdered hi no
  omega

private theorem charge_width (step : Step T D hn N p i A B) (no : i ∉ s)
    (hj : On N j) (ne : j ≠ i) :
    (A.s j).width + debt s j (p j) ≤ (B.s j).width + debt (insert i s) j (p j) ∧
    (B.s j).width + debt s j (p j) ≤ (A.s j).width + debt (insert i s) j (p j) := by
  rw [debt_charge no hj.1]
  rcases lt_or_gt_of_ne ne with l|r
  · have h := step.left j hj l
    have := h.loss
    have := h.gain
    omega
  · have h := step.right j hj r
    have loss := Front.loss h
    have gain := Front.gain h
    simp only [Span.width_reflect] at loss gain
    omega

/-- The numerical invariant is independent of how the new positions
were obtained, once they realize an ordered step. -/
theorem Valid.after_step (h : Valid T hn N p s A) (sel : D.Rel = Selection.nextRel T k)
    (hi : On N i) (no : i ∉ s) (step : Step T D hn N p i A B)
    (ord : Ordered (nextRoots T hn) N p B) :
    Valid T hn N p (insert i s) B := by
  have test := h.future sel hi no step ord
  simp only [Nat.add_zero] at test
  have v : Valid227 T hn N p s A := ⟨h.toOrdered,h.can,h.reserve,Future.toEdge h.future⟩
  refine ⟨ord,step.side.can,?_,?_,?_,?_,Future.after h.future v sel hi no step ord,by simp,
    h.reserve.after sel h.toOrdered ord hi no step (by omega)⟩
  · intro j hj
    by_cases e : j = i
    · subst j
      rw [debt_charge no hi.1]
      omega
    · have low := h.low j hj
      have loss := (charge_width step no hj e).1
      omega
  · intro j hj done
    by_cases e : j = i
    · subst j
      rw [debt_charge no hi.1]
      omega
    have low := h.turned j hj ((Finset.mem_insert.mp done).resolve_left e)
    have loss := (charge_width step no hj e).1
    omega
  · intro j hj fresh
    rw [Finset.mem_insert,not_or] at fresh
    have high := h.high j hj fresh.2
    have gain := (charge_width step no hj fresh.1).2
    omega

  · intro j hj fresh long
    rw [Finset.mem_insert,not_or] at fresh
    have high := h.high_long j hj fresh.2 long
    have gain := (charge_width step no hj fresh.1).2
    omega

theorem valid_empty (lb : 144 ≤ n) (ord : Ordered (nextRoots T hn) N p A)
    (can : A.w ∈ T.Can k)
    (low : ∀ j, On N j → Square.Rich (nextRoots T hn) A.w (p j) (A.s j))
    (seed : SafeSeed (nextRoots T hn) N p A)
    (high : ∀ j, On N j → j ∉ (∅ : Finset ℕ) →
      (A.s j).width+72*p j ≤ n*p j+debt ∅ j (p j)) :
    Valid T hn N p ∅ A := by
  refine ⟨ord,can,(fun j hj => (low j hj).width.trans (Nat.le_add_right _ _)),by simp,?_,fun j hj no _ => high j hj no,?_,?_,
    Reserve.start_band (q:=n-144) (by omega) ord low seed ?_⟩
  · intro i hi no
    have := high i hi no
    omega
  · intro D sel i B hi no step _
    have := high i hi no
    have := (step.side.cost sel).1
    omega
  · intro _ i hi
    left
    simpa [debt] using high i hi (by simp)
  · intro i hi
    have upper := high i hi (by simp)
    simp only [debt,Finset.notMem_empty,ite_false,Nat.add_zero] at upper
    have eq := Nat.mul_le_mul_right (p i) lb
    rw [Nat.add_mul,Nat.sub_mul]
    omega

end Burnside253.Paths.Track
end

-- Burnside253/TrackStep
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A new turn is available at every as yet unturned place of a
valid finite track. First choose its side. Then transport all the other
bars through that same side, with a zero budget beyond each neighbour. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)

variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {W : Wd m} {U : Span}

theorem Valid.advance_side {s : Finset ℕ} (h : Valid T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s)
    (ed : Square.Side T D (p i) A.w W (A.s i) U) :
    ∃ B, Valid T hn N p (insert i s) B ∧ Step T D hn N p i A B ∧ B.w = W ∧ B.s i = U := by
  have v : Valid227 T hn N p s A := ⟨h.toOrdered,h.can,h.reserve,Future.toEdge h.future⟩
  obtain ⟨B,hb,step,word,face⟩ := v.advance_side sel hi no ed
  exact ⟨B,h.after_step sel hi no step hb.toOrdered,step,word,face⟩

/-- Every available index can be turned, independently of the number
of bars, their periods, and the order of the previous turns. -/
theorem Valid.advance {s : Finset ℕ} (h : Valid T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s) :
    ∃ B, Valid T hn N p (insert i s) B ∧ Step T D hn N p i A B := by
  obtain ⟨W,U,ed⟩ := (h.bar i hi).turn sel h.can (h.turn_room hi no)
  obtain ⟨B,hb,step,_⟩ := h.advance_side sel hi no ed
  exact ⟨B,hb,step⟩

end Burnside253.Paths.Track
end

-- Burnside253/VertexGates
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Matching two ordered cuts in two old canonical words. The distinguished
blocks may overlap. The second gate fixes the intervening text after a
single splice at the first one. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.Ind
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {U V X Y P Q P' Q' A B : Wd m}
local notation "cv" => T.toTower.cls k

theorem Gate.join_cut (a : Gate (T.Can k) A) (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (l : Cut U A P) (l' : Cut V A P') (eq : V = P'++Y) : P++Y ∈ T.Can k := by
  obtain ⟨R,h⟩ := l
  obtain ⟨S,g⟩ := l'
  rw [h] at u
  rw [g] at v
  rw [eq,List.append_assoc] at g
  rw [List.append_cancel_left g,← List.append_assoc]
  exact a _ _ _ _ u v

/-- The two prefix classes both change by left multiplication by z. -/
theorem Gate.interval (a : Gate (T.Can k) A) (b : Gate (T.Can k) B)
    (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (l : Cut U A P) (r : Cut U B Q) (l' : Cut V A P') (r' : Cut V B Q')
    (le : P'.length ≤ Q'.length)
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k}
    (e : cv P' = z * cv P) (f : cv Q' = z * cv Q) :
    ∃ H, Q = P++H ∧ Q' = P'++H := by
  obtain ⟨H,h⟩ := List.prefix_of_prefix_length_le l'.prefix r'.prefix le
  obtain ⟨R,er⟩ := r
  obtain ⟨S,es⟩ := r'
  rw [← h] at es f
  have mid : cv (P++H) = cv Q := by
    rw [T.toTower.cls_append,e,mul_assoc] at f
    rw [T.toTower.cls_append]
    exact mul_left_cancel f
  have w : P++H++B++S ∈ T.Can k := by
    rw [List.append_assoc P H,List.append_assoc]
    apply a.join_cut u v l l'
    simpa only [List.append_assoc] using es
  rw [er] at u
  exact ⟨H, b.left_eq (T:=T.toTower) le_rfl u w mid.symm, h.symm⟩

end Burnside253.Pair
end

-- Burnside253/TrackCover
section
-- SPDX-License-Identifier: GPL-3.0-only


/-!
# Coverage in a family of ordered images

Index j denotes the cut after j images (including both outer cuts).
There can be overlaps, so a gap is defined by order of starts rather
than by disjointness. Only the images at j and j+1 can increase the
bound for a fresh reading in gap j.
-/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar span)
open FreeGroup (invRev)

variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {s : Finset ℕ} {F : Roots (Fin m × Bool)}
    {A B : Config m} {M K : Span}

/-- The open cut after index j. Neither boundary need be present. -/
structure Gap (N : ℕ) (A : Config m) (j : ℕ) (M : Span) : Prop where
  le : j ≤ N
  left : ∀ a, On N a → a ≤ j → (A.s a).start < M.start
  right : ∀ a, On N a → j < a → M.start < (A.s a).start

def sideCount (N : ℕ) (s : Finset ℕ) (i : ℕ) : ℕ :=
  if On N i ∧ i ∈ s then 1 else 0

def adjacent (N : ℕ) (s : Finset ℕ) (j : ℕ) : ℕ :=
  sideCount N s j + sideCount N s (j+1)

structure Coverage (F : Roots (Fin m × Bool)) (N : ℕ) (s : Finset ℕ) (A : Config m) : Prop where
  tight : ∀ {j r M}, Bar F A.w r M → Gap N A j M →
    M.width ≤ (51 + 21 * adjacent N s j) * r

theorem Coverage.limit (h : Coverage F N s A) {r : ℕ} (bar : Bar F A.w r M)
    (gap : Gap N A j M) : M.width ≤ (52 + 21 * adjacent N s j) * r :=
  (h.tight bar gap).trans (Nat.mul_le_mul_right r (by omega))

theorem Coverage.initial
    (all : ∀ u ∈ Marks.all F.family A.w, 51*u.line.p ≤ u.width → ∃ i, On N i ∧ (A.s i).start = u.start) :
    Coverage F N ∅ A := by
  constructor
  intro j r M bar gap
  simp only [adjacent,sideCount,Finset.notMem_empty,and_false,↓reduceIte]
  by_contra! bad
  have rich45 : Square.Rich F A.w r M := by
    obtain ⟨x,cx,px,rx,u,lo,hi,c⟩ := Marked.of_long (j:=45) bar (by omega)
    exact ⟨x,cx,px,rx,u,lo,by omega,c⟩
  obtain ⟨u,hu,per,eq⟩ := rich45.hit
  obtain ⟨i,hi,st⟩ := all u hu (by rw [eq] at bad;change 51*r < u.width at bad;omega)
  have same : (A.s i).start = M.start := by rw [eq]; exact st
  rcases le_or_gt i j with h|h
  · exact (gap.left i hi h).ne same
  · exact (gap.right i hi h).ne same.symm

theorem Ordered.gap (ord : Ordered F N p A) (avoid : ∀ i, On N i → (A.s i).start ≠ M.start) :
    ∃ j, Gap N A j M := by
  have aux (l : ℕ) (le : l ≤ N) :
      ∃ j, j ≤ l ∧ (∀ a, On N a → a ≤ j → (A.s a).start < M.start) ∧
        ∀ a, On N a → a ≤ l → j < a → M.start < (A.s a).start := by
    induction l with
    | zero =>
      exact ⟨0,le_rfl,fun _ ha h => (not_lt_of_ge h ha.1).elim,
        fun _ _ h lt => (not_lt_of_ge h lt).elim⟩
    | succ l ih =>
      have hl : On N (l+1) := ⟨Nat.succ_pos _,le⟩
      rcases lt_or_gt_of_ne (avoid _ hl) with h|h
      · refine ⟨l+1,le_rfl,?_,by intros; omega⟩
        intro a ha ha'
        rcases lt_or_eq_of_le ha' with lt|rfl
        · exact (ord.lt _ _ ha hl lt).trans h
        · exact h
      · obtain ⟨j,hj,left,right⟩ := ih (by omega)
        refine ⟨j,by omega,left,?_⟩
        intro a ha lim lt
        rcases lt_or_eq_of_le lim with before|rfl
        · exact right a ha (by omega) lt
        · exact h
  obtain ⟨j,hj,left,right⟩ := aux N le_rfl
  exact ⟨j,hj,left,fun a ha => right a ha ha.2⟩

theorem adjacent_le : adjacent N s j ≤ 2 := by
  unfold adjacent sideCount
  split <;> split <;> decide

theorem Coverage.final (h : Coverage F N s A) (ord : Ordered F N p A)
    (u : Square.Label m) (hu : u ∈ Marks.all F.family A.w) (big : 95*u.line.p < u.width) :
    ∃ i, On N i ∧ A.s i = span u ∧ p i = u.line.p := by
  have bar := Square.marked_bar hu
  by_cases hit : ∃ i, On N i ∧ (A.s i).start = (span u).start
  · obtain ⟨i,hi,e⟩ := hit
    exact ⟨i,hi,(ord.bar i hi).inject bar e⟩
  · have avoid (i) (hi : On N i) : (A.s i).start ≠ (span u).start :=
      fun e => hit ⟨i,hi,e⟩
    obtain ⟨j,cut⟩ := ord.gap avoid
    have b := h.limit bar cut
    have two : adjacent N s j ≤ 2 := adjacent_le
    have ub := Nat.mul_le_mul_right u.line.p (show 52+21*adjacent N s j ≤ 95 by omega)
    exact (big.not_ge (b.trans ub)).elim

section Geometry
variable {X Y : Wd m} {I J J' : Span} {a b : ℕ}

private theorem reflect_lt (h : Bar F X a I) (g : Bar F X b J) :
    (J.reflect X.length).start < (I.reflect X.length).start ↔ I.start < J.start := by
  have bound := g.bound
  simp only [Span.reflect]
  constructor
  · intro lt
    rcases lt_trichotomy I.start J.start with e|e|e
    · exact e
    · have := (h.inject g e).1
      subst I;omega
    · have := g.order h e
      omega
  · intro lt
    have := h.order g lt
    omega

/-- Pull a 52-period run from the left flank back through one change.
The input run is still a Bar, even when it is not an input mark. -/
private theorem pull_front (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (bar : Bar (nextRoots T hn) Y r M)
    (lt : M.start < J'.start) (big : 51*r ≤ M.width) :
    ∃ K, Bar (nextRoots T hn) X r K ∧ K.start = M.start ∧ K.start < J.start ∧
      M.width < K.width + 21*r := by
  have early := bar.order (ed.bars sel hn).2 lt
  obtain ⟨L,U,R,c,S,P,G,Q,ready,corr,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,d,e,py,change,run,hc,_,hd⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  have large := ready.large
  change M.stop < J'.start + J'.width at early
  rw [st',wd'] at early
  obtain ⟨f,old,lo,_,stay,eqPart,_,cost⟩ := change.pull_strict (r:=30) (by decide) read cx (by omega) early
    (by unfold Span.stop;omega) run hc
    (.inr (fun r low high => (Closed.of_maxOcc (nextRoots_ctx T D hn sel) ready.maximal cx r low high).1))
  have := x.pos
  refine ⟨⟨M.start,f-M.start⟩,Bar.of_long ?_ cx rfl ?_,rfl,lo.trans_eq st.symm,?_⟩
  · dsimp only;omega
  · have stop : (⟨M.start,f-M.start⟩ : Span).stop = f := by unfold Span.stop;dsimp;omega
    rw [stop]; exact old
  · unfold Span.stop at cost eqPart
    dsimp only;omega

private theorem protected_front (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (guard : Bar (nextRoots T hn) X a I)
    (old : Bar (nextRoots T hn) X r K) (nw : Bar (nextRoots T hn) Y r M)
    (left : K.start < I.start) (right : I.start < J.start)
    (room : 21*a+I.contact J ≤ I.width ∨ Marked (nextRoots T hn) X a I 30) (same : K.start = M.start) : K.width = M.width := by
  have bar := (Corner.prefix_far ed sel old guard left right room).1
  exact congrArg Span.width (bar.inject nw same).1

end Geometry


private theorem old_gap_left (va : Valid T hn N p s A)
    (e : Step T D hn N p i A B) (hi : On N i)
    (gap : Gap N B j M) (ji : j < i) (same : K.start = M.start)
    (early : K.start < (A.s i).start) : Gap N A j K := by
  refine ⟨gap.le,?_,?_⟩
  · intro a ha aj
    rw [(e.left a ha (by omega)).same,same]
    exact gap.left a ha aj
  · intro a ha ja
    rcases lt_trichotomy a i with lt|rfl|gt
    · rw [(e.left a ha lt).same,same]
      exact gap.right a ha ja
    · exact early
    · exact early.trans (va.lt _ _ hi ha gt)

private theorem old_gap_right (va : Valid T hn N p s A)
    (vb : Valid T hn N p (insert i s) B) (e : Step T D hn N p i A B) (hi : On N i)
    (gap : Gap N B j M) (ij : i ≤ j)
    (old : Bar (nextRoots T hn) A.w r K) (nw : Bar (nextRoots T hn) B.w r M)
    (same : (K.reflect A.w.length).start = (M.reflect B.w.length).start)
    (later : (K.reflect A.w.length).start < ((A.s i).reflect A.w.length).start) :
    Gap N A j K := by
  have lt := (reflect_lt (va.bar i hi) old).mp later
  refine ⟨gap.le,?_,?_⟩
  · intro a ha aj
    rcases lt_trichotomy a i with ai|rfl|ia
    · exact (va.lt _ _ ha hi ai).trans lt
    · exact lt
    · apply (reflect_lt (va.bar a ha) old).mp
      rw [same,(e.right a ha ia).same]
      exact (reflect_lt (vb.bar a ha) nw).mpr (gap.left a ha aj)
  · intro a ha ja
    apply (reflect_lt old (va.bar a ha)).mp
    rw [same,(e.right a ha (by omega)).same]
    exact (reflect_lt nw (vb.bar a ha)).mpr (gap.right a ha ja)

private theorem adjacent_insert (hi : On N i) (fresh : i ∉ s) :
    adjacent N (insert i s) j = adjacent N s j + (if i = j ∨ i = j+1 then 1 else 0) := by
  by_cases a : i = j
  · subst i
    simp [adjacent,sideCount,fresh,hi]
    omega
  by_cases b : i = j+1
  · subst i
    simp [adjacent,sideCount,fresh,hi]
  · simp [adjacent,sideCount,a,Ne.symm a,b,Ne.symm b]

private theorem charged (hi : On N i) (fresh : i ∉ s)
    (h : K.width ≤ (51 + 21 * adjacent N s j) * r)
    (gain : M.width < K.width + 21*r)
    (fixed : i ≠ j → i ≠ j+1 → K.width = M.width) :
    M.width ≤ (51 + 21 * adjacent N (insert i s) j) * r := by
  rw [adjacent_insert hi fresh]
  split
  · rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,Nat.add_mul]
    omega
  · next miss =>
    rw [Nat.add_zero,← fixed (fun a => miss (.inl a)) (fun a => miss (.inr a))]
    exact h

/-- An unturned site can change the estimate only in one of its two
adjacent gaps. The argument for the opposite direction uses reflected
coordinates but leaves the original list indices unchanged. -/
theorem Coverage.next (h : Coverage (nextRoots T hn) N s A)
    (va : Valid T hn N p s A) (vb : Valid T hn N p (insert i s) B)
    (e : Step T D hn N p i A B) (sel : D.Rel = Selection.nextRel T k)
    (hi : On N i) (fresh : i ∉ s) : Coverage (nextRoots T hn) N (insert i s) B := by
  constructor
  intro j r M bar gap
  by_cases big : 51*r ≤ M.width
  case neg =>
    exact (le_of_not_ge big).trans (Nat.mul_le_mul_right _ (by omega))
  rcases lt_or_ge j i with ji|ij
  · obtain ⟨K,old,same,early,gain⟩ := pull_front sel e.side bar (gap.right i hi ji) big
    have before := old_gap_left va e hi gap ji same early
    apply charged hi fresh (h.tight old before) gain
    intro _ far
    have hj : On N (i-1) := ⟨by omega,by have := hi.2;omega⟩
    exact protected_front sel e.side (va.bar _ hj) old bar
      (before.right _ hj (by omega)) (va.lt _ _ hj hi (by omega))
      (va.reserve.right_guard va.toOrdered hj hi fresh (by have := hj.1;omega)) same
  · have right := (reflect_lt (vb.bar _ hi) bar).mpr (gap.left _ hi ij)
    obtain ⟨L,back,same,early,gain⟩ :=
      pull_front sel (e.side.mirror sel) (bar.mirror sel) right big
    let K := L.reflect A.w.length
    have old : Bar (nextRoots T hn) A.w r K := by
      have rev := back.mirror sel
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
      exact rev
    have rev : K.reflect A.w.length = L := by
      have bound := back.bound
      rw [FreeGroup.invRev_length] at bound
      exact Span.refl_twice bound
    have before := old_gap_right va vb e hi gap ij old bar (by rw [rev];exact same)
      (by rw [rev];exact early)
    apply charged hi fresh (h.tight old before) gain
    intro far _
    have hj : On N (i+1) := ⟨Nat.succ_pos _,by have := gap.le;omega⟩
    have first := (reflect_lt (va.bar _ hj) old).mpr (before.left _ hj (by omega))
    rw [rev] at first
    have second := (reflect_lt (va.bar _ hi) (va.bar _ hj)).mpr
      (va.lt _ _ hi hj (Nat.lt_succ_self _))
    exact protected_front (K:=L) (M:=M.reflect B.w.length) sel (e.side.mirror sel)
      ((va.bar _ hj).mirror sel)
      back (bar.mirror sel) first second (by
        rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ hj).bound]
        exact (va.reserve.left_guard va.toOrdered hj hi fresh rfl).imp id
          (fun c => c.mirror (by decide) ((va.bar _ hj).mirror sel))) same

end Burnside253.Paths.Track
end

-- Burnside253/TrackRules
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! The actual step, interchange, and independent variation of the
two ends of an intermediate reading. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
variable {s : Finset ℕ} {O X Y : Config m}

theorem interchange (ha : Valid T hn N p s A)
    (hb : Valid T hn N p (insert i s) B) (hc : Valid T hn N p (insert j s) C)
    (hx : Valid T hn N p (insert j (insert i s)) X)
    (hy : Valid T hn N p (insert i (insert j s)) Y)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (hj : On N j)
    (ni : i ∉ s) (nj : j ∉ s) (lt : i < j) : X = Y := by
  refine Step.join ha hx.toOrdered hy.toOrdered l r r' l' sel hi hj ni nj lt ?_
  intro t ht it tj ex ey
  exact (bridge_of_class ha hb hc hx hy l r r' l' sel hi hj ni nj ht it tj ex ey).2.1

theorem rules (sel : D.Rel = Selection.nextRel T k) : Rules T D hn N p := by
  refine ⟨sel,fun h hi ni => h.advance sel hi ni,?_,?_⟩
  · intro s A B C X Y i j ha hb hc hx hy l r r' l' hi hj ni nj ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact interchange ha hb hc hx hy l r r' l' sel hi hj ni nj lt
    · exact (interchange ha hc hb hy hx r l l' r' sel hj hi nj ni gt).symm
  · intro s A B C X i j t ha hb hc hx l r r' l' hi hj ni nj ht it tj
    have hy : Valid T hn N p (insert i (insert j s)) X := by
      rw [Finset.insert_comm];exact hx
    have ex := (Step.outside ha l r r' l' sel hi hj ni nj (it.trans tj)).2.1
    exact (bridge_of_class ha hb hc hx hy l r r' l' sel hi hj ni nj ht it tj ex rfl).2.2

theorem Reach.coverage (h : Reach T D hn N p O s A) (sel : D.Rel = Selection.nextRel T k)
    (initial : Coverage (nextRoots T hn) N ∅ O) :
    Coverage (nextRoots T hn) N s A := by
  induction h with
  | base _ => exact initial
  | turn past hi fresh va step ih => exact ih.next past.valid va step sel hi fresh

end Burnside253.Paths.Track
end

-- Burnside253/VertexMiddle
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Compare the full maximal readings, including the letters that block
both ends, in two words without requiring the two words to coincide. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {F : Roots (Fin m × Bool)} {I J : Span} {p q : ℕ}
    {U V A B C P Q R P' Q' R' M H K : Wd m}
local notation "cv" => T.toTower.cls k

namespace Bridge

theorem ends (a : Bar F U p I) (b : Bar F U q J) (ord : I.start < J.start) :
    I.stop < J.start+11*p ∧ I.stop < J.start+11*q := by
  have en := a.order b ord
  obtain ⟨_,_,ca,rfl,ha⟩ := a
  obtain ⟨_,_,cb,rfl,hb⟩ := b
  have e := ha.ordered_overlap hb ca cb ord en
  exact ⟨e.1,e.2.1⟩

/-- Restrict a mark to a common word. Retain each of its two blockers. -/
theorem interior (a : Bar F (P++M++R) p I)
    (l : P.length < I.start) (r : I.stop < P.length+M.length) :
    Bar F M p ⟨I.start-P.length,I.width⟩ := by
  obtain ⟨big,x,cx,px,h⟩ := a
  obtain ⟨y,cy,py,tr⟩ := F.translate cx P.length 0
  simp only [Nat.zero_add] at tr
  have cl : Closed F M (I.start-P.length) (I.start-P.length+I.width) := by
    intro z i j cz rd le ge
    obtain ⟨u,cu,_,tr'⟩ := F.translate cz 0 P.length
    simp only [Nat.zero_add] at tr'
    have lift : Reads (P++M++R) u (P.length+i) (P.length+j) := by
      have := rd.order
      have := rd.bound
      refine ⟨by omega,by simp only [List.length_append];omega,?_⟩
      intro b low high
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show P.length ≤ b by omega)
      rw [at_middle _ _ _ (by omega), tr']
      exact rd.at_pos _ (by omega) (by omega)
    have := big.2 cu lift (by omega) (by unfold Span.stop;omega)
    unfold Span.stop at this
    omega
  refine ⟨⟨big.1,cl⟩,y,cy,py.trans px,?_⟩
  simp only [Span.stop] at r ⊢
  refine ⟨⟨by omega,by omega,?_⟩,?_,?_⟩
  · intro i il ir
    rw [← at_middle P M R (by omega : i < M.length),tr]
    exact h.at_pos _ (by omega) (by unfold Span.stop;omega)
  · intro i hi
    rw [← at_middle P M R (by omega : i < M.length),tr]
    exact h.left _ (by omega)
  · rw [← at_middle P M R (by omega : I.start-P.length+I.width < M.length),tr,
      show P.length+(I.start-P.length+I.width) = I.stop by unfold Span.stop;omega]
    exact h.right

/-- The entire middle block, its offset and its width are forced by
three cut classes. There is no lower bound on the gaps between the cuts
apart from the two strict margins and one full period in the centre. -/
theorem three (a : Pair.Gate (T.Can k) A) (b : Pair.Gate (T.Can k) B)
    (c : Pair.Gate (T.Can k) C) (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (pu : Pair.Cut U A P) (qu : Pair.Cut U B Q) (ru : Pair.Cut U C R)
    (pv : Pair.Cut V A P') (qv : Pair.Cut V B Q') (rv : Pair.Cut V C R')
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k}
    (pl : cv P' = z*cv P) (ql : cv Q' = z*cv Q) (rl : cv R' = z*cv R)
    (hu : Bar F U p I) (hv : Bar F V p J)
    (lu : P.length < I.start) (lv : P'.length < J.start)
    (cu : I.start ≤ Q.length) (cv' : J.start ≤ Q'.length)
    (du : Q.length+p ≤ I.stop) (dv : Q'.length+p ≤ J.stop)
    (eu : I.stop < R.length+C.length) (ev : J.stop < R'.length+C.length)
    (ord : Q'.length ≤ R'.length) :
    I.start-P.length = J.start-P'.length ∧ I.width = J.width := by
  obtain ⟨H,eq,eq'⟩ := a.interval b u v pu qu pv qv (by omega) pl ql
  obtain ⟨K,er,er'⟩ := b.interval c u v qu ru qv rv ord ql rl
  obtain ⟨X,xx⟩ := ru
  obtain ⟨Y,yy⟩ := rv
  subst Q Q' R R'
  simp only [List.length_append] at cu cv' du dv eu ev
  let M := H++K++C
  have ux : U = P++M++X := by simpa only [M,List.append_assoc] using xx
  have vy : V = P'++M++Y := by simpa only [M,List.append_assoc] using yy
  rw [ux] at hu
  rw [vy] at hv
  have iu := interior hu lu (by simp only [M,List.length_append];omega)
  have iv := interior hv lv (by simp only [M,List.length_append];omega)
  have id := common iu iv (a:=H.length) (by simp only;omega)
    (by simp only [Span.stop] at du ⊢; omega)
    (by simp only;omega) (by simp only [Span.stop] at dv ⊢; omega)
  have hs := congrArg Span.start id
  have hw := congrArg Span.width id
  exact ⟨hs,hw⟩

end Bridge
end Burnside253.Paths.Track
end

-- Burnside253/VertexAlign
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Compare a marked pair through gates of length ten periods.
A gate can fall just inside the next mark. In that case its own
periodic reading, extended from a full common period, transmits
the letter that blocks extension of the next mark. -/
namespace Burnside253.Paths.Track.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {F : Roots (Fin m × Bool)} {I J L R : Span} {p q a b c d : ℕ}
    {U V A B P Q P' Q' : Wd m} {x y : Line (Fin m × Bool)}
local notation "cv" => T.toTower.cls k

/-- Equality at corresponding positions inside the marked anchors. -/
def Anchor (U V : Wd m) (a b p : ℕ) : Prop :=
  ∀ t, t < p → U[a+t]? = V[b+t]?

theorem anchor (hu : Pair.Cut U A P) (hv : Pair.Cut V A P') (len : p ≤ A.length) :
    Anchor U V P.length P'.length p := by
  obtain ⟨X,ux⟩ := hu
  obtain ⟨Y,vy⟩ := hv
  intro t ht
  rw [ux,vy,at_middle _ _ _ (ht.trans_le len),at_middle _ _ _ (ht.trans_le len)]

theorem Anchor.symm (h : Anchor U V a b p) : Anchor V U b a p := fun i hi => (h i hi).symm

theorem Anchor.phase (h : Anchor U V a b p)
    (hx : Run U x I.start I.stop) (hy : Run V y J.start J.stop)
    (px : x.p = p) (py : y.p = p)
    (la : I.start ≤ a) (ra : a+p ≤ I.stop) (lb : J.start ≤ b) (rb : b+p ≤ J.stop)
    {i j : ℕ} (eq : i+b=j+a) : x.letter i = y.letter j := by
  have same := Line.phase (l:=a) (r:=b) (px.trans py.symm) (by
    intro t ht
    exact Option.some.inj ((hx.at_pos (a+t) (by omega) (by omega)).symm.trans
      ((h t (by omega)).trans (hy.at_pos (b+t) (by omega) (by omega)))))
  have pos : 1 ≤ p := px ▸ x.pos
  have lower : a ≤ a*p := by simpa using Nat.mul_le_mul_left a pos
  have at' := same (i+a*p-a)
  rw [show a+(i+a*p-a)=i+a*x.p by rw [px];omega,
    show b+(i+a*p-a)=j+a*y.p by rw [py];omega,periodic_add_mul x.periodic,
    periodic_add_mul y.periodic] at at'
  exact at'

theorem Anchor.inside (h : Anchor U V a b p) (u : Bar F U p I) (v : Bar F V p J)
    (la : I.start ≤ a) (ra : a+p ≤ I.stop) (lb : J.start ≤ b) (rb : b+p ≤ J.stop)
    {i j : ℕ} (eq : i+b=j+a) (li : I.start ≤ i) (ri : i < I.stop)
    (lj : J.start ≤ j) (rj : j < J.stop) : U[i]? = V[j]? := by
  obtain ⟨_,_,_,px,hx⟩ := u
  obtain ⟨_,_,_,py,hy⟩ := v
  rw [hx.at_pos _ li ri,hy.at_pos _ lj rj,h.phase hx hy px py la ra lb rb eq]

/-- The signed distance between two anchors, and the literal text
between them in case the first precedes the second. -/
theorem interval (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (ga : Pair.Gate (T.Can k) A) (gb : Pair.Gate (T.Can k) B)
    (pu : Pair.Cut U A P) (pv : Pair.Cut V A P')
    (qu : Pair.Cut U B Q) (qv : Pair.Cut V B Q')
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k}
    (pl : cv P' = z*cv P) (ql : cv Q' = z*cv Q) :
    P.length+Q'.length = P'.length+Q.length ∧
      ∀ i j : ℕ, i+P'.length=j+P.length → P.length ≤ i → i < Q.length →
        U[i]? = V[j]? := by
  rcases le_total P'.length Q'.length with le|le
  · obtain ⟨H,eq,eq'⟩ := ga.interval gb u v pu qu pv qv le pl ql
    obtain ⟨X,ux⟩ := qu
    obtain ⟨Y,vy⟩ := qv
    subst Q Q'
    simp only [List.length_append]
    refine ⟨by omega,?_⟩
    intro i j h l r
    rw [ux,vy,List.append_assoc P H,List.append_assoc P' H,
      show i=P.length+(i-P.length) by omega,show j=P'.length+(i-P.length) by omega,
      at_middle _ _ _ (by rw [List.length_append];omega),at_middle _ _ _ (by rw [List.length_append];omega)]
  obtain ⟨H,eq,eq'⟩ := gb.interval ga u v qu pu qv pv le ql pl
  rw [eq,eq',List.length_append,List.length_append]
  exact ⟨by omega,fun _ _ _ _ _ => by omega⟩

/-- Transfer the letter immediately before the central span. -/
theorem Anchor.start_le (h : Anchor U V a b p) (u : Bar F U p I) (v : Bar F V p J)
    (la : I.start ≤ a) (ra : a+p ≤ I.stop) (lb : J.start ≤ b) (rb : b+p ≤ J.stop)
    (seen : ∀ i j : ℕ, i+b=j+a → I.start ≤ i+1 → J.start ≤ j+1 → i < a →
      U[i]? = V[j]?) (start : I.start = 0 → a=b) : b-J.start ≤ a-I.start := by
  by_contra! bad
  have nz : 0<I.start := by by_contra! z; have := start (by omega);omega
  let i := I.start-1
  let j := b-(a-i)
  have e : i+1=I.start := by unfold i;omega
  have pos := v.pos
  have eq : i+b=j+a := by unfold j;omega
  obtain ⟨_,_,_,px,hx⟩ := u
  obtain ⟨_,_,_,py,hy⟩ := v
  apply hx.left _ e
  rw [seen i j eq (by omega) (by omega) (by omega),hy.at_pos _ (by omega) (by omega),
      h.phase hx hy px py la ra lb rb eq]

theorem Anchor.stop_le (h : Anchor U V a b p) (u : Bar F U p I) (v : Bar F V p J)
    (la : I.start ≤ a) (ra : a+p ≤ I.stop) (lb : J.start ≤ b) (rb : b+p ≤ J.stop)
    (seen : ∀ i j : ℕ, i+b=j+a → i ≤ I.stop → j ≤ J.stop → a ≤ i →
      U[i]? = V[j]?) : J.stop-b ≤ I.stop-a := by
  by_contra! bad
  let j := b+(I.stop-a)
  have eq : I.stop+b=j+a := by unfold j;omega
  obtain ⟨_,_,_,px,hx⟩ := u
  obtain ⟨_,_,_,py,hy⟩ := v
  apply hx.right
  rw [seen I.stop j eq le_rfl (by omega) (by omega),hy.at_pos _ (by omega) (by omega),
      h.phase hx hy px py la ra lb rb eq]

/-- The distances from the first gate to its right endpoint and from
the second gate to its left endpoint are preserved simultaneously. -/
theorem align (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (ga : Pair.Gate (T.Can k) A) (gb : Pair.Gate (T.Can k) B)
    (pu : Pair.Cut U A P) (pv : Pair.Cut V A P')
    (qu : Pair.Cut U B Q) (qv : Pair.Cut V B Q')
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k}
    (pl : cv P' = z*cv P) (ql : cv Q' = z*cv Q)
    (l : Bar F U p I) (l' : Bar F V p J) (r : Bar F U q L) (r' : Bar F V q R)
    (ord : I.start < L.start) (ord' : J.start < R.start)
    (lu : I.start ≤ P.length) (lu' : P.length+p ≤ I.stop)
    (lv : J.start ≤ P'.length) (lv' : P'.length+p ≤ J.stop)
    (ru : L.start ≤ Q.length) (ru' : Q.length+q ≤ L.stop)
    (rv : R.start ≤ Q'.length) (rv' : Q'.length+q ≤ R.stop)
    (len : p ≤ A.length) (len' : q ≤ B.length) :
    I.stop-P.length=J.stop-P'.length ∧ Q.length-L.start=Q'.length-R.start := by
  obtain ⟨eq,copy⟩ := interval u v ga gb pu pv qu qv pl ql
  have a := anchor pu pv len
  have b := anchor qu qv len'
  have left : ∀ i j : ℕ, i+Q'.length=j+Q.length → L.start ≤ i+1 → R.start ≤ j+1 →
      i < Q.length → U[i]? = V[j]? := by
    intro i j same low low' hi
    by_cases le : P.length ≤ i
    · exact copy i j (by omega) le hi
    exact a.inside l l' lu lu' lv lv' (by omega) (by omega) (by omega) (by omega) (by omega)
  have endL := l.order r ord
  have endR := l'.order r' ord'
  have right : ∀ i j : ℕ, i+P'.length=j+P.length → i ≤ I.stop → j ≤ J.stop →
      P.length ≤ i → U[i]? = V[j]? := by
    intro i j same low low' hi
    by_cases le : i < Q.length
    · exact copy i j same hi le
    exact b.inside r r' ru ru' rv rv' (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨le_antisymm ?_ (a.stop_le l l' lu lu' lv lv' right),
    le_antisymm ?_ (b.start_le r r' ru ru' rv rv' left (by omega))⟩
  · apply a.symm.stop_le l' l lv lv' lu lu'
    intro i j h il jl hi
    exact (right j i (by omega) jl il (by omega)).symm
  · apply b.symm.start_le r' r rv rv' ru ru' _ (by omega)
    intro i j h il jl hi
    exact (left j i (by omega) jl il (by omega)).symm

end Burnside253.Paths.Track.Bridge
end

-- Burnside253/TransportCore
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Transport across two old-rank splice positions. The two ten-copy
blocks may overlap. In particular no quantitative separation from the
turn at the centre is needed. -/
namespace Burnside253.Paths.Track.Transport
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k s t s' t' u v q d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {W A B C E L R X Y : Wd m} {hn : 1 ≤ n} {I J : Span}
local notation "cv" => T.toTower.cls k

/-- Half-open interval with absolute endpoints. -/
def part (W : Wd m) (s t : ℕ) := (W.drop s).take (t-s)

theorem size (b : t ≤ W.length) : (part W s t).length = t-s := by
  rw [part,List.length_take,List.length_drop,Nat.min_eq_left (by omega)]

theorem join (W : Wd m) (le : s ≤ t) :
    W.take s ++ part W s t ++ W.drop t = W := by
  rw [part,List.take_drop,Nat.add_sub_of_le le]
  have eq := List.take_append_drop s (W.take t)
  rw [List.take_take,Nat.min_eq_left le] at eq
  rw [eq,List.take_append_drop]

theorem take_eq (W : Wd m) (le : s ≤ u) (hi : u ≤ t) :
    W.take u = W.take s ++ (part W s t).take (u-s) := by
  rw [part,List.take_take,Nat.min_eq_left (by omega),List.take_drop,Nat.add_sub_of_le le]
  simpa only [List.take_take,Nat.min_eq_left le] using (List.take_append_drop s (W.take u)).symm

theorem phase_eq (W : Wd m) (le : s ≤ u) (hi : u+q ≤ t) :
    (W.drop u).take q = ((part W s t).drop (u-s)).take q := by
  rw [part,List.drop_take,List.drop_drop,Nat.add_sub_of_le le,List.take_take,
    Nat.min_eq_left (by omega)]

theorem reflect (le : s ≤ t) (hi : t ≤ W.length) :
    part (invRev W) (W.length-t) (W.length-s) = invRev (part W s t) := by
  have e := congrArg invRev (join W le)
  rw [FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc] at e
  have left : (invRev (W.drop t)).length = W.length-t := by
    rw [FreeGroup.invRev_length,List.length_drop]
  have mid : (invRev (part W s t)).length = W.length-s-(W.length-t) := by
    rw [FreeGroup.invRev_length,size hi]; omega
  rw [part,← e,List.append_assoc,← mid,← left,List.drop_left,List.take_left]

theorem prefixes (w : W ∈ T.Can k) (le : s ≤ t) (b : t ≤ W.length)
    (h : u ≤ t-s) (h' : v ≤ t-s)
    (same : cv ((part W s t).take u) = cv ((part W s t).take v)) : u = v := by
  have rel : cv (W.take (s+u)) = cv (W.take (s+v)) := by
    rw [take_eq W (Nat.le_add_right _ _) (by omega : s+u ≤ t),
      take_eq W (Nat.le_add_right _ _) (by omega : s+v ≤ t),
      Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
      T.toTower.cls_append,T.toTower.cls_append,same]
  exact Nat.add_left_cancel (canonical_simple T le_rfl w _ _ (by omega : s+u ≤ W.length)
    (by omega : s+v ≤ W.length) ((T.toTower.cls_eq_iff le_rfl).mp rel))

/-- Replace the left exterior, then the right. This works even if the
right gate starts before the left gate has ended. -/
theorem splice (hx : Marker T k X) (hy : Marker T k Y)
    (xa : X <+: A) (xb : X <+: B) (ya : Y <:+ A) (yb : Y <:+ B)
    {L' R' : Wd m} (ca : L++A++R ∈ T.Can k) (cb : L'++B++R' ∈ T.Can k) :
    L++B++R ∈ T.Can k := by
  have first : L++B++R' ∈ T.Can k := by
    obtain ⟨P,e⟩ := xa
    obtain ⟨Q,f⟩ := xb
    rw [← e] at ca
    rw [← f] at cb ⊢
    simp only [List.append_assoc] at ca cb ⊢
    simpa only [List.append_assoc] using splice_marker T le_rfl hx
      (L₁:=L) (L₂:=L') (R₁:=P++R) (R₂:=Q++R')
      (by simpa only [List.append_assoc] using ca) (by simpa only [List.append_assoc] using cb)
  obtain ⟨P,e⟩ := ya
  obtain ⟨Q,f⟩ := yb
  rw [← e,← List.append_assoc L] at ca
  rw [← f,← List.append_assoc L] at first ⊢
  exact splice_marker T le_rfl hy first ca

private theorem front_mark (bar : Bar (nextRoots T hn) A q I)
    (front : Front q d A B I J) (room : 4*q+d ≤ I.width)
    (ha : I.start+10*q ≤ t) (hb : J.start+10*q ≤ t') :
    A.take I.start = B.take I.start ∧
    ∃ a, Selection.Root T k a ∧ ten a <+: part A I.start t ∧ ten a <+: part B I.start t' := by
  obtain ⟨L,a,R,root,per,len,eq⟩ := Bridge.block (d:=0) (e:=0) bar (by have := bar.large;omega)
  rw [Nat.add_zero] at len
  let X := ten a
  have lx : X.length = 10*q := by unfold X ten;rw [length_flatten_replicate,per]
  have copy := front.take11 (by omega)
  rw [← front.same] at copy
  have take (u : ℕ) (le : u ≤ I.start+10*q) : A.take u = B.take u := by
    have h := congrArg (List.take u) copy
    simpa only [List.take_take,Nat.min_eq_left le] using h
  have start : (A.drop I.start).take (10*q) = X := by
    change A = L++X++R at eq
    rw [eq,← len,List.append_assoc,List.drop_left,← lx,List.take_left]
  have start' : (B.drop I.start).take (10*q) = X := by
    rw [List.take_drop,← take _ (by omega),← List.take_drop,start]
  refine ⟨take _ (by omega),a,root,?_,?_⟩
  · change X <+: _
    apply List.prefix_iff_eq_take.mpr
    rw [part,lx,List.take_take,Nat.min_eq_left (by omega),start]
  · have := front.same
    change X <+: _
    apply List.prefix_iff_eq_take.mpr
    rw [part,lx,List.take_take,Nat.min_eq_left (by omega),start']



private theorem revtake (W : Wd m) (u : ℕ) :
    (invRev W).take (W.length-u) = invRev (W.drop u) := by
  have eq := congrArg invRev (List.take_append_drop u W)
  rw [FreeGroup.invRev_append] at eq
  have len : (invRev (W.drop u)).length = W.length-u := by
    rw [FreeGroup.invRev_length,List.length_drop]
  rw [← eq,← len,List.take_left]

private theorem revprefix (h : X <+: invRev W) : invRev X <:+ W := by
  obtain ⟨Q,h⟩ := h
  exact ⟨invRev Q,by rw [← FreeGroup.invRev_append,h,FreeGroup.invRev_invRev]⟩

private theorem back_mark {D : RankData m} (sel : D.Rel = Selection.nextRel T k)
    (bar : Bar (nextRoots T hn) A q I) (bar' : Bar (nextRoots T hn) B q J)
    (back : Back q d A B I J) (room : 4*q+d ≤ I.width)
    (ha : s+10*q ≤ I.stop) (hb : s+10*q ≤ J.stop) :
    A.drop I.stop = B.drop J.stop ∧
    ∃ Y, Marker T k Y ∧ Y <:+ part A s I.stop ∧ Y <:+ part B s J.stop := by
  have ba := bar.bound
  have bb := bar'.bound
  have marks := front_mark (t:=A.length-s) (t':=B.length-s)
    (bar.mirror sel) back room (by simp only [Span.reflect];omega) (by simp only [Span.reflect];omega)
  have eq : A.length-I.stop = B.length-J.stop := Front.same back
  simp only [Span.reflect] at marks
  obtain ⟨first,a,root,pa,pb⟩ := marks
  rw [revtake,eq,revtake] at first
  rw [reflect (by omega) ba] at pa
  rw [eq,reflect (by omega) bb] at pb
  have rt := root.inverse le_rfl
  refine ⟨by simpa only [FreeGroup.invRev_invRev] using congrArg invRev first,
    invRev (ten a),⟨_,rt.prim,rt.red,rt.fresh,?_⟩,revprefix pa,revprefix pb⟩
  exact S41.invRev_pow _ _

/-- The two candidate interiors are old-rank canonical in their given
outer contexts and they share the two endpoint gates. -/
structure Gates (T : TowerFull m n 10 0 (k : ℕ∞)) (A B : Wd m) (s t u : ℕ) : Prop where
  pre : A.take s = B.take s
  suf : A.drop t = B.drop u
  left : ∃ X, Marker T k X ∧ X <+: part A s t ∧ X <+: part B s u
  right : ∃ Y, Marker T k Y ∧ Y <:+ part A s t ∧ Y <:+ part B s u

theorem gates {D : RankData m} {I' J' : Span} {q' e : ℕ}
    (sel : D.Rel = Selection.nextRel T k)
    (left : Bar (nextRoots T hn) A q I) (right : Bar (nextRoots T hn) A q' J)
    (left' : Bar (nextRoots T hn) B q I') (right' : Bar (nextRoots T hn) B q' J')
    (ord : I.start < J.start) (ord' : I'.start < J'.start)
    (front : Front q d A B I I') (back : Back q' e A B J J')
    (room : 4*q+d ≤ I.width) (room' : 4*q'+e ≤ J.width) :
    Gates T A B I.start J.stop J'.stop := by
  have x := left.order right ord
  have y := left'.order right' ord'
  have st := front.same
  have := left.large
  have := right.large
  obtain ⟨pr,a,ha,old,now⟩ := front_mark (t:=J.stop) (t':=J'.stop) left front room
    (by unfold Span.stop at *; omega) (by have := left'.1;unfold Span.stop at *;omega)
  obtain ⟨sf,b,hb,last,fin⟩ := back_mark (s:=I.start) sel right right' back room'
    (by unfold Span.stop;omega) (by have := right'.1;unfold Span.stop;omega)
  exact ⟨pr,sf,⟨ten a,⟨_,ha.prim,ha.red,ha.fresh,rfl⟩,old,now⟩,b,hb,last,fin⟩

end Burnside253.Paths.Track.Transport
end
