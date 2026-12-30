module
public import CyclicBase

@[expose] public section

-- Burnside253/OldHalves
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Action
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry

variable {m n k i r q : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) {A a X Y : Wd m}

/-- Apply the preceding subword bound to an arbitrary strictly later list. -/
theorem gap_fit (hi : i ≤ k) (hr : i < r) (h3 : T.toTower.IH3At r)
    (hA : A ∈ T.Can i) (hin : X <:+: A) (hq : 40 ≤ q)
    (hf : Fits (Rt T.toTower r) q X) :
    Fits (Rt T.toTower r) (q+40) (T.can i X) := by
  let V := T.restrict (ENat.natCast_le_natCast.mpr hi)
  let D : RankData m := ⟨T.Rel r,T.Can i,T.can i,T.dec i⟩
  let Z := setData V D
  have step : Z.toTower.IH3At (i+1) := by
    unfold Tower.IH3At
    rw [show Z.Rel (i+1) = T.Rel r from setData_rel_succ V D]
    refine ⟨h3.1,h3.2.1,h3.2.2.1,?_⟩
    intro j hj
    rw [setData_rel_of_le V D (show j ≤ i by omega)]
    exact h3.2.2.2 j (by omega)
  have eq : Rt Z.toTower (i+1) = Rt T.toTower r := by
    unfold Rt; rw [show Z.Rel (i+1) = T.Rel r from setData_rel_succ V D]
  have hZ : A ∈ Z.Can i := by rw [setData_Can_of_le V D le_rfl];exact hA
  rw [← eq] at hf ⊢
  rw [show T.can i = Z.can i from (setData_can_of_le V D le_rfl).symm]
  exact subword_fit Z le_rfl step hZ hin hq hf

theorem fit_mul (h3 : T.toTower.IH3At (k+1)) {s : ℕ}
    (hX : Fits (Rt T.toTower (k+1)) q (T.can k X))
    (hY : Fits (Rt T.toTower (k+1)) s (T.can k Y)) :
    Fits (Rt T.toTower (k+1)) (q+20+s) (T.can k (X++Y)) := by
  obtain ⟨P,F,G,H,Q,Z,tri,eA,eB,_,ec⟩ := T.toTower.ih10_exists le_rfl
    (T.toTower.can_mem k le_rfl X) (T.toTower.can_mem k le_rfl Y)
  have h := (T.toTower.sideFree_zero k h3 _ _ _ tri).2.2
  have hh : Fits (Rt T.toTower (k+1)) 20 H := by
    intro a ha v hv f
    have := Sec72.Free.bnd (rt_rot _ h3) ha ((tfree_iff _ _ _).mp h) v hv f
    omega
  rw [eA] at hX
  rw [eB] at hY
  rw [T.toTower.can_append_can le_rfl] at ec
  rw [ec]
  exact ((hX.infix (List.infix_append_left.trans List.infix_append_left)).append hh).append
    (hY.infix List.infix_append_right)

structure Lists : Prop where
  three : ∀ j, 1 ≤ j → j ≤ k+1 → T.toTower.IH3At j
  overlap : ∀ j r, 1 ≤ j → j ≤ r → r ≤ k+1 →
    ∀ x ∈ Rt T.toTower j, ∀ y ∈ Rt T.toTower r, ∀ c,
    c <+: (List.replicate n x).flatten → c <+: (List.replicate n y).flatten →
    (j < r → c.length < 2*y.length) ∧
      (j = r → x ≠ y → x.length ≤ y.length → c.length < min (11*x.length) (2*y.length))
  occurs : ∀ i, i < k → ∀ a ∈ Rt T.toTower (i+1),
    ∃ W ∈ T.Can i, (List.replicate n a).flatten <:+: W

variable (hn : 188 ≤ n) (L : Lists T)

/-- The first prefix correction cannot swallow a segment of ten periods
of the old root.  The suffix correction either consumes the whole remaining
segment or leaves a literal infix.  Both output sides are controlled for
each later list by disjointness of relator ranks. -/
theorem gap_long_fit (hi : i < k) (h3i : T.toTower.IH3At (i+1))
    (h3 : T.toTower.IH3At (k+1)) (ha : a ∈ Rt T.toTower (i+1))
    (hA : A ∈ T.Can i) (hin : X <:+: A) (fx : FracPower a X)
    (long : 10*a.length ≤ X.length) (hf : Fits (Rt T.toTower (k+1)) q X) :
    Fits (Rt T.toTower (k+1)) (q+40) (T.can i X) := by
  have le := rk_mono hi.le (le_refl (k : ℕ∞))
  have hside {Y : Wd m} (hY : FreeMod n T.Rel 10 i Y) :
      Fits (Rt T.toTower (k+1)) 20 Y := by
    intro b hb v hv fv
    have fr : T.toTower.Free k Y := fun _ hb' =>
      T.toTower.freeMod_no_root_pow (T.toTower.root_facts h3 hb).2.1 h3
        (by omega) hY hb'
    have := Tower.Free.short T.toTower h3 fr hb fv hv
    omega
  obtain ⟨L,R,eA⟩ := hin
  obtain ⟨P,D,F,t,e₁,e₂⟩ := T.ih12 i le A (L++X) hA ⟨R,eA⟩
  rcases List.append_eq_append_iff.mp e₁ with ⟨M,ep,eu⟩|⟨Z,_,ed⟩
  · have cand : L ++ (M++F) ∈ T.Can i := by
      have h := T.toTower.can_mem i le (L++X)
      rw [e₂,ep,List.append_assoc] at h
      exact h
    obtain ⟨B,G,W,s,e₃,e₄⟩ := T.toTower.ih12_suffix T.ih7 T.ih12 (i := i)
      le cand (List.suffix_append _ _)
    have df := T.toTower.triAt_cls t
    rw [T.toTower.cls_nil,mul_one] at df
    have eq : T.can i X = T.can i (M++F) := by
      apply (T.toTower.cls_eq_iff le).mp
      rw [eu,T.toTower.cls_append,T.toTower.cls_append,df]
    rw [eq,e₄]
    have hg := hside s.2.2.1
    have hh := hside t.2.2.1
    rcases List.append_eq_append_iff.mp e₃ with ⟨Z,_,ew⟩|⟨V,em,ew⟩
    · have sub : W <:+: F := ⟨Z,[],by rw [ew,List.append_nil]⟩
      exact (hg.append (hh.infix sub)).mono (by omega)
    · have sub : V <:+: X := ⟨B,D,by rw [eu,em]⟩
      rw [ew]
      exact (hg.append ((hf.infix sub).append hh)).mono (by omega)
  · have sub : X <:+: D := ⟨Z,[],by rw [List.append_nil,ed]⟩
    have fd := (T.toTower.sideFree_zero i h3i _ _ _ t).1
    exact False.elim (Nat.not_lt.mpr long (Tower.Free.short T.toTower h3i fd ha fx sub))

include hn L in
theorem raw_piece_sharp (hi : i < k) (ha : a ∈ Rt T.toTower (i+1))
    (hin : X <:+: (List.replicate n a).flatten)
    (small : i+1 = r → 2*X.length + 144*a.length ≤ n*a.length)
    (hri : i < r) (hr : r ≤ k+1) :
    Fits (Rt T.toTower r) (if i+1 = r then n-144 else 4) X := by
  intro b hb u hu fu
  have pa := (rt_prim _ (L.three (i+1) (by omega) (by omega)) a ha).length_pos
  have hr3 := L.three r (by omega) hr
  have pb := (T.toTower.root_primitive hr3 (by omega) hb).length_pos
  have hm := Nat.mul_le_mul_right b.length hn
  let w := if i+1 = r then 11 else 2
  by_cases long : w*b.length ≤ u.length
  · obtain ⟨j,hj⟩ := S44.rot_pow_prefix pb fu long
    obtain ⟨l,N,hp⟩ := S44b.frac_prefix_rot pa
      (show FracPower a (List.replicate w (b.rotate j)).flatten from
        ⟨n,hj.isInfix.trans (hu.trans hin)⟩)
    have len := (hj.isInfix.trans (hu.trans hin)).length_le
    have pre : (List.replicate w (b.rotate j)).flatten <+:
        (List.replicate n (a.rotate l)).flatten := by
      apply S44b.prefix_pow_comparable hp (List.prefix_refl _)
      simpa only [length_flatten_replicate,List.length_rotate] using len
    have hx := rt_rot _ (L.three (i+1) (by omega) (by omega)) a ha l
    have hy : b.rotate j ∈ Rt T.toTower r := by
      cases r with
      | zero => omega
      | succ r => exact rt_rot _ hr3 b hb j
    have pre' := S41.pow_prefix_pow (b.rotate j) (show w ≤ n by unfold w; split <;> omega)
    have he := L.overlap (i+1) r (by omega) hri hr _ hx _ hy _ pre pre'
    simp only [length_flatten_replicate,List.length_rotate] at he
    have er : r = i+1 := by
      by_contra h
      rw [show w = 2 by unfold w; split <;> omega] at he
      omega
    rw [show w = 11 by unfold w; split <;> omega] at he long pre pre'
    have bound := small er.symm
    rw [er,ite_eq_left rfl,Nat.sub_mul]
    have left := hu.length_le
    by_cases e : a.rotate l = b.rotate j
    · have eq : a.length = b.length := by simpa using congrArg List.length e
      rw [← eq]; omega
    · by_cases le : a.length ≤ b.length
      · have := he.2 er.symm e le; omega
      · subst r
        have h := L.overlap (i+1) (i+1) (by omega) le_rfl hr _ hy _ hx _ pre' pre
        have hv := h.2 rfl (Ne.symm e) (by simp;omega)
        simp only [length_flatten_replicate,List.length_rotate] at hv
        omega
  · unfold w at long
    split
    · rw [ite_eq_left (by assumption)] at long
      rw [Nat.sub_mul]; omega
    · rw [ite_eq_right (by assumption)] at long
      omega

include hn L in
theorem raw_piece (hi : i < k) (ha : a ∈ Rt T.toTower (i+1))
    (hin : X <:+: (List.replicate n a).flatten)
    (small : 2*X.length + 144*a.length ≤ n*a.length)
    (hri : i < r) (hr : r ≤ k+1) :
    Fits (Rt T.toTower r) (if i+1 = r then n-144 else 40) X :=
  (raw_piece_sharp T hn L hi ha hin (fun _ => small) hri hr).mono (by split <;> omega)

include hn L in
theorem old_piece_spec (hi : i < k) (ha : a ∈ Rt T.toTower (i+1))
    (hin : X <:+: (List.replicate n a).flatten)
    (small : 2*X.length + 144*a.length ≤ n*a.length ∨
      31*a.length ≤ X.length ∧ X.length ≤ 40*a.length) :
    T.can k X = T.can i X ∧ Fits (Rt T.toTower (k+1)) 80 (T.can k X) := by
  obtain ⟨W,hw,sub⟩ := L.occurs i hi _ ha
  have later (r : ℕ) (hr : i+1 < r) (hu : r ≤ k+1) :
      Fits (Rt T.toTower r) 80 (T.can i X) := by
    apply gap_fit T (q:=40) hi.le (by omega) (L.three r (by omega) hu) hw (hin.trans sub) le_rfl
    exact (raw_piece_sharp T hn L hi ha hin (by omega) (by omega : i < r) hu).mono
      (by split <;> omega)
  have same : Fits (Rt T.toTower (i+1)) (n-104) (T.can i X) := by
    rcases small with small|⟨long,upper⟩
    · have raw := raw_piece T hn L hi ha hin small (r:=i+1) (by omega) (by omega)
      rw [ite_eq_left rfl] at raw
      exact (gap_fit T hi.le (by omega : i < i+1) (L.three (i+1) (by omega) (by omega)) hw
        (hin.trans sub) (by omega) raw).mono (by omega)
    have h3 := L.three (i+1) (by omega) (by omega)
    have h5 : RootOverlap T.toTower i := by
      intro x y c hx hy px py ne le
      have h := L.overlap (i+1) (i+1) (by omega) le_rfl (by omega) x hx y hy c px py
      exact lt_of_lt_of_le (h.2 rfl ne le) (min_le_left _ _)
    have le := rk_mono hi.le (le_refl (k : ℕ∞))
    have sc := line_bound_frac T.toTower (by omega) T.ih7 T.ih12 le h3
      (T.ih9 i le) h5 ha (show FracPower a X from ⟨n,hin⟩) long upper hw (hin.trans sub)
    intro b hb u hu fu
    have z := Packing.block_lt hb (rt_prim _ h3 _ hb).length_pos fu
    have cap := (Packing.mono _ hu).trans sc
    have t := Nat.mul_le_mul_right b.length (show
        Packing.score (Rt T.toTower (i+1)) u + 21 ≤ 41 by omega)
    have q := Nat.mul_le_mul_right b.length (show 82 ≤ n-104 by omega)
    omega
  have stable : ∀ j, i ≤ j → j ≤ k → T.can j X = T.can i X := by
    intro j
    induction j with
    | zero =>
      intro lo _
      rw [show i = 0 by omega]
    | succ j ih =>
      intro lo up
      by_cases eq : i = j+1
      · rw [eq]
      have hj := rk_mono up (le_refl (k : ℕ∞))
      have e := ih (by omega) (by omega)
      rw [T.can_succ j hj,e]
      apply T.ih6 _ hj
      apply T.ih4 j hj
      · rw [← e]; exact T.toTower.can_mem _ (rk_pred hj) _
      intro b u hb fu hu
      have all : Fits (Rt T.toTower (j+1)) (n-104) (T.can i X) := by
        by_cases h : i = j
        · rwa [← h]
        exact (later (j+1) (by omega) (by omega)).mono (by omega)
      have h := all b hb u hu fu
      rw [Nat.sub_mul] at h
      have := Nat.mul_le_mul_right b.length hn
      omega
  refine ⟨stable k hi.le le_rfl,?_⟩
  rw [stable k hi.le le_rfl]
  exact later (k+1) (by omega) le_rfl

include hn L in
theorem old_piece (hi : i < k) (ha : a ∈ Rt T.toTower (i+1))
    (hin : X <:+: (List.replicate n a).flatten)
    (small : 2*X.length + 144*a.length ≤ n*a.length) :
    Fits (Rt T.toTower (k+1)) 80 (T.can k X) :=
  (old_piece_spec T hn L hi ha hin (.inl small)).2

include hn L in
/-- A sufficiently long stable piece costs 2+10+10 periods of a later
root. The input list and output list can have nonconsecutive ranks. -/
theorem old_long_piece (hi : i < k) (ha : a ∈ Rt T.toTower (i+1))
    (hin : X <:+: (List.replicate n a).flatten)
    (long : 10*a.length ≤ X.length)
    (small : 2*X.length + 144*a.length ≤ n*a.length ∨
      31*a.length ≤ X.length ∧ X.length ≤ 40*a.length) :
    Fits (Rt T.toTower (k+1)) 44 (T.can k X) := by
  obtain ⟨W,hw,sub⟩ := L.occurs i hi _ ha
  rw [(old_piece_spec T hn L hi ha hin small).1]
  have h := raw_piece_sharp T hn L hi ha hin (by omega) (r := k+1) (by omega) le_rfl
  rw [ite_eq_right (show i+1 ≠ k+1 by omega)] at h
  exact gap_long_fit T hi (L.three _ (by omega) (by omega)) (L.three _ (by omega) le_rfl)
    ha hw (hin.trans sub) ⟨n,hin⟩ long h

include L in
/-- In particular, at 233 and 235 three pieces give at most 86 periods.
This uses the old IH4 cutoff n/2−52, without replacing it by n/2−22. -/
theorem old_half_bound_three (hn' : 220 ≤ n) (hi : i < k) (ha : a ∈ Rt T.toTower (i+1))
    (hin : X <:+: (List.replicate n a).flatten)
    (short : 2*X.length ≤ (n+1)*a.length) :
    Fits (Rt T.toTower (k+1)) 172 (T.can k X) := by
  have hn : 188 ≤ n := by omega
  have p := (rt_prim _ (L.three (i+1) (by omega) (by omega)) a ha).length_pos
  have mul := Nat.mul_le_mul_right a.length hn'
  rw [Nat.add_mul,one_mul] at short
  by_cases long : 30*a.length ≤ X.length
  · let l := X.length/3
    let B := X.take l
    let Y := (X.drop l).take l
    let Z := (X.drop l).drop l
    have e : X = B++Y++Z := by
      unfold B Y Z; rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
    have inc : B++Y++Z <:+: (List.replicate n a).flatten := by rwa [← e]
    have lb : B.length = X.length/3 := by simp [B,l,Nat.div_le_self]
    have ly : Y.length = X.length/3 := by simp only [Y,l,List.length_take,List.length_drop]; omega
    have lz : Z.length = X.length - 2*(X.length/3) := by simp only [Z,l,List.length_drop]; omega
    have h3 := L.three (k+1) (by omega) le_rfl
    rw [e]
    refine fit_mul T (q := 108) (s := 44) h3 (fit_mul T (q := 44) (s := 44) h3 ?_ ?_) ?_
    · exact old_long_piece T hn L hi ha
        (List.infix_append_left.trans (List.infix_append_left.trans inc)) (by omega) (.inl (by omega))
    · exact old_long_piece T hn L hi ha
        (List.infix_append_right.trans (List.infix_append_left.trans inc)) (by omega) (.inl (by omega))
    · exact old_long_piece T hn L hi ha (List.infix_append_right.trans inc) (by omega) (.inl (by omega))
  · exact (old_piece T hn L hi ha hin (by omega)).mono (by decide)

/-- Three segments, each either short enough for the coarse estimate
or long enough for the exact periodic-line estimate. -/
private theorem three_lengths (p u : ℕ) (lo : 30*p ≤ u) (hi : u ≤ 120*p) :
    let good := fun x : ℕ => (10*p ≤ x ∧ x ≤ 22*p) ∨ (31*p ≤ x ∧ x ≤ 40*p)
    ∃ l r t, l+r+t=u ∧ good l ∧ good r ∧ good t := by
  intro good
  have box (a b c d e f : ℕ) (x : a ≤ b) (y : c ≤ d) (z : e ≤ f)
      (left : a+c+e ≤ u) (right : u ≤ b+d+f) :
      ∃ l r t, l+r+t=u ∧ (a ≤ l ∧ l ≤ b) ∧ (c ≤ r ∧ r ≤ d) ∧ (e ≤ t ∧ t ≤ f) := by
    let l := min b (u-c-e)
    let r := min d (u-l-e)
    exact ⟨l,r,u-l-r,by unfold r l;omega⟩
  by_cases h : u ≤ 66*p
  · obtain ⟨l,r,t,sum,L,R,J⟩ := box (10*p) (22*p) (10*p) (22*p) (10*p) (22*p)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨l,r,t,sum,Or.inl L,Or.inl R,Or.inl J⟩
  by_cases k : u ≤ 84*p
  · obtain ⟨l,r,t,sum,L,R,J⟩ := box (31*p) (40*p) (10*p) (22*p) (10*p) (22*p)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨l,r,t,sum,Or.inr L,Or.inl R,Or.inl J⟩
  by_cases j : u ≤ 102*p
  · obtain ⟨l,r,t,sum,L,R,J⟩ := box (31*p) (40*p) (31*p) (40*p) (10*p) (22*p)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨l,r,t,sum,Or.inr L,Or.inr R,Or.inl J⟩
  obtain ⟨l,r,t,sum,L,R,J⟩ := box (31*p) (40*p) (31*p) (40*p) (31*p) (40*p)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨l,r,t,sum,Or.inr L,Or.inr R,Or.inr J⟩

include hn L in
/-- For every n ≥ 188 the half-relator contributes at most 86 periods
of a later root, including the two joins. -/
theorem old_half_bound (hi : i < k) (ha : a ∈ Rt T.toTower (i+1))
    (hin : X <:+: (List.replicate n a).flatten)
    (short : 2*X.length ≤ (n+1)*a.length) :
    Fits (Rt T.toTower (k+1)) 172 (T.can k X) := by
  by_cases big : 220 ≤ n
  · exact old_half_bound_three T L big hi ha hin short
  have mul := Nat.mul_le_mul_right a.length hn
  rw [Nat.add_mul,one_mul] at short
  have h3 := L.three (k+1) (by omega) le_rfl
  by_cases tiny : X.length < 20*a.length
  · exact (old_piece T hn L hi ha hin (by omega)).mono (by decide)
  by_cases small : X.length < 30*a.length
  · let B := X.take (10*a.length)
    let Y := X.drop (10*a.length)
    have e : X = B++Y := (List.take_append_drop _ _).symm
    have inc : B++Y <:+: (List.replicate n a).flatten := by rwa [← e]
    have lb : B.length = 10*a.length := by unfold B; rw [List.length_take]; omega
    have ly : Y.length = X.length-10*a.length := List.length_drop
    rw [e]
    exact (fit_mul T (q:=44) (s:=44) h3
      (old_long_piece T hn L hi ha (List.infix_append_left.trans inc) (by omega) (.inl (by omega)))
      (old_long_piece T hn L hi ha (List.infix_append_right.trans inc) (by omega) (.inl (by omega)))).mono
        (by decide)
  have upper := Nat.mul_le_mul_right a.length (show n ≤ 219 by omega)
  obtain ⟨l,r,t,sum,g₁,g₂,g₃⟩ := three_lengths a.length X.length (by omega) (by omega)
  let B := X.take l
  let Y := (X.drop l).take r
  let Z := (X.drop l).drop r
  have e : X = B++Y++Z := by
    unfold B Y Z; rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have inc : B++Y++Z <:+: (List.replicate n a).flatten := by rwa [← e]
  have lb : B.length = l := by unfold B;rw [List.length_take];omega
  have ly : Y.length = r := by unfold Y;rw [List.length_take,List.length_drop];omega
  have lz : Z.length = t := by unfold Z;rw [List.length_drop,List.length_drop];omega
  rw [e]
  refine fit_mul T (q := 108) (s := 44) h3 (fit_mul T (q := 44) (s := 44) h3 ?_ ?_) ?_
  · exact old_long_piece T hn L hi ha
      (List.infix_append_left.trans (List.infix_append_left.trans inc)) (by omega) (by omega)
  · exact old_long_piece T hn L hi ha
      (List.infix_append_right.trans (List.infix_append_left.trans inc)) (by omega) (by omega)
  · exact old_long_piece T hn L hi ha (List.infix_append_right.trans inc) (by omega) (by omega)

variable (D : RankData m) (sel : D.Rel = Selection.nextRel T k)
    (hs : Selection.UpTo T k) {Q : Type} {C : Chart m Q}

include hn sel hs in
theorem full_lists : Lists (setData T D) := by
  have new := (setData_rel_succ T D).trans sel
  constructor
  · intro j hj h
    by_cases e : j = k+1
    · subst j;exact selected_ih3 T D (by omega) sel
    · exact (setData T D).toTower.ih3At hj (rk_mono (show j ≤ k by omega) le_rfl)
  · intro j r hj le hr x hx y hy c hcx hcy
    by_cases e : r = k+1
    · subst r
      exact Selection.next_ih5 _ (by omega) le_rfl hs
        (fun _ h => setData_rel_of_le T D h) new j x y c hj le hx hy hcx hcy
    · exact (setData T D).ih5 j r (rk_mono (show r ≤ k by omega) le_rfl)
        x y c hj le hx hy hcx hcy
  · intro j hj a ha
    change (List.replicate n a).flatten ∈ (setData T D).Rel (j+1) at ha
    rw [setData_rel_of_le T D hj] at ha
    rw [setData_Can_of_le T D hj.le]
    cases j with
    | zero =>
      obtain ⟨b,_,hc,he⟩ := T.ih3_pow 1 (rk_mono hj le_rfl) le_rfl _ ha
      have eq := TowerGlue.flatten_replicate_inj (by omega : 1 ≤ n) he
      subst b
      exact ⟨_,T.toTower.mem_can_zero_of_isReduced (S41.cycRed_pow_isReduced hc n),List.infix_rfl⟩
    | succ j =>
      rw [hs.later _ (by omega) hj,Selection.root_iff (by omega)] at ha
      obtain ⟨W,hw,sub⟩ := ha.long
      exact ⟨W,hw,(S41.pow_prefix_pow a (show n ≤ 10*n by omega)).isInfix.trans sub⟩

include hn sel hs in
theorem prior_read (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (hi : i < k) (ha : (List.replicate n a).flatten ∈ T.Rel (i+1))
    (hin : X <:+: (List.replicate n a).flatten)
    (short : 2*X.length ≤ (n+1)*a.length) : Readable C.ok X := by
  intro V hv
  have ar : a ∈ Rt (setData T D).toTower (i+1) := by
    change (List.replicate n a).flatten ∈ (setData T D).Rel (i+1)
    rwa [setData_rel_of_le T D hi]
  have bd := old_half_bound (setData T D) hn (full_lists T hn D sel hs) hi ar
    (hv.isInfix.trans hin) (by have := hv.length_le;omega)
  rw [setData_can_of_le T D le_rfl, rt_eq T D] at bd
  exact ok V ⟨T.toTower.can_mem _ le_rfl _,bd.mono (by omega)⟩

include hn sel hs in
theorem all_checks (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (old : ∀ Z, C.F Z = C.F (T.can k Z)) (turn : Anchored T D C) :
    C.Checks (setData T D).toTower (k+1) := by
  intro j hj W hw
  rcases Nat.eq_or_lt_of_le hj with e|lt
  · subst j
    rw [setData_rel_succ,sel] at hw
    obtain ⟨a,ha,rfl⟩ := hw
    exact selected_split T D (by omega) sel ok old turn ha
  rw [setData_rel_of_le T D (show j ≤ k by omega)] at hw
  cases j with
  | zero =>
    rw [T.ih3_zero] at hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    have emp : Readable C.ok [] := by
      intro V hv
      obtain rfl := List.eq_nil_of_prefix_nil hv
      obtain ⟨Z,_,r,_⟩ := C.cover (C.F [])
      exact r _ List.nil_prefix
    exact ⟨[],[],rfl,emp,emp,rfl⟩
  | succ i =>
    have hi : i < k := by omega
    obtain ⟨a,pa,_,e⟩ := T.ih3_pow (i+1) (rk_mono hi le_rfl) (by omega) W hw
    subst W
    let W := (List.replicate n a).flatten
    let P := W.take (W.length/2)
    let S := W.drop (W.length/2)
    have e : (List.replicate n a).flatten = P++S := (List.take_append_drop _ _).symm
    have leng : 2*P.length ≤ (n+1)*a.length ∧
        2*(FreeGroup.invRev S).length ≤ (n+1)*(FreeGroup.invRev a).length := by
      have := pa.length_pos
      simp only [P,S,W,List.length_take,List.length_drop,FreeGroup.invRev_length,
        length_flatten_replicate,Nat.add_mul,one_mul]
      omega
    have hInv := T.ih3_inv _ (rk_mono hi le_rfl) _ hw
    rw [S41.invRev_pow] at hInv
    have his : FreeGroup.invRev S <:+: (List.replicate n (FreeGroup.invRev a)).flatten := by
      rw [← S41.invRev_pow,e,FreeGroup.invRev_append]
      exact List.infix_append_left
    refine ⟨P,S,e,prior_read T hn D sel hs ok hi hw ⟨[],S,e.symm⟩ leng.1,
      prior_read T hn D sel hs ok hi hInv his leng.2,?_⟩
    have hcls : T.toTower.cls k (List.replicate n a).flatten = 1 := by
      apply (T.toTower.cls_eq_one_iff _ _).mpr
      exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨i+1,hi,hw⟩)
    rw [e,T.toTower.cls_append] at hcls
    rw [old P,old (FreeGroup.invRev S)]
    apply congrArg C.F
    apply (T.toTower.cls_eq_iff le_rfl).mp
    rw [T.toTower.cls_invRev]
    exact eq_inv_of_mul_eq_one_left hcls

end Burnside253.Action
end
