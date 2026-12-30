module
public import CyclicBase
public import Stage04

@[expose] public section

-- Burnside253/InsideStep
section
-- SPDX-License-Identifier: GPL-3.0-only
-- Adapted from M. Matveeva's BurnsideOdd/Section72c.lean, 'shape_of_conj'.
-- December 2026. Left and right ends may be unrelated.



/-! # Integrating the interior cut into rank induction

First deduce IH 13 on the reduced domain. Then use the stabilization
lemma at the new rank to recover the old interface at every parameter.
This direction uses no IH 13 at the new rank before it is proved. -/
namespace Burnside253.Inside
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
variable {m n i k d : ℕ} {R : ℕ∞}

/-- A stabilized literal period persists after multiplication on either
side by an arbitrary fixed word, with a possibly later starting index. -/
theorem context_shape (T : Tower m n 10 0 R) (h7 : T.H7) (h11 : T.H11)
    (h12 : T.H12 0) (hi : (i : ℕ∞) ≤ R)
    {a Y Lw Rw : Wd m} {γ : ℕ}
    (hc : ∀ M, γ ≤ M → T.can i (List.replicate M a).flatten =
      Lw ++ (List.replicate (M-γ) Y).flatten ++ Rw)
    (hne : FreeGroup.mk Y ^ n ∉ relN T.Rel i) (L U : Wd m) :
    ∃ (s : ℕ) (P Q : Wd m), ∀ M, s ≤ M →
      T.can i (L ++ (List.replicate M a).flatten ++ U) =
        P ++ (List.replicate (M-s) Y).flatten ++ Q := by
  obtain ⟨ρ, l, hρ, hl, e⟩ :=
    S41.exists_primitive_root _ Y le_rfl (ne_nil_of_pow_not_mem hne)
  have eq : ∀ N, (List.replicate N Y).flatten = (List.replicate (N*l) ρ).flatten :=
    fun N => by rw [e,S41.pow_mul]
  have rel : ∀ j, j ≤ i → (List.replicate n ρ).flatten ∉ T.Rel j := by
    intro j hj h
    apply hne
    rw [e]
    exact pow_mem_of_root hj h
  have ten := Nat.le_mul_of_pos_right 10 hl
  have can : Lw ++ (List.replicate 10 ρ).flatten ++
      ((List.replicate (10*l-10) ρ).flatten ++ Rw) ∈ T.Can i := by
    have h := T.can_mem i hi (List.replicate (γ+10) a).flatten
    rw [hc _ (by omega),show γ+10-γ=10 by omega,eq,
      show 10*l=10+(10*l-10) by omega,flatten_replicate_add] at h
    simpa only [List.append_assoc] using h
  have red : FreeGroup.IsReduced (ρ ++ ρ) := by
    rw [← S41.pow_two]
    exact (T.mem_can_isReduced hi can).infix
      ((S41.pow_prefix_pow ρ (by decide : 2 ≤ 10)).isInfix.trans (List.infix_append _ _ _))
  have lift (M : ℕ) (hM : γ ≤ M) :
      T.can i (L ++ (List.replicate M a).flatten ++ U) =
      T.can i ((L++Lw) ++ (List.replicate ((M-γ)*l) ρ).flatten ++ (Rw++U)) := by
    apply (T.cls_eq_iff hi).mp
    have z : (L++Lw) ++ (List.replicate ((M-γ)*l) ρ).flatten ++ (Rw++U) =
        L ++ T.can i (List.replicate M a).flatten ++ U := by
      rw [hc M hM,eq]
      simp only [List.append_assoc]
    rw [z]
    simp only [T.cls_append,T.cls_can hi]
  obtain ⟨j,W,Z,stable⟩ := stab T h7 h11 h12 hi hρ red rel can (L++Lw) (Rw++U)
  refine ⟨γ+j,W,(List.replicate (j*l-j) ρ).flatten ++ Z,?_⟩
  intro M hM
  have prod : (M-γ)*l = (M-(γ+j))*l+j*l := by
    rw [← Nat.add_mul];congr 1;omega
  have := Nat.le_mul_of_pos_right j hl
  rw [lift M (by omega), show (M-γ)*l = j+((M-(γ+j))*l+(j*l-j)) by omega,
    stable,flatten_replicate_add,eq]
  simp only [List.append_assoc]

/-- One consequence of IH 13 is the two-row statement with no size ceiling. -/
theorem any_rows (T : Tower m n 10 0 R) (h7 : T.H7) (h11 : T.H11)
    (h12 : T.H12 0) (hi : ((i+1 : ℕ) : ℕ∞) ≤ R)
    (h13 : IH13At T (i+1)) (w : ℕ) : TwoRows T i w := by
  intro a L U _ hne _
  obtain ⟨K,M₀,A,B,Y,hK,h,hc⟩ := h13 a hne
  have hY : FreeGroup.mk Y ^ n ∉ relN T.Rel (i+1) := fun z =>
    hne (conj_pow_mem (show Conj (relN T.Rel (i+1)) a Y from hc) z)
  have shape (M : ℕ) (hM : M₀ ≤ M) :
      T.can (i+1) (List.replicate M a).flatten =
        (A ++ (List.replicate (M₀-K) Y).flatten) ++
          (List.replicate (M-M₀) Y).flatten ++ B := by
    rw [h M hM,show M-K=M₀-K+(M-M₀) by omega,flatten_replicate_add]
    simp only [List.append_assoc]
  obtain ⟨s,P,Q,sh⟩ := context_shape T h7 h11 h12 hi shape hY L U
  refine ⟨P,P++Y,fun M => (List.replicate (M-s) Y).flatten ++ Q,
    max 10 s, Nat.le_max_left _ _, ?_⟩
  intro M hM
  constructor
  · rw [sh _ (by omega), List.append_assoc]
  · rw [sh _ (by omega), show M+1-s = (M-s)+1 by omega,
      List.replicate_succ,List.flatten_cons]
    simp only [List.append_assoc]


/-- The new rank needs only the genuine normalized powers at bound k. -/
structure Input (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) (k : ℕ) : Prop
    extends Step.Through12 T D where
  rows : Rows (setData T D).toTower i k

theorem new_period (p : Step.Parameters n k d)
    (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) (h : Input T D k) :
    IH13At (setData T D).toTower (i+1) := by
  have hn : 110 ≤ n := le_trans (by decide) p.lower
  let U := Step.partialTower (le_trans (by decide) p.lower) T D h.toThrough12
  have desc := Step.descent_before_choice T D h.selected hn p.sum p.size p.margin
  have h5 : RootOverlap U.toTower i :=
    RootOverlap.ofSelection U.toTower (by omega) (Step.new_rel T D h.toThrough12)
  exact ih13_of_rows U.toTower hn U.h7 U.h11 U.h12 le_rfl h5
    ((setData T D).ih9 i le_rfl) (by have := p.margin; omega) desc h.rows

theorem input_of_rows (p : Step.Parameters n k d)
    (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) (h : Input T D k) :
    Step.Input T D k := by
  let U := Step.partialTower (le_trans (by decide) p.lower) T D h.toThrough12
  exact ⟨h.toThrough12, any_rows U.toTower U.h7 U.h11 U.h12 le_rfl
    (new_period p T D h) (k+10)⟩

/-- With the old rank and the first twelve properties fixed, this identifies
the exact remaining statement for IH 13 at the selected rank. -/
theorem iff_period (p : Step.Parameters n k d)
    (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) (h : Step.Through12 T D) :
    Rows (setData T D).toTower i k ↔ IH13At (setData T D).toTower (i+1) := by
  let U := Step.partialTower (le_trans (by decide) p.lower) T D h
  constructor
  · exact fun r => new_period p T D ⟨h,r⟩
  · intro h13
    exact rows_of_two (setData T D).toTower le_rfl le_rfl
      (any_rows U.toTower U.h7 U.h11 U.h12 le_rfl h13 k)

def Local (n k : ℕ) : Prop :=
  ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)),
    Selection.UpTo T (j+1) → ∃ D, Input T D k

theorem infinite_of_local (p : Step.Parameters n k d)
    (ho : n % 2 = 1) (h : Local n k) : Infinite (Burnside 2 n) := by
  apply Burnside253.infinite_of_local p ho
  intro j T s
  obtain ⟨D,I⟩ := h j T s
  exact ⟨D,input_of_rows p T D I⟩

theorem odd_family (hn : 188 ≤ n) (ho : n % 2 = 1)
    (h : Local n ((n+83)/2)) : Infinite (Burnside 2 n) :=
  infinite_of_local (d := (n-83)/2) (by constructor <;> omega) ho h

theorem at235 (h : Local 235 159) : Infinite (Burnside 2 235) :=
  odd_family (by decide) (by decide) h

theorem at233 (h : Local 233 158) : Infinite (Burnside 2 233) :=
  odd_family (by decide) (by decide) h

theorem at231 (h : Local 231 157) : Infinite (Burnside 2 231) :=
  odd_family (by decide) (by decide) h

end Burnside253.Inside
end

-- Burnside253/InsideFinite
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # Finite witnesses for the two rows
Ten consecutive suffix pairs suffice, in either orientation. -/
namespace Burnside253.Inside
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
variable {m n i k d : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)

def Witness (i : ℕ) (a : Wd m) : Prop :=
  ∃ (Y X : Wd m), Conj (relN T.Rel i) a Y ∧ X ∈ T.Can i ∧
    (List.replicate 10 Y).flatten <:+: X

theorem stabilize (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : (i : ℕ∞) ≤ R) {a : Wd m}
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel i) (hw : Witness T i a) :
    ∃ (Y : Wd m) (s : ℕ) (P Q : Wd m), FreeGroup.mk Y ^ n ∉ relN T.Rel i ∧
      ∀ M, s ≤ M → T.can i (List.replicate M a).flatten =
        P ++ (List.replicate (M-s) Y).flatten ++ Q := by
  obtain ⟨Y,X,hc,hX,L,U,rfl⟩ := hw
  have hY : FreeGroup.mk Y ^ n ∉ relN T.Rel i :=
    fun h => hne (conj_pow_mem hc h)
  obtain ⟨ρ,l,hρ,hl,e⟩ := S41.exists_primitive_root _ Y le_rfl (ne_nil_of_pow_not_mem hY)
  have rel : ∀ j, j ≤ i → (List.replicate n ρ).flatten ∉ T.Rel j := by
    intro j hj h
    apply hY
    rw [e]
    exact pow_mem_of_root hj h
  have ten := Nat.le_mul_of_pos_right 10 hl
  rw [e,S41.pow_mul,show 10*l=10+(10*l-10) by omega,flatten_replicate_add] at hX
  have can : L ++ (List.replicate 10 ρ).flatten ++
      ((List.replicate (10*l-10) ρ).flatten ++ U) ∈ T.Can i := by
    simpa only [List.append_assoc] using hX
  have red : FreeGroup.IsReduced (ρ ++ ρ) := by
    rw [← S41.pow_two]
    exact (T.mem_can_isReduced hi can).infix
      ((S41.pow_prefix_pow ρ (by decide : 2 ≤ 10)).isInfix.trans (List.infix_append _ _ _))
  obtain ⟨j,W,Z,st⟩ := stab T h7 h11 h12 hi hρ red rel can [] []
  have sh : ∀ M, j ≤ M → T.can i (List.replicate M ρ).flatten =
      W ++ (List.replicate (M-j) ρ).flatten ++ Z := by
    intro M hM
    simpa only [Nat.add_sub_of_le hM,List.nil_append,List.append_nil] using st (M-j)
  obtain ⟨W',he⟩ := shape_along_multiples (T.can i) le_rfl sh hl
  rw [← e] at he
  obtain ⟨s,P,Q,out⟩ := shape_of_conj T h7 h11 h12 hi he hY hc
  exact ⟨Y,s,P,Q,hY,out⟩


private theorem stretch {C : ℕ → Wd m} {P Y : Wd m} {Q : ℕ → Wd m}
    (pairs : ∀ j, j < 10 → C j = P ++ Q j ∧ C (j+1) = (P++Y) ++ Q j) :
    (List.replicate 10 Y).flatten <:+: C 10 := by
  have eq : ∀ j, j < 10 → Q j = (List.replicate j Y).flatten ++ Q 0 := by
    intro j h
    induction j with
    | zero => simp
    | succ j ih =>
      have e := (pairs (j+1) h).1.symm.trans (pairs j (by omega)).2
      rw [List.append_assoc] at e
      rw [List.append_cancel_left e, ih (by omega), List.replicate_succ, List.flatten_cons,
        List.append_assoc]
  refine ⟨P,Q 0,?_⟩
  have e := (pairs 9 (by decide)).2
  rw [eq 9 (by decide)] at e
  rw [show 10=9+1 from rfl, e, List.replicate_succ,List.flatten_cons]
  simp only [List.append_assoc]

theorem witness_of_pairs (h7 : T.H7) (hi : (i : ℕ∞) ≤ R) {a P P' : Wd m}
    {Q C : ℕ → Wd m} (can : ∀ j, j ≤ 10 → C j ∈ T.Can i)
    (val : T.cls i (C 1) = T.cls i a * T.cls i (C 0))
    (pairs : ∀ j, j < 10 → C j = P ++ Q j ∧ C (j+1) = P' ++ Q j) :
    Witness T i a := by
  have p := pairs 0 (by decide)
  rw [p.1,p.2,T.cls_append,T.cls_append,← mul_assoc] at val
  have e := mul_right_cancel val
  rcases List.append_eq_append_iff.mp ((pairs 1 (by decide)).1.symm.trans p.2)
    with ⟨Y,u,_⟩|⟨Y,u,_⟩
  · subst P'
    refine ⟨Y,C 10,conj_of_quot (FreeGroup.mk P)⁻¹ ?_,can _ le_rfl,stretch pairs⟩
    rw [map_inv]
    change T.cls i Y = (T.cls i P)⁻¹ * T.cls i a * (T.cls i P)⁻¹⁻¹
    rw [T.cls_append] at e
    rw [inv_inv,mul_assoc,← e,inv_mul_cancel_left]
  · subst P
    let A := fun j => C (10-j)
    let B := fun j => Q (9-j)
    have rev : ∀ j, j < 10 → A j = P' ++ B j ∧ A (j+1) = (P'++Y) ++ B j := by
      intro j hj
      unfold A B
      rw [show 10-j=9-j+1 by omega,show 10-(j+1)=9-j by omega]
      exact (pairs (9-j) (by omega)).symm
    have occ : (List.replicate 10 Y).flatten <:+: C 0 := stretch rev
    refine ⟨FreeGroup.invRev Y,FreeGroup.invRev (C 0),conj_of_quot (FreeGroup.mk P')⁻¹ ?_,
      T.invRev_mem_can h7 hi (can 0 (by decide)),?_⟩
    · rw [map_inv]
      change T.cls i (FreeGroup.invRev Y) = (T.cls i P')⁻¹ * T.cls i a * (T.cls i P')⁻¹⁻¹
      rw [T.cls_append,← mul_assoc] at e
      rw [T.cls_invRev, inv_inv,mul_assoc,eq_mul_inv_of_mul_eq e.symm]
      group
    · obtain ⟨L,U,he⟩ := occ
      refine ⟨FreeGroup.invRev U,FreeGroup.invRev L,?_⟩
      rw [← he,FreeGroup.invRev_append,FreeGroup.invRev_append,invRev_flatten_replicate,
        List.append_assoc]


/-- Only eleven values of the new canonical map (at some starting
index s) and ten consecutive common-suffix pairs are requested. -/
def TenPairs (i k : ℕ) : Prop :=
  ∀ (a L U : Wd m), Primitive a → FreeGroup.mk a ^ n ∉ relN T.Rel (i+1) →
    (∀ N, 10 ≤ N → T.can i (List.replicate (N+20) a).flatten =
      L ++ (List.replicate N a).flatten ++ U ∧
      Bounded T (i+1) k (L ++ (List.replicate N a).flatten ++ U)) →
    ∃ (P P' : Wd m) (Q : ℕ → Wd m) (s : ℕ), 10 ≤ s ∧ ∀ j, j < 10 →
      T.can (i+1) (L ++ (List.replicate (s+j) a).flatten ++ U) = P ++ Q j ∧
      T.can (i+1) (L ++ (List.replicate (s+(j+1)) a).flatten ++ U) = P' ++ Q j

theorem ten_iff_rows (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) : TenPairs T i k ↔ Rows T i k := by
  constructor
  · intro ten a L U ha hne f
    obtain ⟨P,P',Q,s,hs,pairs⟩ := ten a L U ha hne f
    let C := fun j => T.can (i+1) (L ++ (List.replicate (s+j) a).flatten ++ U)
    have e (j : ℕ) : T.cls (i+1) (C j) = T.cls (i+1) a ^ (s+j+20) := by
      unfold C
      rw [← (f (s+j) (by omega)).1,← T.can_succ i hi,T.cls_can hi,T.cls_pow]
    have v : T.cls (i+1) (C 1) = T.cls (i+1) a * T.cls (i+1) (C 0) := by
      rw [e,e,show s+1+20=s+0+20+1 by omega,pow_succ']
    have w := witness_of_pairs T h7 hi (fun j _ => T.can_mem _ hi _) v pairs
    obtain ⟨Y,r,H,V,hY,h⟩ := stabilize T h7 h11 h12 hi hne w
    obtain ⟨t,A,B,out⟩ := context_shape T h7 h11 h12 hi h hY L U
    refine ⟨A,A++Y,fun M => (List.replicate (M-t) Y).flatten ++ B,
      max 10 t, Nat.le_max_left _ _, ?_⟩
    intro M hM
    constructor
    · rw [out _ (by omega),List.append_assoc]
    · rw [out _ (by omega),show M+1-t=(M-t)+1 by omega,List.replicate_succ,
        List.flatten_cons]
      simp only [List.append_assoc]
  · intro rows a L U ha hne f
    obtain ⟨P,P',Q,s,hs,pairs⟩ := rows a L U ha hne f
    exact ⟨P,P',fun j => Q (s+j),s,hs,fun j _ => pairs (s+j) (by omega)⟩

variable {T} {D : RankData m}

theorem ten_iff_period (p : Step.Parameters n k d)
    (U : TowerFull m n 10 0 (i : ℕ∞)) (h : Step.Through12 U D) :
    TenPairs (setData U D).toTower i k ↔ IH13At (setData U D).toTower (i+1) := by
  let V := Step.partialTower (le_trans (by decide) p.lower) U D h
  exact (ten_iff_rows V.toTower V.h7 V.h11 V.h12 le_rfl).trans (iff_period p U D h)

def LocalTen (n k : ℕ) : Prop :=
  ∀ (j : ℕ) (U : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)),
    Selection.UpTo U (j+1) → ∃ D, Step.Through12 U D ∧
      TenPairs (setData U D).toTower (j+1) k

theorem from_ten (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : LocalTen n ((n+83)/2)) : Infinite (Burnside 2 n) := by
  apply odd_family (by omega) ho
  intro j U sel
  obtain ⟨D,H,r⟩ := h j U sel
  let V := Step.partialTower (by omega) U D H
  exact ⟨D,H,(ten_iff_rows V.toTower V.h7 V.h11 V.h12 le_rfl).mp r⟩

theorem ten235 (h : LocalTen 235 159) : Infinite (Burnside 2 235) :=
  from_ten (by decide) (by decide) h

theorem ten233 (h : LocalTen 233 158) : Infinite (Burnside 2 233) :=
  from_ten (by decide) (by decide) h

theorem ten231 (h : LocalTen 231 157) : Infinite (Burnside 2 231) :=
  from_ten (by decide) (by decide) h


/-- A single occurrence somewhere in the new language is another way
to formulate the remaining goal. The witnessing word need not be a
canonical form of one of the given powers. -/
def Occurs (T : Tower m n 10 0 R) (i k : ℕ) : Prop :=
  ∀ (a L U : Wd m), Primitive a → FreeGroup.mk a ^ n ∉ relN T.Rel (i+1) →
    (∀ N, 10 ≤ N → T.can i (List.replicate (N+20) a).flatten =
      L ++ (List.replicate N a).flatten ++ U ∧
      Bounded T (i+1) k (L ++ (List.replicate N a).flatten ++ U)) →
    Witness T (i+1) a

theorem occurrence_iff_period (p : Step.Parameters n k d)
    (U : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) (H : Step.Through12 U D) :
    Occurs (setData U D).toTower i k ↔ IH13At (setData U D).toTower (i+1) := by
  let V := Step.partialTower (le_trans (by decide) p.lower) U D H
  constructor
  · intro occ
    apply (iff_period p U D H).mp
    intro a L Z ha hne f
    obtain ⟨Y,r,A,B,hY,h⟩ := stabilize V.toTower V.h7 V.h11 V.h12 le_rfl hne
      (occ a L Z ha hne f)
    obtain ⟨t,P,Q,out⟩ := context_shape V.toTower V.h7 V.h11 V.h12 le_rfl h hY L Z
    refine ⟨P,P++Y,fun M => (List.replicate (M-t) Y).flatten ++ Q,
      max 10 t, Nat.le_max_left _ _, ?_⟩
    intro M hM
    constructor
    · exact (out _ (by omega)).trans (List.append_assoc _ _ _)
    · have e := out (M+1) (by omega)
      conv at e => rhs; rw [show M+1-t=(M-t)+1 by omega,List.replicate_succ,List.flatten_cons]
      exact e.trans (by simp only [List.append_assoc])
  · intro h13 a _ _ _ hne _
    obtain ⟨K,M,W,Z,Y,le,shape,hc⟩ := h13 a hne
    refine ⟨Y,_,hc,V.toTower.can_mem (i+1) le_rfl (List.replicate (M+10) a).flatten,
      W ++ (List.replicate (M-K) Y).flatten,Z,?_⟩
    have e := shape (M+10) (by omega)
    conv at e => rhs; rw [show M+10-K=M-K+10 by omega,flatten_replicate_add]
    exact (by simp only [List.append_assoc] at e ⊢; exact e.symm)

end Burnside253.Inside
end

-- Burnside253/SubShape
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A geometric version of Burnside253.subword_bound. Adapted from
M. Matveeva, BurnsideOdd/Section72l.lean, via Burnside253/Subword.lean.
The inequalities for a potential are replaced by literal decompositions.
The interior is either an infix of the original word or the whole
canonical word with a uniform bound independent of the input. -/
namespace Burnside253.LocalGeometry
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72
variable {m n k : ℕ} {R : ℕ∞}

private theorem cancel_common_prefix {X₀ Y₀ W A' G₁ Z G₂ B' : Wd m}
    (hX : X₀ ++ FreeGroup.invRev W = A' ++ G₁ ++ Z)
    (hY : W ++ Y₀ = FreeGroup.invRev Z ++ G₂ ++ B')
    (hred : FreeGroup.reduce ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      (A' ++ G₁) ++ (G₂ ++ B')) :
    A' ++ G₁ <+: X₀ ∧ G₂ ++ B' <:+ Y₀ := by
  have hmk : FreeGroup.mk ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      FreeGroup.mk (X₀ ++ Y₀) := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have hr : FreeGroup.reduce ((X₀ ++ FreeGroup.invRev W) ++ (W ++ Y₀)) =
      FreeGroup.reduce (X₀ ++ Y₀) := by
    rw [← FreeGroup.toWord_mk, hmk, FreeGroup.toWord_mk]
  have hle : (FreeGroup.reduce (X₀ ++ Y₀)).length ≤ (X₀ ++ Y₀).length :=
    (FreeGroup.Red.sublist FreeGroup.reduce.red).length_le
  rw [hr] at hred
  have l1 := congrArg List.length hred
  have l2 := congrArg List.length hX
  have l3 := congrArg List.length hY
  simp only [List.length_append, FreeGroup.invRev_length] at l1 l2 l3 hle
  have hWZ : W.length ≤ Z.length := by omega
  have hs1 : FreeGroup.invRev W <:+ A' ++ G₁ ++ Z := by rw [← hX]; exact List.suffix_append _ _
  have hs2 : Z <:+ A' ++ G₁ ++ Z := List.suffix_append _ _
  have hs : FreeGroup.invRev W <:+ Z :=
    List.suffix_of_suffix_length_le hs1 hs2 (by rw [FreeGroup.invRev_length]; exact hWZ)
  obtain ⟨Z₀, hZ₀⟩ := hs
  constructor
  · refine ⟨Z₀, ?_⟩
    rw [← hZ₀, ← List.append_assoc] at hX
    exact (List.append_cancel_right hX).symm
  · refine ⟨FreeGroup.invRev Z₀, ?_⟩
    rw [← hZ₀, FreeGroup.invRev_append, FreeGroup.invRev_invRev] at hY
    simp only [List.append_assoc] at hY
    have := List.append_cancel_left hY
    exact this.symm

/-- A subword either retains its middle with two short sides, or
normalization consumes the middle and leaves two pairs of short sides. -/
theorem subword_pieces (T : Tower m n 10 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hi : (i : ℕ∞) ≤ R) (h3 : T.IH3At (i + 1))
    {A U : Wd m} (hA : A ∈ T.Can i) (hin : U <:+: A) :
    (∃ L V R : Wd m, T.can i U = L ++ V ++ R ∧
      Sec72.Free (Rt T (i+1)) 10 L ∧ V <:+: U ∧ Sec72.Free (Rt T (i+1)) 10 R) ∨
    (∃ X Y : Wd m, T.can i U = X ++ Y ∧ Sec72.Free (Rt T (i+1)) 20 X ∧
      Sec72.Free (Rt T (i+1)) 20 Y) := by
  obtain ⟨L, Rr, he'⟩ := hin
  have he := he'.symm
  have hS : T.SideFree i := T.sideFree_zero i h3
  have sh : ∀ {D : Wd m}, T.Free i D → Sec72.Free (Rt T (i + 1)) 10 D :=
    fun hD => (tfree_iff T i _).mp hD
  have pairs : ∀ {E F : Wd m}, Sec72.Free (Rt T (i + 1)) 20 E →
      Sec72.Free (Rt T (i + 1)) 20 F →
      ∃ X Y : Wd m, E ++ F = X ++ Y ∧ Sec72.Free (Rt T (i + 1)) 20 X ∧
        Sec72.Free (Rt T (i + 1)) 20 Y :=
    fun {E F} hE hF => ⟨E, F, rfl, hE, hF⟩
  obtain ⟨P₁, D₁, D₃, triD, e1, e2⟩ := h12 i hi A (L ++ U) hA ⟨Rr, he.symm⟩
  obtain ⟨fD₁, -, fD₃⟩ := hS D₁ [] D₃ triD
  rcases List.append_eq_append_iff.mp e1 with ⟨U₁, hP, hU'⟩ | ⟨c', hL, hD⟩
  ·
    have hmem : L ++ (U₁ ++ D₃) ∈ T.Can i := by
      have := T.can_mem i hi (L ++ U)
      rw [e2, hP, List.append_assoc] at this
      exact this
    obtain ⟨E₂, E₃, S'', triE, f1, f2⟩ := T.ih12_suffix h7 h12 (i := i)
      (by rw [Nat.add_zero]; exact hi) hmem (List.suffix_append _ _)
    obtain ⟨-, -, fE₃⟩ := hS [] E₂ E₃ triE
    have hc : T.can i U = T.can i (U₁ ++ D₃) := by
      apply (T.cls_eq_iff hi).mp
      have ht := T.triAt_cls triD
      rw [T.cls_nil, mul_one] at ht
      rw [hU', T.cls_append, T.cls_append, ht]
    rcases List.append_eq_append_iff.mp f1 with ⟨a', -, hD₃⟩ | ⟨c', hU₁, hV⟩
    · have hS' : Sec72.Free (Rt T (i + 1)) 10 S'' :=
        free_infix (sh fD₃) ⟨a', [], by rw [hD₃, List.append_nil]⟩
      exact Or.inl ⟨E₃, [], S'', by rw [hc, f2, List.append_nil],
        sh fE₃, ⟨[], U, by simp⟩, hS'⟩
    · have hc' : c' <:+: U := ⟨E₂, D₁, by rw [hU', hU₁]⟩
      exact Or.inl ⟨E₃, c', D₃, by rw [hc, f2, hV, List.append_assoc],
        sh fE₃, hc', sh fD₃⟩
  · right
    obtain ⟨L₁, F₁, F₃, triF, g1, g2⟩ :=
      h12 i hi A L hA ⟨U ++ Rr, by rw [he, List.append_assoc]⟩
    obtain ⟨fF₁, -, fF₃⟩ := hS F₁ [] F₃ triF
    have hXm : FreeGroup.invRev (T.can i L) ∈ T.Can i :=
      T.invRev_mem_can h7 hi (T.can_mem i hi L)
    have hYm : T.can i (L ++ U) ∈ T.Can i := T.can_mem i hi _
    set d := T.dec i (FreeGroup.invRev (T.can i L)) (T.can i (L ++ U)) with hd
    obtain ⟨triG, hX', hY', hred, hcan⟩ := T.ih10 i hi _ _ hXm hYm
    obtain ⟨-, -, fG₃⟩ := hS _ _ _ triG
    have hc : T.can i U = T.can i (FreeGroup.invRev (T.can i L) ++ T.can i (L ++ U)) := by
      apply (T.cls_eq_iff hi).mp
      rw [T.cls_append, T.cls_invRev, T.cls_can hi, T.cls_can hi, T.cls_append]
      group
    have hL₁ : L₁ <+: L := ⟨F₁, g1.symm⟩
    have hP₁ : P₁ <+: L := ⟨c', hL.symm⟩
    rcases le_total L₁.length P₁.length with hl | hl
    · obtain ⟨Q, hQ⟩ := List.prefix_of_prefix_length_le hL₁ hP₁ hl
      have hF : F₁ = Q ++ c' := by
        have : L₁ ++ F₁ = L₁ ++ (Q ++ c') := by rw [← g1, hL, ← hQ, List.append_assoc]
        exact List.append_cancel_left this
      have sQ : Sec72.Free (Rt T (i + 1)) 10 Q :=
        free_infix (sh fF₁) ⟨[], c', by rw [hF, List.nil_append]⟩
      have hXe : FreeGroup.invRev (T.can i L) = FreeGroup.invRev F₃ ++ FreeGroup.invRev L₁ := by
        rw [g2, FreeGroup.invRev_append]
      have hYe : T.can i (L ++ U) = L₁ ++ (Q ++ D₃) := by rw [e2, ← hQ, List.append_assoc]
      obtain ⟨h1, h2⟩ := cancel_common_prefix (X₀ := FreeGroup.invRev F₃) (W := L₁) (Y₀ := Q ++ D₃)
        (hXe.symm.trans hX') (hYe.symm.trans hY') (by rw [← hXe, ← hYe]; exact hred)
      have sA : Sec72.Free (Rt T (i + 1)) 10 d.A' :=
        free_infix (free_invRev (rt_inv T h3) (sh fF₃)) ((List.prefix_append _ _).trans h1).isInfix
      rw [hc, hcan]
      exact pairs (short_pair T h3 sA (sh fG₃))
        (free_infix (short_pair T h3 sQ (sh fD₃)) ((List.suffix_append _ _).trans h2).isInfix)
    · obtain ⟨Q', hQ'⟩ := List.prefix_of_prefix_length_le hP₁ hL₁ hl
      have hc' : c' = Q' ++ F₁ := by
        have : P₁ ++ c' = P₁ ++ (Q' ++ F₁) := by rw [← hL, g1, ← hQ', List.append_assoc]
        exact List.append_cancel_left this
      have sQ' : Sec72.Free (Rt T (i + 1)) 10 Q' :=
        free_infix (sh fD₁) ⟨[], F₁ ++ U, by rw [hD, hc']; simp⟩
      have hXe : FreeGroup.invRev (T.can i L) =
          (FreeGroup.invRev F₃ ++ FreeGroup.invRev Q') ++ FreeGroup.invRev P₁ := by
        rw [g2, ← hQ', FreeGroup.invRev_append, FreeGroup.invRev_append, List.append_assoc]
      have hYe : T.can i (L ++ U) = P₁ ++ D₃ := e2
      obtain ⟨h1, h2⟩ := cancel_common_prefix (X₀ := FreeGroup.invRev F₃ ++ FreeGroup.invRev Q')
        (W := P₁) (Y₀ := D₃)
        (hXe.symm.trans hX') (hYe.symm.trans hY') (by rw [← hXe, ← hYe]; exact hred)
      have s2 := short_pair T h3 (free_invRev (rt_inv T h3) (sh fF₃))
        (free_invRev (rt_inv T h3) sQ')
      rw [hc, hcan, List.append_assoc]
      exact pairs (free_infix s2 ((List.prefix_append _ _).trans h1).isInfix)
        (short_pair T h3 (sh fG₃) (free_infix (sh fD₃) ((List.suffix_append _ _).trans h2).isInfix))

/-- Canonicalization at the old rank preserves the input cutoff
in the middle and charges at most ten periods at either end. -/
theorem subshape (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k) {A U : Wd m} {cap : ℕ}
    (hA : A ∈ T.Can k) (hin : U <:+: A) (fit : Fits (roots D n) (n+cap) A) :
    ∃ L V R, T.can k U = L ++ V ++ R ∧ Fits (roots D n) 20 L ∧
      Fits (roots D n) (n+cap) V ∧ Fits (roots D n) 20 R := by
  have h3 := selected_ih3 T D (by omega) sel
  rw [← setData_Can_of_le T D le_rfl] at hA
  rw [← setData_can_of_le T D le_rfl]
  have short {t : ℕ} {E : Wd m}
      (h : Sec72.Free (Rt (setData T D).toTower (k+1)) t E) :
      Fits (roots D n) (2*t) E := by
    rw [← rt_eq T D]
    intro a ha u hu hf
    have len := Sec72.Free.bnd (rt_rot _ h3) ha h u hu hf
    rw [Nat.mul_assoc]
    omega
  let S := setData T D
  rcases subword_pieces S.toTower S.ih7 S.ih12 le_rfl h3 hA hin with
    ⟨L,V,R,eq,l,sub,r⟩ | ⟨X,Y,eq,x,y⟩
  · exact ⟨L,V,R,eq,short l,fit.infix (sub.trans hin),short r⟩
  · have empty : Fits (roots D n) 20 [] := by
      intro a ha u hu hf
      have := hu.length_le
      rw [List.length_nil] at this
      omega
    exact ⟨[],X++Y,[],by rw [List.nil_append,List.append_nil,eq],empty,
      ((short x).append (short y)).mono (by omega),empty⟩

end Burnside253.LocalGeometry
end

-- Burnside253/Marks
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! The finite, position-ordered list of *all* marks of an input word.
The line remembers the phase in the ambient word. No decidability of
root selection or prior construction of an orbit is needed. -/
namespace Burnside253.Geometry
open BurnsideOdd

variable {α : Type} {x y : Line α} {S : Family α} {s t u r : ℕ}

def Line.rich45 (x : Line α) (s t : ℕ) : Prop :=
  ∃ a, s ≤ a ∧ a+45*x.p ≤ t ∧ x.clean a

theorem Line.rich45_of_long (x : Line α) (h : s+52*x.p ≤ t) : x.rich45 s t := by
  obtain ⟨a,lo,hi,clean⟩ := x.exists_clean_at s
  exact ⟨a,lo,by omega,clean⟩

theorem Line.rich45_add (x : Line α) (s t : ℕ) :
    x.rich45 (s+x.p) (t+x.p) ↔ x.rich45 s t := by
  constructor
  · rintro ⟨a,lo,hi,clean⟩
    refine ⟨a-x.p,by omega,by omega,(x.clean_add _).mp ?_⟩
    rwa [Nat.sub_add_cancel (by omega : x.p ≤ a)]
  · rintro ⟨a,lo,hi,clean⟩
    exact ⟨a+x.p,by omega,by omega,(x.clean_add _).mpr clean⟩

theorem Line.rich45_transfer {a b : ℕ} (eq : x.p = y.p)
    (align : ∀ i, x.letter (s+i) = y.letter (t+i)) (len : s+b=t+a) :
    x.rich45 s a ↔ y.rich45 t b := by
  have e (i) : x.clean (s+i) ↔ y.clean (t+i) :=
    Line.clean_transfer eq (fun j => by rw [Nat.add_assoc,Nat.add_assoc,align])
  constructor
  · rintro ⟨r,lo,hi,clean⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact ⟨t+i,by omega,by omega,(e i).mp clean⟩
  · rintro ⟨r,lo,hi,clean⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact ⟨s+i,by omega,by omega,(e i).mpr clean⟩

end Burnside253.Geometry

namespace Burnside253.Marks
open BurnsideOdd BurnsideOdd.Ind Geometry Windows Paths LocalGeometry

variable {α : Type} {S : Family α} {w : List α} {m n k : ℕ}

structure Mark (α : Type) where
  line : Line α
  start : ℕ
  stop : ℕ

def Mark.width (u : Mark α) := u.stop - u.start

/-- Absolute half-open interval, with the exact threshold in letters. -/
structure Good (S : Family α) (w : List α) (u : Mark α) : Prop where
  current : S.current u.line
  run : Run w u.line u.start u.stop
  rich45 : u.line.rich45 u.start u.stop

variable {u v z : Mark α}

theorem Good.long (h : Good S w u) : u.start+45*u.line.p ≤ u.stop := by
  obtain ⟨_,l,r,_⟩ := h.rich45
  omega

theorem Good.bounds (h : Good S w u) :
    u.start < u.stop ∧ u.stop ≤ w.length ∧ 45*u.line.p ≤ u.width := by
  have := h.long
  have := u.line.pos
  unfold Mark.width
  exact ⟨by omega,h.run.bound,by omega⟩

/-- A common start or end forces equality, including the phased lines. -/
theorem Good.covered (hu : Good S w u) (hv : Good S w v)
    (left : v.start ≤ u.start) (right : u.stop ≤ v.stop) : u = v := by
  have long := hu.long
  have other := hv.long
  obtain ⟨eq,l,r⟩ := no_cover hu.current hv.current hu.run hv.run.toReads
    (by omega) (by omega) left right (by intro; omega)
  cases u
  cases v
  simp_all

theorem Good.start_inj (hu : Good S w u) (hv : Good S w v)
    (eq : u.start = v.start) : u = v := by
  rcases le_total u.stop v.stop with h|h
  · exact hu.covered hv eq.ge h
  · exact (hv.covered hu eq.le h).symm

theorem Good.stop_inj (hu : Good S w u) (hv : Good S w v)
    (eq : u.stop = v.stop) : u = v := by
  rcases le_total v.start u.start with h|h
  · exact hu.covered hv h eq.le
  · exact (hv.covered hu h eq.ge).symm

theorem Good.order (hu : Good S w u) (hv : Good S w v) :
    u.start < v.start ↔ u.stop < v.stop := by
  constructor
  · intro lt
    by_contra! bad
    have eq := hv.covered hu lt.le bad
    rw [eq] at lt
    omega
  · intro lt
    by_contra! bad
    have eq := hu.covered hv bad lt.le
    rw [eq] at lt
    omega

theorem Good.overlap (hu : Good S w u) (hv : Good S w v) (lt : u.start < v.start) :
    u.stop < v.start+11*u.line.p ∧ u.stop < v.start+11*v.line.p :=
  (hu.run.ordered_overlap hv.run hu.current hv.current lt ((hu.order hv).mp lt)).imp_right
    And.left

/-- A clean cut gives separate bounds at both ends. -/
theorem Good.before {y : Line α} {l r a : ℕ} (hu : Good S w u)
    (hy : S.current y) (ry : Run w y l r) (lt : l < u.start) (stop : r < u.stop)
    (lo : u.start ≤ a) (clean : u.line.clean a) : r < a + 10*u.line.p := by
  by_contra! bad
  have h := hu.run.common ry.toReads (l:=u.start) (r:=r) le_rfl lt.le stop.le le_rfl
  exact h.no_clean_left hu.current hy (ry.distinct hu.run lt stop (by omega)).symm
    lo (by omega) clean

theorem Good.after {y : Line α} {l r a : ℕ} (hu : Good S w u)
    (hy : S.current y) (ry : Run w y l r) (lt : u.start < l) (stop : u.stop < r)
    (hi : a+45*u.line.p ≤ u.stop) (clean : u.line.clean a) : a+35*u.line.p < l := by
  by_contra! bad
  have h := hu.run.common ry.toReads (l:=l) (r:=u.stop) lt.le le_rfl le_rfl stop.le
  have e := (u.line.clean_mul a 45).mpr clean
  exact h.no_clean_right hu.current hy (hu.run.distinct ry lt stop (by omega))
    (by omega) (by omega) e

theorem Good.spacing (hu : Good S w u) (hv : Good S w v) (lt : u.start < v.start) :
    u.start+35*u.line.p < v.start ∧ u.stop+35*v.line.p < v.stop := by
  have ord := (hu.order hv).mp lt
  obtain ⟨a,lo,hi,c⟩ := hu.rich45
  obtain ⟨b,l,r,d⟩ := hv.rich45
  have := hu.after hv.current hv.run lt ord hi c
  have := hv.before hu.current hu.run lt ord l d
  omega

/-- Non-neighbours are separated by at least 31 periods of any
intermediate mark. There is no triple intersection. -/
theorem Good.gap (hu : Good S w u) (hv : Good S w v) (hz : Good S w z)
    (left : u.start < v.start) (right : v.start < z.start) :
    u.stop+25*v.line.p+2 ≤ z.start := by
  have ord := (hu.order hv).mp left
  obtain ⟨a,lo,hi,c⟩ := hv.rich45
  have := hv.before hu.current hu.run left ord lo c
  have := hv.after hz.current hz.run right ((hv.order hz).mp right) hi c
  omega

open Classical in
/-- The test is classical only because set membership for an abstract
root family is a proposition. Uniqueness removes the choice of witness. -/
noncomputable def atStart (S : Family α) (w : List α) (s : ℕ) : Option (Mark α) :=
  if h : ∃ u, Good S w u ∧ u.start = s then some h.choose else none

theorem atStart_eq {s : ℕ} : atStart S w s = some u ↔ Good S w u ∧ u.start = s := by
  classical
  unfold atStart
  split
  · next h =>
    obtain ⟨good,eq⟩ := h.choose_spec
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨good,eq⟩
    · rintro ⟨hu,hs⟩
      exact good.start_inj hu (eq.trans hs.symm)
  · next h =>
    exact iff_of_false (by simp) (fun bad => h ⟨u,bad⟩)

noncomputable def all (S : Family α) (w : List α) : List (Mark α) :=
  (List.range w.length).filterMap (atStart S w)

theorem mem_iff : u ∈ all S w ↔ Good S w u := by
  rw [all,List.mem_filterMap]
  constructor
  · rintro ⟨s,_,hit⟩
    exact (atStart_eq.mp hit).1
  · intro hu
    exact ⟨u.start,List.mem_range.mpr (lt_of_lt_of_le hu.bounds.1 hu.bounds.2.1),
      atStart_eq.mpr ⟨hu,rfl⟩⟩

theorem ordered (S : Family α) (w : List α) :
    (all S w).Pairwise (fun u v => u.start < v.start ∧ u.stop < v.stop) := by
  apply List.pairwise_filterMap.mpr
  apply List.pairwise_lt_range.imp
  intro s t lt u hs v ht
  obtain ⟨gu,eu⟩ := atStart_eq.mp hs
  obtain ⟨gv,ev⟩ := atStart_eq.mp ht
  exact ⟨by omega,(gu.order gv).mp (by omega)⟩

theorem nodup (S : Family α) (w : List α) : (all S w).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply (ordered S w).imp
  intro u v h e
  subst v
  exact (Nat.lt_irrefl _) h.1

theorem indexed {i j : ℕ} (hi : i < (all S w).length) (hj : j < (all S w).length)
    (lt : i < j) :
    (all S w)[i].start < (all S w)[j].start ∧ (all S w)[i].stop < (all S w)[j].stop :=
  (ordered S w).rel_getElem_of_lt hi hj lt

/-- Every mark occupies a fresh block of at least 36 letters. -/
theorem size (S : Family α) (w : List α) : 36*(all S w).length ≤ w.length := by
  have aux : ∀ (xs : List (Mark α)) (a : ℕ), a ≤ w.length →
      (∀ u ∈ xs, Good S w u ∧ a ≤ u.start) →
      xs.Pairwise (fun u v => u.start < v.start ∧ u.stop < v.stop) →
      a+36*xs.length ≤ w.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons u xs ih =>
      intro a ha mem pair
      obtain ⟨gu,au⟩ := mem u (by simp)
      obtain ⟨after,rest⟩ := List.pairwise_cons.mp pair
      have pos := u.line.pos
      have len := gu.long
      have top := gu.run.bound
      have h := ih (u.start+36) (by omega) (by
        intro v hv
        have gv := (mem v (List.mem_cons_of_mem _ hv)).1
        have := (gu.spacing gv (after v hv).1).1
        exact ⟨gv,by omega⟩) rest
      rw [List.length_cons]
      omega
  exact aux _ 0 (Nat.zero_le _) (fun _ h => ⟨mem_iff.mp h,Nat.zero_le _⟩) (ordered S w) |>
    le_trans (by omega)

variable {D : Roots α} {C : RankCtx α} {L M R b : List α}

theorem literal (eqRoots : D.set = C.Root) (hit : u ∈ all D.family w) :
    ∃ L M R b, w = L++M++R ∧ L.length = u.start ∧ L.length+M.length = u.stop ∧
      M.length = u.width ∧ b ∈ C.Root ∧ b.length = u.line.p ∧ FracPower b M ∧
      C.MaxOcc L M R ∧ 45*b.length ≤ M.length := by
  have h := mem_iff.mp hit
  have len := h.bounds.2.2
  have endpt : u.start+u.width = u.stop := Nat.add_sub_of_le h.run.order
  have run : Run w u.line u.start (u.start+u.width) := by rw [endpt];exact h.run
  obtain ⟨L,M,R,b,e,st,size,root,per,frac,maximal⟩ :=
    split_run eqRoots h.current run (by omega)
  exact ⟨_,_,_,_,e,st,by omega,size,root,per,frac,maximal,by omega⟩

theorem of_maxOcc (eqRoots : D.set = C.Root) (eq : w = L++M++R)
    (occ : C.MaxOcc L M R) (hb : b ∈ C.Root) (frac : FracPower b M)
    (long : 52*b.length ≤ M.length) :
    ∃! u, u ∈ all D.family w ∧ u.start = L.length ∧ u.stop = L.length+M.length ∧
      u.line.p = b.length := by
  obtain ⟨x,hx,px,run⟩ := run_of_maxOcc eqRoots occ hb frac
  rw [← eq] at run
  let u := Mark.mk x L.length (L.length+M.length)
  have gu : Good D.family w u := ⟨hx,run,x.rich45_of_long (by simp only [u,px]; omega)⟩
  refine ⟨u,⟨mem_iff.mpr gu,rfl,rfl,px⟩,?_⟩
  rintro v ⟨hv,ev,_⟩
  exact (mem_iff.mp hv).start_inj gu ev

def marked (S : Family α) (w : List α) (s e : ℕ) : Prop :=
  ∃ u ∈ all S w, u.start = s ∧ u.stop = e

theorem marked_imp (eqRoots : D.set = C.Root) (s e : ℕ) :
    marked D.family w s e →
      ∃ L M R b, w = L++M++R ∧ L.length = s ∧ L.length+M.length = e ∧
        C.MaxOcc L M R ∧ b ∈ C.Root ∧ FracPower b M ∧ 45*b.length ≤ M.length := by
  · rintro ⟨u,h,rfl,rfl⟩
    obtain ⟨L,M,R,b,eq,st,sp,_,hb,_,frac,occ,len⟩ := literal eqRoots h
    exact ⟨_,_,_,_,eq,st,sp,occ,hb,frac,len⟩
theorem marked_of (eqRoots : D.set = C.Root) (s e : ℕ) :
    (∃ L M R b, w = L++M++R ∧ L.length = s ∧ L.length+M.length = e ∧
        C.MaxOcc L M R ∧ b ∈ C.Root ∧ FracPower b M ∧ 52*b.length ≤ M.length) →
    marked D.family w s e := by
  · rintro ⟨L,M,R,b,eq,rfl,rfl,occ,hb,frac,len⟩
    obtain ⟨u,⟨hu,st,sp,_⟩,_⟩ := of_maxOcc eqRoots eq occ hb frac len
    exact ⟨u,hu,st,sp⟩

/-- Every reading of 52 or more periods has a unique covering mark
on the same phased line, at its actual position. -/
theorem extend {x : Line α} {s e : ℕ} (hx : S.current x) (rd : Reads w x s e)
    (long : s+52*x.p ≤ e) :
    ∃! u, u ∈ all S w ∧ u.line = x ∧ u.start ≤ s ∧ e ≤ u.stop := by
  obtain ⟨l,r,hl,hr,run⟩ := Windows.maximal rd
  have gu : Good S w ⟨x,l,r⟩ := ⟨hx,run,x.rich45_of_long (by simp only;omega)⟩
  refine ⟨⟨x,l,r⟩,⟨mem_iff.mpr gu,rfl,hl,hr⟩,?_⟩
  rintro v ⟨hv,ev,lv,rv⟩
  have gv := mem_iff.mp hv
  have p := x.pos
  rw [← ev] at run
  have same := gv.run.coincide run (by omega) (by omega)
  exact gv.start_inj gu same.1.symm

theorem cover (hb : b ∈ D.set) (frac : FracPower b M) (eq : w = L++M++R)
    (long : 52*b.length ≤ M.length) :
    ∃ u ∈ all D.family w, u.line.p = b.length ∧ u.start ≤ L.length ∧
      L.length+M.length ≤ u.stop ∧ M.length ≤ u.width := by
  obtain ⟨r,h⟩ := (frac_iff (D.primitive _ hb) L M R).mp frac
  have cur : D.family.current (lineOf b (D.primitive _ hb) r) := ⟨b,hb,r,rfl⟩
  rw [← eq] at h
  obtain ⟨u,⟨hit,per,left,right⟩,_⟩ := extend cur h (Nat.add_le_add_left long _)
  exact ⟨u,hit,by rw [per];rfl,left,right,by unfold Mark.width;omega⟩

theorem empty_imp :
    all D.family w = [] → ∀ b ∈ D.set, ∀ M, M <:+: w → FracPower b M → M.length < 52*b.length := by
  · rintro nil b hb M ⟨L,R,eq⟩ frac
    by_contra! long
    obtain ⟨_,hu,_⟩ := cover hb frac eq.symm long
    simp [nil] at hu
theorem empty_of :
    (∀ b ∈ D.set, ∀ M, M <:+: w → FracPower b M → M.length < 45*b.length) →
      all D.family w = [] := by
  · intro small
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hu
    have h := mem_iff.mp hu
    obtain ⟨b,hb,r,ph⟩ := h.current
    let L := w.take u.start
    let M := (w.drop u.start).take u.width
    let R := (w.drop u.start).drop u.width
    have e : L++M++R = w := by
      unfold L M R
      rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
    have len := h.bounds
    have st : L.length = u.start := by unfold L;rw [List.length_take];omega
    have mid : M.length = u.width := by
      unfold M Mark.width
      rw [List.length_take,List.length_drop]
      omega
    have frac : FracPower b M := by
      apply (frac_iff (D.primitive _ hb) L M R).mpr
      refine ⟨r,?_⟩
      rw [e,← ph,st,mid,show u.start+u.width=u.stop from Nat.add_sub_of_le h.run.order]
      exact h.run.toReads
    have bound := small b hb M ⟨L,R,e⟩ frac
    have per : u.line.p = b.length := by rw [ph];rfl
    omega

theorem last_of_list (bound : ∀ v, (all S w).getLast? = some v →
    2*v.width ≤ (n+62)*v.line.p) : Last S n w := by
  intro x s e hx run long
  let u := Mark.mk x s e
  have hu : u ∈ all S w := mem_iff.mpr ⟨hx,run,x.rich45_of_long (by simp only [u];omega)⟩
  have ne : all S w ≠ [] := List.ne_nil_of_mem hu
  let v := (all S w).getLast ne
  have hv := (mem_iff.mp (List.getLast_mem ne) : Good S w v)
  have le : s ≤ v.start := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hu
    change u.start ≤ _
    unfold v
    rw [← eq,List.getLast_eq_getElem]
    rcases Nat.eq_or_lt_of_le (show j ≤ (all S w).length-1 by omega) with same|lt
    · subst j; exact le_rfl
    · exact (indexed hj _ lt).1.le
  exact ⟨_,_,_,hv.current,hv.run,le,by have := hv.long;omega,
    bound v (List.getLast?_eq_some_getLast ne)⟩

section Selected
variable (T : TowerFull m n 10 0 (k : ℕ∞)) (E : RankData m)
  (hn : 128 ≤ n) {A : Wd m}

noncomputable def selected (hn : 1 ≤ n) (A : Wd m) :=
  all (nextRoots T hn).family A

theorem post_selected (sel : E.Rel = Selection.nextRel T k) (hA : Strip T E 83 A)
    (bound : ∀ v, (selected T (by omega) A).getLast? = some v →
      2*v.width ≤ (n+62)*v.line.p) (x : Fin m × Bool) :
    Strip T E 83 (T.can k (A++[x])) :=
  post_last T E hn sel hA (last_of_list bound) x

end Selected

end Burnside253.Marks
end

-- Burnside253/MarkScan
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Finite search for marks relative to a root test. It uses no search
over an infinite space of lines, phases, or roots. -/
namespace Burnside253.Marks.Scan
open BurnsideOdd Geometry Windows
variable {α : Type} {D : Roots α} {w b : List α} {x : Line α} {s e : ℕ}

def block (w : List α) (s p : ℕ) := (w.drop s).take p

def fromBlock (b : List α) (hb : Primitive b) (s : ℕ) : Line α :=
  lineOf b hb (s*b.length-s)

theorem fromBlock_letter (hb : Primitive b) (s j : ℕ) :
    some ((fromBlock b hb s).letter (s+j)) = pw b j := by
  have : s ≤ s*b.length := Nat.le_mul_of_pos_right _ hb.length_pos
  rw [fromBlock,lineOf_pw,show s*b.length-s+(s+j) = j+s*b.length by omega]
  exact periodic_add_mul (pw_add_length b) j s

/-- The first period at an actual occurrence recovers both the root in
the correct phase and the entire absolute line. -/
theorem reconstruct (hx : D.family.current x) (rd : Reads w x s e)
    (long : s+x.p ≤ e) :
    ∃ h : block w s x.p ∈ D.set,
      fromBlock (block w s x.p) (D.primitive _ h) s = x := by
  obtain ⟨c,hc,r,rfl⟩ := hx
  change s+c.length ≤ e at long
  change ∃ h : block w s c.length ∈ D.set, fromBlock _ (D.primitive _ h) s = _
  have len : (block w s c.length).length = c.length := by
    have := rd.bound
    rw [block,List.length_take,List.length_drop]
    omega
  have eq : block w s c.length = c.rotate (r+s) := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < c.length
    · rw [block,List.getElem?_take_of_lt hj,List.getElem?_drop,rd.at_pos _ (by omega) (by omega),
        lineOf_pw,← pw_of_lt (by rw [List.length_rotate]; exact hj),Sec72.pw_rotate]
      rw [show r+(s+j) = j+(r+s) by omega]
    · rw [List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by rw [List.length_rotate];omega)]
  rw [eq]
  refine ⟨D.rotate _ hc _,?_⟩
  apply eq_of_tail (s := s)
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  apply Option.some.inj
  rw [fromBlock_letter,Sec72.pw_rotate,lineOf_pw,show r+(s+j)=j+(r+s) by omega]

/-- All position tests are finite, including maximality at either end. -/
def Test (w : List α) (x : Line α) (s e : ℕ) : Prop :=
  x.rich45 s e ∧ e ≤ w.length ∧
  (0 < s → w[s-1]? ≠ some (x.letter (s-1))) ∧ w[e]? ≠ some (x.letter e) ∧
  ∀ j : Fin e, s ≤ j.val → w[j.val]? = some (x.letter j.val)

theorem test_iff (hx : D.family.current x) :
    Test w x s e ↔ Good D.family w ⟨x,s,e⟩ := by
  constructor
  · rintro ⟨long,len,l,r,atpos⟩
    refine ⟨hx,⟨⟨?_,len,?_⟩,?_,r⟩,long⟩
    · change s ≤ e
      obtain ⟨_,_,_,_⟩ := long
      omega
    · intro i hi he
      exact atpos ⟨i,he⟩ hi
    · intro i eq
      change i+1 = s at eq
      have no := l (by omega)
      rw [show s-1 = i by omega] at no
      exact no
  · intro h
    exact ⟨h.rich45,h.run.bound,fun pos => h.run.left _ (show s-1+1=s by omega),
      h.run.right,fun j hj => h.run.at_pos _ hj j.isLt⟩

variable [DecidableEq α]

instance decClean (x : Line α) (s : ℕ) : Decidable (x.clean s) :=
  decidable_of_iff (∀ d : Fin x.p, 0 < d.val →
    ¬∀ i : Fin d.val, x.letter (s+x.p+i.val-d.val) = x.letter (s+i.val)) (by
    constructor
    · intro h d pd sd e
      exact h ⟨d,sd⟩ pd (fun i => e _ i.isLt)
    · intro h d pd e
      exact h _ pd d.isLt (fun i hi => e ⟨i,hi⟩))

instance decRich (x : Line α) (s t : ℕ) : Decidable (x.rich45 s t) :=
  decidable_of_iff (∃ a : Fin (t+1), s ≤ a.val ∧ a.val+45*x.p ≤ t ∧ x.clean a.val) (by
    constructor
    · rintro ⟨a,h⟩;exact ⟨a.val,h⟩
    · rintro ⟨a,l,r,c⟩;exact ⟨⟨a,by omega⟩,l,r,c⟩)

instance (w : List α) (x : Line α) (s e : ℕ) : Decidable (Test w x s e) := by
  unfold Test
  infer_instance

def check (w : List α) (s : ℕ) (x : Line α) (e : ℕ) : Option (Mark α) :=
  if Test w x s e then some ⟨x,s,e⟩ else none

def tryPeriod (D : Roots α) [DecidablePred (fun a => a ∈ D.set)] (w : List α) (s p : ℕ) :
    Option (Mark α) :=
  if h : block w s p ∈ D.set then
    (List.range (w.length+1)).findSome? (check w s (fromBlock _ (D.primitive _ h) s))
  else none

def find (D : Roots α) [DecidablePred (fun a => a ∈ D.set)] (w : List α) (s : ℕ) : Option (Mark α) :=
  (List.range (w.length/45+1)).findSome? (tryPeriod D w s)

def scan (D : Roots α) [DecidablePred (fun a => a ∈ D.set)] (w : List α) : List (Mark α) :=
  (List.range w.length).filterMap (find D w)

variable [DecidablePred (fun a => a ∈ D.set)] {u : Mark α}

theorem sound (hit : find D w s = some u) : Good D.family w u ∧ u.start = s := by
  obtain ⟨p,_,opt⟩ := List.exists_of_findSome?_eq_some hit
  unfold tryPeriod at opt
  split at opt
  · next root =>
    obtain ⟨e,_,hc⟩ := List.exists_of_findSome?_eq_some opt
    unfold check at hc
    split at hc
    · next yes =>
      cases hc
      exact ⟨(test_iff (D := D) (x := fromBlock _ (D.primitive _ root) s)
        ⟨_,root,_,rfl⟩).mp yes,rfl⟩
    · contradiction
  · contradiction

theorem complete (h : Good D.family w u) : find D w u.start = some u := by
  obtain ⟨root,eq⟩ := reconstruct h.current h.run.toReads (by have := h.long;omega)
  have yes : (find D w u.start).isSome := by
    apply List.findSome?_isSome_iff.mpr
    have p := h.long
    have top := h.run.bound
    refine ⟨u.line.p,List.mem_range.mpr (by omega),?_⟩
    rw [tryPeriod,dite_eq_left root,eq]
    apply List.findSome?_isSome_iff.mpr
    refine ⟨u.stop,List.mem_range.mpr (by omega),?_⟩
    rw [check,ite_eq_left ((test_iff h.current).mpr h)]
    rfl
  cases hit : find D w u.start with
  | none => simp [hit] at yes
  | some v =>
    have hs := sound hit
    exact congrArg some (hs.1.start_inj h hs.2)

theorem find_eq (D : Roots α) [DecidablePred (fun a => a ∈ D.set)] (w : List α) (s : ℕ) :
    find D w s = atStart D.family w s := by
  cases hit : find D w s with
  | none =>
    cases got : atStart D.family w s with
    | none => rfl
    | some v =>
      obtain ⟨hv,eq⟩ := atStart_eq.mp got
      have := complete hv
      rw [eq,hit] at this
      contradiction
  | some u => exact (atStart_eq.mpr (sound hit)).symm

theorem scan_eq (D : Roots α) [DecidablePred (fun a => a ∈ D.set)] (w : List α) :
    scan D w = all D.family w := by
  rw [scan,all,show find D w = atStart D.family w from funext (find_eq D w)]

end Burnside253.Marks.Scan
end

-- Burnside253/MarkTail
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! A short suffix replacement affects at most the last mark of each
list. If present on both sides, it has the same phased line and start. -/
namespace Burnside253.Marks
open BurnsideOdd BurnsideOdd.Ind Geometry Windows Paths LocalGeometry
variable {α : Type} {S : Family α} {w : List α} {m n k : ℕ}

def before (c : ℕ) (xs : List (Mark α)) := xs.filter (fun u => decide (u.stop < c))
def touching (c : ℕ) (xs : List (Mark α)) := xs.filter (fun u => !decide (u.stop < c))

theorem partition (S : Family α) (w : List α) (c : ℕ) :
    all S w = before c (all S w) ++ touching c (all S w) := by
  have h : (all S w).Pairwise (fun u v => u.stop < v.stop) := (ordered _ _).imp And.right
  symm
  apply List.Perm.eq_of_pairwise (le := fun u v => u.stop < v.stop)
    (by intro _ _ _ _ l r; omega) _ h (List.filter_append_perm _ _)
  refine List.pairwise_append.mpr ⟨h.filter _,h.filter _,?_⟩
  intro u hu v hv
  simp only [List.mem_filter,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at hu hv
  omega

theorem before_eq (S : Family α) (P U V : List α) :
    before P.length (all S (P++U)) = before P.length (all S (P++V)) := by
  have mv (U V : List α) (u : Mark α) (hit : u ∈ before P.length (all S (P++U))) :
      u ∈ before P.length (all S (P++V)) := by
    simp only [before,List.mem_filter,decide_eq_true_eq,mem_iff] at hit ⊢
    have same : SamePrefix (P++U) (P++V) P.length := by
      intro j hj
      rw [List.getElem?_append_left hj,List.getElem?_append_left hj]
    exact ⟨⟨hit.1.current,hit.1.run.copy same hit.2 (by simp),hit.1.rich45⟩,hit.2⟩
  have sorted (U : List α) :
      (before P.length (all S (P++U))).Pairwise (fun u v => u.start < v.start) :=
    ((ordered S _).imp And.left).filter _
  have nd (U : List α) : (before P.length (all S (P++U))).Nodup :=
    (nodup _ _).filter _
  exact List.Perm.eq_of_pairwise (le := fun u v => u.start < v.start)
    (by intro _ _ _ _ l r; omega) (sorted _) (sorted _)
    ((List.perm_ext_iff_of_nodup (nd _) (nd _)).mpr (fun u => ⟨mv _ _ u,mv _ _ u⟩))

variable {D : Roots (Fin m × Bool)} {P U V : Wd m} {u v : Mark (Fin m × Bool)}

theorem reach (short : Fits D.set 20 U)
    (hit : u ∈ touching P.length (all D.family (P++U))) :
    Good D.family (P++U) u ∧ u.start+35*u.line.p ≤ P.length ∧
    P.length ≤ u.stop ∧ u.stop ≤ P.length+10*u.line.p := by
  simp only [touching,List.mem_filter,mem_iff,Bool.not_eq_true',decide_eq_false_iff_not] at hit
  have := tail_bound short _ _ _ hit.1.current hit.1.run
  have := hit.1.long
  have := u.line.pos
  exact ⟨hit.1,by omega,by omega,by omega⟩

theorem touching_size (P : Wd m) (short : Fits D.set 20 U) :
    (touching P.length (all D.family (P++U))).length ≤ 1 := by
  have no : (touching P.length (all D.family (P++U))).Pairwise (fun _ _ => False) := by
    have h : (touching P.length (all D.family (P++U))).Pairwise
        (fun u v => u.start < v.start ∧ u.stop < v.stop) := (ordered _ _).filter _
    apply h.imp_of_mem
    intro u v hu hv lt
    have a := reach short hu
    have b := reach short hv
    have := (a.1.overlap b.1 lt.1).2
    omega
  by_contra! bad
  exact no.rel_getElem_of_lt (i := 0) (j := 1) (by omega) (by omega) (by decide)

theorem same_at_cut (old : Fits D.set 20 U) (new : Fits D.set 20 V)
    (hu : u ∈ touching P.length (all D.family (P++U)))
    (hv : v ∈ touching P.length (all D.family (P++V))) :
    u.line = v.line ∧ u.start = v.start ∧
    u.stop ≤ v.stop+10*u.line.p ∧ v.stop ≤ u.stop+10*u.line.p := by
  obtain ⟨gu,lu,cu,ru⟩ := reach old hu
  obtain ⟨gv,lv,cv,rv⟩ := reach new hv
  have same : SamePrefix (P++U) (P++V) P.length := by
    intro j hj
    rw [List.getElem?_append_left hj,List.getElem?_append_left hj]
  have pu := u.line.pos
  have pv := v.line.pos
  have rd : Reads (P++V) u.line u.start P.length :=
    (gu.run.restrict le_rfl (by omega) cu).copy same le_rfl (by simp)
  have a : u.line = v.line := by
    by_contra ne
    have mt := rd.common gv.run.toReads (le_max_left _ v.start) (le_max_right u.start _) le_rfl cv
    have := (Geometry.overlap gu.current gv.current ne mt).1
    have := (Geometry.overlap gv.current gu.current (Ne.symm ne) mt.symm).1
    omega
  have eq := congrArg Line.p a
  refine ⟨a,?_,by omega,by omega⟩
  rcases lt_trichotomy u.start v.start with l | e | r
  · have m := rd.at_pos (v.start-1) (by omega) (by omega)
    rw [a] at m
    exact (gv.run.left _ (by omega) m).elim
  · exact e
  · have m := gv.run.at_pos (u.start-1) (by omega) (by omega)
    rw [← a,← same _ (by omega)] at m
    exact (gu.run.left _ (by omega) m).elim

/-- Common prefix of actual lists after adjoining one letter. -/
theorem post_prefix (T : TowerFull m n 10 0 (k : ℕ∞)) (E : RankData m) (hn : 110 ≤ n)
    (sel : E.Rel = Selection.nextRel T k) {A : Wd m} (hA : A ∈ T.Can k)
    (x : Fin m × Bool) :
    ∃ F X Y, selected T (by omega) A = F++X ∧
      selected T (by omega) (T.can k (A++[x])) = F++Y ∧
      X.length ≤ 1 ∧ Y.length ≤ 1 ∧
      ∀ u ∈ X, ∀ v ∈ Y, u.line = v.line ∧ u.start = v.start ∧
        u.stop ≤ v.stop+10*u.line.p ∧ v.stop ≤ u.stop+10*u.line.p := by
  obtain ⟨P,U,V,a,b,hu,hv⟩ := tails T E hn sel hA x
  rw [← nextRoots_eq T E (by omega) sel] at hu hv
  unfold selected
  rw [b,a]
  refine ⟨_,_,_,partition _ _ P.length,?_,touching_size P hu,touching_size P hv,
    fun _ h _ g => same_at_cut hu hv h g⟩
  rw [before_eq _ P U V]
  exact partition _ _ _

end Burnside253.Marks
end

-- Burnside253/MarkTurn
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Finite enumeration of all directed insertion targets of a word in
a bounded strip. The initial phase is read from the actual word. -/
namespace Burnside253.Marks
open BurnsideOdd BurnsideOdd.Ind Geometry Windows Paths LocalGeometry
variable {m n k c q : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (E : RankData m)
  {A B L U R a Z : Wd m} {u : Mark (Fin m × Bool)}

/-- Replace the actual occurrence with the inverse complement. -/
def turnAt (A : Wd m) (u : Mark (Fin m × Bool)) : Wd m :=
  let b := Scan.block A u.start u.line.p
  let tail := (List.replicate n b).flatten.drop u.width
  T.can k (A.take u.start ++ FreeGroup.invRev tail ++ A.drop u.stop)

theorem turnAt_eq (hn : 1 ≤ n) (eq : A = L++U++R)
    (st : u.start = L.length) (sp : u.stop = L.length+U.length)
    (per : u.line.p = a.length) (len : a.length ≤ U.length)
    (whole : U++Z = (List.replicate n a).flatten) :
    turnAt T A u = T.can k (L++FreeGroup.invRev Z++R) := by
  have pre : a <+: U := by
    have first : a <+: (List.replicate n a).flatten := by
      simpa using S41.pow_prefix_pow a hn
    exact List.prefix_of_prefix_length_le first ⟨Z,whole⟩ len
  have block : Scan.block A u.start u.line.p = a := by
    obtain ⟨Y,ey⟩ := pre
    rw [Scan.block,st,per,eq,← ey,List.append_assoc,List.drop_left,
      List.append_assoc,List.take_left]
  have width : u.width = U.length := by unfold Mark.width; omega
  have left : A.take u.start = L := by rw [st,eq,List.append_assoc,List.take_left]
  have right : A.drop u.stop = R := by rw [sp,eq,← List.length_append,List.drop_left]
  dsimp only [turnAt]
  rw [block,width,← whole,List.drop_left,left,right]

theorem turnAt_full (hn : 1 ≤ n) (sel : E.Rel = Selection.nextRel T k)
    (hq : q ≤ n) (ha : Strip T E q A)
    (hit : u ∈ selected T hn A) (long : (n-c)*u.line.p ≤ 2*u.width) :
    FullTurn T E c A (turnAt T A u) := by
  obtain ⟨L,U,R,a,eq,st,sp,wid,root,per,frac,occ,len⟩ :=
    literal (nextRoots_ctx T E hn sel) hit
  have ra := (at_root sel hn).mp root
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot ra.prim.length_pos frac
  have fit := ha.2 a (by rw [← nextRoots_eq T E hn sel];exact ra)
    U ⟨L,R,eq.symm⟩ frac
  have p : U <+: (List.replicate n (a.rotate j)).flatten := by
    apply S44b.prefix_pow_comparable pre (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate]
    rw [Nat.add_mul] at fit
    have := Nat.mul_le_mul_right a.length hq
    omega
  obtain ⟨Z,hz⟩ := p
  have size := List.length_rotate a j
  exact ⟨L,U,R,_,Z,eq,ra.rotate hn le_rfl j,occ,hz,
    by rw [size,per,wid];exact long,
    (turnAt_eq T hn eq st.symm sp.symm (by rw [size,per]) (by omega) hz).symm⟩

theorem full_at_mark (hn : 1 ≤ n) (sel : E.Rel = Selection.nextRel T k)
    (hc : c+106 ≤ n) (turn : FullTurn T E c A B) :
    ∃ u ∈ selected T hn A, (n-c)*u.line.p ≤ 2*u.width ∧ turnAt T A u = B := by
  obtain ⟨L,U,R,a,Z,eq,ra,occ,hz,len,out⟩ := turn
  have long : 52*a.length ≤ U.length := by
    have := Nat.mul_le_mul_right a.length (show 106 ≤ n-c by omega)
    omega
  obtain ⟨u,⟨hu,st,sp,per⟩,_⟩ := of_maxOcc (nextRoots_ctx T E hn sel)
    eq occ ((at_root sel hn).mpr ra) ⟨n,[],Z,by rw [List.nil_append,hz]⟩ long
  refine ⟨u,hu,?_,(turnAt_eq T hn eq st sp per (by omega) hz).trans out⟩
  rw [per,show u.width = U.length by unfold Mark.width; omega]
  exact len

noncomputable def targets (hn : 1 ≤ n) (c : ℕ) (A : Wd m) : List (Wd m) :=
  ((selected T hn A).filter fun u => decide ((n-c)*u.line.p ≤ 2*u.width)).map (turnAt T A)

theorem mem_targets (hn : 1 ≤ n) (sel : E.Rel = Selection.nextRel T k)
    (hq : q ≤ n) (hc : c+106 ≤ n) (ha : Strip T E q A) :
    B ∈ targets T hn c A ↔ Insertion T c A B := by
  simp only [targets,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨u,⟨hit,long⟩,rfl⟩
    exact forget (turnAt_full T E hn sel hq ha hit long)
  · intro ins
    obtain ⟨u,hu,long,eq⟩ := full_at_mark T E hn sel hc (realize sel (by omega) hq ha ins)
    exact ⟨u,⟨hu,long⟩,eq⟩

theorem targets_size (hn : 1 ≤ n) (c : ℕ) (A : Wd m) :
    36*(targets T hn c A).length ≤ A.length := by
  rw [targets,List.length_map]
  exact (Nat.mul_le_mul_left 36 (List.length_filter_le _ _)).trans (size _ _)

end Burnside253.Marks
end

-- Burnside253/Reversal
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Reverse the turn at the specified maximal extension. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a b L P V Q R U S X G Y : Wd m}

/-- Carry the phase at V back to the start of the maximal extension. -/
theorem phase_at_start (hn : 1 ≤ n) (ha : Selection.Root T k a)
    (g : FracPower a (P++V++Q)) (room : (P++V++Q).length ≤ n*a.length)
    (pv : V <+: (List.replicate n b).flatten) (hb : Selection.Root T k b)
    (len : 11*b.length ≤ V.length) :
    ∃ c W, Selection.Root T k c ∧ c.length = a.length ∧
      (P++V++Q)++W = (List.replicate n c).flatten ∧
      V++Q++W++P = (List.replicate n b).flatten := by
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot ha.prim.length_pos g
  have hc := ha.rotate hn le_rfl j
  have pre' : P++V++Q <+: (List.replicate n (a.rotate j)).flatten := by
    apply S44b.prefix_pow_comparable pre (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate];exact room
  obtain ⟨W,hw⟩ := pre'
  have rot : V++Q++W++P = (List.replicate n ((a.rotate j).rotate P.length)).flatten := by
    rw [← L515.pow_rotate hc.prim.length_pos n P.length,← hw,
      List.append_assoc P V Q,List.append_assoc P (V++Q) W,List.rotate_append_length_eq]
  have e := coincident hb (hc.rotate hn le_rfl P.length) pv
    (by rw [← rot];exact ⟨Q++W++P,by simp [List.append_assoc]⟩) len
  exact ⟨_,W,hc,List.length_rotate _ _,hw,by rw [e,rot]⟩

theorem Ready.reverse_at (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k)
    (g : Corresponds T D L R S X G Y) (room : G.length ≤ n*a.length) :
    ∃ c W, Selection.Root T k c ∧ c.length = a.length ∧
      G++W = (List.replicate n c).flatten ∧
      T.can k (X++FreeGroup.invRev W++Y) = L++U++R := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := g
  obtain ⟨_,_,_,_,len,fg⟩ := h.margins sel cut hp hq hm
  have ri := h.root.inverse le_rfl
  let b := (FreeGroup.invRev a).rotate d₂.length
  have bpow : (List.replicate n b).flatten = V++e₁++FreeGroup.invRev U++d₂ := by
    unfold b
    rw [← L515.pow_rotate ri.prim.length_pos,← S41.invRev_pow,← h.eq,
      FreeGroup.invRev_append,cut.hv]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pv : V <+: (List.replicate n b).flatten := by
    rw [bpow]; exact ⟨e₁++FreeGroup.invRev U++d₂, by simp [List.append_assoc]⟩
  obtain ⟨c,W,rc,pc,hw,rot⟩ := phase_at_start h.pos ri fg
    (by rwa [FreeGroup.invRev_length]) pv (ri.rotate h.pos le_rfl d₂.length)
    (by simpa [b] using len)
  refine ⟨c,W,rc,pc.trans FreeGroup.invRev_length,hw,?_⟩
  let T' := setData T D
  have ed := T'.toTower.triAt_cls (i:=k) cut.triD
  have ee := T'.toTower.triAt_cls (i:=k) cut.triE
  rw [← based_eq T X P V Q W Y,← hp,← hq,rot,bpow]
  have target := T.ih6 k le_rfl _ h.can
  apply Eq.trans _ target
  rw [← setData_can_of_le T D le_rfl]
  apply (T'.toTower.cls_eq_iff le_rfl).mp
  rw [cut.hL,cut.hR]
  simp only [T'.toTower.cls_append,T'.toTower.cls_invRev,← ed,← ee]
  group


/-- The reverse move exists without any upper bound on G, if performed
at the start of the surviving segment. -/
theorem Ready.reverse_insertion (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y) :
    Insertion T (n-22) (X++G++Y) (L++U++R) := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := g
  obtain ⟨_,_,_,_,len,_⟩ := h.margins sel cut hp hq hm
  have ri := h.root.inverse le_rfl
  let b := (FreeGroup.invRev a).rotate d₂.length
  have bpow : (List.replicate n b).flatten = V++e₁++FreeGroup.invRev U++d₂ := by
    unfold b
    rw [← L515.pow_rotate ri.prim.length_pos,← S41.invRev_pow,← h.eq,
      FreeGroup.invRev_append,cut.hv]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  refine ⟨L'++d₃,V,e₃++R',b,by rw [hp,hq];simp [List.append_assoc],
    ri.rotate h.pos le_rfl d₂.length,?_,?_,?_⟩
  · rw [bpow];exact ⟨e₁++FreeGroup.invRev U++d₂, by simp [List.append_assoc]⟩
  · simp only [b,List.length_rotate,FreeGroup.invRev_length]
    have := Nat.mul_le_mul_right a.length (show n-(n-22) ≤ 22 by omega)
    omega
  · let T' := setData T D
    have ed := T'.toTower.triAt_cls (i:=k) cut.triD
    have ee := T'.toTower.triAt_cls (i:=k) cut.triE
    rw [bpow]
    apply Eq.trans _ (T.ih6 k le_rfl _ h.can)
    rw [← setData_can_of_le T D le_rfl]
    apply (T'.toTower.cls_eq_iff le_rfl).mp
    rw [cut.hL,cut.hR]
    simp only [T'.toTower.cls_append,T'.toTower.cls_invRev,← ed,← ee]
    group

theorem Ready.left_change (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y) :
    ∃ y z l c d, y.p = a.length ∧
      LeftChange (nextRoots T h.pos).family (L++U++R) (X++G++Y) y z
        L.length (L.length+U.length) l c d ∧
      Run (X++G++Y) z X.length (X.length+G.length) := by
  have ax := selected_axioms h.pos sel
  have ha := (at_root sel h.pos).mpr h.root
  have e := nextRoots_ctx T D h.pos sel
  obtain ⟨y,hy,py,ry⟩ := run_of_maxOcc e h.maximal ha
    ⟨n,(show U <+: _ from ⟨S,h.eq⟩).isInfix⟩
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := g
  obtain ⟨_,_,lp,_,len,fg⟩ := h.margins sel cut hp hq hm
  obtain ⟨z,hz,pz,rz⟩ := run_of_maxOcc e hm ((at_root sel h.pos).mpr (h.root.inverse le_rfl)) fg
  rw [FreeGroup.invRev_length] at pz
  have hd : Sec72.Free (nextRoots T h.pos).set 10 d₁ := by
    rw [e]; exact ax.side_runs d₁ ⟨_,_,_,cut.triD,.inl rfl⟩
  have hd' : Sec72.Free (nextRoots T h.pos).set 10 d₃ := by
    rw [e]; exact ax.side_runs d₃ ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have w : X++(P++V++Q)++Y = L'++d₃++(V++Q++Y) := by
    rw [hp];simp only [List.append_assoc]
  have pl := congrArg List.length hp
  simp only [List.length_append] at pl rz
  refine ⟨y,z,L'.length,L'.length+d₃.length,L'.length+d₃.length+V.length,py,
    ⟨ry,rz.restrict (by omega) (by omega) (by omega),hy,hz,py.trans pz.symm,
      ?_,by omega,?_,?_,?_,by omega,?_⟩,by simpa only [List.length_append] using rz⟩
  · rw [cut.hL,List.length_append]; omega
  · intro i hi
    rw [w,cut.hL]
    simp only [List.append_assoc,List.getElem?_append_left hi]
  · simp only [cut.hL,List.length_append,List.append_assoc (L'++d₁)]
    exact side_of_free _ hd _ _
  · rw [w];exact side_of_free _ hd' _ _
  · intro t ht rd
    have := (rz.contains rd (by omega) (by omega)).1
    omega

end Burnside253.Paths
end

-- Burnside253/Trim
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Trimming a word with two short ends and a middle in the 44 strip.
If an occurrence exceeds the 64 strip it meets both ends, so a single
turn suffices. All bounds use twice the lengths, without rounding. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows

variable {m n k q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A L V R P U Q a S X G Y : Wd m}

/-- A fragment of a current root in the given strip fits for every root.
On a second line the overlap is shorter than eleven of its own periods. -/
theorem fragment_fit {F : Roots (Fin m × Bool)} (hq : 22 ≤ q)
    (ha : a ∈ F.set) (fg : FracPower a G) (bound : 2*G.length ≤ q*a.length) :
    Fits F.set q G := by
  intro b hb M sub fm
  obtain ⟨r,whole⟩ := (frac_iff (F.primitive _ ha) [] G []).mp fg
  simp only [List.nil_append,List.append_nil,List.length_nil,zero_add] at whole
  have ca : F.family.current (lineOf a (F.primitive _ ha) r) := ⟨a,ha,r,rfl⟩
  obtain ⟨P,Q,e⟩ := sub
  obtain ⟨s,part⟩ := (frac_iff (F.primitive _ hb) P M Q).mp fm
  have cb : F.family.current (lineOf b (F.primitive _ hb) s) := ⟨b,hb,s,rfl⟩
  rw [e] at part
  have len := part.bound
  by_cases eq : lineOf b (F.primitive _ hb) s = lineOf a (F.primitive _ ha) r
  · have per : b.length = a.length := congrArg Line.p eq
    rw [per]; omega
  · have overlap := (Geometry.overlap cb ca eq
      (part.common whole le_rfl (Nat.zero_le _) le_rfl len)).1
    change P.length+M.length-P.length < 11*b.length at overlap
    have := Nat.mul_le_mul_right b.length hq
    omega

/-- A long occurrence in `L ++ V ++ R` must begin in `L` and end in `R`.
The two remaining contexts thus inherit the twenty-unit bounds. -/
private theorem trim_contexts {F : Set (Wd m)}
    (fl : Fits F 20 L) (fv : Fits F (n+44) V) (fr : Fits F 20 R)
    (e : L++V++R = P++U++Q) (ha : a ∈ F) (fu : FracPower a U)
    (long : (n+64)*a.length < 2*U.length) : Fits F 20 P ∧ Fits F 20 Q := by
  have len := congrArg List.length e
  simp only [List.length_append] at len
  have l : L <+: P++U++Q := ⟨V++R,by rw [← e,List.append_assoc]⟩
  have r : R <:+ P++U++Q := ⟨L++V,e⟩
  have p : P <+: P++U++Q := ⟨U++Q,by rw [List.append_assoc]⟩
  have g : Q <:+ P++U++Q := List.suffix_append _ _
  constructor
  · apply fl.infix
    apply List.IsPrefix.isInfix
    apply List.prefix_of_prefix_length_le p l
    by_contra! late
    have sub : U++Q <:+ V++R :=
      List.suffix_of_suffix_length_le
        (show U++Q <:+ P++U++Q from ⟨P,by rw [List.append_assoc]⟩)
        (show V++R <:+ P++U++Q from ⟨L,by rw [← e,List.append_assoc]⟩)
        (by simp only [List.length_append]; omega)
    exact (Nat.not_le.mpr long) ((fv.append fr) _ ha _
      (List.infix_append_left.trans sub.isInfix) fu)
  · apply fr.infix
    apply List.IsSuffix.isInfix
    apply List.suffix_of_suffix_length_le g r
    by_contra! early
    have sub : P++U <+: L++V :=
      List.prefix_of_prefix_length_le (List.prefix_append _ Q)
        (show L++V <+: P++U++Q from ⟨R,e⟩) (by simp only [List.length_append]; omega)
    have left : Fits F (n+64) (L++V) := (fl.append fv).mono (by omega)
    exact (Nat.not_le.mpr long) (left _ ha _ (List.infix_append_right.trans sub.isInfix) fu)

/-- A side of the two-triangle normalization adds at most 20 units to
the remaining context, independently of the new central extension. -/
private theorem trim_flanks (h : Ready T D P U Q a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D P Q S X G Y)
    (left : Fits (roots D n) 20 P) (right : Fits (roots D n) 20 Q) :
    Fits (roots D n) 40 X ∧ Fits (roots D n) 40 Y := by
  obtain ⟨_,P',d₁,d₂,d₃,V,e₁,e₂,e₃,Q',H,K,cut,hx,hy,_⟩ := g
  have ax := selected_axioms h.pos sel
  have short {Z} (hz : ((setData T D).toTower.ctxS (k+1) 10).Side Z) :
      Fits (roots D n) 20 Z := by
    rw [← rt_eq T D]
    intro b hb W sub fr
    have small := ax.runs hz hb fr sub
    change W.length < 10*b.length at small
    omega
  have l : Fits (roots D n) 20 P' := left.infix ⟨[],d₁,by simp [cut.hL]⟩
  have r : Fits (roots D n) 20 Q' := right.infix ⟨e₂,[],by simp [cut.hR]⟩
  have ld := short ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := short ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  exact ⟨(l.append ld).infix ⟨[],H,by rw [List.nil_append,hx]⟩,
    (re.append r).infix ⟨K,[],by rw [List.append_nil,hy]⟩⟩

/-- Extend a violating subword at its actual position. The upper bound
from the three pieces leaves enough room for the complementary segment. -/
private theorem trim_ready (hn : 146 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (lo : 64 ≤ q) (ha : A ∈ T.Can k) (fit : Fits (roots D n) (n+84) A)
    (bad : ¬Fits (roots D n) (n+q) A) :
    ∃ P U Q a S, A = P++U++Q ∧ Ready T D P U Q a S ∧
      (n+q)*a.length < 2*U.length := by
  have pos : 1 ≤ n := by omega
  rw [← nextRoots_eq T D pos sel] at bad
  unfold Fits at bad
  push Not at bad
  obtain ⟨b,hb,M,⟨H,K,eq⟩,fm,long⟩ := bad
  have len : 52*b.length ≤ M.length := by
    have := Nat.mul_le_mul_right b.length (show 106 ≤ n+q by omega)
    omega
  obtain ⟨u,hu,per,_,_,wide⟩ := Marks.cover hb fm eq.symm len
  obtain ⟨P,U,Q,a,e,_,_,width,ha',size,fu,hm,big⟩ :=
    Marks.literal (nextRoots_ctx T D pos sel) hu
  have rt := (at_root sel pos).mp ha'
  have upper := fit a (by rw [← rt_eq T D];exact ha') U ⟨P,Q,e.symm⟩ fu
  rw [Nat.add_mul] at upper
  have room := Nat.mul_le_mul_right a.length hn
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot rt.prim.length_pos fu
  have pref : U <+: (List.replicate n (a.rotate j)).flatten := by
    apply S44b.prefix_pow_comparable pre (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate]
    omega
  obtain ⟨S,pow⟩ := pref
  refine ⟨P,U,Q,a.rotate j,S,e,
    ⟨e ▸ ha,rt.rotate pos le_rfl j,hm,pow,?_,?_⟩,?_⟩
  · rw [List.length_rotate]; omega
  · rw [List.length_rotate]; omega
  · rw [List.length_rotate,size,per]; omega

/-- If the q strip fails, one actual turn reaches the (120-q) strip.
In particular a violation at 83 gives a representative in strip 37. -/
theorem trim_bad (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hn : 146 ≤ n) (sel : D.Rel = Selection.nextRel T k) (lo : 64 ≤ q) (hi : q ≤ 84)
    {A L V R : Wd m} (ha : A ∈ T.Can k) (e : A = L++V++R)
    (fl : Fits (roots D n) 20 L) (fv : Fits (roots D n) (n+44) V)
    (fr : Fits (roots D n) 20 R) (bad : ¬Fits (roots D n) (n+q) A) :
    ∃ B, Strip T D (120-q) B ∧ (setData T D).toTower.cls (k+1) A =
      (setData T D).toTower.cls (k+1) B ∧ B ≠ [] := by
  have fit : Fits (roots D n) (n+84) A := by
    rw [e]; exact ((fl.append fv).append fr).mono (by omega)
  obtain ⟨P,U,Q,a,S,eq,h,long⟩ := trim_ready hn sel lo ha fit bad
  have aux := Nat.mul_le_mul_right a.length (Nat.add_le_add_left lo n)
  have root : a ∈ roots D n := by rw [← nextRoots_eq T D h.pos sel]; exact h.root
  obtain ⟨left,right⟩ := trim_contexts fl fv fr (e.symm.trans eq) root
    ⟨n,(show U <+: _ from ⟨S,h.eq⟩).isInfix⟩ (aux.trans_lt long)
  obtain ⟨X,G,Y,g⟩ := h.exists_corresponding sel
  obtain ⟨fx,fy⟩ := trim_flanks h sel g left right
  obtain ⟨_,upper,big,fg⟩ := h.cost sel g
  have fG : Fits (roots D n) (n+40-q) G := by
    rw [← nextRoots_eq T D h.pos sel]
    apply fragment_fit (by omega) (show FreeGroup.invRev a ∈ (nextRoots T h.pos).set
      from h.root.inverse le_rfl) fg
    rw [FreeGroup.invRev_length,Nat.sub_mul,Nat.add_mul]
    rw [Nat.add_mul] at long
    omega
  have turn : FullTurn T D 0 A (X++G++Y) := by
    refine ⟨P,U,Q,a,S,eq,h.root,h.maximal,h.eq,?_,g.result⟩
    rw [Nat.sub_zero]
    rw [Nat.add_mul] at long
    omega
  refine ⟨X++G++Y,⟨?_,((fx.append fG).append fy).mono (by omega)⟩,
    (insert_class sel (forget turn)).symm,?_⟩
  · rw [← g.result]
    exact T.toTower.can_mem _ le_rfl _
  · intro empty
    have pos := h.root.prim.length_pos
    have zero := congrArg List.length empty
    simp only [List.length_append,List.length_nil] at zero
    omega

/-- The same dichotomy uniformly trims to 64 at n ≥ 146. -/
theorem trim64 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hn : 146 ≤ n) (sel : D.Rel = Selection.nextRel T k) {A L V R : Wd m}
    (ha : A ∈ T.Can k) (e : A = L++V++R) (fl : Fits (roots D n) 20 L)
    (fv : Fits (roots D n) (n+44) V) (fr : Fits (roots D n) 20 R) (ne : A ≠ []) :
    ∃ B, Strip T D 64 B ∧ (setData T D).toTower.cls (k+1) A =
      (setData T D).toTower.cls (k+1) B ∧ B ≠ [] := by
  by_cases fit : Fits (roots D n) (n+64) A
  · exact ⟨A,⟨ha,fit⟩,rfl,ne⟩
  obtain ⟨B,hb,eq,nz⟩ := trim_bad T D hn sel le_rfl (by decide) ha e fl fv fr fit
  exact ⟨B,⟨hb.1,hb.2.mono (by omega)⟩,eq,nz⟩

theorem trim (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hn : 208 ≤ n) (sel : D.Rel = Selection.nextRel T k) {A L V R : Wd m}
    (ha : A ∈ T.Can k) (e : A = L++V++R) (fl : Fits (roots D n) 20 L)
    (fv : Fits (roots D n) (n+44) V) (fr : Fits (roots D n) 20 R) (ne : A ≠ []) :
    ∃ B, Strip T D 83 B ∧ (setData T D).toTower.cls (k+1) A =
      (setData T D).toTower.cls (k+1) B ∧ B ≠ [] := by
  obtain ⟨B,hb,eq,nz⟩ := trim64 T D (by omega) sel ha e fl fv fr ne
  exact ⟨B,⟨hb.1,hb.2.mono (by omega)⟩,eq,nz⟩

end Burnside253.Paths
end

-- Burnside253/Paths
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! The two actions from a local word choice and paths in the beta strip. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind First Action LocalGeometry
variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
local notation "Letter" => Fin m × Bool

def Edge (A B : Wd m) : Prop :=
  Strip T D 83 A ∧ Strip T D 83 B ∧ Insertion T 20 A B

def Joined := Relation.EqvGen (Edge T D)

variable {T D} {A B : Wd m}

theorem post_edge (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (h : Edge T D A B) (x : Letter) :
    Insertion T 41 (T.can k (A++[x])) (T.can k (B++[x])) := by
  obtain ⟨ha,_,L,V,Y,a,rfl,root,pv,len,rfl⟩ := h
  have ar : a ∈ roots D n := by
    change (List.replicate n a).flatten ∈ D.Rel
    rw [sel]; exact ⟨a,root,rfl⟩
  have pa := root.prim.length_pos
  have hm := Nat.mul_le_mul_right a.length hn
  rw [Nat.sub_mul] at len
  obtain ⟨v,S,pre,hv,out,ins⟩ := transport T D hn sel x ar ha.1
    ⟨n,pv.isInfix⟩ (by omega)
  exact ⟨L,v,S,a,out,root,pre.trans pv,by rw [Nat.sub_mul];omega,ins⟩

theorem post_strip (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (h : Strip T D 83 A) (x : Letter) : Strip T D 103 (T.can k (A++[x])) :=
  ⟨T.toTower.can_mem _ le_rfl _,post_fit T D hn sel h.1 x h.2⟩

variable (T D) (f : Wd m → D.Can)

/-- Intermediates may be outside the core, but after one extra letter
they have to stay in the domain of f. -/
def Guarded (A : Wd m) : Prop := ∀ x : Letter, Strip T D 83 (T.can k (A++[x]))

def Link (A B : Wd m) : Prop :=
  Move T D 83 A B ∧ Guarded T D A ∧ Guarded T D B

def Travel := Relation.EqvGen (Link T D)

def Safe (Z : Wd m) : Prop := Strip T D 61 (T.can k Z) ∧
    ∃ U, Core T D U ∧ Travel T D (T.can k Z) U

def ConstantOnTurns : Prop := ∀ A B, Strip T D 83 A → Strip T D 83 B →
    FullTurn T D 41 A B → f A = f B

/-- A word choice on the smaller domain H+41.5. Class preservation
and nonvanishing will follow from the trajectory of the selection. -/
structure Laws : Prop where
  selected : D.Rel = Selection.nextRel T k
  const : ConstantOnTurns T D f
  inverse : ∀ A, Strip T D 83 A → (f (FreeGroup.invRev A)).val = FreeGroup.invRev (f A).val
  common : ∀ A B, Core T D A → Core T D B → f A = f B → Travel T D A B
  prefixes : ∀ A, Core T D A → ∀ P, P <+: A → Safe T D P
  append : ∀ A, Core T D A → ∀ x : Letter, Safe T D (A++[x])
  right_rep : ∀ q, ∃ A, Core T D A ∧ f A = q ∧
    ∀ x : Letter, Core T D (T.can k (A++[x])) ∧ Safe T D (x::A)
  trajectory : ∀ A, Strip T D 83 A → Connected T D (n-40) A (f A).val

structure Data : Prop extends Laws T D f where
  output : ∀ q : D.Can, q.val ∈ T.Can k ∧ Fits (roots D n) (n+44) q.val
  small : ∀ A ∈ T.Can k, Fits (roots D n) (n-104) A → (f A).val = A

variable {T D f} (h : Data T D f) (hn : 124 ≤ n)

theorem widen {p q : ℕ} (s : Strip T D p A) (le : p ≤ q) :
    Strip T D q A := ⟨s.1,s.2.mono (by omega)⟩

theorem safe_core (hA : Core T D (T.can k A)) : Safe T D A :=
  ⟨widen (p:=41) hA (by decide),_,hA,Relation.EqvGen.refl _⟩

theorem simple_guard (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hA : Strip T D 63 A) : Guarded T D A := by
  intro x
  exact ⟨T.toTower.can_mem _ le_rfl _,
    (post_fit T D hn sel hA.1 x hA.2).mono (by omega)⟩

include h hn in
theorem congr_insert (ha : Strip T D 83 A) (hb : Strip T D 83 B)
    (e : Insertion T 41 A B) : f A = f B :=
  h.const _ _ ha hb (realize h.selected (by omega) (by omega) ha e)

include h hn in
theorem one_step (e : Edge T D A B) (ga : Guarded T D A) (gb : Guarded T D B)
    (x : Letter) : f A = f B ∧ f (T.can k (A++[x])) = f (T.can k (B++[x])) := by
  refine ⟨congr_insert h hn (widen e.1 (by decide)) (widen e.2.1 (by decide)) ?_,
    congr_insert h hn (ga x) (gb x) (post_edge (by omega) h.selected e x)⟩
  obtain ⟨L,V,Y,a,ea,ra,pv,len,out⟩ := e.2.2
  exact ⟨L,V,Y,a,ea,ra,pv,le_trans (Nat.mul_le_mul_right _ (by omega)) len,out⟩

include h hn in
theorem post_path (join : Travel T D A B) (x : Letter) :
    f A = f B ∧ f (T.can k (A++[x])) = f (T.can k (B++[x])) := by
  induction join with
  | rel a b h' =>
    obtain ⟨⟨ha,hb,mv⟩,ga,gb⟩ := h'
    rcases orient h.selected (by omega) (by omega) ha mv with l|r
    · exact one_step h hn ⟨ha,hb,l⟩ ga gb x
    · have e := one_step h hn ⟨hb,ha,r⟩ gb ga x
      exact ⟨e.1.symm,e.2.symm⟩
  | refl => exact ⟨rfl,rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1,ih.2.trans ih'.2⟩

include h hn in
theorem post (ha : Safe T D A) (hb : Core T D B) (eq : f (T.can k A) = f B)
    (x : Letter) : f (T.can k (A++[x])) = f (T.can k (B++[x])) := by
  obtain ⟨_,U,hu,t⟩ := ha
  obtain ⟨eu,ew⟩ := post_path h hn t x
  rw [T.toTower.can_append_left le_rfl] at ew
  exact ew.trans (post_path h hn (h.common _ _ hu hb (eu.symm.trans eq)) x).2

include h hn in
theorem pre (ha : Safe T D (FreeGroup.invRev A)) (hb : Core T D B)
    (eq : f (T.can k A) = f B) (x : Letter) :
    f (T.can k (x::A)) = f (T.can k (x::B)) := by
  have aa := strip_inv T D (by omega) h.selected ha.1
  rw [← T.ih7 _ le_rfl,FreeGroup.invRev_invRev] at aa
  have bb : Strip T D 41 B := hb
  have rb := strip_inv T D (by omega) h.selected bb
  have inv : f (T.can k (FreeGroup.invRev A)) = f (FreeGroup.invRev B) := by
    apply Subtype.ext
    rw [T.ih7 k le_rfl,h.inverse _ (widen aa (by decide)),h.inverse _ (widen bb (by decide)),eq]
  have p := post h hn ha rb inv (li x)
  have left := simple_guard (by omega) h.selected (widen ha.1 (by decide)) (li x)
  rw [T.toTower.can_append_left le_rfl] at left
  have right := simple_guard (by omega) h.selected (widen rb (by decide)) (li x)
  have e := (h.inverse _ left).trans ((congrArg FreeGroup.invRev
    (congrArg Subtype.val p)).trans (h.inverse _ right).symm)
  rw [← T.ih7 k le_rfl,← T.ih7 k le_rfl,FreeGroup.invRev_append,FreeGroup.invRev_append,
    FreeGroup.invRev_invRev,FreeGroup.invRev_invRev,
    show FreeGroup.invRev [li x] = [x] from congrArg (fun c => [c]) (li_li x)] at e
  exact Subtype.ext e

theorem Data.onto_core (h : Data T D f) (q : D.Can) : ∃ A, Core T D A ∧ f A = q := by
  obtain ⟨A,ha,eq,_⟩ := h.right_rep q
  exact ⟨A,ha,eq⟩

include h hn in
theorem sound (ha : Strip T D 83 A) :
    (setData T D).toTower.cls (k+1) (f A).val = (setData T D).toTower.cls (k+1) A ∧
      (A ≠ [] ↔ (f A).val ≠ []) :=
  invariant h.selected (by omega) (h.trajectory _ ha)

noncomputable def representative (h : Data T D f) (q : D.Can) := (h.onto_core q).choose

theorem rep_spec (h : Data T D f) (q : D.Can) :
    Core T D (representative h q) ∧ f (representative h q) = q :=
  (h.onto_core q).choose_spec

noncomputable def chart (h : Data T D f) (hn : 124 ≤ n) : Chart m D.Can where
  F A := f (T.can k A)
  L x q := f (T.can k (x :: representative h q))
  R x q := f (T.can k (representative h q ++ [x]))
  ok := Safe T D
  left := by
    intro A ha x
    obtain ⟨hb,e⟩ := rep_spec h (f (T.can k A))
    exact (pre h hn ha hb e.symm x).symm
  right := by
    intro A ha x
    obtain ⟨hb,e⟩ := rep_spec h (f (T.can k A))
    exact (post h hn ha hb e.symm x).symm
  free := by
    intro A B he
    apply congrArg f
    apply (T.toTower.cls_eq_iff le_rfl).mp
    unfold Tower.cls
    rw [he]
  cover := by
    intro q
    obtain ⟨A,ha,rfl,edge⟩ := h.right_rep q
    refine ⟨A,congrArg f (T.ih6 _ le_rfl _ ha.1),h.prefixes _ ha,?_⟩
    intro x
    obtain ⟨after,before⟩ := edge x
    have ia := strip_inv T D (le_trans (by decide) hn) h.selected (q:=41) ha
    refine ⟨before,h.prefixes _ ia _ (List.prefix_refl _),?_,?_⟩
    · rw [show x::A = [x]++A from rfl,FreeGroup.invRev_append]
      exact h.append _ ia (li x)
    · apply safe_core
      rw [T.ih7 k le_rfl]
      exact strip_inv T D (le_trans (by decide) hn) h.selected (q:=41) after

include h hn in
theorem chart_F (A : Wd m) (ha : A ∈ T.Can k) :
    (chart h hn).F A = f A := congrArg f (T.ih6 _ le_rfl _ ha)

include h hn in
theorem route (lower : 208 ≤ n) (eq : ∀ A, D.can A = ((chart h hn).eval A).val) :
    Route T D (chart h hn) 44 := by
  refine ⟨h.selected,eq,fun _ hA => safe_core hA,?_,?_,?_,?_,h.output,?_,?_⟩
  · intro Z
    exact (chart_F h hn _ (T.toTower.can_mem k le_rfl Z)).symm
  · intro G V Y Z b root pv len a b' ins
    rw [chart_F h hn _ a.1,chart_F h hn _ b'.1]
    exact congr_insert h hn (widen (p := 41) a (by decide)) (widen (p := 41) b' (by decide))
      ⟨G,V,Y,b,rfl,root,pv,len,ins⟩
  · intro A hA
    change Safe T D A at hA
    have e := (sound h hn (widen hA.1 (by decide))).1
    have ep : (setData T D).toTower.cls (k+1) A =
        (setData T D).toTower.cls (k+1) (T.can k A) :=
      QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _))
    exact e.trans ep.symm
  · intro q
    obtain ⟨A,ha,rfl⟩ := h.onto_core q
    have hb := strip_inv T D (by omega) h.selected (q := 41) ha
    refine ⟨A,chart_F h hn _ ha.1,h.prefixes _ ha,h.prefixes _ hb,?_⟩
    rw [chart_F h hn _ hb.1]
    exact h.inverse _ (widen (p := 41) ha (by decide))
  · intro A ha fit
    rw [chart_F h hn _ ha]
    exact h.small A ha fit
  · rintro A ha _ ⟨X,hX,U,hin,e⟩ ne
    obtain ⟨old,fit⟩ := h.output ⟨X,hX⟩
    obtain ⟨L,V,R,shape,fl,fv,fr⟩ := subshape T D (by omega) h.selected old hin fit
    obtain ⟨Z,hz,ze,nz⟩ := trim T D lower h.selected ha (e.trans shape) fl fv fr ne
    obtain ⟨B,hb,eB⟩ := h.onto_core (f Z)
    refine ⟨B,h.prefixes _ hb,?_,?_⟩
    · have ea := (sound h hn hz).1
      have eb := (sound h hn (A:=B) (widen (p := 41) hb (by decide))).1
      rw [eB] at eb
      exact ze.trans (ea.symm.trans eb)
    · rw [chart_F h hn _ hb.1,eB]
      exact (sound h hn hz).2.mp nz

theorem canonical (h : Data T D f) (hn : 208 ≤ n) (hs : Selection.UpTo T k)
    (eq : ∀ A, D.can A = ((chart h (le_trans (by decide) hn)).eval A).val) :
    Step.Canonical T D :=
  ((route h (le_trans (by decide) hn) hn eq).certify hn hs).canonical (by omega)

/-- Construct the new word map. The old field D.can is ignored. -/
noncomputable def install (h : Data T D f) (hn : 124 ≤ n) : RankData m :=
  {D with can := fun W => ((chart h hn).eval W).val}

theorem install_data (h : Data T D f) (hn : 124 ≤ n) :
    Data T (install h hn) f :=
  ⟨⟨h.selected,h.const,h.inverse,h.common,h.prefixes,h.append,h.right_rep,h.trajectory⟩,h.output,h.small⟩

/-- Criterion involving only the word choice, local paths, and the old tower. -/
theorem construct (h : Data T D f) (hn : 208 ≤ n) (hs : Selection.UpTo T k) :
    Step.Canonical T (install h (le_trans (by decide) hn)) :=
  canonical (install_data h (le_trans (by decide) hn)) hn hs (fun _ => rfl)

end Burnside253.Paths
end

-- Burnside253/WordStep
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Geometric conditions involving the new set and local word choice.
The table D.can is not used to verify any of them. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open LocalGeometry Action
variable {m n k w d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {f : Wd m → D.Can} {A B : Wd m}

theorem link_of_last (hn : 128 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (e : Move T D 83 A B)
    (a : Last (nextRoots T (by omega)).family n A)
    (b : Last (nextRoots T (by omega)).family n B) : Link T D A B :=
  ⟨e,post_last T D hn sel e.1 a,post_last T D hn sel e.2.1 b⟩

theorem agreement (hn : 208 ≤ n) (hs : Selection.UpTo T k)
    (h : Data T D f) (ha : Strip T D 83 A) :
    (install h (le_trans (by decide) hn)).can A = (f A).val := by
  have can := construct h hn hs
  have e := (sound h (le_trans (by decide) hn) ha).1
  have eq := (can.ih8 A (f A).val).mp (QuotientGroup.eq.mp e.symm)
  exact eq.trans (can.ih6 _ (f A).property)

theorem bounded_strip (hw : 2*w ≤ n+83) (hA : A ∈ T.Can k)
    (hb : Bounded (setData T D).toTower (k+1) w A) : Strip T D 83 A := by
  refine ⟨hA,?_⟩
  intro a ha u hu fu
  rw [← rt_eq T D] at ha
  have b := hb a u ha fu hu
  have l := Nat.mul_le_mul_right a.length hw
  rw [Nat.mul_assoc] at l
  omega

variable (T D f)

/-- The data for a product are six words. Only membership of the
repaired product in D.Can needs to be proved. -/
structure Repairs : Prop where
  product : ∀ A B, A ∈ D.Can → B ∈ D.Can →
    let t := D.dec A B
    CanTriAt n 10 (setData T D).Rel (k+1) (k+1) t.D₁ t.D₂ t.D₃ ∧
    A = t.A' ++ t.D₁ ++ t.X ∧ B = FreeGroup.invRev t.X ++ t.D₂ ++ t.B' ∧
    FreeGroup.reduce (A ++ B) = (t.A' ++ t.D₁) ++ (t.D₂ ++ t.B') ∧
    t.A' ++ t.D₃ ++ t.B' ∈ D.Can
  pre : ∀ A P, A ∈ D.Can → P <+: A →
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ X++V ∈ D.Can
  splice : ∀ a : Wd m, Primitive a → CycRed a →
    (∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j) →
    (∀ L₁ R₁ L₂ R₂ : Wd m,
      L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ D.Can →
      L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can →
      L₁ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can) ∧
    (∀ L R : Wd m, L ++ (List.replicate 10 a).flatten ++ R ∈ D.Can →
      L ++ (List.replicate 11 a).flatten ++ R ∈ D.Can)

structure Setup : Prop extends Data T D f, Repairs T D

structure WordStep (w : ℕ) : Prop extends Setup T D f where
  occurs : Inside.Occurs (setData T D).toTower k w

variable {T D f}

theorem Setup.through (hn : 208 ≤ n) (hs : Selection.UpTo T k)
    (h : Setup T D f) :
    Step.Through12 T (install h.toData (le_trans (by decide) hn)) := by
  let E := install h.toData (le_trans (by decide) hn)
  have can : Step.Canonical T E := construct h.toData hn hs
  let Z := (setData T D).toTower
  have fixed {X Y : Wd m} (hy : Y ∈ D.Can)
      (e : Z.cls (k+1) X = Z.cls (k+1) Y) : E.can X = Y :=
    ((can.ih8 X Y).mp (QuotientGroup.eq.mp e)).trans (can.ih6 Y hy)
  refine ⟨can,?_,?_,?_⟩
  · intro A B ha hb
    obtain ⟨tri,ea,eb,red,out⟩ := h.product A B ha hb
    refine ⟨tri,ea,eb,red,fixed out ?_⟩
    have eq := Z.triAt_cls tri
    change Z.cls (k+1) (A++B) = Z.cls (k+1) ((D.dec A B).A'++(D.dec A B).D₃++(D.dec A B).B')
    generalize D.dec A B = t at ea eb eq ⊢
    rw [ea,eb]
    simp only [Z.cls_append,Z.cls_invRev,← eq]
    group
  · intro a _ _ _ _ ha hc fresh u v
    obtain ⟨cross,extend⟩ := h.splice a ha hc fresh
    exact splice10 D.Can a cross extend u v
  · intro A P ha hp
    obtain ⟨X,U,V,tri,e,hv⟩ := h.pre _ _ ha hp
    refine ⟨X,U,V,tri,e,fixed hv ?_⟩
    have eq := Z.triAt_cls tri
    rw [Z.cls_nil,mul_one] at eq
    rw [e,Z.cls_append,Z.cls_append,eq]

theorem WordStep.input (hn : 208 ≤ n) (p : Step.Parameters n w d) (hs : Selection.UpTo T k)
    (h : WordStep T D f w) :
    Inside.Input T (install h.toData (le_trans (by decide) p.lower)) w := by
  let E := install h.toData (le_trans (by decide) p.lower)
  have through : Step.Through12 T E := h.toSetup.through hn hs
  refine ⟨through,(Inside.iff_period p T E through).mpr
    ((Inside.occurrence_iff_period p T E through).mp ?_)⟩
  intro a L U ha ne hyp
  rw [setData_can_of_le T E le_rfl] at hyp
  apply h.occurs a L U ha ne
  rw [setData_can_of_le T D le_rfl]
  exact hyp

def Words (n w : ℕ) : Prop :=
  ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)), Selection.UpTo T (j+1) →
    ∃ (D : RankData 2) (f : Wd 2 → D.Can), WordStep T D f w

theorem from_words (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : Words n ((n+83)/2)) : Infinite (Burnside 2 n) := by
  apply Inside.odd_family (by omega) ho
  intro j T hs
  obtain ⟨D,f,step⟩ := h j T hs
  have p : Step.Parameters n ((n+83)/2) ((n-83)/2) := by constructor <;> omega
  exact ⟨_,step.input hn p hs⟩

theorem words253 (h : Words 253 168) : Infinite (Burnside 2 253) :=
  from_words (by decide) (by decide) h

theorem words235 (h : Words 235 159) : Infinite (Burnside 2 235) :=
  from_words (by decide) (by decide) h

theorem words233 (h : Words 233 158) : Infinite (Burnside 2 233) :=
  from_words (by decide) (by decide) h

theorem words231 (h : Words 231 157) : Infinite (Burnside 2 231) :=
  from_words (by decide) (by decide) h

end Burnside253.Paths
end

-- Burnside253/DiamondCore
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # Two commuting insertions, including overlapping source readings

The left insertion is based at the beginning of its reading, the
right insertion at the end. Their actions on the old quotient are
multiplication on opposite sides. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
variable {a a' b b' L U R S P V Q W U' R' S' P' V' W' A B M : Wd m}

namespace Diamond

theorem atStart (ha : Selection.Root T k a) (ha' : Selection.Root T k a')
    (whole : U++S = (List.replicate n a).flatten)
    (whole' : U'++S' = (List.replicate n a').flatten)
    (len : 11*a.length ≤ U.length) (keep : U.take (11*a.length) <+: U') :
    U++S = U'++S' := by
  have pre : U.take (11*a.length) <+: (List.replicate n a).flatten :=
    (List.take_prefix _ _).trans ⟨S,whole⟩
  have pre' : U.take (11*a.length) <+: (List.replicate n a').flatten :=
    keep.trans ⟨S',whole'⟩
  rw [whole,whole',coincident ha ha' pre pre' (by rw [List.length_take];omega)]

/-- The phase at the right endpoint is the rotation through V.length.
Its inverse begins with the inverse of any retained suffix of V. -/
theorem atEnd (hn : 1 ≤ n) (hb : Selection.Root T k b) (hb' : Selection.Root T k b')
    (whole : V++W = (List.replicate n b).flatten)
    (whole' : V'++W' = (List.replicate n b').flatten)
    (len : 11*b.length ≤ V.length) (keep : V.drop (V.length-11*b.length) <:+ V') :
    W++V = W'++V' := by
  have phase {v w c : Wd m} (hc : Selection.Root T k c)
      (e : v++w = (List.replicate n c).flatten) :
      FreeGroup.invRev (w++v) =
        (List.replicate n (FreeGroup.invRev (c.rotate v.length))).flatten := by
    rw [← S41.invRev_pow,← L515.pow_rotate hc.prim.length_pos,← e,
      List.rotate_append_length_eq]
  have eq := phase hb whole
  have eq' := phase hb' whole'
  let Z := V.drop (V.length-11*b.length)
  have pre : FreeGroup.invRev Z <+:
      (List.replicate n (FreeGroup.invRev (b.rotate V.length))).flatten := by
    rw [← eq]
    exact prefix_invRev_of_suffix ((List.drop_suffix _ _).trans (List.suffix_append _ _))
  have pre' : FreeGroup.invRev Z <+:
      (List.replicate n (FreeGroup.invRev (b'.rotate V'.length))).flatten := by
    rw [← eq']
    exact prefix_invRev_of_suffix (keep.trans (List.suffix_append _ _))
  have same := coincident ((hb.rotate hn le_rfl V.length).inverse le_rfl)
    ((hb'.rotate hn le_rfl V'.length).inverse le_rfl) pre pre'
    (by unfold Z;rw [FreeGroup.invRev_length,List.length_rotate,FreeGroup.invRev_length,
      List.length_drop];omega)
  rw [same] at eq
  have h := congrArg FreeGroup.invRev (eq.trans eq'.symm)
  simpa only [FreeGroup.invRev_invRev] using h

theorem leftClass (T : TowerFull m n 10 0 (k : ℕ∞))
    (L U R S : Wd m) :
    T.toTower.cls k (T.can k (L++FreeGroup.invRev S++R)) =
      (T.toTower.cls k L * (T.toTower.cls k (U++S))⁻¹ * (T.toTower.cls k L)⁻¹) *
        T.toTower.cls k (L++U++R) := by
  rw [T.toTower.cls_can le_rfl]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

theorem rightClass (T : TowerFull m n 10 0 (k : ℕ∞))
    (P V Q W : Wd m) :
    T.toTower.cls k (T.can k (P++FreeGroup.invRev W++Q)) =
      T.toTower.cls k (P++V++Q) *
        ((T.toTower.cls k Q)⁻¹ * (T.toTower.cls k (W++V))⁻¹ * T.toTower.cls k Q) := by
  rw [T.toTower.cls_can le_rfl]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

theorem commute (same : L++U++R = P++V++Q)
    (afterLeft : T.can k (L++FreeGroup.invRev S++R) = P'++V'++Q)
    (afterRight : T.can k (P++FreeGroup.invRev W++Q) = L++U'++R')
    (left : U++S = U'++S') (right : W++V = W'++V') :
    T.can k (P'++FreeGroup.invRev W'++Q) = T.can k (L++FreeGroup.invRev S'++R') := by
  apply (T.toTower.cls_eq_iff le_rfl).mp
  have e := rightClass T P' V' Q W'
  have f := leftClass T L U' R' S'
  rw [← afterLeft,← right,leftClass T L U R S,same] at e
  rw [← afterRight,← left,rightClass T P V Q W] at f
  rw [T.toTower.cls_can le_rfl] at e f
  exact e.trans ((mul_assoc _ _ _).trans f.symm)

end Diamond

end Burnside253.Paths
end
