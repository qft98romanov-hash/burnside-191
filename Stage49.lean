module
public import Foundations
public import Stage04
public import Stage19
public import Stage21
public import Stage32
public import Stage33
public import Stage36
public import Stage43

@[expose] public section

-- Burnside253/Advance/Direct
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Direct
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c
variable {α : Type*}

private theorem strip {A : List α} (ha : A ≠ []) (Z : List α) :
    ∃ j Q, Z = (List.replicate j A).flatten ++ Q ∧ ¬ A <+: Q := by
  by_cases e : A <+: Z
  · obtain ⟨W,hW⟩ := e
    have smaller : W.length < Z.length := by
      rw [← hW,List.length_append]
      have := List.length_pos_iff.mpr ha
      omega
    obtain ⟨j,Q,e,h⟩ := strip ha W
    exact ⟨j+1,Q,by rw [← hW,e,List.replicate_succ,List.flatten_cons,List.append_assoc],h⟩
  · exact ⟨0,Z,by simp,e⟩
termination_by Z.length

private theorem segment {X Y W P D Q : List α} (h : P ++ D ++ Q = X ++ Y ++ W)
    (l : X.length ≤ P.length) (r : W.length ≤ Q.length) : D <:+: Y := by
  have pre : X <+: P ++ D ++ Q := by rw [h,List.append_assoc]; exact List.prefix_append _ _
  have pre' : P <+: P ++ D ++ Q := by rw [List.append_assoc]; exact List.prefix_append _ _
  obtain ⟨F,eq⟩ := List.prefix_of_prefix_length_le pre pre' l
  have suf : W <:+ P ++ D ++ Q := by rw [h]; exact List.suffix_append _ _
  obtain ⟨G,eq'⟩ := List.suffix_of_suffix_length_le suf (List.suffix_append _ _) r
  refine ⟨F,G,?_⟩
  rw [← eq,← eq'] at h
  rw [← List.append_assoc] at h
  have e := List.append_cancel_right h
  simp only [List.append_assoc] at e ⊢
  exact List.append_cancel_left e

/-- The growth of a long power by 2τ+1 copies forces τ literal copies
either in the triangle side or in the unchanged right factor. -/
theorem extract {A P Z X D B : List α} {τ : ℕ} (ha : A ≠ [])
    (pre : X <+: P ++ Z)
    (out : P ++ (List.replicate (2*τ+1) A).flatten ++ Z = X ++ D ++ B) :
    (List.replicate τ A).flatten <:+: D ∨ (List.replicate τ A).flatten <:+: B := by
  obtain ⟨j,Q,rfl,stop⟩ := strip ha Z
  let H := P ++ (List.replicate j A).flatten
  let V := (List.replicate τ A).flatten
  change X <+: P ++ ((List.replicate j A).flatten ++ Q) at pre
  rw [← List.append_assoc] at pre
  change X <+: H ++ Q at pre
  have eq : H ++ A ++ V ++ (V ++ Q) = X ++ D ++ B := by
    rw [←out]
    have move : (List.replicate (2*τ+1) A).flatten ++ (List.replicate j A).flatten =
        (List.replicate j A).flatten ++ (List.replicate (2*τ+1) A).flatten := by
      rw [←flatten_replicate_add,←flatten_replicate_add,Nat.add_comm (2*τ+1)]
    unfold H V
    conv_rhs => rw [List.append_assoc,← List.append_assoc _ _ Q,move,
      List.replicate_succ,List.flatten_cons,show 2*τ=τ+τ by omega,flatten_replicate_add]
    simp only [List.append_assoc]
  by_cases big : (V ++ Q).length ≤ B.length
  · right
    have h : B <:+ H ++ A ++ V ++ (V ++ Q) := by rw [eq];exact List.suffix_append _ _
    exact (List.prefix_append V Q).isInfix.trans
      (List.suffix_of_suffix_length_le (List.suffix_append _ _) h big).isInfix
  left
  apply segment eq _ (by omega)
  by_contra! bad
  have h : X <+: H ++ A ++ V ++ (V ++ Q) := by
    rw [eq,List.append_assoc]; exact List.prefix_append _ _
  have a : H ++ A <+: H ++ A ++ V ++ (V ++ Q) := by
    rw [List.append_assoc (H ++ A)]; exact List.prefix_append _ _
  obtain ⟨W,hW⟩ := (List.prefix_of_prefix_length_le a h bad.le).trans pre
  rw [List.append_assoc] at hW
  exact stop ⟨W,List.append_cancel_left hW⟩

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ⊤)

/-- At rank i, a primitive period witnessing the eventual powers of U
can be read off a single canonical word of exponent 2τ+1. -/
theorem witness (i : ℕ) (U : Wd m) (hn : FreeGroup.mk U ^ n ∉ T.toTower.N i) :
    ∃ A a : Wd m, ∃ k : ℕ, Conj (T.toTower.N i) U A ∧ Primitive a ∧
      A = (List.replicate k a).flatten ∧
      (List.replicate τ a).flatten <:+: T.can i (List.replicate (2*τ+1) U).flatten := by
  obtain ⟨K,M,W,Z,A,hK,disp,conj⟩ := T.ih13 i le_top U hn
  have hc : Conj (T.toTower.N i) U A := conj
  have ha : FreeGroup.mk A ^ n ∉ T.toTower.N i := fun h => hn (conj_pow_mem hc h)
  have ne := ne_nil_of_pow_not_mem ha
  obtain ⟨a,k,hp,hk,he⟩ := S41.exists_primitive_root _ A le_rfl ne
  refine ⟨A,a,k,hc,hp,he,?_⟩
  let b := 2*τ+1
  obtain ⟨X,D₁,D₂,D₃,B,Y,tri,hX,hB,-,prod⟩ := T.toTower.ih10_exists (rk_top i)
    (T.toTower.can_mem i le_top (List.replicate M U).flatten)
    (T.toTower.can_mem i le_top (List.replicate b U).flatten)
  rw [T.toTower.can_append_can (rk_top i),←flatten_replicate_add,disp _ (by omega),
    show M+b-K=M-K+b by omega,flatten_replicate_add,←List.append_assoc W] at prod
  rw [disp M le_rfl] at hX
  have pre : X <+: W ++ (List.replicate (M-K) A).flatten ++ Z :=
    ⟨D₁++Y, by rw [hX,List.append_assoc]⟩
  have sub : (List.replicate τ a).flatten <+: (List.replicate τ A).flatten := by
    rw [he,S41.pow_mul]
    exact S41.pow_prefix_pow _ (Nat.le_mul_of_pos_right _ hk)
  rcases extract ne pre prod with hD|h
  · have f := tri.2.2.1.2
    exfalso
    apply f a hp _ (sub.isInfix.trans hD)
    intro j _ hj mem
    apply ha
    rw [he]
    exact pow_mem_of_root (by omega) mem
  · change (List.replicate τ a).flatten <:+: T.can i (List.replicate b U).flatten
    rw [hB]
    exact (sub.isInfix.trans h).trans List.infix_append_right

/-- It is enough that the canonical (2τ+1)-st power be permanent from
one rank onwards. No transfer of the eventual periods is needed. -/
theorem power (hτ : 2 ≤ τ) (hn : 1 ≤ n)
    (spec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r)
    (U : Wd m) (i : ℕ)
    (fixed : ∀ j, T.can i (List.replicate (2*τ+1) U).flatten ∈ T.Can j) :
    ∃ r, FreeGroup.mk U ^ n ∈ T.toTower.N r := by
  by_cases done : FreeGroup.mk U ^ n ∈ T.toTower.N i
  · exact ⟨i,done⟩
  obtain ⟨A,a,k,hc,hp,he,hit⟩ := witness T i U done
  obtain ⟨r,hr⟩ := T.lemma_8_5 spec hτ hn a hp (fun j => ⟨_,fixed j,hit⟩)
  refine ⟨max i r,conj_pow_mem (conj_mono (T.toTower.N_mono (Nat.le_max_left i r)) hc) ?_⟩
  rw [he]
  exact pow_mem_of_root (Nat.le_max_right i r) hr

#print axioms Burnside253.Direct.power
end Burnside253.Direct
end

-- Burnside253/Advance/Uniform
section
-- SPDX-License-Identifier: GPL-3.0-only
-- Adapted from Burnside253.Limit and BurnsideOdd.Tower.



namespace Burnside253.Direct
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c
variable {m n τ : ℕ} (T : TowerFull m n τ 0 ⊤)

/-- A word surviving rank i is retained at rank i+1 whenever every new
root occurs with relative length at most q/2. -/
def Retains (q : ℕ) : Prop :=
  ∀ i A, A ∈ T.Can i →
    (∀ a u, a ∈ Rt T.toTower (i+1) → FracPower a u → u <:+: A →
      2*u.length ≤ q*a.length) → A ∈ T.Can (i+1)

theorem ordinary (hn : 12*τ+5 ≤ n) : Retains T (2*τ+1) := by
  intro i A hA bd
  apply T.ih4 i le_top _ hA
  intro a u ha hu h
  have b := bd a u ha hu h
  have z := Nat.mul_le_mul_right a.length hn
  have e : (12*τ+5)*a.length = (2*τ+1)*a.length + (10*τ+4)*a.length := by ring
  omega

variable {T} (keep : Retains T (2*τ+1)) (ht : 3 ≤ τ)
include keep ht
theorem of_cubeFree {A : Wd m} (hr : FreeGroup.IsReduced A) (hc : CubeFree A)
    (i : ℕ) : A ∈ T.Can i := by
  induction i with
  | zero =>
    rw [T.ih1_zero]
    exact ⟨A, by rw [T.can_zero, hr.reduce_eq]⟩
  | succ i ih =>
    apply keep i A ih
    intro a u ha hf hu
    have hp := (rt_prim T.toTower (T.toTower.ih3At (by omega : 1 ≤ i+1) le_top) _ ha).length_pos
    by_contra! bad
    have := Nat.mul_le_mul_right a.length (show 6 ≤ 2*τ+1 by omega)
    obtain ⟨d, hd, hd3⟩ := Tower.fracPower_cube hp hf (by omega)
    exact hc d hd (hd3.trans hu)

omit keep ht in
theorem large_roots (T : TowerFull m n τ 0 ⊤) (L : ℕ) :
    ∃ r, ∀ j, r ≤ j → ∀ a ∈ Rt T.toTower (j+1), L < a.length := by
  obtain ⟨r, hr⟩ := S8b.exists_bound (List.finite_length_le (Fin m × Bool) L)
    (fun b k => ∀ j, (List.replicate n b).flatten ∈ T.Rel j → j ≤ k)
    (by
      intro b _
      by_cases h : ∃ j₀, (List.replicate n b).flatten ∈ T.Rel j₀
      · obtain ⟨j₀, hj₀⟩ := h
        refine ⟨j₀, fun j hj => ?_⟩
        by_contra hlt
        exact Set.disjoint_left.mp (T.ih3_disj j j₀ le_top le_top (by omega)) hj hj₀
      · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ h⟩)
  refine ⟨r, fun j hj a ha => ?_⟩
  by_contra! hs
  obtain ⟨k,hk,h⟩ := hr a hs
  have := h (j+1) ha
  omega

/- The two fixed outer words eventually have total length below half a
period of any new root. The triangle contributes fewer than τ periods. -/
omit ht in
theorem stable_product {A B : Wd m} (hA : ∀ i, A ∈ T.Can i) (hB : ∀ i, B ∈ T.Can i) :
    ∃ r, T.toTower.Stable (A ++ B) r := by
  obtain ⟨r,hr⟩ := large_roots T (2*(A.length+B.length))
  refine ⟨r, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have h3 := T.toTower.ih3At (by omega : 1 ≤ j+1) le_top
    obtain ⟨L,D₁,D₂,D₃,R,Z,tri,hX,hY,-,h⟩ :=
      T.toTower.ih10_exists (rk_top j) (hA j) (hB j)
    have f := (T.toTower.sideFree_zero j h3 _ _ _ tri).2.2
    have mem : T.can j (A ++ B) ∈ T.Can (j+1) := by
      apply keep j _ (T.toTower.can_mem j le_top _)
      intro a u ha hu sub
      have big := hr j hj a ha
      rw [h] at sub
      have bD := Sec72.Free.bnd (rt_rot T.toTower h3) ha ((tfree_iff T.toTower j D₃).mp f)
      have l : L.length ≤ A.length := by rw [hX]; simp
      have t : R.length ≤ B.length := by rw [hY]; simp; omega
      obtain ⟨U,V,e,p,q⟩ := infix_append_split sub
      obtain ⟨X,Y,e',p',q'⟩ := infix_append_split p
      have uY : Y <:+: u := by rw [e,e']; exact ⟨X,V,rfl⟩
      have by' := bD Y q' (S44.frac_infix hu uY)
      have eq : (2*τ+1)*a.length = 2*(τ*a.length)+a.length := by ring
      have := p'.length_le
      have := q.length_le
      rw [e,e',List.length_append,List.length_append]
      omega
    rw [T.can_succ j le_top, T.ih6 (j+1) le_top _ mem, ih]

theorem stabilize :
    ∀ A : Wd m, ∃ r, T.toTower.Stable A r := by
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    refine ⟨0, T.toTower.stable_of_can_mem (fun i => ?_)⟩
    rw [T.can_zero, FreeGroup.IsReduced.nil.reduce_eq]
    exact of_cubeFree keep ht FreeGroup.IsReduced.nil
      (Tower.cubeFree_of_length_lt (by simp)) i
  | append_singleton A x ih =>
    obtain ⟨s, hs⟩ := ih
    have hA1 := T.toTower.stable_mem hs
    have hx : ∀ i, [x] ∈ T.Can i := fun i =>
      of_cubeFree keep ht FreeGroup.IsReduced.singleton (Tower.cubeFree_of_length_lt (by simp))
        i
    obtain ⟨r₀, hr₀⟩ := stable_product keep hA1 hx
    have key : ∀ i, s ≤ i → T.can i (A ++ [x]) = T.can i (T.can s A ++ [x]) := by
      intro i hi
      rw [← T.toTower.can_append_left (rk_top i) A [x], hs i hi]
    refine ⟨max r₀ s, ?_⟩
    intro i hi
    rw [key i (by omega), key (max r₀ s) (Nat.le_max_right _ _), hr₀ i (by omega),
      hr₀ (max r₀ s) (Nat.le_max_left _ _)]

variable (hn : 1 ≤ n)
include hn

theorem closure (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) : T.toTower.Prop86 := by
  intro g
  obtain ⟨i,hi⟩ := stabilize keep ht (List.replicate (2*τ+1) g.toWord).flatten
  simpa only [FreeGroup.mk_toWord] using power T (by omega) hn hspec g.toWord i (T.toTower.stable_mem hi)

set_option maxRecDepth 4096 in
/-- Equality (17.J), both inclusions. -/
theorem kernel_union (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) :
    T.toTower.K = Subgroup.normalClosure (powers m n) := by
  apply le_antisymm
  · rintro g ⟨j,hg⟩
    change g ∈ relN T.Rel j at hg
    suffices hle : relN T.Rel j ≤ Subgroup.normalClosure (powers m n) from hle hg
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨w,⟨k,_,hw⟩,rfl⟩
    cases k with
    | zero =>
      rw [T.ih3_zero] at hw
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact one_mem _
    | succ k =>
      obtain ⟨a,_,_,rfl⟩ := T.ih3_pow _ le_top (by omega) _ hw
      exact Subgroup.subset_normalClosure ⟨_, Tower.mk_flatten_replicate n a⟩
  · apply Subgroup.normalClosure_le_normal
    intro g hg
    obtain ⟨w,hw⟩ := (show ∃ w : FreeGroup (Fin m), g = w ^ n from hg)
    rw [hw]
    exact closure keep ht hn hspec w

open Tower in
theorem infinite (hm : 2 ≤ m) (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) :
    Infinite (Burnside m n) := by
  apply Infinite.of_injective
    (fun k : ℕ => (QuotientGroup.mk (FreeGroup.mk (posWord (m := m) hm (tmWord k))) :
      Burnside m n))
  intro k l h
  have h1 : (FreeGroup.mk (posWord (m := m) hm (tmWord k)))⁻¹ *
      FreeGroup.mk (posWord (m := m) hm (tmWord l)) ∈ Subgroup.normalClosure (powers m n) :=
    QuotientGroup.eq.mp h
  have hle : Subgroup.normalClosure (powers m n) ≤ T.toTower.K := by
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨x, rfl⟩
    exact closure keep ht hn hspec x
  obtain ⟨r, hr⟩ := hle h1
  have h2 := (T.ih8 r le_top _ _).mp hr
  have hk := of_cubeFree keep ht (posWord_isReduced hm (tmWord k))
    (posWord_cubeFree hm (tmWord_cubeFree k)) r
  have hl := of_cubeFree keep ht (posWord_isReduced hm (tmWord l))
    (posWord_cubeFree hm (tmWord_cubeFree l)) r
  rw [T.ih6 r le_top _ hk, T.ih6 r le_top _ hl] at h2
  have h3 := posWord_injective hm h2
  have h4 := congrArg List.length h3
  simpa [tmWord_length] using h4


omit keep hn in
theorem infinite_of_tower (T : TowerFull m n τ 0 ⊤) (low : 12*τ+5 ≤ n) (hm : 2 ≤ m)
    (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) : Infinite (Burnside m n) :=
  infinite (ordinary T low) ht (by omega) hm hspec

end Burnside253.Direct

namespace Burnside253.Direct
open BurnsideOdd

/-- The initial condition used by the preferred representatives of the
original construction. No existence of such a tower is asserted here. -/
theorem of_short {m n τ : ℕ} (T : TowerFull m n τ 0 ⊤) (ht : 3 ≤ τ)
    (low : 2*τ+45 ≤ n) (hm : 2 ≤ m)
    (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) (short : Retains T (n-44)) :
    Infinite (Burnside m n) := by
  apply infinite (T:=T) _ ht (by omega) hm hspec
  intro i A hA bd
  apply short i A hA
  intro a u ha hf hu
  exact (bd a u ha hf hu).trans (Nat.mul_le_mul_right _ (by omega))

theorem at99 (T : TowerFull 2 99 10 0 ⊤)
    (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) (keep : Retains T 21) :
    Infinite (Burnside 2 99) := infinite keep (by decide) (by decide) (by decide) hspec

theorem at65 (T : TowerFull 2 65 10 0 ⊤)
    (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) (keep : Retains T 21) :
    Infinite (Burnside 2 65) := infinite keep (by decide) (by decide) (by decide) hspec

#print axioms Burnside253.Direct.infinite_of_tower
#print axioms Burnside253.Direct.kernel_union
#print axioms Burnside253.Direct.of_short
#print axioms Burnside253.Direct.at99
#print axioms Burnside253.Direct.at65
end Burnside253.Direct
end

-- Burnside253/Words201
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Separation and explicit binary families. The only group-theoretic input
    in this module is a completed tower with the indicated selection rule.
    No infinitude theorem is used. -/
namespace Burnside253.Binary
open BurnsideOdd
variable {n : ℕ}

def Avoids43 (w : Wd 2) : Prop :=
  ∀ v : Wd 2, v ≠ [] → ¬ (List.replicate 43 v).flatten <:+: w

theorem canonical43 (T : TowerFull 2 n 10 0 ⊤) (hn : 191 ≤ n) {w : Wd 2}
    (hw : FreeGroup.IsReduced w) (free : Avoids43 w) (i : ℕ) : w ∈ T.Can i := by
  induction i with
  | zero =>
    rw [T.ih1_zero]
    exact ⟨w, by rw [T.can_zero, hw.reduce_eq]⟩
  | succ i ih =>
    apply T.ih4 i le_top w ih
    intro a u _ fr sub
    have hi := Nat.mul_le_mul_right a.length hn
    by_cases hz : a.length = 0
    · obtain ⟨j,h⟩ := fr
      have le := h.length_le
      rw [length_flatten_replicate, hz, Nat.mul_zero] at le
      rw [hz]
      omega
    have lt : u.length < 43*a.length := by
      by_contra! ge
      have pr := (List.take_prefix (43*a.length) u).isInfix
      have len : (u.take (43*a.length)).length = 43*a.length := by
        rw [List.length_take, min_eq_left ge]
      obtain ⟨j,eq⟩ := Sec72.eq_rotate_pow_of_frac (Sec72.fracPower_infix fr pr) len
      have hit := pr.trans sub
      rw [eq] at hit
      exact free (a.rotate j) (by intro h; apply hz; rw [← List.length_rotate (n:=j), h];rfl) hit
    omega

def image (n : ℕ) (w : Wd 2) : Burnside 2 n := QuotientGroup.mk (FreeGroup.mk w)

theorem separate (T : TowerFull 2 n 10 0 ⊤) (hn : 191 ≤ n)
    (spec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r)
    {u v : Wd 2} (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v)
    (fu : Avoids43 u) (fv : Avoids43 v) (eq : image n u = image n v) : u = v := by
  have h : (FreeGroup.mk u)⁻¹ * FreeGroup.mk v ∈ Subgroup.normalClosure (powers 2 n) :=
    QuotientGroup.eq.mp eq
  rw [← kernel_union T (by omega) spec] at h
  obtain ⟨r,hr⟩ := h
  have e := (T.ih8 r le_top u v).mp hr
  rwa [T.ih6 r le_top _ (canonical43 T hn hu fu r),
    T.ih6 r le_top _ (canonical43 T hn hv fv r)] at e

/-- The first generator carries a fixed cube-free sequence.
    All signs at the second generator are free. -/
def weave : List Bool → List Bool → Wd 2
  | a :: x, b :: y => (0,a) :: (1,b) :: weave x y
  | _, _ => []

def signs (i : Fin 2) (w : Wd 2) : List Bool :=
  w.filterMap (fun c => if c.1 = i then some c.2 else none)

def word (s : List Bool) := weave (tmWord s.length) s

theorem recover {x y : List Bool} (eq : x.length = y.length) :
    signs 0 (weave x y) = x ∧ signs 1 (weave x y) = y ∧ (weave x y).length = 2*y.length := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [weave,signs]
  | cons a x ih =>
    cases y with
    | nil => simp at eq
    | cons b y =>
      obtain ⟨hx,hy,hl⟩ := ih (y:=y) (by simpa using eq)
      unfold signs at *
      simp [weave,hx,hy,hl, Nat.mul_add]

def Alternating (w : Wd 2) := w.IsChain (fun a b => a.1 ≠ b.1)

theorem weave_alternates (x y : List Bool) : Alternating (weave x y) := by
  unfold Alternating
  induction x generalizing y with
  | nil => simp [weave]
  | cons a x ih =>
    cases y with
    | nil => simp [weave]
    | cons b y =>
      have h := ih y
      cases x <;> cases y <;> simp_all [weave, List.isChain_cons_cons]

theorem alternating_reduced {w : Wd 2} (ha : Alternating w) : FreeGroup.IsReduced w := by
  unfold Alternating at ha
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    cases w with
    | nil => exact .singleton
    | cons b w =>
      obtain ⟨ne,h⟩ := List.isChain_cons_cons.mp ha
      exact FreeGroup.isReduced_cons_cons.mpr ⟨fun e => (ne e).elim, ih h⟩

theorem signs_cube {w : Wd 2} (ha : Alternating w) (free : CubeFree (signs 0 w)) :
    CubeFree w := by
  intro u ne h
  have nz : signs 0 u ≠ [] := by
    have mono := List.IsChain.infix ha h
    cases u with
    | nil => exact (ne rfl).elim
    | cons a u =>
      cases u with
      | nil =>
        have v : a.1 ≠ a.1 := (List.isChain_cons_cons.mp mono).1
        exact (v rfl).elim
      | cons b u =>
        have v : a.1 ≠ b.1 := (List.isChain_cons_cons.mp mono).1
        have ab : a.1 = 0 ∨ b.1 = 0 := by omega
        by_cases h : a.1 = 0
        · simp [signs,h]
        · simp [signs,h,ab.resolve_left h]
  apply free (signs 0 u) nz
  have hit := List.IsInfix.filterMap (fun c : Fin 2 × Bool => if c.1 = 0 then some c.2 else none) h
  simpa only [signs,List.filterMap_append] using hit

theorem cube_avoids43 {w : Wd 2} (hf : CubeFree w) : Avoids43 w := by
  intro u ne h
  have e : (List.replicate 3 u).flatten = u ++ u ++ u := by simp [List.replicate_succ]
  apply hf u ne
  rw [← e]
  exact (S41.pow_prefix_pow u (by decide : 3 ≤ 43)).isInfix.trans h

theorem properties (s : List Bool) :
    FreeGroup.IsReduced (word s) ∧ Avoids43 (word s) ∧ signs 1 (word s) = s ∧
    (word s).length = 2*s.length := by
  have alt := weave_alternates (tmWord s.length) s
  obtain ⟨first,second,len⟩ := recover (y:=s) (tmWord_length s.length)
  exact ⟨alternating_reduced alt, cube_avoids43 (signs_cube alt (first ▸ tmWord_cubeFree s.length)),
    second,len⟩

end Burnside253.Binary
end

-- Burnside253/Advance/Retain
section
-- SPDX-License-Identifier: GPL-3.0-only
-- Adapted from Burnside253.Global, Burnside253.Words201 and Burnside253.Seed.




namespace Burnside253.Direct
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.Ind LocalGeometry
variable {m n i τ k w d q : ℕ} {R : ℕ∞}

def Last (U : TowerFull m n τ 0 R) (q j : ℕ) : Prop :=
  ∀ i, i+1=j → ∀ A, A ∈ U.Can i → Fits (Rt U.toTower (i+1)) q A → A ∈ U.Can (i+1)

theorem seed {U : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)}
    (hs : U.toTower.RelSpecUpTo 1) (nf : ∀ W, W ∈ U.Can 1 ↔ First.NF n W)
    (hn : q < n) : Last U q 1 := by
  rintro i e A hA h
  have hi : i = 0 := by omega
  subst i
  refine (nf A).mpr ⟨U.toTower.mem_can_isReduced (rk_mono (Nat.zero_le 1) le_rfl) hA,?_⟩
  intro c k hk
  have hr : [c] ∈ Rt U.toTower 1 := by
    change (List.replicate n [c]).flatten ∈ U.Rel 1
    rw [(hs 1 le_rfl).1 rfl]
    refine ⟨[c],rfl,?_,rfl⟩
    change FreeGroup.IsReduced (_ ++ _)
    rw [List.flatten_replicate_singleton,←List.replicate_add]
    exact First.isReduced_rep _ _
  have fr : FracPower [c] (List.replicate k c) :=
    ⟨k,by rw [List.flatten_replicate_singleton]⟩
  have b := h _ hr _ hk fr
  simp only [List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one] at b
  omega

theorem promote {U : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    (small : ∀ A, Paths.Hub.Short U D A → A ∈ D.Can) :
    Last (setData U D) (n-44) (k+1) := by
  intro i eq
  have : i = k := by omega
  subst i
  rw [rt_eq,setData_Can_succ,setData_Can_of_le U D le_rfl]
  exact fun A hA h => small A ⟨hA,h⟩

theorem last_limit {p : Step.Parameters n w d} {I : Invariant n} (f : Good I 0) (H : Next p I)
    (claim : ∀ k : ℕ, ∀ U : TowerFull 2 n 10 0 (k : ℕ∞), I k U → Last U q k) :
    Retains (limitTower p I f H) q := by
  intro i A hA h
  let u := stages p I f H i
  have e := limit_extends p I f H (i+1)
  have eq := coherent p I f H (i+1) i (by omega : i ≤ i+1)
  have a := (e.can_set_eq (show i < i+1+1 by omega)).trans (eq.can_set_eq (show i < i+1+1 by omega))
  have b := (e.can_set_eq (show i+1 < i+1+1 by omega)).trans (eq.can_set_eq (show i+1 < i+1+1 by omega))
  have c := (e.rel_eq (show i+1 < i+1+1 by omega)).trans (eq.rel_eq (show i+1 < i+1+1 by omega))
  rw [a] at hA
  rw [b]
  apply claim (i+1) u.1 u.2.2 i rfl _ hA
  intro x hx v hv fr
  apply h x v _ fr hv
  change (List.replicate n x).flatten ∈ (limitTower p I f H).Rel (i+1)
  rw [c]
  exact hx

def Avoids (q : ℕ) (w : Wd m) : Prop :=
  ∀ v : Wd m, v ≠ [] → ¬ (List.replicate q v).flatten <:+: w

theorem canonical {T : TowerFull m n τ 0 ⊤} (ret : Retains T q)
    (bound : 2*k ≤ q) {w : Wd m} (hw : FreeGroup.IsReduced w) (free : Avoids k w)
    (i : ℕ) : w ∈ T.Can i := by
  induction i with
  | zero =>
    rw [T.ih1_zero]
    exact ⟨w, by rw [T.can_zero, hw.reduce_eq]⟩
  | succ i ih =>
    apply ret i w ih
    intro a u _ fr sub
    have hi := Nat.mul_le_mul_right a.length bound
    by_cases hz : a.length = 0
    · obtain ⟨j,h⟩ := fr
      have le := h.length_le
      rw [length_flatten_replicate, hz, Nat.mul_zero] at le
      rw [hz]
      omega
    have lt : u.length < k*a.length := by
      by_contra! ge
      have pr := (List.take_prefix (k*a.length) u).isInfix
      have len : (u.take (k*a.length)).length = k*a.length := by
        rw [List.length_take, min_eq_left ge]
      obtain ⟨j,eq⟩ := Sec72.eq_rotate_pow_of_frac (Sec72.fracPower_infix fr pr) len
      have hit := pr.trans sub
      rw [eq] at hit
      exact free (a.rotate j) (by intro h; apply hz; rw [← List.length_rotate (n:=j), h];rfl) hit
    rw [Nat.mul_assoc] at hi
    omega

theorem separate {T : TowerFull 2 n 10 0 ⊤} (hn : 125 ≤ n) (ret : Retains T q)
    (spec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) (bound : 2*k ≤ q) :
    Set.InjOn (Binary.image n) {w : Wd 2 | FreeGroup.IsReduced w ∧ Avoids k w} := by
  rintro u ⟨hu,fu⟩ v ⟨hv,fv⟩ eq
  have h : (FreeGroup.mk u)⁻¹ * FreeGroup.mk v ∈ Subgroup.normalClosure (powers 2 n) :=
    QuotientGroup.eq.mp eq
  rw [← Direct.kernel_union (ordinary T (by omega)) (by decide) (by omega) spec] at h
  obtain ⟨r,hr⟩ := h
  have e := (T.ih8 r le_top u v).mp hr
  rwa [T.ih6 r le_top _ (canonical ret bound hu fu r),
    T.ih6 r le_top _ (canonical ret bound hv fv r)] at e

end Burnside253.Direct
end

-- Burnside253/ClearArmMirror
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Read the common-suffix arm in the forward coordinates of the
output word. This allows both arms to use the very same grid. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N i j s c w l r a b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U V W X Z : Wd m}

theorem armMark.rev (mark : armMark (nextRoots T one) Z l r a b) (fit : r ≤ Z.length) :
    armMark (nextRoots T one) (invRev Z) (Z.length-r) (Z.length-l) (Z.length-b) (Z.length-a) := by
  obtain ⟨lo,lt,hi,y,cy,long,rd⟩ := mark
  obtain ⟨z,cz,pz,rz⟩ := reverse_read cy rd
  refine ⟨by omega,by omega,by omega,z,cz,?_,rz⟩
  intro late early
  obtain ⟨q,mq,sq,tq⟩ := long (by omega) (by omega)
  obtain ⟨v,mv,l1,l2,_⟩ := Marks.exists_mirror (nextRoots_ctx T (withRoots T) one rfl) (Marks.next_closed T one) mq
  exact ⟨v,mv,by omega,by omega⟩


theorem reverse_pair (bound : r ≤ Z.length) (pair :
    PairClear (nextRoots T one) (invRev Z) (Z.length-r) (Z.length-l)
      (armMark (nextRoots T one) (invRev Z) (Z.length-r) (Z.length-l))) :
    PairClear (nextRoots T one) Z l r (armMark (nextRoots T one) Z l r) := by
  intro x y a b cx cy lo mid hi rx ry
  obtain ⟨u,cu,pu,ru⟩ := reverse_read cy ry
  obtain ⟨v,cv,pv,rv⟩ := reverse_read cx rx
  rw [show Z.length-b = Z.length-(b+10*y.p)+10*u.p by omega] at ru
  rw [show Z.length-a = Z.length-(a+10*x.p)+10*v.p by omega] at rv
  obtain ⟨M,N,mk,lM,rN⟩ := pair _ _ _ _ cu cv (by omega) (by omega) (by omega) ru rv
  have mark := mk.rev (by rw [FreeGroup.invRev_length];omega)
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length,
    show Z.length-(Z.length-l)=l by omega,show Z.length-(Z.length-r)=r by omega] at mark
  have pos := x.pos
  have pos' := y.pos
  exact ⟨_,_,mark,by omega,by omega⟩


theorem Records.copy_right [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 144 ≤ n) (fixed : X ∈ Decided.fixedWords T) (suf : V <:+ X) (src : V <:+ O.w)
    (on : i ∈ active N (Incoming.solve A n)) (late : s+(r-l) ≤ (O.s i).stop)
    (fits : O.w.length-V.length ≤ s) (bound : r ≤ Z.length)
    (same : ∀ j, j < r-l → Z[l+j]? = O.w[s+j]?)
    (stream : Stream53 T one W) (eq : Z = F++ten W++G)
    (low : F.length ≤ l) (high : r ≤ F.length+10*W.length) :
    ArmWords (nextRoots T one) Z l r 52 (armMark (nextRoots T one) Z l r) ∧
      PairClear (nextRoots T one) Z l r (armMark (nextRoots T one) Z l r) := by
  obtain ⟨q,H,C,f,iy,hf,tf,base,on'⟩ := h.reverse_active ix tg lb on
  have oi := (mem_active.mp on).1
  have endp := (g.pin_start.bar _ oi).bound
  have pair : PairClear (nextRoots T one) Z l r (armMark (nextRoots T one) Z l r) := by
    apply reverse_pair bound
    apply hf.copy_pair (s:=O.w.length-(s+(r-l))) iy tf (fixed_rev146 lb fixed)
      (prefix_invRev_of_suffix suf) (by rw [base.word];exact prefix_invRev_of_suffix src) on'
      (by rw [base.start oi];omega) (by rw [FreeGroup.invRev_length];omega)
      (by rw [FreeGroup.invRev_length];omega)
    intro t ht
    rw [base.word]
    unfold invRev
    rw [List.getElem?_reverse (by rw [List.length_map];omega),
      List.getElem?_reverse (by rw [List.length_map];omega),List.getElem?_map,List.getElem?_map,
      List.length_map,List.length_map,
      show Z.length-1-(Z.length-r+t) = l+(r-l-1-t) by omega,
      show O.w.length-1-(O.w.length-(s+(r-l))+t) = s+(r-l-1-t) by omega,
      same _ (by omega)]
  refine ⟨⟨?_,?_,pair.adjacent,fun _ _ mark => mark.2.1⟩,pair⟩
  · rintro L R ⟨hl,_,hr,z,cz,long,rd⟩ _ _
    rw [Nat.max_eq_right hl,Nat.min_eq_right hr]
    refine ⟨z,cz,?_,rd⟩
    intro late early
    obtain ⟨q,mq,sq,tq⟩ := long late early
    exact (stream.2 eq q mq (by omega) (by omega)).elim
  exact fun _ cy _ _ lo hi rd => stream_short stream.1 eq cy rd (low.trans lo) (hi.trans high)

end Burnside253.Paths.Track
end

-- Burnside253/QuietBar
section
-- SPDX-License-Identifier: GPL-3.0-only






namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

structure QuietSpan (T : TowerFull m n 10 0 (k : ℕ∞)) (D P a Q : Wd m) : Prop where
  root : NewFree T a
  quiet : QuietPowers T a 12
  word : D=P++(List.replicate 113 a).flatten++Q
  old : D ∈ T.Can k

namespace QuietSpan
variable (h : QuietSpan T D P a Q)

include h in
theorem size : P.length + 113*a.length ≤ D.length := by
  rw [h.word,List.length_append,List.length_append,length_flatten_replicate];omega

include h in
theorem occ : ten a <:+: D := by
  rw [h.word]
  exact (TowerFull.pow_prefix_le (a:=a) (by decide : 10≤113)).isInfix.trans ⟨P,Q,rfl⟩

include h in
theorem reading {y : Line (Fin m × Bool)}
    (cy : (nextRoots T hn).family.current y) (rd : Reads D y i j) :
    min j (P.length+113*a.length) - max i P.length < 2*a.length ∧
    min j (P.length+113*a.length) - max i P.length < 12*y.p := by
  have := h.root.1.length_pos
  have := y.pos
  by_cases meet : max i P.length ≤ min j (P.length+113*a.length)
  · obtain ⟨c,hc,r,rfl⟩ := cy
    have root : Selection.Root T k c := hc
    have rt := (Selection.root_iff hn).mpr root
    obtain ⟨L,X,R,e,len,sx,sub⟩ := word_frame h.word (le_max_right ..) meet
      (by rw [length_flatten_replicate];omega)
    have fx := Sec72.fracPower_infix (show FracPower a (List.replicate 113 a).flatten from
      ⟨113,List.infix_refl _⟩) sub
    have gx : FracPower c X := by
      apply (frac_iff root.prim L X R).mpr
      refine ⟨r,?_⟩
      rw [←e]
      refine ⟨by omega,by have := rd.bound;omega,?_⟩
      intro u lu ru
      exact rd.at_pos u (by omega) (by omega)
    rw [←sx]
    exact ⟨splice_overlap hn (D:=withRoots T) rfl h.root.1 h.root.2.2 h.old h.occ rt fx gx,
      h.quiet rt fx gx⟩
  omega

include h in
theorem strip (bar : Bar (nextRoots T hn) D q I) :
    min I.stop (P.length+113*a.length) - max I.start P.length < 2*a.length ∧
    min I.stop (P.length+113*a.length) - max I.start P.length < 12*q := by
  obtain ⟨_,x,cx,rfl,run⟩ := bar
  exact h.reading cx run.toReads

include h in
theorem gate (one : 1 ≤ n) (s : ℕ) (lo : P.length ≤ s)
    (hi : s+10*a.length ≤ P.length+113*a.length) :
    ∃ u t, ClearGate (nextRoots T one) D u t ∧ s+2*a.length ≤ u ∧ t<s+5*a.length ∧
      ∃ v w, ClearGate (nextRoots T one) D v w ∧ t ≤ v ∧ w<s+5*a.length := by
  obtain ⟨L,W,R,e,len,sz,fr⟩ := power_frame one h.root h.word ⟨113,List.infix_refl _⟩
    lo (by rw [length_flatten_replicate];omega)
  obtain ⟨b,X,Y,Z,hb,eq,st,en,_⟩ := fr.hidden_pair one h.old (show ten W <:+: D from ⟨L,R,e.symm⟩) L R
  have d : D=X++ten b++Y++ten b++Z := e.trans eq
  refine ⟨_,_,ClearGate.ten_block hb (P:=X) (Q:=Y++ten b++Z) (by simpa only [List.append_assoc] using d),
    by omega,?_,_,_,ClearGate.ten_block hb d,?_,by omega⟩
  · simp only [List.length_append] at en ⊢;omega
  · simp only [List.length_append];omega

include h in
theorem endgate (one : 1 ≤ n) :
    ∃ u t, ClearGate (nextRoots T one) D u t ∧ P.length+109*a.length ≤ u ∧ t<P.length+111*a.length := by
  obtain ⟨b,X,Y,Z,hb,e,lo,hi,_,_,_,small⟩ := h.root.hidden_five one h.old h.occ
  let L := P++(List.replicate 107 a).flatten++X
  have w : D=L++ten b++(Y++ten b++Z++a++Q) := by
    rw [h.word,show 113=107+5+1 by decide,flatten_replicate_add,flatten_replicate_add,e]
    simp [L,List.append_assoc]
  refine ⟨_,_,ClearGate.ten_block hb w,?_,?_⟩ <;>
    simp only [L,List.length_append,ten,length_flatten_replicate] <;> omega
end QuietSpan
end Burnside253.Paths.WindowTurn
end

-- Burnside253/QuietStep
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

namespace QuietSpan
variable (h : QuietSpan T (g.v x).w P a Q)
include h

theorem tiny (hi : On N i)
    (lo : P.length ≤ ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length) :
    ((g.v x).s i).width < 12*p i := by
  obtain ⟨tiny,short⟩ := h.strip ((g.valid x).bar _ hi)
  unfold Span.stop at tiny short
  omega

theorem prev (hi : On N i)
    (lo : P.length ≤ ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length) :
    i-1 ∈ active N x := by
  by_contra no
  have pos := hi.1
  have := (g.valid x).beside hi no (.inr (by omega))
  have := h.tiny hi lo hi'
  omega

theorem fence (hi : On N i)
    (lo : P.length ≤ ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length)
    (gate : ClearGate (nextRoots T hn) (g.v x).w s t)
    (left : ((g.v x).s (i-1)).stop ≤ s)
    (right : t ≤ ((g.v x).s i).start) : False := by
  have pos := hi.1
  have hit := h.prev hi lo hi'
  obtain ⟨hj,bit⟩ := mem_active.mp hit
  have ed := g.pair hj x
  rw [← bit,Function.update_eq_self] at ed
  have new := (g.valid x).bar _ hi
  have old := (g.valid (Function.update x (i-1) false)).bar _ hi
  have keep := (ed.side.mirror g.rules.selected).clear_gate g.rules.selected gate.mirror
    (by simp only [Span.reflect];omega)
  have moved := transport_bar (new.mirror g.rules.selected) keep.1
    (by rw [Span.end_refl new.bound];omega)
    (by rw [FreeGroup.invRev_length];simp only [Span.reflect] at keep;omega)
  have same := ((old.mirror g.rules.selected).inject moved (ed.right _ hi (by omega)).same).1
  have e := congrArg Span.width same
  simp only [Span.width_reflect] at e
  have bound := (g.valid (Function.update x (i-1) false)).beside hi
    (i:=i-1) (by rw [active_minus];simp) (.inr (by omega))
  have := h.tiny hi lo hi'
  omega

theorem retreat (hi : On N i)
    (lo : P.length+12*a.length ≤ ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length) :
    i-1 ∈ active N x ∧
    ((g.v x).s i).start < ((g.v x).s (i-1)).start + 12*a.length ∧
    ((g.v x).s (i-1)).start < ((g.v x).s i).start := by
  have pos := hi.1
  have hit := h.prev hi (by omega) hi'
  have hj := (mem_active.mp hit).1
  refine ⟨hit,?_,(g.valid x).lt _ _ hj hi (by omega)⟩
  by_contra! far
  let u := ((g.v x).s i).start - 10*a.length
  obtain ⟨s,t,gate,low,up,_⟩ := h.gate hn u (by unfold u;omega) (by unfold u;omega)
  unfold u at low up
  have small := (h.strip ((g.valid x).bar _ hj)).1
  exact h.fence hi (by omega) hi' gate (by omega) (by omega)

end QuietSpan
end Burnside253.Paths.WindowTurn
end

-- Burnside253/QuietCopy
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

namespace QuietSpan
variable (h : QuietSpan T (g.v x).w P a Q)
include h

theorem unmarked (hit : i ∈ active N x)
    (lo : P.length ≤ ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length) :
    i ∈ g.unmarkedActive x := by
  refine Cube.mem_unmarkedActive.mpr ⟨mem_active.mp hit,fun rich45 => ?_⟩
  have := h.tiny (mem_active.mp hit).1 lo hi'
  have := rich45.width
  omega

theorem gap (count : (g.unmarkedActive x).card ≤ 2) (hit : i ∈ active N x)
    (hi' : ((g.v x).s i).start ≤ P.length + 111*a.length) :
    ((g.v x).s i).start < P.length+24*a.length := by
  by_contra! lo
  obtain ⟨prev,b1,u1⟩ := h.retreat (mem_active.mp hit).1 (by omega) hi'
  obtain ⟨prev',b2,u2⟩ := h.retreat (mem_active.mp prev).1 (by omega) (by omega)
  have pos := (mem_active.mp prev').1.1
  have sub : ({i,i-1,i-1-1} : Finset ℕ) ⊆ g.unmarkedActive x := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact h.unmarked hit (by omega) hi'
    · exact h.unmarked prev (by omega) (by omega)
    · exact h.unmarked prev' (by omega) (by omega)
  have := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp;omega),
    Finset.card_insert_of_notMem (by simp;omega),Finset.card_singleton] at this
  omega

theorem split_gap (count : (g.unmarkedActive x).card ≤ 2) :
    ∃ j, (∀ i ∈ active N x, i≤j → ((g.v x).s i).stop ≤ P.length+26*a.length) ∧
      (∀ i ∈ active N x, j<i → P.length+111*a.length < ((g.v x).s i).start) := by
  let S := (active N x).filter fun i => ((g.v x).s i).start ≤ P.length+111*a.length
  by_cases ex : S.Nonempty
  · let j := S.max' ex
    obtain ⟨on,less⟩ := Finset.mem_filter.mp (S.max'_mem ex)
    refine ⟨j,?_,?_⟩
    · intro i hit ij
      have le : ((g.v x).s i).start ≤ ((g.v x).s j).start := by
        rcases ij.eq_or_lt with rfl|lt
        · exact le_rfl
        exact ((g.valid x).lt _ _ (mem_active.mp hit).1 (mem_active.mp on).1 lt).le
      have := h.gap count hit (le.trans less)
      have := (h.strip ((g.valid x).bar _ (mem_active.mp hit).1)).1
      omega
    intro i hit ji
    by_contra! bad
    exact ji.not_ge (S.le_max' i (Finset.mem_filter.mpr ⟨hit,bad⟩))
  refine ⟨0,?_,?_⟩
  · intro i hit lo
    have := (mem_active.mp hit).1.1
    omega
  intro i hit _
  by_contra! bad
  exact ex ⟨i,Finset.mem_filter.mpr ⟨hit,bad⟩⟩

theorem copy (count : (g.unmarkedActive x).card ≤ 2) :
    ∃ j l w s, ClearCopy O (g.v x) (active N x) j l w s ∧
      P.length+62*a.length ≤ l ∧ l ≤ P.length+65*a.length ∧
      P.length+109*a.length ≤ l+w ∧ l+w ≤ P.length+111*a.length := by
  obtain ⟨j,left,right⟩ := h.split_gap count
  obtain ⟨u,l,gate,low,high,_⟩ := h.gate hn (P.length+60*a.length) (by omega) (by omega)
  obtain ⟨v,t,other,lo,hi⟩ := h.endgate hn
  have := gate.bounds.1
  have := other.bounds
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy g.rules (j:=j) (c:=l) (w:=v-l)
    (by omega) (by omega) (fun i hit ij => ⟨u,gate,by have := left i hit ij;omega⟩)
    (fun i hit ji => ⟨t,by rw [Nat.add_sub_of_le (by omega : l≤v)];exact other,
        by have := right i hit ji;omega⟩)
  exact ⟨j,l,v-l,s,cp,by omega,by omega,by omega,by omega⟩
end QuietSpan
end Burnside253.Paths.WindowTurn
end

-- Burnside253/QuietPair
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

theorem QuietSpan.no_pair (h : QuietSpan T D P a Q)
    (pair : PairClear (nextRoots T hn) D l r (armMark (nextRoots T hn) D l r))
    (lo : P.length ≤ l) (hi : l + 10*a.length ≤ P.length + 113*a.length)
    (limit : r ≤ P.length + 113*a.length) (room : l+7*a.length ≤ r) : False := by
  obtain ⟨s,t,⟨y,cy,ey,ry⟩,low,up,v,w,⟨z,cz,ez,rz⟩,mid,high⟩ := h.gate hn l lo hi
  subst t w
  obtain ⟨f,g,⟨lb,lt,rb,w,cw,rich45,rd⟩,first,last⟩ :=
    pair y z s v cy cz (by omega) mid (by omega) ry rz
  have small := (h.reading cw rd).1
  obtain ⟨b,mb,sb,tb⟩ := rich45 (by omega) (by omega)
  have good := Marks.mem_iff.mp mb
  have := good.long
  have := (h.reading good.current good.run.toReads).2
  omega

theorem right_pair [Stable T] (h : Records g ch) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live ch j → (entry ch j).tie = g.priority listCode j)
    (lb : 144 ≤ n) (fixed : X ∈ Decided.fixedWords T) (suf : V <:+ X) (src : V <:+ O.w)
    (on : i ∈ active N (Incoming.solve ch n)) (late : s+(r-l) ≤ (O.s i).stop)
    (fits : O.w.length-V.length ≤ s) (bound : r ≤ Z.length)
    (same : ∀ j, j < r-l → Z[l+j]? = O.w[s+j]?) :
    PairClear (nextRoots T hn) Z l r (armMark (nextRoots T hn) Z l r) := by
  obtain ⟨q,H,C,f,iy,hf,tf,base,on'⟩ := h.reverse_active ix tg lb on
  have oi := (mem_active.mp on).1
  have endp := (g.pin_start.bar _ oi).bound
  apply reverse_pair bound
  apply hf.copy_pair (s:=O.w.length-(s+(r-l))) iy tf (fixed_rev146 lb fixed)
    (prefix_invRev_of_suffix suf) (by rw [base.word];exact prefix_invRev_of_suffix src) on'
    (by rw [base.start oi];omega) (by rw [FreeGroup.invRev_length];omega)
    (by rw [FreeGroup.invRev_length];omega)
  intro t ht
  rw [base.word]
  unfold invRev
  rw [List.getElem?_reverse (by rw [List.length_map];omega),
    List.getElem?_reverse (by rw [List.length_map];omega),List.getElem?_map,List.getElem?_map,
    List.length_map,List.length_map,
    show Z.length-1-(Z.length-r+t) = l+(r-l-1-t) by omega,
    show O.w.length-1-(O.w.length-(s+(r-l))+t) = s+(r-l-1-t) by omega,
    same _ (by omega)]
end Burnside253.Paths.WindowTurn
end

-- Burnside253/QuietShell
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

theorem QuietSpan.shell [Stable T] (h : QuietSpan T (g.v (Incoming.solve ch n)).w P a Q)
    (rec : Records g ch) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live ch j → (entry ch j).tie = g.priority listCode j)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : U <+: X) (suf : V <:+ Z)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve ch n)).w U F)
    (mr : ¬ ReachesRight (g.v (Incoming.solve ch n)).w V G)
    (eq : O.w=U++M++V)
    (cp : ClearCopy O (g.v (Incoming.solve ch n)) (active N (Incoming.solve ch n)) j l w s)
    (sl : P.length+62*a.length ≤ l) (el : l ≤ P.length+65*a.length)
    (sr : P.length+109*a.length ≤ l+w) (er : l+w ≤ P.length+111*a.length)
    (late : P.length+92*a.length ≤ F.length) (early : F.length ≤ P.length+94*a.length)
    (room : F.length+8*a.length+G.length ≤ (g.v (Incoming.solve ch n)).w.length) :
    U.length ≤ s+(F.length-l) ∧
      s+(F.length+8*a.length-l) ≤ U.length+M.length := by
  have pos := h.root.1.length_pos
  have orig : U <+: O.w := ⟨M++V,by rw [eq,List.append_assoc]⟩
  have tip : V <:+ O.w := ⟨U++M,eq.symm⟩
  have size : O.w.length=U.length+M.length+V.length := by rw [eq,List.length_append,List.length_append]
  have := cp.pos
  have := cp.oldPos
  have := cp.oldBound
  have := cp.bound
  constructor
  · by_contra! bad
    by_cases ex : ∃ i ∈ active N (Incoming.solve ch n), i ≤ j
    · obtain ⟨i,on,ij⟩ := ex
      have step := cp.left i on ij
      have pair := rec.copy_pair (l:=l) (r:=F.length) (s:=s) ix tg left pre orig on
        (by unfold Span.stop at step;omega) bad.le (show F.length ≤ (g.v (Incoming.solve ch n)).w.length by omega)
        (fun u hu => cp.at_pos u (by omega))
      exact h.no_pair pair (by omega) (by omega) (by omega) (by omega)
    push Not at ex
    have fst := cp.first ex
    have same := cp.prefix_same ex
    let W := O.w.take (s+w+1)
    have out : W <+: (g.v (Incoming.solve ch n)).w := by
      unfold W
      rw [←same]
      exact List.take_prefix ..
    have len : W.length=s+w+1 := by unfold W;rw [List.length_take];omega
    have ow : W <+: O.w := List.take_prefix ..
    apply ml
    rcases le_total U.length W.length with le|le
    · exact ⟨U,(List.prefix_of_prefix_length_le orig ow le).trans out,List.prefix_refl _,by omega⟩
    exact ⟨W,out,List.prefix_of_prefix_length_le ow orig le,by omega⟩
  by_contra! bad
  by_cases ex : ∃ i ∈ active N (Incoming.solve ch n), j < i
  · obtain ⟨i,on,ji⟩ := ex
    have step := cp.right i on ji
    let u := F.length+8*a.length
    have ug : l ≤ u := by unfold u;omega
    have uh : u+7*a.length ≤ l+w := by unfold u;omega
    have pair := right_pair (l:=u) (r:=l+w) (s:=s+(u-l)) rec ix tg (by omega) right suf tip on
      (by unfold Span.stop;omega) (by unfold u;omega)
      (show l+w ≤ (g.v (Incoming.solve ch n)).w.length by omega) (by
        intro v hv
        have := cp.at_pos (u-l+v) (by omega)
        rwa [show l+(u-l+v)=u+v by omega,← Nat.add_assoc s] at this)
    exact h.no_pair pair (by omega) (by unfold u;omega) (by omega) uh
  push Not at ex
  have lst := cp.last ex
  have same := cp.suffix_same ex
  let W := O.w.drop (s-1)
  have out : W <:+ (g.v (Incoming.solve ch n)).w := by
    unfold W
    rw [←same]
    exact List.drop_suffix ..
  have len : W.length=O.w.length-(s-1) := List.length_drop
  have ow : W <:+ O.w := List.drop_suffix ..
  apply mr
  rcases le_total V.length W.length with le|le
  · exact ⟨V,(List.suffix_of_suffix_length_le tip ow le).trans out,List.suffix_refl _,by omega⟩
  exact ⟨W,out,List.suffix_of_suffix_length_le ow tip le,by omega⟩
end Burnside253.Paths.WindowTurn
end

-- Burnside253/QuietCap
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

namespace QuietSpan
variable (h : QuietSpan T D P a Q)
include h

theorem free_short (f : Sec72.Free (nextRoots T hn).set 10 Y) (fr : FracPower a Y) :
    Y.length < 2*a.length := by
  by_contra! long
  obtain ⟨j,hj⟩ := S44.rot_pow_prefix (k:=2) h.root.1.length_pos fr long
  obtain ⟨rt,W,old,sub⟩ := h.root.phase_old hn h.old h.occ j
  obtain ⟨b,hb,⟨z,part⟩,_⟩ := rt.hidden_root hn old sub
  have two : (a.rotate j).rotate z <:+: (List.replicate 2 (a.rotate j)).flatten := by
    simpa using (rotation_infix (a.rotate j) z 1)
  exact f b hb (part.trans (two.trans hj.isInfix))

theorem short_frame (e : M=L++X++R) (eq : M=A++Y++B) (fr : FracPower a X)
    (f : Sec72.Free (nextRoots T hn).set 10 Y ∨ ∃ b, b ∈ (nextRoots T hn).set ∧ FracPower b Y) :
    min (L.length+X.length) (A.length+Y.length) <
      max L.length A.length + 2*a.length := by
  by_contra! long
  obtain ⟨J,W,K,e',st,sz,sub⟩ := word_frame e
    (i:=max L.length A.length) (j:=min (L.length+X.length) (A.length+Y.length))
    (by omega) (by omega) (by omega)
  have sub' : W <:+: Y := by
    have len := congrArg List.length (eq.symm.trans e')
    simp only [List.length_append] at len
    have pre : A <+: J++W++K := ⟨Y++B,by rw [←List.append_assoc,←eq,e']⟩
    have suf : B <:+ J++W++K := ⟨A++Y,eq.symm.trans e'⟩
    obtain ⟨U,rU⟩ := List.prefix_of_prefix_length_le pre
      (show J <+: J++W++K from ⟨W++K,by simp⟩) (by omega)
    obtain ⟨V,rV⟩ := List.suffix_of_suffix_length_le suf (List.suffix_append _ _) (by omega)
    refine ⟨U,V,?_⟩
    apply List.append_cancel_right (bs:=B)
    apply List.append_cancel_left (as:=A)
    simpa only [←rU,←rV,List.append_assoc] using e'.symm.trans eq
  have fw := Sec72.fracPower_infix fr sub
  have soon : W.length < 2*a.length := by
    rcases f with f|⟨b,hb,fb⟩
    · exact h.free_short (hn:=hn) (fun c hc cyc => f c hc (cyc.trans sub')) fw
    exact splice_overlap hn (D:=withRoots T) rfl h.root.1 h.root.2.2 h.old h.occ
      ((Selection.root_iff hn).mpr hb) fw (Sec72.fracPower_infix fb sub')
  omega

theorem cap (structured : QuietCenter T hn M) (fr : FracPower a X) (sub : X <:+: M) :
    X.length < 6*a.length := by
  obtain ⟨L,R,z⟩ := sub
  obtain ⟨A,Y,B,w,fa,fb,fy⟩ := structured
  have e := z.symm
  have first := h.short_frame (hn:=hn) e (show M=[]++A++(Y++B) by rw [w];simp)
    fr (.inl fa)
  have mid := h.short_frame (hn:=hn) e w fr fy
  have last := h.short_frame (hn:=hn) e (show M=(A++Y)++B++[] by simp [w])
    fr (.inl fb)
  have len := congrArg List.length (z.trans w)
  simp only [List.length_nil,List.length_append] at first last len
  omega
end QuietSpan
end Burnside253.Paths.WindowTurn
end

-- Burnside253/QuietReject
section
-- SPDX-License-Identifier: GPL-3.0-only


namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

theorem QuietSpan.clash (h : QuietSpan T (g.v x).w P a Q)
    (cp : ClearCopy O (g.v x) (active N x) j l w s)
    (eq : O.w=U++M++V)
    (structured : QuietCenter T hn M)
    (low : P.length ≤ l) (high : l+w ≤ P.length+111*a.length)
    (late : l ≤ t) (early : t+8*a.length ≤ l+w)
    (fromL : U.length ≤ s+(t-l))
    (toR : s+(t+8*a.length-l) ≤ U.length+M.length) : False := by
  obtain ⟨A,X,B,e,la,lx,sub⟩ := word_frame h.word (i:=t) (j:=t+8*a.length)
    (by omega) (by omega) (by rw [length_flatten_replicate];omega)
  obtain ⟨L,Y,R,f,ll,ly,sub'⟩ := word_frame eq fromL (by omega) toR
  have same : X = Y := by
    apply List.ext_getElem?
    intro i
    by_cases lt : i < X.length
    · have read := cp.at_pos (t-l+i) (by omega)
      rwa [e,f,show l+(t-l+i)=A.length+i by omega,show s+(t-l+i)=L.length+i by omega,
        at_middle A X B lt,at_middle L Y R (by omega)] at read
    rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  have fr := Sec72.fracPower_infix (show FracPower a (List.replicate 113 a).flatten from
      ⟨113,List.infix_refl _⟩) sub
  rw [same] at fr
  have := h.cap structured fr sub'
  omega

theorem quiet_impossible [Stable T] [Splice6 T]
    (prep : Prepared T hn L E R U M V D)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (structured : QuietCenter T hn M) (win : CheapInput T hn X Z (U++M++V))
    (quiet : QuietPowers T a 12) (ha : NewFree T a)
    (word : D=P++(List.replicate 113 a).flatten++Q)
    (late : P.length+92*a.length ≤ F.length) (early : F.length ≤ P.length+94*a.length)
    (room : F.length+8*a.length+G.length ≤ D.length) : False := by
  obtain ⟨N,p,O,A,g,ix,orig,h,tg,fw,bw,out⟩ := flex_ends hn prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  rw [←out] at word ml mr room
  have span : QuietSpan T (g.v (Incoming.solve A n)).w P a Q :=
    ⟨ha,quiet,word,(g.valid _).can⟩
  have count := h.short_count203 ix tg lb left right (prep.left.trans pre) (prep.right.trans suf)
    orig prep.seam (by rw [orig];exact win)
  obtain ⟨j,l,w,s,cp,sl,el,sr,er⟩ := span.copy count
  have ml' : ¬ReachesLeft (g.v (Incoming.solve A n)).w U F := by
    rintro ⟨Y,pre,pf,len⟩
    exact ml ⟨Y,pre,pf.trans prep.left,len⟩
  have mr' : ¬ReachesRight (g.v (Incoming.solve A n)).w V G := by
    rintro ⟨Y,suf,sf,len⟩
    exact mr ⟨Y,suf,sf.trans prep.right,len⟩
  obtain ⟨lo,hi⟩ := span.shell h ix tg lb left right (prep.left.trans pre) (prep.right.trans suf)
    ml' mr' orig cp sl el sr er late early room
  exact span.clash cp orig structured (by omega) er (by omega) (by omega) lo hi

#print axioms quiet_impossible
end Burnside253.Paths.WindowTurn
end

-- Burnside253/QuietRank
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

open Decided (fixedWords)

variable {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}

theorem no_quiet [Stable T] [Splice6 T] (lb : 191 ≤ n) (odd : n%2=1)
    (sel : Selection.UpTo T k) (pos : 0<k)
    (can : T'.Can (k+1) = fixedWords T)
    (rels : ∀ j, j ≤ k+1 → T'.Rel j = (setData T (withRoots T)).Rel j)
    (oldProduct : QuietClear T lb)
    (r : Ready T' (withRoots T') F H R a S)
    (sub : H++B++W <+: (List.replicate n a).flatten)
    (large : 113*a.length < H.length+B.length+W.length)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (recov : RecoverArm T' (F++H++R) (F++(H++B)) W b)
    (late : 92*a.length ≤ H.length) (early : H.length ≤ 94*a.length)
    (wide : 0<W.length) (quiet : QuietPowers T a 12) : False := by
  obtain ⟨K,J,Y,d,q,line,enough,eq⟩ := recov
  let D := F++(H++B)++W++invRev K
  let Z := invRev (K++invRev W++(J++Y))
  let X := F++H++R
  have x : X ∈ fixedWords T := by rw [←can];exact r.can
  have z : Z ∈ fixedWords T := by
    rw [can] at q
    exact fixed_rev146 (by omega) q
  have val : Decided.rule227 lb T (X++Z) = D := by
    rw [←near_rule lb odd sel pos can rels]
    exact recover_old d eq
  obtain ⟨L,E,R',U,M,V,pre,suf,prep,structured,win⟩ := oldProduct X Z x z
  rw [val] at prep
  have ml : ¬ReachesLeft D L (F++H) := by
    rintro ⟨P,h,u,e⟩
    exact missed_left r sub wide (show D=F++(H++B)++W++invRev K from rfl) ⟨P,h,u.trans pre,e⟩
  obtain ⟨G,room,no⟩ := missed_right (D:=D) (Z:=Z) (F:=F) (K:=K) (U:=Y) r.pos r.root hb lt
    sub (by omega) line enough rfl rfl
  have mr : ¬ReachesRight D R' G := by
    rintro ⟨P,h,u,e⟩
    exact no ⟨P,h,u.trans suf,e⟩
  have px : (List.replicate 113 a).flatten <+: H++B++W :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le (by omega : 113≤n)) sub
      (by rw [length_flatten_replicate,List.length_append,List.length_append];omega)
  obtain ⟨A,hA⟩ := px
  have w : D=F++(List.replicate 113 a).flatten++(A++invRev K) := by
    rw [← List.append_assoc,List.append_assoc F,hA]
    simp only [D,List.append_assoc]
  have ha : NewFree T a := ⟨r.root.prim,r.root.red,fun j hj => by
    rw [←rels j hj];exact r.root.fresh j hj⟩
  exact quiet_impossible prep lb x z pre suf ml mr structured win quiet ha w
    (by rw [List.length_append];omega) (by rw [List.length_append];omega) room

#print axioms no_quiet
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushBar
section
-- SPDX-License-Identifier: GPL-3.0-only






namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

structure HushSpan (T : TowerFull m n 10 0 (k : ℕ∞)) (D P a Q : Wd m) : Prop where
  root : NewFree T a
  calm : ∀ {one : 1≤n} {q I}, Square.Rich (nextRoots T one) D q I →
    P.length < I.start → I.stop < P.length+111*a.length → False
  word : D=P++(List.replicate 111 a).flatten++Q
  old : D ∈ T.Can k

namespace HushSpan
variable (h : HushSpan T D P a Q)

include h in
theorem size : P.length + 111*a.length ≤ D.length := by
  rw [h.word,List.length_append,List.length_append,length_flatten_replicate];omega

include h in
theorem occ : ten a <:+: D := by
  rw [h.word]
  exact (TowerFull.pow_prefix_le (a:=a) (by decide : 10≤111)).isInfix.trans ⟨P,Q,rfl⟩

include h in
theorem reading {y : Line (Fin m × Bool)}
    (cy : (nextRoots T hn).family.current y) (rd : Reads D y i j) :
    min j (P.length+111*a.length) - max i P.length < 2*a.length := by
  have := h.root.1.length_pos
  have := y.pos
  by_cases meet : max i P.length ≤ min j (P.length+111*a.length)
  · obtain ⟨c,hc,r,rfl⟩ := cy
    have root : Selection.Root T k c := hc
    have rt := (Selection.root_iff hn).mpr root
    obtain ⟨L,X,R,e,len,sx,sub⟩ := word_frame h.word (le_max_right ..) meet
      (by rw [length_flatten_replicate];omega)
    have fx := Sec72.fracPower_infix (show FracPower a (List.replicate 111 a).flatten from
      ⟨111,List.infix_refl _⟩) sub
    have gx : FracPower c X := by
      apply (frac_iff root.prim L X R).mpr
      refine ⟨r,?_⟩
      rw [←e]
      refine ⟨by omega,by have := rd.bound;omega,?_⟩
      intro u lu ru
      exact rd.at_pos u (by omega) (by omega)
    rw [←sx]
    exact splice_overlap hn (D:=withRoots T) rfl h.root.1 h.root.2.2 h.old h.occ rt fx gx
  omega

include h in
theorem strip (bar : Bar (nextRoots T hn) D q I) :
    min I.stop (P.length+111*a.length) - max I.start P.length < 2*a.length := by
  obtain ⟨_,x,cx,rfl,run⟩ := bar
  exact h.reading cx run.toReads

include h in
theorem not_quiet (bar : Bar (nextRoots T hn) D q I)
    (lo : P.length ≤ I.start) (hi : I.start ≤ P.length+109*a.length)
    (width : 30*q ≤ I.width) : ¬QuietPowers T a 20 := by
  have endp := h.strip bar
  obtain ⟨_,x,⟨c,hc,r,rfl⟩,per,run⟩ := bar
  have root : Selection.Root T k c := hc
  change c.length=q at per
  obtain ⟨L,X,R,e,len,sx,sub⟩ := word_frame (i:=I.start) (j:=I.stop) h.word lo
    (by unfold Span.stop;omega) (by rw [length_flatten_replicate];omega)
  have fx := Sec72.fracPower_infix (show FracPower a (List.replicate 111 a).flatten from
    ⟨111,List.infix_refl _⟩) sub
  have gx : FracPower c X := by
    apply (frac_iff root.prim L X R).mpr
    refine ⟨r,?_⟩
    rw [←e,len,sx,Nat.add_sub_of_le (by unfold Span.stop;omega : I.start ≤ I.stop)]
    exact run.toReads
  intro quiet
  have := quiet ((Selection.root_iff hn).mpr root) fx gx
  unfold Span.stop at sx
  omega

include h in
theorem gate (one : 1 ≤ n) (s : ℕ) (lo : P.length ≤ s)
    (hi : s+10*a.length ≤ P.length+111*a.length) :
    ∃ u t, ClearGate (nextRoots T one) D u t ∧ s+2*a.length ≤ u ∧ t<s+5*a.length ∧
      ∃ v w, ClearGate (nextRoots T one) D v w ∧ t ≤ v ∧ w<s+5*a.length := by
  obtain ⟨L,W,R,e,len,sz,fr⟩ := power_frame one h.root h.word ⟨111,List.infix_refl _⟩
    lo (by rw [length_flatten_replicate];omega)
  obtain ⟨b,X,Y,Z,hb,eq,st,en,_⟩ := fr.hidden_pair one h.old (show ten W <:+: D from ⟨L,R,e.symm⟩) L R
  have d : D=X++ten b++Y++ten b++Z := e.trans eq
  refine ⟨_,_,ClearGate.ten_block hb (P:=X) (Q:=Y++ten b++Z) (by simpa only [List.append_assoc] using d),
    by omega,?_,_,_,ClearGate.ten_block hb d,?_,by omega⟩
  · simp only [List.length_append] at en ⊢;omega
  · simp only [List.length_append];omega

include h in
theorem endgate (one : 1 ≤ n) :
    ∃ u t, ClearGate (nextRoots T one) D u t ∧ P.length+107*a.length ≤ u ∧ t<P.length+109*a.length := by
  obtain ⟨b,X,Y,Z,hb,e,lo,hi,_,_,_,small⟩ := h.root.hidden_five one h.old h.occ
  let L := P++(List.replicate 105 a).flatten++X
  have w : D=L++ten b++(Y++ten b++Z++a++Q) := by
    rw [h.word,show 111=105+5+1 by decide,flatten_replicate_add,flatten_replicate_add,e]
    simp [L,List.append_assoc]
  refine ⟨_,_,ClearGate.ten_block hb w,?_,?_⟩ <;>
    simp only [L,List.length_append,ten,length_flatten_replicate] <;> omega
end HushSpan
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushFence
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

namespace HushSpan

theorem absent_step (g : Cube T (withRoots T) hn N p O)
    (no : j ∉ active N x) : g.w (Function.update x j false) i = g.w x i := by
  have eq : g.v (Function.update x j false)=g.v x := by
    apply g.agree
    intro a ha
    by_cases e : a=j
    · subst a
      rw [Function.update_self]
      cases bit : x j
      · rfl
      exact (no (mem_active.mpr ⟨ha,bit⟩)).elim
    exact Function.update_of_ne e _ _
  rw [Cube.w,Cube.w,eq]

theorem held_left (hi : On N i)
    (guard : i-1 ∈ active N x → ∃ s t, ClearGate (nextRoots T hn) (g.v x).w s t ∧
      ((g.v x).s (i-1)).stop ≤ s ∧ t ≤ ((g.v x).s i).start) :
    g.w (Function.update x (i-1) false) i = g.w x i := by
  have pos := hi.1
  by_cases hit : i-1 ∈ active N x
  swap
  · exact absent_step g hit
  obtain ⟨s,t,gate,left,right⟩ := guard hit
  obtain ⟨hj,bit⟩ := mem_active.mp hit
  have ed := g.pair hj x
  rw [← bit,Function.update_eq_self] at ed
  have new := (g.valid x).bar _ hi
  have old := (g.valid (Function.update x (i-1) false)).bar _ hi
  have keep := (ed.side.mirror g.rules.selected).clear_gate g.rules.selected gate.mirror
    (by simp only [Span.reflect];omega)
  have moved := transport_bar (new.mirror g.rules.selected) keep.1
    (by rw [Span.end_refl new.bound];omega)
    (by rw [FreeGroup.invRev_length];simp only [Span.reflect] at keep;omega)
  have same := ((old.mirror g.rules.selected).inject moved (ed.right _ hi (by omega)).same).1
  have check := congrArg Span.width same
  exact check

theorem held_right (hi : On N i)
    (guard : i+1 ∈ active N x → ∃ s t, ClearGate (nextRoots T hn) (g.v x).w s t ∧
      ((g.v x).s i).stop ≤ s ∧ t ≤ ((g.v x).s (i+1)).start) :
    g.w (Function.update x (i+1) false) i = g.w x i := by
  by_cases hit : i+1 ∈ active N x
  swap
  · exact absent_step g hit
  obtain ⟨s,t,gate,left,right⟩ := guard hit
  obtain ⟨hj,bit⟩ := mem_active.mp hit
  have ed := g.pair hj x
  rw [← bit,Function.update_eq_self] at ed
  have new := (g.valid x).bar _ hi
  have old := (g.valid (Function.update x (i+1) false)).bar _ hi
  have keep := ed.side.clear_gate g.rules.selected gate right
  have moved := transport_bar new keep.1 (by omega)
    (by have := ((g.valid (Function.update x (i+1) false)).bar _ hj).bound
        unfold Span.stop at this;omega)
  exact congrArg Span.width (old.inject moved (ed.left _ hi (by omega)).same).1

variable (h : HushSpan T (g.v x).w P a Q)
include h

theorem unmarked (hit : i ∈ active N x)
    (lo : P.length < ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 109*a.length) :
    i ∈ g.unmarkedActive x := by
  have := h.strip ((g.valid x).bar _ (mem_active.mp hit).1)
  exact Cube.mem_unmarkedActive.mpr ⟨mem_active.mp hit,fun rich45 => h.calm rich45 lo (by omega)⟩

theorem small (hit : i ∈ active N x)
    (lo : P.length < ((g.v x).s i).start)
    (hi' : ((g.v x).s i).start ≤ P.length + 109*a.length) :
    g.w x i < 51*p i := by
  exact (Cube.mem_shortActive.mp (Cube.unmarked_short (h.unmarked hit lo hi'))).2

theorem protected_before (hit : i ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (prev : ∀ j ∈ active N x, j<i → ((g.v x).s j).start ≤ P.length + 30*a.length) :
    g.w (Function.update x (i-1) false) i = g.w x i := by
  have on := (mem_active.mp hit).1
  have pos := on.1
  apply held_left on
  intro j
  obtain ⟨u,t,gate,lo,hi,_⟩ := h.gate hn (P.length+40*a.length) (by omega) (by omega)
  have := h.strip ((g.valid x).bar _ (mem_active.mp j).1)
  have := prev _ j (by omega)
  exact ⟨u,t,gate,by omega,by omega⟩

theorem protected_after (hit : i ∈ active N x)
    (early : ((g.v x).s i).start ≤ P.length+105*a.length)
    (next : ∀ j ∈ active N x, i<j → P.length + 109*a.length < ((g.v x).s j).start) :
    g.w (Function.update x (i+1) false) i = g.w x i := by
  apply held_right (mem_active.mp hit).1
  intro j
  obtain ⟨u,t,gate,lo,hi⟩ := h.endgate hn
  have := h.strip ((g.valid x).bar _ (mem_active.mp hit).1)
  have := next _ j (by omega)
  exact ⟨u,t,gate,by omega,by omega⟩
end HushSpan
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushGates
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

namespace HushSpan
variable (h : HushSpan T D P a Q)
include h

theorem push_left (bar : Bar (nextRoots T hn) D q I)
    (big : 30*q ≤ I.width) (lo : P.length+a.length < I.start)
    (hi : I.start ≤ P.length+109*a.length) :
    ∃ u t, ClearGate (nextRoots T hn) D u t ∧ I.start ≤ u+a.length ∧ t ≤ I.start := by
  have small := h.strip bar
  obtain ⟨J,b,st,w⟩ := bar.previous_power h.word lo (by omega)
  have close := b.smaller_contact bar (by omega)
  unfold Span.contact Span.stop at close
  exact ⟨_,_,ClearGate.part b le_rfl (by unfold Span.stop;omega),by omega,by omega⟩

theorem push_right (bar : Bar (nextRoots T hn) D q I)
    (big : 30*q ≤ I.width) (lo : P.length < I.start)
    (hi : I.start ≤ P.length+107*a.length) :
    ∃ u t, ClearGate (nextRoots T hn) D u t ∧ I.stop ≤ u ∧
      2*t < 2*I.start+3*a.length := by
  have small := h.strip bar
  obtain ⟨J,b,st,w⟩ := bar.next_power h.word lo (by omega)
  have close := bar.smaller_contact b (by omega)
  unfold Span.contact Span.stop at close
  refine ⟨_,_,ClearGate.part (a:=J.start+2*q) b (by omega) (by unfold Span.stop;omega),?_,?_⟩
  · unfold Span.stop;omega
  omega

omit h in
theorem jump (span : HushSpan T (g.v x).w P a Q)
    (hit : i ∈ active N x) (lo : P.length < ((g.v x).s i).start)
    (hi : ((g.v x).s i).start ≤ P.length+107*a.length)
    (left : g.w (Function.update x (i-1) false) i = g.w x i) :
    i+1 ∈ active N x ∧
      2*((g.v x).s (i+1)).start < 2*((g.v x).s i).start + 3*a.length := by
  obtain ⟨on,bit⟩ := mem_active.mp hit
  have short := span.small hit lo (by omega)
  have len := (g.endpoint_estimate (Cube.mem_shortActive.mpr ⟨⟨on,bit⟩,short⟩) (.inl left)).1
  unfold Cube.w at len
  obtain ⟨u,t,gate,l,r⟩ := span.push_right ((g.valid x).bar _ on) (by omega) lo hi
  by_contra no
  apply short.not_ge
  apply g.two_protected on bit left
  apply held_right on
  intro yes
  exact ⟨u,t,gate,l,by have := mt (fun h => And.intro yes h) no;omega⟩
end HushSpan
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushCap
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

namespace HushSpan
variable (h : HushSpan T D P a Q)
include h

theorem free_short (f : Sec72.Free (nextRoots T hn).set 10 Y) (fr : FracPower a Y) :
    Y.length < 2*a.length := by
  by_contra! long
  obtain ⟨j,hj⟩ := S44.rot_pow_prefix (k:=2) h.root.1.length_pos fr long
  obtain ⟨rt,W,old,sub⟩ := h.root.phase_old hn h.old h.occ j
  obtain ⟨b,hb,⟨z,part⟩,_⟩ := rt.hidden_root hn old sub
  have two : (a.rotate j).rotate z <:+: (List.replicate 2 (a.rotate j)).flatten := by
    simpa using (rotation_infix (a.rotate j) z 1)
  exact f b hb (part.trans (two.trans hj.isInfix))

theorem short_edge (dense : ¬QuietPowers T a 20) (e : M=L++X++R) (eq : M=A++Y++B) (fr : FracPower a X)
    (f : Sec72.Free (nextRoots T hn).set 10 Y) :
    min (L.length+X.length) (A.length+Y.length) <
      max L.length A.length + a.length := by
  by_contra! long
  obtain ⟨J,W,K,e',st,sz,sub⟩ := word_frame e
    (i:=max L.length A.length) (j:=min (L.length+X.length) (A.length+Y.length))
    (by omega) (by omega) (by omega)
  have sub' : W <:+: Y := by
    have len := congrArg List.length (eq.symm.trans e')
    simp only [List.length_append] at len
    have pre : A <+: J++W++K := ⟨Y++B,by rw [←List.append_assoc,←eq,e']⟩
    have suf : B <:+ J++W++K := ⟨A++Y,eq.symm.trans e'⟩
    obtain ⟨U,rU⟩ := List.prefix_of_prefix_length_le pre
      (show J <+: J++W++K from ⟨W++K,by simp⟩) (by omega)
    obtain ⟨V,rV⟩ := List.suffix_of_suffix_length_le suf (List.suffix_append _ _) (by omega)
    refine ⟨U,V,?_⟩
    apply List.append_cancel_right (bs:=B)
    apply List.append_cancel_left (as:=A)
    simpa only [←rU,←rV,List.append_assoc] using e'.symm.trans eq
  have fw := Sec72.fracPower_infix fr sub
  have soon : W.length < a.length := by
    by_contra! bad
    obtain ⟨j,hj⟩ := S44.rot_pow_prefix (k:=1) h.root.1.length_pos fw (by omega)
    rw [S41.pow_one] at hj
    obtain ⟨rt,W',old,hit⟩ := h.root.phase_old hn h.old h.occ j
    have free : Sec72.Free (nextRoots T hn).set 10 (a.rotate j) :=
      fun c hc occ => f c hc (occ.trans (hj.isInfix.trans sub'))
    have quiet : QuietPowers T (a.rotate j) 20 :=
      fun _ hc _ => count_first hn rt old hit free hc
    obtain ⟨j',eq'⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate j) from ⟨j,rfl⟩)
    exact dense (eq' ▸ quiet.rotate j')
  omega

theorem free_dense (dense : ¬QuietPowers T a 20)
    (f : Sec72.Free (nextRoots T hn).set 10 Y) (fr : FracPower a Y) :
    Y.length < a.length := by
  have cut : Y=[]++Y++[] := by simp
  have := h.short_edge (hn:=hn) dense cut cut fr f
  simpa using this

theorem short_frame (e : M=L++X++R) (eq : M=A++Y++B) (fr : FracPower a X)
    (f : Sec72.Free (nextRoots T hn).set 10 Y ∨ ∃ b, b ∈ (nextRoots T hn).set ∧ FracPower b Y) :
    min (L.length+X.length) (A.length+Y.length) <
      max L.length A.length + 2*a.length := by
  by_contra! long
  obtain ⟨J,W,K,e',st,sz,sub⟩ := word_frame e
    (i:=max L.length A.length) (j:=min (L.length+X.length) (A.length+Y.length))
    (by omega) (by omega) (by omega)
  have sub' : W <:+: Y := by
    have len := congrArg List.length (eq.symm.trans e')
    simp only [List.length_append] at len
    have pre : A <+: J++W++K := ⟨Y++B,by rw [←List.append_assoc,←eq,e']⟩
    have suf : B <:+ J++W++K := ⟨A++Y,eq.symm.trans e'⟩
    obtain ⟨U,rU⟩ := List.prefix_of_prefix_length_le pre
      (show J <+: J++W++K from ⟨W++K,by simp⟩) (by omega)
    obtain ⟨V,rV⟩ := List.suffix_of_suffix_length_le suf (List.suffix_append _ _) (by omega)
    refine ⟨U,V,?_⟩
    apply List.append_cancel_right (bs:=B)
    apply List.append_cancel_left (as:=A)
    simpa only [←rU,←rV,List.append_assoc] using e'.symm.trans eq
  have fw := Sec72.fracPower_infix fr sub
  have soon : W.length < 2*a.length := by
    rcases f with f|⟨b,hb,fb⟩
    · exact h.free_short (hn:=hn) (fun c hc cyc => f c hc (cyc.trans sub')) fw
    exact splice_overlap hn (D:=withRoots T) rfl h.root.1 h.root.2.2 h.old h.occ
      ((Selection.root_iff hn).mpr hb) fw (Sec72.fracPower_infix fb sub')
  omega

theorem cap (structured : QuietCenter T hn M) (fr : FracPower a X) (sub : X <:+: M) :
    X.length < 6*a.length := by
  obtain ⟨L,R,z⟩ := sub
  obtain ⟨A,Y,B,w,fa,fb,fy⟩ := structured
  have e := z.symm
  have first := h.short_frame (hn:=hn) e (show M=[]++A++(Y++B) by rw [w];simp)
    fr (.inl fa)
  have mid := h.short_frame (hn:=hn) e w fr fy
  have last := h.short_frame (hn:=hn) e (show M=(A++Y)++B++[] by simp [w])
    fr (.inl fb)
  have len := congrArg List.length (z.trans w)
  simp only [List.length_nil,List.length_append] at first last len
  omega
theorem cap_dense (dense : ¬QuietPowers T a 20) (structured : QuietCenter T hn M) (fr : FracPower a X) (sub : X <:+: M) :
    X.length < 4*a.length := by
  obtain ⟨L,R,z⟩ := sub
  obtain ⟨A,Y,B,w,fa,fb,fy⟩ := structured
  have e := z.symm
  have first := h.short_edge (hn:=hn) dense e (show M=[]++A++(Y++B) by rw [w];simp)
    fr fa
  have mid := h.short_frame (hn:=hn) e w fr fy
  have last := h.short_edge (hn:=hn) dense e (show M=(A++Y)++B++[] by simp [w])
    fr fb
  have len := congrArg List.length (z.trans w)
  simp only [List.length_nil,List.length_append] at first last len
  omega
end HushSpan
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushPair
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

theorem HushSpan.no_pair (h : HushSpan T D P a Q)
    (pair : PairClear (nextRoots T hn) D l r (armMark (nextRoots T hn) D l r))
    (lo : P.length < l) (hi : l + 10*a.length ≤ P.length + 111*a.length)
    (limit : r < P.length + 111*a.length) (room : l+7*a.length ≤ r) : False := by
  obtain ⟨s,t,⟨y,cy,ey,ry⟩,low,up,v,w,⟨z,cz,ez,rz⟩,mid,high⟩ := h.gate hn l lo.le hi
  subst t w
  obtain ⟨f,g,⟨lb,lt,rb,w,cw,rich45,rd⟩,first,last⟩ :=
    pair y z s v cy cz (by omega) mid (by omega) ry rz
  have small := h.reading cw rd
  obtain ⟨b,mb,sb,tb⟩ := rich45 (by omega) (by omega)
  have good := Marks.mem_iff.mp mb
  have rg : Square.Rich (nextRoots T hn) D b.line.p ⟨b.start,b.width⟩ := ordered_rich mb
  have sz : (⟨b.start,b.width⟩ : Span).stop=b.stop := Nat.add_sub_of_le good.run.order
  exact h.calm rg (by simp;omega) (by omega)
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushCenter
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

theorem QuietCenter.visible (structured : QuietCenter T hn M)
    (bar : Bar (nextRoots T hn) (U++M++V) q I)
    (large : max U.length I.start + 31*q < min (U.length+M.length) I.stop) :
    ∃ A G B, M=A++G++B ∧
      Sec72.Free (nextRoots T hn).set 10 A ∧ Sec72.Free (nextRoots T hn).set 10 B ∧
      I.start ≤ U.length+A.length ∧ U.length+A.length+G.length ≤ I.stop := by
  obtain ⟨A,G,B,rfl,fa,fb,fg⟩ := structured
  have free {W} (f : Sec72.Free (nextRoots T hn).set 10 W) :
      Fits (nextRoots T hn).set 20 W := by
    intro b hb Y sub fr
    have := Sec72.Free.bnd (nextRoots T hn).rotate hb f Y sub fr
    omega
  have pos := bar.pos
  obtain ⟨_,x,cx,rfl,rx⟩ := bar
  have fst := inside (P:=U) (Q:=G++B++V) (free fa) cx
    (show Reads (U++A++(G++B++V)) x I.start I.stop from
      by simpa only [List.append_assoc] using rx.toReads)
  have snd := inside (P:=U++A++G) (Q:=V) (free fb) cx
    (show Reads (U++A++G++B++V) x I.start I.stop from
      by simpa only [List.append_assoc] using rx.toReads)
  simp only [List.length_append] at fst snd large
  rcases fg with fg|⟨a,ha,frac⟩
  · have := inside (P:=U++A) (Q:=B++V) (free fg) cx
      (show Reads (U++A++G++(B++V)) x I.start I.stop from
        by simpa only [List.append_assoc] using rx.toReads)
    rw [List.length_append] at this
    omega
  obtain ⟨t,rd⟩ := (frac_iff ha.prim (U++A) G (B++V)).mp frac
  let y := lineOf a ha.prim t
  have cy : (nextRoots T hn).family.current y := ⟨a,ha,t,rfl⟩
  have ry : Reads (U++(A++G++B)++V) y (U.length+A.length) (U.length+A.length+G.length) := by
    simpa only [List.append_assoc,List.length_append] using rd
  have xy : x=y := by
    by_contra ne
    have agr := rx.common ry (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
    have := (Geometry.overlap cx cy ne agr).1
    omega
  subst x
  refine ⟨A,G,B,rfl,fa,fb,?_,?_⟩
  · by_contra! bad
    exact rx.left (I.start-1) (by omega) (ry.at_pos _ (by omega) (by omega))
  by_contra! bad
  exact rx.right (ry.at_pos I.stop (by omega) (by omega))

theorem HushSpan.pull (h : HushSpan T (g.v x).w P a Q)
    (cp : ClearCopy O (g.v x) (active N x) j l w s)
    (eq : O.w=U++M++V)
    (low : P.length ≤ l) (high : l+w ≤ P.length+109*a.length)
    (late : l ≤ t) (early : t+u ≤ l+w)
    (fromL : U.length ≤ s+(t-l))
    (toR : s+(t+u-l) ≤ U.length+M.length) :
    ∃ X, FracPower a X ∧ X <:+: M ∧ X.length=u := by
  obtain ⟨A,X,B,e,la,lx,sub⟩ := word_frame h.word (i:=t) (j:=t+u)
    (by omega) (by omega) (by rw [length_flatten_replicate];omega)
  obtain ⟨L,Y,R,f,ll,ly,sub'⟩ := word_frame eq fromL (by omega) toR
  have same : X = Y := by
    apply List.ext_getElem?
    intro i
    by_cases lt : i < X.length
    · have read := cp.at_pos (t-l+i) (by omega)
      rwa [e,f,show l+(t-l+i)=A.length+i by omega,show s+(t-l+i)=L.length+i by omega,
        at_middle A X B lt,at_middle L Y R (by omega)] at read
    rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  have fr := Sec72.fracPower_infix (show FracPower a (List.replicate 111 a).flatten from
      ⟨111,List.infix_refl _⟩) sub
  rw [same] at fr
  exact ⟨Y,fr,sub',by omega⟩
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushShell
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

theorem HushSpan.left_end [Stable T] (h : HushSpan T (g.v (Incoming.solve ch n)).w P a Q)
    (rec : Records g ch) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live ch j → (entry ch j).tie = g.priority listCode j)
    (lb : 191 ≤ n) (left : X ∈ Decided.fixedWords T)
    (pre : U <+: X)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve ch n)).w U F)
    (eq : O.w=U++M++V)
    (cp : ClearCopy O (g.v (Incoming.solve ch n)) (active N (Incoming.solve ch n)) j l w s)
    (sl : P.length < l) (el : l+7*a.length ≤ F.length)
    (sr : F.length ≤ l+w) (er : F.length ≤ P.length+94*a.length) :
    U.length ≤ s+(F.length-l) := by
  have pos := h.root.1.length_pos
  have orig : U <+: O.w := ⟨M++V,by rw [eq,List.append_assoc]⟩
  have tip : V <:+ O.w := ⟨U++M,eq.symm⟩
  have size : O.w.length=U.length+M.length+V.length := by rw [eq,List.length_append,List.length_append]
  have := cp.pos
  have := cp.oldPos
  have := cp.oldBound
  have := cp.bound
  by_contra! bad
  by_cases ex : ∃ i ∈ active N (Incoming.solve ch n), i ≤ j
  · obtain ⟨i,on,ij⟩ := ex
    have step := cp.left i on ij
    have pair := rec.copy_pair (l:=l) (r:=F.length) (s:=s) ix tg left pre orig on
      (by unfold Span.stop at step;omega) bad.le (show F.length ≤ (g.v (Incoming.solve ch n)).w.length by omega)
      (fun u hu => cp.at_pos u (by omega))
    exact h.no_pair pair (by omega) (by omega) (by omega) (by omega)
  push Not at ex
  have fst := cp.first ex
  have same := cp.prefix_same ex
  let W := O.w.take (s+w+1)
  have out : W <+: (g.v (Incoming.solve ch n)).w := by
    unfold W
    rw [←same]
    exact List.take_prefix ..
  have len : W.length=s+w+1 := by unfold W;rw [List.length_take];omega
  have ow : W <+: O.w := List.take_prefix ..
  apply ml
  rcases le_total U.length W.length with le|le
  · exact ⟨U,(List.prefix_of_prefix_length_le orig ow le).trans out,List.prefix_refl _,by omega⟩
  exact ⟨W,out,List.prefix_of_prefix_length_le ow orig le,by omega⟩

theorem HushSpan.right_end [Stable T] (h : HushSpan T (g.v (Incoming.solve ch n)).w P a Q)
    (rec : Records g ch) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live ch j → (entry ch j).tie = g.priority listCode j)
    (lb : 191 ≤ n) (right : Z ∈ Decided.fixedWords T)
    (suf : V <:+ Z)
    (mr : ¬ ReachesRight (g.v (Incoming.solve ch n)).w V G)
    (eq : O.w=U++M++V)
    (cp : ClearCopy O (g.v (Incoming.solve ch n)) (active N (Incoming.solve ch n)) j l w s)
    (sl : l ≤ t) (el : P.length < t) (up : t ≤ P.length+100*a.length)
    (sr : t+7*a.length ≤ l+w) (er : l+w ≤ P.length+109*a.length)
    (room : t+G.length ≤ (g.v (Incoming.solve ch n)).w.length) :
    s+(t-l) ≤ U.length+M.length := by
  have pos := h.root.1.length_pos
  have orig : U <+: O.w := ⟨M++V,by rw [eq,List.append_assoc]⟩
  have tip : V <:+ O.w := ⟨U++M,eq.symm⟩
  have size : O.w.length=U.length+M.length+V.length := by rw [eq,List.length_append,List.length_append]
  have := cp.pos
  have := cp.oldPos
  have := cp.oldBound
  have := cp.bound
  by_contra! bad
  by_cases ex : ∃ i ∈ active N (Incoming.solve ch n), j < i
  · obtain ⟨i,on,ji⟩ := ex
    have step := cp.right i on ji
    let u := t
    have ug : l ≤ u := by unfold u;omega
    have uh : u+7*a.length ≤ l+w := by unfold u;omega
    have pair := right_pair (l:=u) (r:=l+w) (s:=s+(u-l)) rec ix tg (by omega) right suf tip on
      (by unfold Span.stop;omega) (by unfold u;omega)
      (show l+w ≤ (g.v (Incoming.solve ch n)).w.length by omega) (by
        intro v hv
        have := cp.at_pos (u-l+v) (by omega)
        rwa [show l+(u-l+v)=u+v by omega,← Nat.add_assoc s] at this)
    exact h.no_pair pair (by omega) (by unfold u;omega) (by omega) uh
  push Not at ex
  have lst := cp.last ex
  have same := cp.suffix_same ex
  let W := O.w.drop (s-1)
  have out : W <:+ (g.v (Incoming.solve ch n)).w := by
    unfold W
    rw [←same]
    exact List.drop_suffix ..
  have len : W.length=O.w.length-(s-1) := List.length_drop
  have ow : W <:+ O.w := List.drop_suffix ..
  apply mr
  rcases le_total V.length W.length with le|le
  · exact ⟨V,(List.suffix_of_suffix_length_le tip ow le).trans out,List.suffix_refl _,by omega⟩
  exact ⟨W,out,List.suffix_of_suffix_length_le ow tip le,by omega⟩
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushRows
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

namespace HushSpan
variable (h : HushSpan T (g.v x).w P a Q)

theorem pigeon (count : (g.unmarkedActive x).card ≤ 2)
    (one : i ∈ g.unmarkedActive x) (two : j ∈ g.unmarkedActive x)
    (three : t ∈ g.unmarkedActive x) (first : i<j) (last : j<t) : False := by
  have sub : ({i,j,t} : Finset ℕ) ⊆ g.unmarkedActive x := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact one
    · exact two
    exact three
  have := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp;omega),
    Finset.card_insert_of_notMem (by simp;omega),Finset.card_singleton] at this
  omega

include h

theorem pick (count : (g.unmarkedActive x).card ≤ 2)
    (med : t ∈ active N x)
    (low : P.length+60*a.length ≤ ((g.v x).s t).start)
    (up : ((g.v x).s t).start < P.length+106*a.length) :
    ∃ i, i ∈ active N x ∧ P.length+50*a.length ≤ ((g.v x).s i).start ∧
      ((g.v x).s i).start < P.length+106*a.length ∧
      ∀ j ∈ active N x, j<i → ((g.v x).s j).start ≤ P.length+30*a.length := by
  have pos := h.root.1.length_pos
  have mt := h.unmarked med (by omega) (by omega)
  have order : ∀ j ∈ active N x, j<t → ((g.v x).s j).start < ((g.v x).s t).start :=
    fun j hit lt => (g.valid x).lt _ _ (mem_active.mp hit).1 (mem_active.mp med).1 lt
  by_cases prior : ∃ i ∈ active N x, i<t ∧ P.length+50*a.length ≤ ((g.v x).s i).start
  · obtain ⟨i,hit,lt,lo⟩ := prior
    have := order i hit lt
    refine ⟨i,hit,lo,by omega,?_⟩
    intro j act ji
    by_contra! late
    have := order j act (by omega)
    exact pigeon count (h.unmarked act (by omega) (by omega))
      (h.unmarked hit (by omega) (by omega)) mt ji lt
  have lock : g.w (Function.update x (t-1) false) t = g.w x t := by
    have on := (mem_active.mp med).1
    have p := on.1
    apply held_left on
    intro before
    have small : ((g.v x).s (t-1)).start < P.length+50*a.length :=
      lt_of_not_ge fun ge => prior ⟨_,before,by omega,ge⟩
    obtain ⟨u,v,gate,left,right,_⟩ := h.gate hn (P.length+53*a.length) (by omega) (by omega)
    have := h.strip ((g.valid x).bar _ (mem_active.mp before).1)
    exact ⟨u,v,gate,by omega,by omega⟩
  obtain ⟨after,late⟩ := h.jump med (by omega) (by omega) lock
  have := (g.valid x).lt _ _ (mem_active.mp med).1 (mem_active.mp after).1 (by omega)
  refine ⟨t,med,by omega,up,?_⟩
  intro j hit jt
  by_contra! gt
  have := order _ hit jt
  exact pigeon count (h.unmarked hit (by omega) (by omega)) mt
    (h.unmarked after (by omega) (by omega)) jt (by omega)

theorem after (count : (g.unmarkedActive x).card ≤ 2)
    (hit : i ∈ active N x) (hit' : i+1 ∈ active N x)
    (lo : P.length < ((g.v x).s i).start) (hi : ((g.v x).s (i+1)).start ≤ P.length+109*a.length) :
    ∀ j ∈ active N x, i+1<j → P.length+109*a.length < ((g.v x).s j).start := by
  intro j act lt
  by_contra! bad
  have := (g.valid x).lt _ _ (mem_active.mp hit).1 (mem_active.mp hit').1 (by omega)
  have := (g.valid x).lt _ _ (mem_active.mp hit').1 (mem_active.mp act).1 lt
  exact pigeon count (h.unmarked hit lo (by omega)) (h.unmarked hit' (by omega) hi)
    (h.unmarked act (by omega) bad) (by omega) lt
end HushSpan
end Burnside253.Paths.WindowTurn
end

-- Burnside253/HushSplit
section
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

namespace HushSpan
variable (h : HushSpan T (g.v x).w P a Q)
include h

theorem bypass (none : ∀ i ∈ active N x, P.length+60*a.length ≤ ((g.v x).s i).start →
        P.length+106*a.length ≤ ((g.v x).s i).start) :
    ∃ j l w s, ClearCopy O (g.v x) (active N x) j l w s ∧
      P.length < l ∧ l ≤ P.length+70*a.length ∧
      P.length+105*a.length ≤ l+w ∧ l+w ≤ P.length+109*a.length ∧
      (P.length+107*a.length ≤ l+w ∨ ¬ QuietPowers T a 20) := by
  have pos := h.root.1.length_pos
  obtain ⟨f,l,left,low,high,_⟩ := h.gate hn (P.length+64*a.length) (by omega) (by omega)
  have := left.bounds
  let R := (active N x).filter fun i => P.length+60*a.length ≤ ((g.v x).s i).start
  have split : ∃ j u t, ClearGate (nextRoots T hn) (g.v x).w u t ∧
      P.length+105*a.length ≤ u ∧ u ≤ P.length+109*a.length ∧
      (P.length+107*a.length ≤ u ∨ ¬ QuietPowers T a 20) ∧
      (∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop ≤ f) ∧
      (∀ i ∈ active N x, j<i → t ≤ ((g.v x).s i).start) := by
    by_cases ex : R.Nonempty
    · let i := R.min' ex
      obtain ⟨hit,lim⟩ := Finset.mem_filter.mp (R.min'_mem ex)
      change i ∈ active N x at hit
      have large := none _ hit lim
      have on := (mem_active.mp hit).1
      have ip := on.1
      have early : ∀ j ∈ active N x, j ≤ i-1 → ((g.v x).s j).stop ≤ f := by
        intro j hj ji
        have small : ((g.v x).s j).start < P.length+60*a.length := by
          by_contra! ge
          have le : i ≤ j := R.min'_le _ (Finset.mem_filter.mpr ⟨hj,ge⟩)
          omega
        have := h.strip ((g.valid x).bar _ (mem_active.mp hj).1)
        omega
      have offer : ∃ u t, ClearGate (nextRoots T hn) (g.v x).w u t ∧
          P.length+105*a.length ≤ u ∧ u ≤ P.length+109*a.length ∧
      (P.length+107*a.length ≤ u ∨ ¬ QuietPowers T a 20) ∧ t ≤ ((g.v x).s i).start := by
        by_cases late : P.length+109*a.length < ((g.v x).s i).start
        · obtain ⟨u,t,gate,lo,hi⟩ := h.endgate hn
          have := gate.bounds
          exact ⟨u,t,gate,by omega,by omega,.inl (by omega),by omega⟩
        have lock : g.w (Function.update x (i-1) false) i = g.w x i :=
          held_left on (fun prev => ⟨f,l,left,early _ prev le_rfl,by omega⟩)
        have short := Cube.unmarked_short (h.unmarked hit (by omega) (by omega))
        have big := (g.endpoint_estimate short (.inl lock)).1
        unfold Cube.w at big
        obtain ⟨u,t,gate,lo,hi⟩ := h.push_left ((g.valid x).bar _ on) (by omega)
          (by omega) (by omega)
        have := gate.bounds
        have dense := h.not_quiet ((g.valid x).bar _ on) (by omega) (by omega) (by omega)
        exact ⟨u,t,gate,by omega,by omega,.inr dense,hi⟩
      obtain ⟨u,t,gate,lo,hi,den,ts⟩ := offer
      refine ⟨i-1,u,t,gate,lo,hi,den,early,?_⟩
      intro j hj ij
      rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
      · exact ts
      exact ts.trans ((g.valid x).lt _ _ on (mem_active.mp hj).1 lt).le
    obtain ⟨u,t,gate,lo,hi⟩ := h.endgate hn
    have := gate.bounds
    refine ⟨N,u,t,gate,by omega,by omega,.inl (by omega),?_,?_⟩
    · intro i hit _
      have small : ((g.v x).s i).start < P.length+60*a.length :=
        lt_of_not_ge fun ge => ex ⟨i,Finset.mem_filter.mpr ⟨hit,ge⟩⟩
      have := h.strip ((g.valid x).bar _ (mem_active.mp hit).1)
      omega
    intro i hit lt
    exact (lt.not_ge (mem_active.mp hit).1.2).elim
  obtain ⟨j,u,t,gate,lo,hi,den,early,late⟩ := split
  have := gate.bounds
  obtain ⟨s,cp⟩ := (g.reach x).clear_copy g.rules (j:=j) (c:=l) (w:=u-l)
    (by omega) (by omega) (fun i hit ij => ⟨f,left,early i hit ij⟩)
    (fun i hit ji => ⟨t,by rw [Nat.add_sub_of_le (by omega : l≤u)];exact gate,late i hit ji⟩)
  refine ⟨j,l,u-l,s,cp,by omega,by omega,by omega,by omega,?_⟩
  rwa [Nat.add_sub_of_le (by omega : l ≤ u)]
end HushSpan
end Burnside253.Paths.WindowTurn
end
