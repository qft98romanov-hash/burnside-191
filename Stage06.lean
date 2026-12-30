module
public import Stage03
public import Stage04
public import Stage05

@[expose] public section

-- Burnside253/Diamond
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # A diamond for ordered maximal turns -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
variable {a a' b b' L U R S P V Q W L' U' R' S' P' V' Q' W' M : Wd m}

namespace Diamond

/-- The common middle includes the overlap exactly once. -/
theorem middle (same : L++U++R = P++V++Q) (order : L.length < P.length) :
    ∃ M, L++U++R = L++M++Q := by
  have pre : L <+: P++V++Q := by
    rw [← same]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  obtain ⟨A,h⟩ := List.prefix_of_prefix_length_le pre
    ((List.prefix_append P V).trans (List.prefix_append _ Q)) order.le
  exact ⟨A++V,by rw [same,← h,List.append_assoc L A V]⟩

theorem direct (same : L++U++R = L++M++Q)
    (afterLeft : T.can k (L++FreeGroup.invRev S++R) = P'++V'++Q)
    (right : W++V = W'++V') :
    T.can k (P'++FreeGroup.invRev W'++Q) =
      T.can k (L++FreeGroup.invRev (U++S)++M++FreeGroup.invRev (W++V)++Q) := by
  have e := rightClass T P' V' Q W'
  rw [← afterLeft,← right,leftClass T L U R S,same,T.toTower.cls_can le_rfl] at e
  apply (T.toTower.cls_eq_iff le_rfl).mp
  rw [e]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

end Diamond

/-- Both second turns are literal normalizations of a single word
with the inverse left relator inserted at the start of the first
reading and the inverse right relator inserted at the end of the second. -/
theorem Ready.diamond_word (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (same : L++U++R = P++V++Q) (order : L.length < P.length)
    (left' : Ready T D L U' R' a' S') (right' : Ready T D P' V' Q b' W')
    (afterLeft : T.can k (L++FreeGroup.invRev S++R) = P'++V'++Q)
    (afterRight : T.can k (P++FreeGroup.invRev W++Q) = L++U'++R')
    (longL : 11*a.length ≤ U.length) (longR : 11*b.length ≤ V.length)
    (keepLeft : U.take (11*a.length) <+: U')
    (keepRight : V.drop (V.length-11*b.length) <:+ V') :
    ∃ M, L++U++R = L++M++Q ∧
      T.can k (P'++FreeGroup.invRev W'++Q) =
        T.can k (L++FreeGroup.invRev (U++S)++M++FreeGroup.invRev (W++V)++Q) ∧
      T.can k (L++FreeGroup.invRev S'++R') =
        T.can k (L++FreeGroup.invRev (U++S)++M++FreeGroup.invRev (W++V)++Q) := by
  have e := Diamond.atStart left.root left'.root left.eq left'.eq longL keepLeft
  have f := Diamond.atEnd right.pos right.root right'.root right.eq right'.eq longR keepRight
  obtain ⟨M,hm⟩ := Diamond.middle same order
  have direct := Diamond.direct hm afterLeft f
  exact ⟨M,hm,direct,(Diamond.commute same afterLeft afterRight e f).symm.trans direct⟩

theorem Ready.diamond (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (same : L++U++R = P++V++Q) (order : L.length < P.length)
    (left' : Ready T D L U' R' a' S') (right' : Ready T D P' V' Q b' W')
    (afterLeft : T.can k (L++FreeGroup.invRev S++R) = P'++V'++Q)
    (afterRight : T.can k (P++FreeGroup.invRev W++Q) = L++U'++R')
    (longL : 11*a.length ≤ U.length) (longR : 11*b.length ≤ V.length)
    (keepLeft : U.take (11*a.length) <+: U')
    (keepRight : V.drop (V.length-11*b.length) <:+ V') :
    T.can k (P'++FreeGroup.invRev W'++Q) = T.can k (L++FreeGroup.invRev S'++R') := by
  obtain ⟨_,_,e,f⟩ := left.diamond_word right same order left' right' afterLeft afterRight longL longR
    keepLeft keepRight
  exact e.trans f.symm

theorem Ready.diamond' (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (same : L++U++R = P++V++Q) (order : L.length < P.length)
    (left' : Ready T D L' U' R' a' S') (right' : Ready T D P' V' Q' b' W')
    (afterLeft : T.can k (L++FreeGroup.invRev S++R) = P'++V'++Q')
    (afterRight : T.can k (P++FreeGroup.invRev W++Q) = L'++U'++R')
    (longL : 11*a.length ≤ U.length) (longR : 11*b.length ≤ V.length)
    (keepLeft : L++U.take (11*a.length) = L'++U'.take (11*a.length))
    (keepRight : V.drop (V.length-11*b.length)++Q = V'.drop (V'.length-11*b.length)++Q')
    (lenLeft : L.length = L'.length) (lenRight : Q.length = Q'.length) :
    T.can k (P'++FreeGroup.invRev W'++Q') = T.can k (L'++FreeGroup.invRev S'++R') := by
  have le := congrArg (List.take L.length) keepLeft
  rw [List.take_left,lenLeft,List.take_left] at le
  subst L'
  have re : Q = Q' := by
    have s : Q <:+ V'.drop (V'.length-11*b.length)++Q' := by
      rw [← keepRight]; exact List.suffix_append _ _
    exact (List.suffix_of_suffix_length_le s (List.suffix_append _ _) lenRight.le).eq_of_length
      lenRight
  subst Q'
  apply left.diamond right same order left' right' afterLeft afterRight longL longR
  · rw [List.append_cancel_left keepLeft]
    exact List.take_prefix _ _
  · rw [List.append_cancel_right keepRight]
    exact List.drop_suffix _ _

end Burnside253.Paths
end

-- Burnside253/Remaining
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! Which families can actually obstruct the period step?
At a small cyclic bound one old-normalized thirtieth power suffices. -/
namespace Burnside253.Inside
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
variable {m n i K w : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)

def Long (i K : ℕ) (a : Wd m) : Prop :=
  ∃ j b, b ∈ Rt T (i+1) ∧ (List.replicate (K-1) b).flatten <+: a.rotate j

/-- No claim about the canonical form of a product or stabilization at
the next level enters the small-period argument. -/
theorem witness_or_long (hn : 110 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hk : 52 ≤ K)
    (fix : ∀ X, X ∈ T.Can i → Bounded T (i+1) K X → X ∈ T.Can (i+1))
    {a : Wd m} (ha : Primitive a) (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (old : ∃ X ∈ T.Can i, (List.replicate 10 a).flatten <:+: X) :
    Witness T (i+1) a ∨ Long T i K a := by
  by_cases small : ∀ N, Bounded T (i+1) K (List.replicate N a).flatten
  · left
    obtain ⟨j,L,U,h⟩ := seam T hn h7 h11 h12 hi h5 h9 hk ha hne old small
    obtain ⟨e,b⟩ := h 10 le_rfl
    exact ⟨a.rotate j,_,conj_rot _ _,fix _ (by rw [← e];exact T.can_mem i (rk_pred hi) _) b,
      L,U,rfl⟩
  · right
    unfold Bounded at small
    push Not at small
    obtain ⟨N,b,u,hb,f,h,l⟩ := small
    apply large_rotation T (T.ih3At (by omega) hi) hne hb f h
    rwa [show K-1+1=K by omega]

/-- The literal long block is an additional hypothesis on the remaining
families. There are still infinitely many possible families. -/
def Remaining (i w K : ℕ) : Prop :=
  ∀ (a L U : Wd m), Primitive a → FreeGroup.mk a ^ n ∉ relN T.Rel (i+1) →
    (∀ N, 10 ≤ N → T.can i (List.replicate (N+20) a).flatten =
      L ++ (List.replicate N a).flatten ++ U ∧
      Bounded T (i+1) w (L ++ (List.replicate N a).flatten ++ U)) →
    Long T i K a → Witness T (i+1) a

theorem restrict_occurs (hn : 110 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hk : 52 ≤ K)
    (fix : ∀ X, X ∈ T.Can i → Bounded T (i+1) K X → X ∈ T.Can (i+1))
    (rest : Remaining T i w K) : Occurs T i w := by
  intro a L U ha ne fam
  have old : ∃ X ∈ T.Can i, (List.replicate 10 a).flatten <:+: X :=
    ⟨_,T.can_mem i (rk_pred hi) _,L,U,(fam 10 le_rfl).1.symm⟩
  exact (witness_or_long T hn h7 h11 h12 hi h5 h9 hk fix ha ne old).elim id
    (rest a L U ha ne fam)

end Burnside253.Inside

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n k K w : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {f : Wd m → D.Can}

theorem Setup.complete (hn : 208 ≤ n) (hs : Selection.UpTo T k) (h : Setup T D f)
    (hk : 52 ≤ K)
    (fix : ∀ X, X ∈ T.Can k → Bounded (setData T D).toTower (k+1) K X → X ∈ D.Can)
    (rest : Remaining (setData T D).toTower k w K) : WordStep T D f w := by
  let E := install h.toData (le_trans (by decide) hn)
  have through : Step.Through12 T E := h.through hn hs
  let V := Step.partialTower (le_trans (by decide) hn) T E through
  have h5 : RootOverlap V.toTower k :=
    RootOverlap.ofSelection V.toTower (by omega) (Step.new_rel T E through)
  have share : ∀ X, X ∈ V.Can k → Bounded V.toTower (k+1) K X → X ∈ V.Can (k+1) := by
    intro X hx hb
    rw [show V.Can (k+1) = D.Can from setData_Can_succ T E]
    rw [show V.Can k = T.Can k from setData_Can_of_le T E le_rfl] at hx
    exact fix X hx hb
  have eo : V.can k = (setData T D).can k :=
    (setData_can_of_le T E le_rfl).trans (setData_can_of_le T D le_rfl).symm
  have hh : Remaining V.toTower k w K := by
    unfold Remaining
    rw [eo]
    exact rest
  have all := restrict_occurs V.toTower (by omega) V.h7 V.h11 V.h12 le_rfl h5
    ((setData T E).ih9 k le_rfl) hk share hh
  unfold Occurs at all
  rw [eo] at all
  exact ⟨h,all⟩

/-- The old IH4 threshold already removes all families except those
with at least floor((n-104)/2)-1 copies of a selected root. -/
theorem Setup.reduce (hn : 208 ≤ n) (hs : Selection.UpTo T k) (h : Setup T D f)
    (rest : Remaining (setData T D).toTower k w ((n-104)/2)) : WordStep T D f w := by
  refine h.complete hn hs (by omega) ?_ rest
  intro X hx hb
  have e : (f X).val = X := by
    apply h.small X hx
    intro a ha u hu fu
    rw [← LocalGeometry.rt_eq T D] at ha
    have b := hb a u ha fu hu
    have t := Nat.mul_le_mul_right a.length (show 2*((n-104)/2) ≤ n-104 by omega)
    rw [Nat.mul_assoc] at t
    omega
  exact e ▸ (f X).property

def Reduced (n w : ℕ) : Prop :=
  ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)), Selection.UpTo T (j+1) →
    ∃ (D : RankData 2) (f : Wd 2 → D.Can), Setup T D f ∧
      Remaining (setData T D).toTower (j+1) w ((n-104)/2)

theorem from_reduced (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : Reduced n ((n+83)/2)) : Infinite (Burnside 2 n) := by
  apply from_words hn ho
  intro j T hs
  obtain ⟨D,f,step,rest⟩ := h j T hs
  exact ⟨D,f,step.reduce hn hs rest⟩

theorem reduced253 (h : Reduced 253 168) :
    Infinite (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin 2) | ∃ x, g = x ^ 253}) :=
  from_reduced (by decide) (by decide) h

theorem reduced235 (h : Reduced 235 159) : Infinite (Burnside 2 235) :=
  from_reduced (by decide) (by decide) h

end Burnside253.Paths
end

-- Burnside253/Tables
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A bridge from finite decisions to words, exposing the realization
hypotheses explicitly. Neither a small-word axiom nor an output cutoff
is required in the presence of those hypotheses. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain live site)
open Incoming
variable {m n k w : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {f : Wd m → D.Can} {A B : Wd m}

/-- At each head, the initial length is read literally from the input.
Every long reading of the output fits inside one selected head with
the same period. A zero choice makes no edits. -/
def Models (S : Set (Wd m)) (n : ℕ) (A B : Wd m) : Prop :=
  ∃ C : Chain, Valid C n ∧
    (∀ i, live C i → ∃ a ∈ S, ∃ U, U <:+: A ∧ FracPower a U ∧
        (site C i true).p = a.length ∧ (site C i true).F false false false = (U.length : ℤ)) ∧
    (∀ a ∈ S, ∀ U, U <:+: B → FracPower a U → 95*a.length < U.length →
      ∃ i, live C i ∧ (site C i true).p = a.length ∧
        let z := solve C n
        (U.length : ℤ) ≤ (site C i true).F (z (i-1)) (z i) (z (i+1))) ∧
    ((∀ i, solve C n i = false) → B = A)

def Tables (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (f : Wd m → D.Can) :=
  ∀ A, Strip T D 83 A → Models (roots D n) n A (f A).val

theorem Models.small {S : Set (Wd m)} (hn : 44 ≤ n) (mod : Models S n A B)
    (fit : Fits S (n-44) A) : B = A := by
  obtain ⟨C,good,initial,_,no⟩ := mod
  apply no
  apply good.zero
  intro i hi
  obtain ⟨a,ha,U,inc,frac,per,e⟩ := initial _ hi
  have bound := fit _ ha _ inc frac
  dsimp only [Adaptive.Site.H]
  rw [e,per]
  have eq : ((n:ℤ) - 44) * (a.length:ℤ) = (((n-44)*a.length:ℕ):ℤ) := by
    rw [Nat.cast_mul,Nat.cast_sub hn]; norm_num
  rw [← sub_mul,eq]
  exact_mod_cast bound

theorem Models.output {S : Set (Wd m)} (hn : 146 ≤ n) (mod : Models S n A B) :
    Fits S (n+44) B := by
  obtain ⟨C,good,_,cover,_⟩ := mod
  intro a ha U inc frac
  by_cases large : 95*a.length < U.length
  · obtain ⟨i,hi,per,e⟩ := cover _ ha _ inc frac large
    have best := (good.output hi).1
    dsimp only [Adaptive.Site.H] at best
    rw [per] at best
    have aux : (2:ℤ)*U.length ≤ (n:ℤ)*a.length + 44*a.length := by omega
    rw [Nat.add_mul]
    exact_mod_cast aux
  · have := Nat.mul_le_mul_right a.length (show 190 ≤ n+44 by omega)
    omega

theorem old_membership {r : ℕ} (path : Connected T D r A B) :
    A ∈ T.Can k ↔ B ∈ T.Can k := by
  induction path with
  | rel a b h => exact iff_of_true h.1.1 h.2.1.1
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem Tables.data (hn : 146 ≤ n) (h : Laws T D f) (tables : Tables T D f) :
    Data T D f := by
  refine ⟨h,?_,?_⟩
  · intro q
    obtain ⟨A,ha,rfl,_⟩ := h.right_rep q
    have hA := widen (p:=41) (q:=83) ha (by decide)
    exact ⟨(old_membership (h.trajectory _ hA)).mp ha.1,(tables A hA).output hn⟩
  · intro A ha fit
    exact (tables A ⟨ha,fit.mono (by omega)⟩).small (by omega) (fit.mono (by omega))

/-- For the new decision rule, the only families left in the period
argument have a rotation beginning with at least floor((n-44)/2)-1
copies. This is conditional on realization of the tables on words. -/
theorem Setup.reduce_tables (hn : 208 ≤ n) (hs : Selection.UpTo T k) (h : Setup T D f)
    (tables : Tables T D f)
    (rest : Inside.Remaining (setData T D).toTower k w ((n-44)/2)) : WordStep T D f w := by
  refine h.complete hn hs (by omega) ?_ rest
  intro X hx hb
  have fit : Fits (roots D n) (n-44) X := by
    intro a ha u hu fu
    rw [← rt_eq T D] at ha
    have b := hb a u ha fu hu
    have t := Nat.mul_le_mul_right a.length (show 2*((n-44)/2) ≤ n-44 by omega)
    rw [Nat.mul_assoc] at t
    omega
  have eq := (tables X ⟨hx,fit.mono (by omega)⟩).small (by omega) fit
  exact eq ▸ (f X).property


/-- The geometric tasks still required at every rank. No assumed
quotient test, no preassigned global normalizer and no IH13. -/
def Geometric (n w : ℕ) : Prop :=
  ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)), Selection.UpTo T (j+1) →
    ∃ (D : RankData 2) (f : Wd 2 → D.Can), Laws T D f ∧ Tables T D f ∧ Repairs T D ∧
      Inside.Remaining (setData T D).toTower (j+1) w ((n-44)/2)

theorem geometric (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : Geometric n ((n+83)/2)) : Infinite (Burnside 2 n) := by
  apply from_words hn ho
  intro j T hs
  obtain ⟨D,f,laws,tables,repairs,rest⟩ := h j T hs
  have step : Setup T D f := ⟨tables.data (by omega) laws,repairs⟩
  exact ⟨D,f,step.reduce_tables hn hs tables rest⟩

theorem geometric253 (h : Geometric 253 168) :
    Infinite (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin 2) | ∃ x, g = x ^ 253}) :=
  geometric (by decide) (by decide) h

theorem geometric235 (h : Geometric 235 159) : Infinite (Burnside 2 235) :=
  geometric (by decide) (by decide) h

theorem geometric233 (h : Geometric 233 158) : Infinite (Burnside 2 233) :=
  geometric (by decide) (by decide) h

theorem geometric231 (h : Geometric 231 157) : Infinite (Burnside 2 231) :=
  geometric (by decide) (by decide) h

end Burnside253.Paths
end

-- Burnside253/PairPump
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! # Three cuts on a single word

Splice only at the old rank. Two occurrences separated by one step
allow all repetitions in the old language, even if the occurrences
overlap. A single distant cut identifies the text in a NEW word.
Neither the nine intervening translates nor their order are needed. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n i t : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
variable {B Y L U X P Q H A W : Wd m} {C : Set (Wd m)}

/-- A location where canonical contexts can be recombined. -/
def Gate (C : Set (Wd m)) (B : Wd m) : Prop :=
  ∀ L U P Q, L ++ B ++ U ∈ C → P ++ B ++ Q ∈ C → L ++ B ++ Q ∈ C

/-- The same block appears again after the text Y. Overlap is allowed. -/
def Loop (C : Set (Wd m)) (B Y : Wd m) : Prop :=
  ∃ H A W, H ++ B ++ A ∈ C ∧ H ++ B ++ A = H ++ Y ++ B ++ W

def Cut (X B L : Wd m) : Prop := ∃ U, X = L ++ B ++ U

theorem gate_of_fresh (h11 : T.H11) (hi : (i : ℕ∞) ≤ R)
    (hb : Primitive B) (red : CycRed B)
    (fresh : ∀ j, j ≤ i → (List.replicate n B).flatten ∉ T.Rel j) :
    Gate (T.Can i) (List.replicate 10 B).flatten :=
  fun L U P Q h g => h11 i hi B L U P Q hb red fresh h g 10 le_rfl

theorem Gate.iterate (gate : Gate C B) (loop : Loop C B Y)
    (left : L ++ B ++ U ∈ C) (right : P ++ B ++ Q ∈ C) (j : ℕ) :
    L ++ (List.replicate j Y).flatten ++ B ++ Q ∈ C := by
  obtain ⟨H,A,W,hA,e⟩ := loop
  have tail : B++A = Y++B++W := by
    simp only [List.append_assoc] at e
    rw [List.append_assoc]
    exact List.append_cancel_left e
  have step (M F : Wd m) (h : M ++ B ++ F ∈ C) :
      M ++ Y ++ B ++ W ∈ C := by
    have r := gate M F H A h hA
    rw [List.append_assoc,tail] at r
    simpa only [List.append_assoc] using r
  suffices all : ∀ k, ∃ V, L ++ (List.replicate k Y).flatten ++ B ++ V ∈ C by
    obtain ⟨V,v⟩ := all j
    exact gate _ _ _ _ v right
  intro k
  induction k with
  | zero => exact ⟨U,by simpa using left⟩
  | succ k ih =>
    obtain ⟨V,hv⟩ := ih
    refine ⟨W,?_⟩
    rw [Sec72.flatten_replicate_succ,← List.append_assoc]
    exact step _ _ hv

/-- Identify one output from three independent old input words.
Only a class comparison with that output is required. -/
theorem extract (hi : (i : ℕ∞) ≤ R) (gate : Gate (T.Can i) B)
    (loop : Loop (T.Can i) B Y) (left : L ++ B ++ U ∈ T.Can i)
    (right : P ++ B ++ Q ∈ T.Can i) (can : X ∈ T.Can i)
    (val : T.cls i X = T.cls i L * T.cls i Y ^ t * T.cls i B * T.cls i Q) :
    (List.replicate t Y).flatten <:+: X := by
  have e : T.cls i X = T.cls i (L ++ (List.replicate t Y).flatten ++ B ++ Q) := by
    simp only [T.cls_append,T.cls_pow,val]
  have id := (T.cls_eq_iff hi).mp e
  rw [T.ih6 i hi _ can,T.ih6 i hi _ (gate.iterate loop left right t)] at id
  exact ⟨L,B++Q,by rw [id,List.append_assoc (L++_)]⟩

theorem Cut.prefix (c : Cut X B L) : L <+: X := by
  obtain ⟨V,rfl⟩ := c
  exact ⟨B++V,by simp⟩

/-- One return that records a displacement, and a distant occurrence
whose class records its t-th power. -/
theorem forward (hi : (i : ℕ∞) ≤ R) (gate : Gate (T.Can i) B)
    (can : X ∈ T.Can i) (zero : Cut X B L) (step : Cut X B (L++Y))
    (far : Cut X B P)
    (val : T.cls i P = T.cls i L * T.cls i Y ^ t) :
    (List.replicate t Y).flatten <:+: X := by
  obtain ⟨U,z⟩ := zero
  obtain ⟨W,s⟩ := step
  obtain ⟨Q,f⟩ := far
  have left : L ++ B ++ U ∈ T.Can i := z ▸ can
  have right : P ++ B ++ Q ∈ T.Can i := f ▸ can
  exact extract hi gate ⟨L,U,W,left,z.symm.trans s⟩ left right can
    (by rw [f,T.cls_append,T.cls_append,val])


/-- Nothing is required about the order of the cuts.  A translation
that shortens the prefix gives the inverse period in the reverse word. -/
theorem recover (hi : (i : ℕ∞) ≤ R) (gate : Gate (T.Can i) B)
    (can : X ∈ T.Can i) (zero : Cut X B L) (step : Cut X B U)
    (far : Cut X B P) {g : FreeGroup (Fin m) ⧸ T.N i}
    (once : T.cls i U = T.cls i L * g) (many : T.cls i P = T.cls i L * g ^ t) :
    ∃ Y, T.cls i Y = g ∧
      ((List.replicate t Y).flatten <:+: X ∨
       (List.replicate t Y).flatten <:+: FreeGroup.invRev X) := by
  by_cases le : L.length ≤ U.length
  · obtain ⟨Y,y⟩ := List.prefix_of_prefix_length_le zero.prefix step.prefix le
    rw [← y] at once step
    rw [T.cls_append] at once
    have e := mul_left_cancel once
    exact ⟨Y,e,.inl (forward hi gate can zero step far (by rw [e,many]))⟩
  obtain ⟨Y,y⟩ := List.prefix_of_prefix_length_le step.prefix zero.prefix (by omega)
  rw [← y] at zero
  have eq : T.cls i L = T.cls i U * T.cls i Y := by rw [← y,T.cls_append]
  have gye : T.cls i Y = g⁻¹ := by
    rw [once,mul_assoc] at eq
    have e := mul_left_cancel ((mul_one (T.cls i L)).trans eq)
    exact (inv_eq_of_mul_eq_one_right e.symm).symm
  obtain ⟨Z,z⟩ := zero
  obtain ⟨W,s⟩ := step
  obtain ⟨Q,f⟩ := far
  have left : P ++ B ++ Q ∈ T.Can i := f ▸ can
  have right : U ++ B ++ W ∈ T.Can i := s ▸ can
  have last : U ++ Y ++ B ++ Z ∈ T.Can i := z ▸ can
  have val : T.cls i L = T.cls i P * T.cls i Y ^ t := by
    rw [many,gye,inv_pow,mul_assoc,mul_inv_cancel,mul_one]
  have ans : (List.replicate t Y).flatten <:+: X :=
    extract hi gate ⟨U,W,Z,right,s.symm.trans z⟩ left last can (by
      rw [z,T.cls_append,T.cls_append,y,val]
      )
  refine ⟨FreeGroup.invRev Y,by rw [T.cls_invRev,gye,inv_inv],.inr ?_⟩
  rw [← S41.invRev_pow]
  exact S41.infix_invRev ans

theorem old_eq (h : T.cls i L = T.cls i U) : T.cls (i+1) L = T.cls (i+1) U :=
  QuotientGroup.eq.mpr (T.N_mono (Nat.le_succ i) (QuotientGroup.eq.mp h))

theorem witness (h7 : T.H7) (hi : ((i+1 : ℕ) : ℕ∞) ≤ R)
    (gate : Gate (T.Can i) B) (can : X ∈ T.Can (i+1))
    (zero : Cut X B L) (step : Cut X B U) (far : Cut X B P)
    (once : T.cls i U = T.cls i L * T.cls i W)
    (many : T.cls i P = T.cls i L * T.cls i W ^ 10)
    (hc : Conj (relN T.Rel (i+1)) A W) : Witness T (i+1) A := by
  obtain ⟨Y,eq,occ⟩ := recover (rk_pred hi) gate (T.can_mono_mem (Nat.le_succ i) hi can)
    zero step far once many
  obtain ⟨g,hg⟩ := conj_quot hc
  have cy : Conj (relN T.Rel (i+1)) A Y := conj_of_quot g ((old_eq eq).trans hg)
  exact occ.elim (fun h => ⟨Y,X,cy,can,h⟩)
    (fun h => ⟨Y,_,cy,T.invRev_mem_can h7 hi can,h⟩)

end Burnside253.Pair
end

-- Burnside253/MarkTables
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A chain indexed by the actual input marks. Initial lengths and periods
are fixed by geometry. The six variable endpoint positions, and a local
tie rule, are left as parameters. -/
namespace Burnside253.Marks
open BurnsideOdd BurnsideOdd.Ind Geometry Windows Paths LocalGeometry
open Descending (Chain Entry SetB entry live site next flat)
open Incoming (Valid solve)
variable {α : Type} {m n k i : ℕ}

/-- The six undetermined coordinates in (algebra:2). The two left
coordinates with left neighbour on are indexed by the mark's own bit.
Likewise for the right neighbour. The right coordinates already include
the displacement by minus n periods in the on state. -/
structure Frame where
  leftSelf : ℤ
  rightSelf : ℤ
  leftNeighbour : Bool → ℤ
  rightNeighbour : Bool → ℤ
  tie : SetB → SetB → Bool
  bonus : Bool := false
  tag : Bool → Bool → Bool → Bool := fun _ _ _ => false

namespace Frame
variable (t : Frame) (u : Mark α)

def left (l s : Bool) : ℤ :=
  if l then t.leftNeighbour s else if s then t.leftSelf else 0

def right (s b : Bool) : ℤ :=
  if b then t.rightNeighbour s else if s then t.rightSelf else (u.width : ℤ)

def F (l s b : Bool) : ℤ :=
  if s then t.left l s - t.right u s b else t.right u s b - t.left l s

def cell : Entry := ⟨u.line.p,t.F u,t.tie,t.tag,t.bonus⟩

@[simp] theorem initial : t.F u false false false = (u.width : ℤ) := by
  simp [F,left,right]

/-- The two single-turn endpoint bounds, in letters. -/
def Own (n : ℕ) : Prop :=
  (∀ l, t.left l true < t.left l false + 10*u.line.p ∧
    t.left l false < t.left l true + 10*u.line.p) ∧
  (∀ b, t.right u true b + (n:ℤ)*u.line.p < t.right u false b + 10*u.line.p ∧
    t.right u false b < t.right u true b + (n:ℤ)*u.line.p + 10*u.line.p)

theorem sum (h : t.Own u n) (l s b : Bool) :
    (n:ℤ)*u.line.p - 20*u.line.p < t.F u l s b + t.F u l (!s) b ∧
    t.F u l s b + t.F u l (!s) b < (n:ℤ)*u.line.p + 20*u.line.p := by
  have := h.1 l
  have := h.2 b
  cases s <;> simp only [F,Bool.not_true,Bool.not_false,↓reduceIte,Bool.false_eq_true] <;> omega

end Frame

/-- One cell per actual mark, in the same order. -/
noncomputable def chain (D : Roots α) (w : List α) (f : Mark α → Frame) : Chain :=
  (all D.family w).map fun u => (f u).cell u

variable {D : Roots α} {w : List α} {f : Mark α → Frame}

@[simp] theorem chain_length :
    (chain D w f).length = (all D.family w).length := List.length_map _

theorem live_iff :
    live (chain D w f) i ↔ 0 < i ∧ i ≤ (all D.family w).length := by
  rw [live,chain_length]

/-- The chain uses one-based indices. The list itself is zero-based. -/
noncomputable def head (hi : live (chain D w f) i) : Mark α :=
  (all D.family w)[i-1]'(by obtain ⟨_,_⟩ := live_iff.mp hi; omega)

theorem head_mem (hi : live (chain D w f) i) : head hi ∈ all D.family w :=
  List.getElem_mem _

theorem head_eq (hi : live (chain D w f) i) :
    entry (chain D w f) i = (f (head hi)).cell (head hi) := by
  rw [entry,dite_eq_left hi]
  unfold chain
  rw [List.getElem_map]
  rfl

theorem head_order {j : ℕ} (hi : live (chain D w f) i) (hj : live (chain D w f) j)
    (lt : i < j) :
    (head hi).start < (head hj).start ∧ (head hi).stop < (head hj).stop := by
  have := (live_iff.mp hi).1
  unfold head
  apply indexed
  omega

theorem head_surj (f : Mark α → Frame) {u : Mark α} (hu : u ∈ all D.family w) :
    ∃ i, ∃ hi : live (chain D w f) i, head hi = u := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hu
  refine ⟨j+1,live_iff.mpr ⟨by omega,by omega⟩,?_⟩
  exact eq

theorem head_site (hi : live (chain D w f) i) :
    (site (chain D w f) i true).p = (head hi).line.p ∧
    (site (chain D w f) i true).F = (f (head hi)).F (head hi) := by
  unfold site
  rw [head_eq hi]
  exact ⟨rfl,rfl⟩

theorem head_base (hi : live (chain D w f) i) :
    (site (chain D w f) i true).F false false false = ((head hi).width : ℤ) := by
  rw [(head_site hi).2,Frame.initial]

theorem head_long (hi : live (chain D w f) i) :
    45*((site (chain D w f) i true).p : ℤ) ≤
      (site (chain D w f) i true).F false false false := by
  rw [head_base hi,(head_site hi).1]
  exact_mod_cast (mem_iff.mp (head_mem hi)).bounds.2.2

/-- The entire input clause of Paths.Models. -/
theorem initial {C : RankCtx α} (eqRoots : D.set = C.Root)
    (hi : live (chain D w f) i) :
    ∃ a ∈ D.set, ∃ U, U <:+: w ∧ FracPower a U ∧
      (site (chain D w f) i true).p = a.length ∧
      (site (chain D w f) i true).F false false false = (U.length : ℤ) := by
  obtain ⟨L,U,R,a,eq,_,_,wid,ha,per,frac,_⟩ := literal eqRoots (head_mem hi)
  rw [← eqRoots] at ha
  exact ⟨a,ha,U,⟨L,R,eq.symm⟩,frac,(head_site hi).1.trans per.symm,
    by rw [head_base hi,wid]⟩

/-- Converse coverage, including the lower threshold of 52. -/
theorem covers_input (f : Mark α → Frame) {a U : List α} (ha : a ∈ D.set)
    (sub : U <:+: w) (frac : FracPower a U) (long : 52*a.length ≤ U.length) :
    ∃ i, live (chain D w f) i ∧ (site (chain D w f) i true).p = a.length ∧
      (U.length : ℤ) ≤ (site (chain D w f) i true).F false false false := by
  obtain ⟨L,R,eq⟩ := sub
  obtain ⟨u,hu,per,_,_,len⟩ := cover ha frac eq.symm long
  obtain ⟨i,hi,rfl⟩ := head_surj f hu
  exact ⟨i,hi,(head_site hi).1.trans per,by rw [head_base hi]; omega⟩

/-- The endpoint data still needed for the geometric realization.
The Edit predicate is the literal before/after condition from WordCosts.
Its identity case permits an absent or unchanged neighbour. -/
structure Moves (D : Roots α) (w : List α) (f : Mark α → Frame) (n : ℕ) : Prop where
  boost : ∀ i, live (chain D w f) i → (entry (chain D w f) i).bonus = true → (n:ℤ) ≤ 191
  own : ∀ u ∈ all D.family w, (f u).Own u n
  switch : ∀ i, live (chain D w f) i → ∀ d l s b b',
    let t := site (chain D w f) i d
    Edit D.family t.p t.q (t.F l s b) (t.F l s b')

theorem Moves.sum (h : Moves D w f n) (hi : live (chain D w f) i)
    (d l s b : Bool) :
    let t := site (chain D w f) i d
    t.H n - 20*t.p < t.F l s b + t.F l (!s) b ∧
    t.F l s b + t.F l (!s) b < t.H n + 20*t.p := by
  have own := h.own _ (head_mem hi)
  unfold site
  rw [head_eq hi]
  cases d
  · exact Frame.sum _ _ own b s l
  · exact Frame.sum _ _ own l s b

/-- In the chain, a missing neighbour has period zero. No actual line
has this period, so an Edit certificate necessarily means equality. -/
theorem Moves.valid (h : Moves D w f n) : Valid (chain D w f) n := by
  refine ⟨⟨?_,?_,h.boost⟩⟩
  · intro i hi d
    apply Geometry.of_edits (S := D.family) (pLeft := (site (chain D w f) i (!d)).q)
    · unfold site
      rw [head_eq hi]
      exact (head hi).line.pos
    · exact h.sum hi d
    · intro l l' s b
      cases d
      · exact h.switch _ hi true b s l l'
      · exact h.switch _ hi false b s l l'
    · exact h.switch _ hi d
  · intro i hi d missing l s
    have zero : (site (chain D w f) i d).q = 0 := by
      change (entry (chain D w f) (next i d)).p = 0
      rw [entry,dite_eq_right missing]
      rfl
    rcases h.switch _ hi d l s false true with same | ⟨_,_,_,y,_,_,_,_,_,_,_,_,_,_,py,_⟩
    · exact same
    · have := y.pos
      omega

/-- Long *maximal* output marks must be images with the correct
period and the length in the chosen table cell. No assumption about
arbitrary output substrings is needed. -/
def Carries (D : Roots α) (B : List α) (A : Chain) (x : Descending.State) : Prop :=
  ∀ v ∈ all D.family B, 95*v.line.p < v.width →
    ∃ i, live A i ∧ (site A i true).p = v.line.p ∧
      (v.width : ℤ) = (site A i true).F (x (i-1)) (x i) (x (i+1))

theorem carries_zero (D : Roots α) (w : List α) (f : Mark α → Frame) :
    Carries D w (chain D w f) (fun _ => false) := by
  intro v hv _
  obtain ⟨i,hi,rfl⟩ := head_surj f hv
  exact ⟨i,hi,(head_site hi).1,(head_base hi).symm⟩

theorem Carries.cover {B a U : List α} {A : Chain} {x : Descending.State}
    (h : Carries D B A x) (ha : a ∈ D.set) (sub : U <:+: B)
    (frac : FracPower a U) (long : 95*a.length < U.length) :
    ∃ i, live A i ∧ (site A i true).p = a.length ∧
      (U.length : ℤ) ≤ (site A i true).F (x (i-1)) (x i) (x (i+1)) := by
  obtain ⟨L,R,eq⟩ := sub
  obtain ⟨v,hv,per,_,_,len⟩ := Marks.cover ha frac eq.symm (by omega)
  obtain ⟨i,hi,pi,e⟩ := h _ hv (by omega)
  exact ⟨i,hi,pi.trans per,by omega⟩

section Models
variable {E : Roots (Fin m × Bool)} {A B : Wd m} {g : Mark (Fin m × Bool) → Frame}

theorem models {C : RankCtx (Fin m × Bool)} (eqRoots : E.set = C.Root)
    (moves : Moves E A g n) (images : Carries E B (chain E A g) (solve (chain E A g) n))
    (stays : (∀ i, solve (chain E A g) n i = false) → B = A) :
    Models E.set n A B := by
  refine ⟨chain E A g,moves.valid,fun _ hi => initial eqRoots hi,?_,stays⟩
  intro a ha U sub frac long
  exact images.cover ha sub frac long

/-- The unmarked case is resolved without any coordinate or image data. -/
theorem models_empty (n : ℕ) (nil : all E.family A = []) : Models E.set n A A := by
  have vac : ∀ i, ¬ live [] i := by intro i; simp [live]; omega
  refine ⟨[],⟨⟨fun i hi => (vac i hi).elim,fun i hi => (vac i hi).elim,fun i hi => (vac i hi).elim⟩⟩,
    fun i hi => (vac i hi).elim,?_,fun _ => rfl⟩
  intro a ha U sub frac long
  have := empty_imp nil _ ha _ sub frac
  omega

variable (T : TowerFull m n 10 0 (k : ℕ∞)) (Z : RankData m) (hn : 1 ≤ n)
  (sel : Z.Rel = Selection.nextRel T k)

include sel in
theorem selected_initial (hi : live (chain (nextRoots T hn) A g) i) :
    ∃ a ∈ roots Z n, ∃ U, U <:+: A ∧ FracPower a U ∧
      (site (chain (nextRoots T hn) A g) i true).p = a.length ∧
      (site (chain (nextRoots T hn) A g) i true).F false false false = (U.length : ℤ) := by
  rw [← nextRoots_eq T Z hn sel]
  exact initial (nextRoots_ctx T Z hn sel) hi

include sel in
theorem selected_models (moves : Moves (nextRoots T hn) A g n)
    (images : Carries (nextRoots T hn) B (chain (nextRoots T hn) A g)
      (solve (chain (nextRoots T hn) A g) n))
    (stays : (∀ i, solve (chain (nextRoots T hn) A g) n i = false) → B = A) :
    Models (roots Z n) n A B := by
  rw [← nextRoots_eq T Z hn sel]
  exact models (nextRoots_ctx T Z hn sel) moves images stays

end Models
end Burnside253.Marks
end

-- Burnside253/MarkMirror
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Reflection on actual marks, and the induced action on frames and
the incoming-period selector. -/
namespace Burnside253.Marks
open BurnsideOdd BurnsideOdd.Ind Geometry Windows Paths LocalGeometry
open Descending (reflect reflectEntry revIndex)
open Incoming (Valid solve)
variable {m n k : ℕ}
variable {D : Roots (Fin m × Bool)} {C : RankCtx (Fin m × Bool)} {A : Wd m} {u v : Mark (Fin m × Bool)}

def Closed (D : Roots (Fin m × Bool)) : Prop := ∀ b ∈ D.set, FreeGroup.invRev b ∈ D.set

def Opp (N : ℕ) (u v : Mark (Fin m × Bool)) : Prop :=
  v.start + u.stop = N ∧ v.stop + u.start = N ∧ v.line.p = u.line.p

theorem Opp.width {N : ℕ} (h : Opp N u v) : v.width = u.width := by
  unfold Opp at h
  unfold Mark.width
  omega

theorem next_closed (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) :
    Closed (nextRoots T hn) := fun _ hb => hb.inverse le_rfl

theorem rich_mirror {x y : Line (Fin m × Bool)} {s t i j : ℕ}
    (left : Reads A x s t) (right : Reads (FreeGroup.invRev A) y i j)
    (p : y.p = x.p) (lo : i+t ≤ A.length) (hi : A.length ≤ j+s)
    (rich45 : x.rich45 s t) : y.rich45 i j := by
  obtain ⟨a,l,r,clean⟩ := rich45
  have bound := left.bound
  have pp := x.pos
  let b := A.length - a - 45*x.p
  have eb : b+a+45*x.p=A.length := by unfold b;omega
  refine ⟨b,by omega,by omega,(y.clean_mul b 44).mp ?_⟩
  let c := b+44*y.p
  have eq (k : ℕ) (hk : k < x.p) :
      y.letter (c+k) = ((x.letter (a+(x.p-1-k))).1, !(x.letter (a+(x.p-1-k))).2) := by
    unfold c
    have h := right.at_pos (b+44*y.p+k) (by omega) (by omega)
    unfold FreeGroup.invRev at h
    rw [List.getElem?_reverse (by rw [List.length_map];omega),List.getElem?_map,List.length_map,
      show A.length-1-(b+44*y.p+k)=a+(x.p-1-k) by omega,
      left.at_pos _ (by omega) (by omega)] at h
    exact (Option.some.inj h).symm
  intro d hd sd bad
  apply clean d hd (by omega)
  intro k hk
  have h := bad (d-1-k) (by omega)
  change y.letter (c+y.p+(d-1-k)-d) = y.letter (c+(d-1-k)) at h
  rw [show c+y.p+(d-1-k)-d=c+(x.p-1-k) by omega,eq _ (by omega),eq _ (by omega),
    show a+(x.p-1-(x.p-1-k))=a+k by omega,show a+(x.p-1-(d-1-k))=a+x.p+k-d by omega] at h
  simpa only [Bool.not_not,Prod.mk.eta] using
    (congrArg (fun g : Fin m × Bool => (g.1,!g.2)) h).symm

/-- Close the inverse interval to a maximal reading. -/
private theorem mirror_cover (eqRoots : D.set = C.Root) (inv : Closed D)
    (hu : u ∈ all D.family A) :
    ∃ v ∈ all D.family (FreeGroup.invRev A), v.start+u.stop ≤ A.length ∧
      A.length ≤ v.stop+u.start ∧ v.line.p = u.line.p := by
  obtain ⟨L,M,R,b,e,st,sp,_,hb,per,frac,_,len⟩ := literal eqRoots hu
  rw [← eqRoots] at hb
  have back : FreeGroup.invRev A = FreeGroup.invRev R ++ FreeGroup.invRev M ++ FreeGroup.invRev L := by
    rw [e,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  have root := inv b hb
  obtain ⟨r,h⟩ := (frac_iff (D.primitive _ root) (FreeGroup.invRev R) (FreeGroup.invRev M)
    (FreeGroup.invRev L)).mp (fracPower_invRev frac)
  rw [← back] at h
  obtain ⟨l,t,hl,ht,run⟩ := Windows.maximal h
  have size := congrArg List.length e
  simp only [List.length_append,FreeGroup.invRev_length] at size hl ht
  have p : (lineOf (FreeGroup.invRev b) (D.primitive _ root) r).p = u.line.p := by
    change (FreeGroup.invRev b).length = _
    rw [FreeGroup.invRev_length,per]
  have lo : l+u.stop ≤ A.length := by omega
  have hi : A.length ≤ t+u.start := by omega
  have good := mem_iff.mp hu
  exact ⟨⟨_,l,t⟩,mem_iff.mpr ⟨⟨_,root,r,rfl⟩,run,rich_mirror good.run.toReads run.toReads p lo hi
    good.rich45⟩,lo,hi,p⟩

/-- Closing in both directions forces equality by noncontainment. -/
theorem exists_mirror (eqRoots : D.set = C.Root) (inv : Closed D)
    (hu : u ∈ all D.family A) :
    ∃ v ∈ all D.family (FreeGroup.invRev A), Opp A.length u v := by
  obtain ⟨v,hv,lo,hi,p⟩ := mirror_cover eqRoots inv hu
  obtain ⟨z,hz,lo',hi',_⟩ := mirror_cover eqRoots inv hv
  rw [FreeGroup.invRev_invRev] at hz
  rw [FreeGroup.invRev_length] at lo' hi'
  have e := (mem_iff.mp hu).covered (mem_iff.mp hz) (by omega) (by omega)
  subst z
  exact ⟨v,hv,by unfold Opp;omega⟩

open Classical in
noncomputable def mirror (D : Roots (Fin m × Bool)) (A : Wd m) (u : Mark (Fin m × Bool)) : Mark (Fin m × Bool) :=
  if h : ∃ v ∈ all D.family (FreeGroup.invRev A), Opp A.length u v then h.choose else u

theorem mirror_spec (eqRoots : D.set = C.Root) (inv : Closed D)
    (hu : u ∈ all D.family A) :
    mirror D A u ∈ all D.family (FreeGroup.invRev A) ∧ Opp A.length u (mirror D A u) := by
  have h := exists_mirror eqRoots inv hu
  unfold mirror
  rw [dite_eq_left h]
  exact h.choose_spec

theorem mirror_twice (eqRoots : D.set = C.Root) (inv : Closed D)
    (hu : u ∈ all D.family A) : mirror D (FreeGroup.invRev A) (mirror D A u) = u := by
  obtain ⟨hv,l,_,_⟩ := mirror_spec eqRoots inv hu
  obtain ⟨hz,l',_,_⟩ := mirror_spec eqRoots inv hv
  rw [FreeGroup.invRev_invRev] at hz
  rw [FreeGroup.invRev_length] at l'
  have r := (mirror_spec eqRoots inv hu).2.2.1
  exact (mem_iff.mp hz).start_inj (mem_iff.mp hu) (by omega)

/-- Equality of the full lists, with the actual inverse marks in
reverse order. In particular there are no extra inverse occurrences. -/
theorem mirror_list (eqRoots : D.set = C.Root) (inv : Closed D) (A : Wd m) :
    all D.family (FreeGroup.invRev A) = (all D.family A).reverse.map (mirror D A) := by
  have left : (all D.family (FreeGroup.invRev A)).Pairwise (fun u v => u.start < v.start) :=
    (ordered _ _).imp And.left
  have right : ((all D.family A).reverse.map (mirror D A)).Pairwise
      (fun u v => u.start < v.start) := by
    rw [List.pairwise_map,List.pairwise_reverse]
    apply (ordered _ _).imp_of_mem
    intro u v hu hv lt
    have a := (mirror_spec eqRoots inv hu).2.1
    have b := (mirror_spec eqRoots inv hv).2.1
    omega
  apply List.Perm.eq_of_pairwise (le := fun u v => u.start < v.start)
    (by intro x y _ _ l r; omega) left right
  have nd := List.nodup_iff_pairwise_ne.mpr (right.imp (by
    intro x y lt e
    subst y
    exact (Nat.lt_irrefl _) lt))
  apply (List.perm_ext_iff_of_nodup (nodup _ _) nd).mpr
  intro v
  rw [List.mem_map]
  constructor
  · intro hv
    have hu := (mirror_spec eqRoots inv hv).1
    have eq := mirror_twice eqRoots inv hv
    rw [FreeGroup.invRev_invRev] at hu eq
    exact ⟨_,List.mem_reverse.mpr hu,eq⟩
  · rintro ⟨u,hu,rfl⟩
    exact (mirror_spec eqRoots inv (List.mem_reverse.mp hu)).1

/-- Coordinates reflected about the interval, shifting both coordinates
by the full relation length when the central bit is one. -/
def Frame.reversed (t : Frame) (n : ℕ) (v : Mark (Fin m × Bool)) : Frame where
  leftSelf := (v.width:ℤ) - (n:ℤ)*v.line.p - t.rightSelf
  rightSelf := (v.width:ℤ) - (n:ℤ)*v.line.p - t.leftSelf
  leftNeighbour s := (v.width:ℤ) - (if s then (n:ℤ)*v.line.p else 0) - t.rightNeighbour s
  rightNeighbour s := (v.width:ℤ) - (if s then (n:ℤ)*v.line.p else 0) - t.leftNeighbour s
  tie L R := t.tie R L
  tag l s b := t.tag b s l
  bonus := t.bonus

theorem Frame.reversed_cell (t : Frame) (n : ℕ) {N : ℕ} (opp : Opp N u v) :
    (t.reversed n v).cell v = reflectEntry (t.cell u) := by
  have p := opp.2.2
  have size := opp.width
  have eq : (t.reversed n v).F v = (fun l s b => t.F u b s l) := by
    funext l s b
    cases l <;> cases s <;> cases b <;>
      simp [F,left,right,reversed,size,p]
  unfold cell reflectEntry
  simp only [p,eq]
  rfl

noncomputable def mirrorFrames (n : ℕ) (D : Roots (Fin m × Bool)) (A : Wd m)
    (f : Mark (Fin m × Bool) → Frame) (v : Mark (Fin m × Bool)) : Frame :=
  (f (mirror D (FreeGroup.invRev A) v)).reversed n v

theorem mirror_chain (eqRoots : D.set = C.Root) (inv : Closed D) (n : ℕ) (A : Wd m)
    (f : Mark (Fin m × Bool) → Frame) :
    chain D (FreeGroup.invRev A) (mirrorFrames n D A f) = reflect (chain D A f) := by
  unfold chain reflect
  rw [mirror_list eqRoots inv,← List.map_reverse,List.map_map,List.map_map]
  apply List.map_congr_left
  intro u hu
  have hit := List.mem_reverse.mp hu
  simp only [Function.comp_apply,mirrorFrames,mirror_twice eqRoots inv hit]
  exact Frame.reversed_cell _ _ (mirror_spec eqRoots inv hit).2

/-- The finite selector at every actual mark of the inverse word.
To apply this to an independently specified family one must also show
that its coordinates and local tie priorities transform as here. -/
theorem mirror_solve (eqRoots : D.set = C.Root) (inv : Closed D)
    {f : Mark (Fin m × Bool) → Frame} (h : Valid (chain D A f) n) (i : ℕ) :
    solve (chain D (FreeGroup.invRev A) (mirrorFrames n D A f)) n i =
      solve (chain D A f) n (revIndex (chain D A f) i) := by
  rw [mirror_chain eqRoots inv]
  exact h.reflect_solve i

/-- Use the first mark of the input word to test the *left* end.
The empty-list case is vacuous. -/
theorem pre_selected (T : TowerFull m n 10 0 (k : ℕ∞)) (E : RankData m) (hn : 128 ≤ n)
    (sel : E.Rel = Selection.nextRel T k) (hA : Strip T E 83 A)
    (bound : ∀ v, (Marks.selected T (by omega) A).head? = some v →
      2*v.width ≤ (n+62)*v.line.p) (x : Fin m × Bool) :
    Strip T E 83 (T.can k (x::A)) := by
  apply pre_last T E hn sel hA
  apply last_of_list
  intro v hv
  have eq := nextRoots_ctx T E (by omega) sel
  have inv := next_closed T (by omega)
  rw [mirror_list eq inv,List.getLast?_map,List.getLast?_reverse] at hv
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hv
  have mem : u ∈ all (nextRoots T (by omega)).family A := by
    obtain ⟨tail,out⟩ := List.head?_eq_some_iff.mp hu
    rw [out]
    simp
  have opp := (mirror_spec eq inv mem).2
  rw [opp.width,opp.2.2]
  exact bound u hu

end Burnside253.Marks
end

-- Burnside253/MarkFront
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Front replacement and the representative at the right end (aal:end).
The geometric transfer of marks uses absolute positions. No closure
under inversion is needed for an arbitrary prefix replacement. -/
namespace Burnside253.Marks
open BurnsideOdd BurnsideOdd.Ind Geometry Windows Paths LocalGeometry
open Descending (live site)
open Sweep (bound len)

variable {α : Type} {m n k i q : ℕ} {D : Roots (Fin m × Bool)}
  {A B P U V Z : Wd m} {u v : Mark (Fin m × Bool)} {f : Mark (Fin m × Bool) → Frame}

def Thin (D : Roots (Fin m × Bool)) (n : ℕ) (A : Wd m) : Prop :=
  ∀ u, (all D.family A).getLast? = some u → 2*u.width ≤ (n+20)*u.line.p

/-- Characterize the last mark by its start. -/
theorem last_iff {S : Family α} {w : List α} {u : Mark α} :
    (all S w).getLast? = some u ↔
      u ∈ all S w ∧ ∀ v ∈ all S w, v.start ≤ u.start := by
  have le (ne : all S w ≠ []) : ∀ v ∈ all S w, v.start ≤ ((all S w).getLast ne).start := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    rw [List.getLast_eq_getElem]
    rcases Nat.eq_or_lt_of_le (show j ≤ (all S w).length-1 by omega) with same|lt
    · subst j; exact le_rfl
    · exact (indexed hj _ lt).1.le
  constructor
  · intro e
    have ne : all S w ≠ [] := by intro nil; simp [nil] at e
    rw [← List.getLast_of_getLast?_eq_some e]
    exact ⟨List.getLast_mem ne,le ne⟩
  · rintro ⟨hu,top⟩
    have ne := List.ne_nil_of_mem hu
    have last := List.getLast_mem ne
    have eq := (mem_iff.mp last).start_inj (mem_iff.mp hu)
      (Nat.le_antisymm (top _ last) (le ne _ hu))
    rw [List.getLast?_eq_some_getLast ne,eq]

theorem reading_fit {x : Line (Fin m × Bool)} {s t : ℕ} (fit : Fits D.set q A)
    (cur : D.family.current x) (rd : Reads A x s t) :
    2*(t-s) ≤ q*x.p := by
  obtain ⟨a,ha,r,rfl⟩ := cur
  let W := (A.drop s).take (t-s)
  have size : W.length = t-s := by
    have := rd.bound
    unfold W; rw [List.length_take,List.length_drop];omega
  have sub : W <:+: A :=
    (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have frac : FracPower a W := by
    apply fracPower_of_letters (D.primitive _ ha).length_pos (ρ := r+s)
    intro j hj
    rw [size] at hj
    unfold W
    rw [List.getElem?_take_of_lt hj,List.getElem?_drop,rd.at_pos _ (by omega) (by omega),
      lineOf_pw,Nat.add_assoc]
  rw [← size]
  exact fit _ ha _ sub frac

theorem mark_fit (fit : Fits D.set q A) (hit : u ∈ all D.family A) :
    2*u.width ≤ q*u.line.p :=
  reading_fit fit (mem_iff.mp hit).current (mem_iff.mp hit).run.toReads

/-- At the common suffix, preserve each mark starting strictly after
the cut, including both blockers, its period and its length. -/
theorem copy_after (U : Wd m) (hu : u ∈ all D.family (V++P)) (gt : V.length < u.start) :
    ∃ v ∈ all D.family (U++P), U.length < v.start ∧
      v.start+V.length = u.start+U.length ∧ v.width = u.width ∧ v.line.p = u.line.p := by
  have gu := mem_iff.mp hu
  obtain ⟨y,cur,per,phase⟩ := D.translate gu.current V.length U.length
  let s := U.length + (u.start-V.length)
  let e := U.length + (u.stop-V.length)
  have l : s+V.length = u.start+U.length := by unfold s;omega
  have r : e+V.length = u.stop+U.length := by unfold e; have := gu.run.order; omega
  have same (j : ℕ) (lo : U.length ≤ j) :
      (U++P)[j]? = some (y.letter j) ↔
      (V++P)[V.length+(j-U.length)]? = some (u.line.letter (V.length+(j-U.length))) := by
    rw [List.getElem?_append_right lo,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,← phase,Nat.add_sub_of_le lo]
  have size := gu.long
  have total := gu.run.bound
  rw [List.length_append] at total
  have run : Run (U++P) y s e := by
    refine ⟨⟨by omega,by rw [List.length_append];omega,?_⟩,?_,?_⟩
    · intro j hj he
      exact (same _ (by omega)).mpr (gu.run.at_pos _ (by omega) (by omega))
    · intro j hj bad
      exact gu.run.left _ (by omega : V.length+(j-U.length)+1 = u.start)
        ((same j (by omega)).mp bad)
    · intro bad
      have h := (same e (by omega)).mp bad
      rw [show V.length+(e-U.length) = u.stop by omega] at h
      exact gu.run.right h
  have align : ∀ i, y.letter (s+i) = u.line.letter (u.start+i) := by
    intro i
    rw [show s+i = U.length + (u.start-V.length+i) by omega,phase]
    congr 1
    omega
  have hv : Good D.family (U++P) ⟨y,s,e⟩ := ⟨cur,run,
    (Line.rich45_transfer (a:=e) (b:=u.stop) per align (by omega)).mpr gu.rich45⟩
  exact ⟨_,mem_iff.mpr hv,by simp only;omega,l,by unfold Mark.width;simp only;omega,per⟩

/-- The start of every noninitial mark lies strictly inside the common
suffix. Only the length bound on the new prefix is needed. -/
theorem past_front (shortV : Fits D.set 20 V)
    (hu : u ∈ all D.family (V++P)) (hv : v ∈ all D.family (V++P))
    (lt : u.start < v.start) : V.length < v.start := by
  have gu := mem_iff.mp hu
  have gap := (gu.spacing (mem_iff.mp hv) lt).1
  have size := gu.long
  have pos := u.line.pos
  by_contra! bad
  have rd : Reads V u.line u.start (u.start+11*u.line.p) := by
    refine ⟨by omega,by omega,?_⟩
    intro j lo hi
    rw [← List.getElem?_append_left (l₂ := P) (by omega)]
    exact gu.run.at_pos _ lo (by omega)
  have := reading_fit shortV gu.current rd
  omega

/-- If the final mark lies beyond the cut it is still final in the
other word. Any later mark there would transfer back past it. -/
theorem copy_last (U : Wd m) (hv : (all D.family (V++P)).getLast? = some v)
    (gt : V.length < v.start) :
    ∃ u, (all D.family (U++P)).getLast? = some u ∧
      u.width = v.width ∧ u.line.p = v.line.p := by
  obtain ⟨mem,high⟩ := last_iff.mp hv
  obtain ⟨u,hu,l,eq,w,p⟩ := copy_after U mem gt
  refine ⟨u,last_iff.mpr ⟨hu,?_⟩,w,p⟩
  intro z hz
  by_contra! lt
  obtain ⟨z',hz',_,ez,_⟩ := copy_after V hz (by omega)
  have := high _ hz'
  omega

theorem head_last (hi : live (chain D A f) i) (last : i = (chain D A f).length) :
    (all D.family A).getLast? = some (head hi) := by
  apply last_iff.mpr
  refine ⟨head_mem hi,?_⟩
  intro v hv
  obtain ⟨j,hj,rfl⟩ := head_surj f hv
  rcases Nat.eq_or_lt_of_le (hj.2.trans last.ge) with e|lt
  · subst j;exact le_rfl
  · exact (head_order hj hi lt).1.le

theorem head_bound_iff (hi : live (chain D A f) i) :
    bound (chain D A f) n q (fun _ => false) i ↔
      2*(head hi).width ≤ (n+q)*(head hi).line.p := by
  unfold bound len
  rw [head_base hi,(head_site hi).1]
  norm_cast

theorem after_first (shortV : Fits D.set 20 V) (hi : live (chain D (V++P) f) i)
    (later : 1 < i) : V.length < (head hi).start := by
  have one : live (chain D (V++P) f) 1 := ⟨by omega,le_trans later.le hi.2⟩
  exact past_front shortV (head_mem one) (head_mem hi) (head_order one hi later).1

/-- Initial sweep data for replacing the prefix. The old prefix may
even be arbitrary, as the surviving marks keep both blockers. -/
theorem front_bounds (f : Mark (Fin m × Bool) → Frame) (shortV : Fits D.set 20 V)
    (fitB : Fits D.set (n+41) (U++P)) (thin : Thin D n (U++P)) :
    let C := chain D (V++P) f
    (∀ i, live C i → bound C n (if i = 1 then 61 else 41) (fun _ => false) i) ∧
    (∀ i, live C i → i = C.length → 2 ≤ C.length → bound C n 20 (fun _ => false) i) := by
  dsimp only
  constructor
  · intro i hi
    split
    · have full : Fits D.set (n+61) (V++P) :=
        (shortV.append (fitB.infix List.infix_append_right)).mono (by omega)
      exact (head_bound_iff (n := n) (q := 61) hi).mpr (mark_fit full (head_mem hi))
    · have next := after_first shortV hi (by have := hi.1;omega)
      obtain ⟨u,hu,_,_,wid,per⟩ := copy_after U (head_mem hi) next
      apply (head_bound_iff (n := n) (q := 41) hi).mpr
      rw [← wid,← per]
      exact mark_fit fitB hu
  · intro i hi last two
    have gt := after_first shortV hi (by omega)
    obtain ⟨u,hu,wid,per⟩ := copy_last U (head_last hi last) gt
    apply (head_bound_iff (n := n) (q := 20) hi).mpr
    rw [← wid,← per]
    exact thin u hu

theorem front_input (f : Mark (Fin m × Bool) → Frame) (base : B = U++P) (edit : Z = V++P)
    (shortV : Fits D.set 20 V) (fitB : Fits D.set (n+41) B) (thin : Thin D n B) :
    Sweep.LeftInput (chain D Z f) n (fun _ => false) := by
  subst B Z
  exact front_bounds f shortV fitB thin

/-- A long run starts no later than an image of length in [21,H+10].
In particular the image need not qualify as a mark of the new word. -/
def EndImage (D : Roots (Fin m × Bool)) (n : ℕ) (A : Wd m) : Prop :=
  ∀ x s e, D.family.current x → Run A x s e → s+95*x.p < e →
    ∃ y a b, D.family.current y ∧ Run A y a b ∧ s ≤ a ∧
      a+21*y.p ≤ b ∧ 2*(b-a) ≤ (n+20)*y.p

theorem EndImage.of_marks (mark : Line (Fin m × Bool) → ℕ → ℕ → Prop)
    (cover : ∀ x s e, D.family.current x → Run A x s e → s+95*x.p < e → mark x s e)
    (last : (∀ x s e, ¬ mark x s e) ∨
      ∃ y a b, D.family.current y ∧ Run A y a b ∧
        (∀ x s e, mark x s e → s ≤ a) ∧
        a+21*y.p ≤ b ∧ 2*(b-a) ≤ (n+20)*y.p) : EndImage D n A := by
  intro x s e hx run len
  have hit := cover x s e hx run len
  rcases last with nil | ⟨y,a,b,hy,ry,top,low,up⟩
  · exact (nil _ _ _ hit).elim
  · exact ⟨_,_,_,hy,ry,top _ _ _ hit,low,up⟩

/-- When the last image still qualifies as a 52-mark, the last actual
mark is small. It may be new, in which case the 95-period bound suffices. -/
theorem Thin.of_marks (hn : 170 ≤ n) (mark : Line (Fin m × Bool) → ℕ → ℕ → Prop)
    (cover : ∀ x s e, D.family.current x → Run A x s e → s+95*x.p < e → mark x s e)
    (last : (∀ x s e, ¬ mark x s e) ∨
      ∃ y a b, D.family.current y ∧ Run A y a b ∧
        (∀ x s e, mark x s e → s ≤ a) ∧
        a+52*y.p ≤ b ∧ 2*(b-a) ≤ (n+20)*y.p) : Thin D n A := by
  intro u hu
  obtain ⟨mem,top⟩ := last_iff.mp hu
  have gu := mem_iff.mp mem
  by_cases long : u.start+95*u.line.p < u.stop
  · have hit := cover _ _ _ gu.current gu.run long
    rcases last with nil | ⟨y,a,b,hy,ry,last',low,up⟩
    · exact (nil _ _ _ hit).elim
    · have gv : Good D.family A ⟨y,a,b⟩ := ⟨hy,ry,y.rich45_of_long low⟩
      have eq := gu.start_inj gv (Nat.le_antisymm (last' _ _ _ hit) (top _ (mem_iff.mpr gv)))
      rw [eq]; exact up
  · have := Nat.mul_le_mul_right u.line.p (show 190 ≤ n+20 by omega)
    unfold Mark.width
    omega

theorem Thin.endImage (thin : Thin D n A) : EndImage D n A := by
  intro x s e hx run long
  have mem : Mark.mk x s e ∈ all D.family A := mem_iff.mpr ⟨hx,run,x.rich45_of_long (by simp only;omega)⟩
  have ne := List.ne_nil_of_mem mem
  have last := List.getLast?_eq_some_getLast ne
  obtain ⟨hv,le⟩ := last_iff.mp last
  have gv := mem_iff.mp hv
  exact ⟨_,_,_,gv.current,gv.run,le _ mem,by have := gv.long;omega,thin _ last⟩

/-- Reuse the suffix argument at a shifted numerical cutoff. The
selected roots and the word stay fixed throughout. -/
theorem EndImage.post_fit (image : EndImage D n (P++U)) (hn : 170 ≤ n)
    (fit : Fits D.set (n+41) (P++U))
    (old : Fits D.set 20 U) (new : Fits D.set 20 V) :
    Fits D.set (n+41) (P++V) := by
  have last : Last D.family (n-42) (P++U) := by
    unfold Last
    rw [show n-42+62=n+20 by omega]
    exact image
  exact (replace_tail (by omega) last (fit.infix List.infix_append_left) old new).mono (by omega)

theorem Thin.post_fit (thin : Thin D n (P++U)) (hn : 170 ≤ n)
    (fit : Fits D.set (n+41) (P++U))
    (old : Fits D.set 20 U) (new : Fits D.set 20 V) :
    Fits D.set (n+41) (P++V) :=
  thin.endImage.post_fit hn fit old new

section Canonical
variable {T : TowerFull m n 10 0 (k : ℕ∞)} {E : RankData m}

theorem EndImage.post_core (hn : 170 ≤ n) (sel : E.Rel = Selection.nextRel T k)
    (hB : Action.Core T E B) (image : EndImage (nextRoots T (by omega)) n B)
    (x : Fin m × Bool) : Action.Core T E (T.can k (B++[x])) := by
  obtain ⟨P,U,V,a,b,hu,hv⟩ := tails T E (by omega) sel hB.1 x
  refine ⟨T.toTower.can_mem _ le_rfl _,?_⟩
  have h := hB.2
  rw [a] at image h
  rw [b]
  rw [← nextRoots_eq T E (by omega) sel] at hu hv h ⊢
  exact image.post_fit hn h hu hv

theorem Thin.post_core (hn : 170 ≤ n) (sel : E.Rel = Selection.nextRel T k)
    (hB : Action.Core T E B) (thin : Thin (nextRoots T (by omega)) n B)
    (x : Fin m × Bool) : Action.Core T E (T.can k (B++[x])) :=
  EndImage.post_core hn sel hB thin.endImage x

theorem Thin.pre_input (hn : 110 ≤ n) (sel : E.Rel = Selection.nextRel T k)
    (hB : Action.Core T E B) (thin : Thin (nextRoots T (by omega)) n B)
    (y : Fin m × Bool) (f : Mark (Fin m × Bool) → Frame) :
    Sweep.LeftInput (chain (nextRoots T (by omega)) (T.can k (y::B)) f) n (fun _ => false) := by
  let z : Fin m × Bool := (y.1,!y.2)
  have hz : FreeGroup.invRev [z] = [y] := by
    change [(y.1,!(!y.2))] = [y]
    simp
  obtain ⟨P,U,V,a,b,_,hv⟩ := tails T E hn sel (T.invRev_mem_can le_rfl hB.1) z
  have l := congrArg FreeGroup.invRev a
  have r := congrArg FreeGroup.invRev b
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append] at l
  rw [← T.ih7 k le_rfl,FreeGroup.invRev_append,FreeGroup.invRev_append,
    FreeGroup.invRev_invRev,hz] at r
  have fit := hB.2
  rw [← nextRoots_eq T E (by omega) sel] at hv fit
  exact front_input f l r (next_inv_fit T (by omega) hv) fit thin

end Canonical
end Burnside253.Marks
end

-- Burnside253/AnchorWidth
section
-- SPDX-License-Identifier: GPL-3.0-only


/-! The central cut may be shorter when every current root has a
six-copy splice in the preceding rank. This predicate depends only on
the preceding tower and is common to all words and orientations. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m n k : ℕ}

def HasShortGate (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ {a : Wd m}, Selection.Root T k a →
    Pair.Gate (T.Can k) (List.replicate 6 a).flatten

noncomputable def anchorWidth (T : TowerFull m n 10 0 (k : ℕ∞)) : ℕ := by
  classical
  exact if HasShortGate T then 6 else 10

noncomputable def anchor (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) :=
  (List.replicate (anchorWidth T) a).flatten

theorem anchorWidth_short {T : TowerFull m n 10 0 (k : ℕ∞)} (h : HasShortGate T) :
    anchorWidth T = 6 := by simp [anchorWidth,h]

theorem anchorWidth_long {T : TowerFull m n 10 0 (k : ℕ∞)} (h : ¬HasShortGate T) :
    anchorWidth T = 10 := by simp [anchorWidth,h]

theorem anchorWidth_cases (T : TowerFull m n 10 0 (k : ℕ∞)) :
    anchorWidth T = 6 ∨ anchorWidth T = 10 := by
  by_cases h : HasShortGate T
  · exact .inl (anchorWidth_short h)
  · exact .inr (anchorWidth_long h)

theorem anchorBounds (T : TowerFull m n 10 0 (k : ℕ∞)) (d : ℕ) :
    6*d ≤ anchorWidth T*d ∧ anchorWidth T*d ≤ 10*d := by
  rcases anchorWidth_cases T with h|h <;> rw [h] <;> omega

theorem gateAnchor {T : TowerFull m n 10 0 (k : ℕ∞)} {a : Wd m} (rt : Selection.Root T k a) :
    Pair.Gate (T.Can k) (anchor T a) := by
  unfold anchor
  by_cases h : HasShortGate T
  · rw [anchorWidth_short h]
    exact h rt
  · rw [anchorWidth_long h]
    exact Pair.gate_of_fresh (T:=T.toTower) T.ih11 le_rfl rt.prim rt.red rt.fresh

end Burnside253.Paths
end

-- Burnside253/SweepWords
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A finite table path induces a guarded path between the corresponding
words. The realization assumptions concern individual states and turns
only. In particular no path or extension is assumed in ChartWords. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State live)
open Sweep (Width Guard Flip bound)

variable {m n k : ℕ}

/-- Geometry of a chain of images in one word family. The final
condition is directional, matching the source-length test on flips. -/
structure ChartWords (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (A : Chain) (w : State → Wd m) (hn : 229 ≤ n) : Prop where
  good : Descending.Good A n
  same : ∀ x y, (∀ i, live A i → x i = y i) → w x = w y
  fit : ∀ x (q : ℕ), 41 ≤ q → Width A n (q:ℤ) x → Strip T D q (w x)
  last : ∀ x, Guard A n 61 x → Last (nextRoots T (by omega)).family n (w x)
  turn : ∀ x y, Width A n n x → Flip A 22 x y → FullTurn T D (n-22) (w x) (w y)

variable {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Chain} {w : State → Wd m} {hn : 229 ≤ n} {x y : State} {Z : Wd m}

namespace ChartWords

theorem flip_mono {c : ℤ} (hc : 22 ≤ c) (e : Flip A c x y) : Flip A 22 x y := by
  obtain ⟨i,hi,hb,he⟩ := e
  exact ⟨i,hi,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg _)) hb,he⟩

theorem guard_mono {r : ℤ} (hr : r ≤ 61) (e : Guard A n r x) : Guard A n 61 x :=
  ⟨e.1,fun i hi he => (e.2 i hi he).mono hr⟩

theorem link (h : ChartWords T D A w hn) (sel : D.Rel = Selection.nextRel T k)
    {c r : ℤ} (hc : 22 ≤ c) (hr : r ≤ 61)
    (e : Sweep.Edge A c (Guard A n r) x y) : Link T D (w x) (w y) :=
  link_of_last (by omega) sel
    ⟨h.fit x 83 (by decide) e.1.1,h.fit y 83 (by decide) e.2.1.1,
      h.turn x y (e.1.1.mono (by omega)) (flip_mono hc e.2.2)⟩
    (h.last x (guard_mono hr e.1)) (h.last y (guard_mono hr e.2.1))

theorem travel (h : ChartWords T D A w hn) (sel : D.Rel = Selection.nextRel T k)
    {c r : ℤ} (hc : 22 ≤ c) (hr : r ≤ 61)
    (e : Relation.EqvGen (Sweep.Edge A c (Guard A n r)) x y) : Travel T D (w x) (w y) := by
  induction e with
  | rel _ _ e => exact .rel _ _ (h.link sel hc hr e)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem core (h : ChartWords T D A w hn) (x : State) :
    ∃ y, Core T D (w y) ∧ Relation.ReflTransGen (Flip A 190) x y := by
  obtain ⟨y,hy,path⟩ := Sweep.core_keep h.good (by omega) x
  exact ⟨y,h.fit y 41 le_rfl hy,path⟩

theorem connect (h : ChartWords T D A w hn) (sel : D.Rel = Selection.nextRel T k)
    (hx : Width A n 41 x) (hy : Width A n 41 y) : Travel T D (w x) (w y) := by
  obtain ⟨z,hz,p⟩ := Sweep.connect_live h.good (by omega) hx hy
  rw [← h.same z y hz]
  exact h.travel sel (by decide) (by decide) p

theorem extend (h : ChartWords T D A w hn) (sel : D.Rel = Selection.nextRel T k)
    (hx : ∀ i, live A i → bound A n (if i = A.length then 61 else 41) x i) :
    ∃ y, Core T D (w y) ∧ Travel T D (w x) (w y) := by
  obtain ⟨y,hy,path⟩ := Sweep.extend_keep h.good (by omega) hx
  exact ⟨y,h.fit y 41 le_rfl hy,h.travel sel (by decide) (by decide) path⟩

theorem safe (h : ChartWords T D A w hn) (sel : D.Rel = Selection.nextRel T k)
    (hx : ∀ i, live A i → bound A n (if i = A.length then 61 else 41) x i)
    (eq : T.can k Z = w x) : Safe T D Z := by
  obtain ⟨y,hy,path⟩ := h.extend sel hx
  unfold Safe
  rw [eq]
  refine ⟨h.fit _ 61 (by decide) ?_,_,hy,path⟩
  intro i hi
  exact (hx i hi).mono (by split <;> decide)

end ChartWords
end Burnside253.Paths
end

-- Burnside253/Trajectory
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! A path from the all-zero word to the chosen word, installing bits
from right to left. Only one neighbour can differ from either endpoint
at each comparison. -/

namespace Burnside253.Sweep
open Descending (Chain State live site)
open Relation
variable {A : Chain} {n : ℤ} {x y : State}

/-- The input has width H+42, the chosen state has width H+22.
Throughout the path the unprocessed prefix stays below H+63 and
the processed suffix below H+43. -/
theorem mix_output (g : Descending.Good A n) (hx : Width A n 84 x) (hy : Width A n 44 y)
    (k : ℕ) : Width A n 126 (mix x y k) := by
  intro i hi
  rcases le_or_gt i k with h | h
  · have hb := hx i hi
    unfold bound at hb ⊢
    unfold len at hb
    rw [mixed_left h,add_mul]
    rw [add_mul] at hb
    have := (g.table i hi true).col (x (i-1)) (x i) (mix x y k (i+1)) (x (i+1))
    omega
  · have hb := hy i hi
    suffices hs : bound A n 86 (mix x y k) i from hs.mono (by decide)
    unfold bound at hb ⊢
    unfold len at hb
    rw [mixed_right h,add_mul]
    rw [add_mul] at hb
    have := (g.table i hi true).row (mix x y k (i-1)) (y (i-1)) (y i) (y (i+1))
    omega

theorem output_width (g : Descending.Good A n) : Width A n 44 (Incoming.solve A n) := by
  intro i hi
  have valid : Incoming.Valid A n := ⟨g⟩
  unfold bound len
  rw [add_mul]
  exact (valid.output hi).1.le

/-- All table flips along this interpolation have source measure >24. -/
theorem selector_path (g : Descending.Good A n) (initial : Width A n 84 (fun _ => false))
    (large : ∀ i, live A i → 45 * (site A i true).p ≤ len A (fun _ => false) i) :
    ReflTransGen (Edge A 48 (Width A n 126)) (fun _ => false) (Incoming.solve A n) := by
  apply walk (fun _ hi => (Incoming.outside hi n).symm)
    (fun k _ => mix_output g initial (output_width g) k)
  intro i hi _
  rw [mix_here]
  have hb := large i hi
  dsimp only [len] at hb
  have := (g.table i hi true).col false false false (Incoming.solve A n (i+1))
  omega

end Burnside253.Sweep

namespace Burnside253.Paths.ChartWords
open BurnsideOdd BurnsideOdd.Ind
open Descending (Chain State live site)
open Sweep (Width len)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Chain} {w : State → Wd m} {hn : 229 ≤ n}

/-- A table path in the strip of offset 126 can be read as a word
path in any strip containing it. Full turns are invoked only at
sources of width at most n. -/
theorem read_path (h : ChartWords T D A w hn) {x y : State} {q : ℕ} (hq : 126 ≤ q)
    (p : Relation.ReflTransGen (Sweep.Edge A 48 (Width A n 126)) x y) :
    Connected T D q (w x) (w y) := by
  induction p with
  | refl => exact .refl _
  | tail _ e ih =>
    exact .trans _ _ _ ih (.rel _ _
      ⟨h.fit _ q (by omega) (e.1.mono (by omega)),
        h.fit _ q (by omega) (e.2.1.mono (by omega)),
        h.turn _ _ (e.1.mono (by omega)) (flip_mono (by decide) e.2.2)⟩)

/-- Trajectory clause of Paths.Laws for a single chart. -/
theorem trajectory (h : ChartWords T D A w hn)
    (initial : Width A n 84 (fun _ => false))
    (large : ∀ i, live A i → 45 * (site A i true).p ≤ len A (fun _ => false) i) :
    Connected T D (n-40) (w (fun _ => false)) (w (Incoming.solve A n)) :=
  h.read_path (by omega) (Sweep.selector_path h.good initial large)

end Burnside253.Paths.ChartWords
end

-- Burnside253/SweepCommon
section
-- SPDX-License-Identifier: GPL-3.0-only



/-!
# A common representative from three charts

Two families have a shared word. Sweep from this word in its own
chart, and lift the successive long turns to both initial families.
Only the resulting core word is used for guarded travel.
-/
namespace Burnside253.Paths.ChartWords
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Relation
open Descending (Chain State site live)
open Sweep (Width Flip bound len)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C : Chain} {u v w : State → Wd m} {hn : 229 ≤ n}
    {x y z z' : State}

/-- Only one inequality is needed for the length of each image. An
image can be shorter than its containing maximal reading. -/
def Reads (D : RankData m) (n : ℕ) (A : Chain) (u : State → Wd m) : Prop :=
  ∀ x i, live A i → ∃ a ∈ roots D n, ∃ U, U <:+: u x ∧ FracPower a U ∧
    (site A i true).p = a.length ∧ len A x i ≤ (U.length : ℤ)

theorem Reads.width (h : Reads D n A u) {q : ℕ} (hx : Strip T D q (u x)) :
    Width A n q x := by
  intro i hi
  obtain ⟨a,ha,U,sub,frac,per,le⟩ := h x i hi
  have b := hx.2 a ha U sub frac
  unfold bound
  rw [per]
  have hc : 2 * (U.length : ℤ) ≤ ((n:ℤ) + (q:ℤ)) * (a.length : ℤ) := by exact_mod_cast b
  omega

theorem Reads.core (h : Reads D n A u) (hx : Core T D (u x)) :
    Width A n 41 x := h.width (q:=41) hx

/-- One-step closure. A shared word stays in the initial family after
one long turn of the auxiliary chart. Only the width used by the
auxiliary sweep occurs here. No path lifting is assumed. -/
def Lift (n : ℕ) (C : Chain) (w u : State → Wd m) : Prop :=
  ∀ x z z', u x = w z → Width C n 86 z → Flip C 190 z z' → ∃ x', u x' = w z'

theorem Lift.walk (h : Lift n C w u) (eq : u x = w z)
    (p : ReflTransGen (Sweep.Edge C 190 (Width C n 86)) z z') :
    ∃ a, u a = w z' := by
  induction p with
  | refl => exact ⟨x,eq⟩
  | tail _ e ih =>
    obtain ⟨a,ha⟩ := ih
    exact h a _ _ ha e.1 e.2.2

/-- A strict long turn. Strictness is useful when coverage of fresh
marks is given only for lengths greater than 95 periods. -/
def LongTurn (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (X Y : Wd m) : Prop :=
  ∃ L U R a S : Wd m, X = L++U++R ∧ Selection.Root T k a ∧
    ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R ∧ U++S = (List.replicate n a).flatten ∧
    95*a.length < U.length ∧ T.can k (L++FreeGroup.invRev S++R) = Y

theorem Lift.of_long
    (src : ∀ z z', Width C n 86 z → Flip C 190 z z' → LongTurn T D (w z) (w z'))
    (dest : ∀ x Y, Strip T D 86 (u x) → LongTurn T D (u x) Y → ∃ x', u x' = Y)
    (h : ChartWords T D C w hn) : Lift n C w u := by
  intro a b c eq hb e
  apply dest a
  · rw [eq]; exact h.fit b 86 (by decide) hb
  · rw [eq]; exact src b c hb e

/-- Source-level common-state lemma. The auxiliary sweep starts at the
shared state of width H+22 and may pass through width H+43. Neither
guarded travel nor invariance of the selector is required there. -/
theorem common (hu : ChartWords T D A u hn) (hv : ChartWords T D B v hn)
    (hw : ChartWords T D C w hn) (sel : D.Rel = Selection.nextRel T k)
    (ru : Reads D n A u) (rv : Reads D n B v)
    (lu : Lift n C w u) (lv : Lift n C w v)
    (hx : Core T D (u x)) (hy : Core T D (v y)) (hz : Width C n 44 z)
    (xu : ∃ a, u a = w z) (yv : ∃ b, v b = w z) : Travel T D (u x) (v y) := by
  obtain ⟨a,ha⟩ := xu
  obtain ⟨b,hb⟩ := yv
  obtain ⟨s,hs,path⟩ := Sweep.core_keep_width hw.good (by omega) (by decide) hz
  obtain ⟨a',ea⟩ := lu.walk ha path
  obtain ⟨b',eb⟩ := lv.walk hb path
  have bound_s : Core T D (w s) := hw.fit s 41 le_rfl hs
  have p := hu.connect sel (ru.core hx) (ru.core (x:=a') (by rwa [ea]))
  have q := hv.connect sel (rv.core hy) (rv.core (x:=b') (by rwa [eb]))
  rw [ea] at p
  rw [eb] at q
  exact .trans _ _ _ p (.symm _ _ q)

end Burnside253.Paths.ChartWords
end

-- Burnside253/Sheet
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! Turn geometry on a finite family of words. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (Chain State live site next flat)
open Sweep (Width len bound Flip Guard)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Chain} {w : State → Wd m} {s : State → ℕ → ℕ} {i : ℕ} {x : State}

def zero : State := fun _ => false

/-- Two readings at adjacent places. The first place stays to the
left and its start and phase persist. No upper bound on its change
of length at the right end is assumed. -/
def Neighbors (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hn : 1 ≤ n) (p q : ℕ) (u v : ℤ) : Prop :=
  u = v ∨ ∃ (L U R a S X G Y : Wd m) (z : Line (Fin m × Bool)) (j e f : ℕ),
    Ready T D L U R a S ∧ Corresponds T D L R S X G Y ∧ a.length = q ∧
    (nextRoots T hn).family.current z ∧ z.p = p ∧ Run (L++U++R) z j e ∧
    j < L.length ∧ e < L.length+U.length ∧ (j+31*z.p ≤ e ∨ j+20*z.p+(e-L.length) ≤ e) ∧ Run (X++G++Y) z j f ∧
    ((u = (e:ℤ)-j ∧ v = (f:ℤ)-j) ∨ (v = (e:ℤ)-j ∧ u = (f:ℤ)-j))

theorem Neighbors.edit {p q : ℕ} {u v : ℤ} {hn : 1 ≤ n}
    (h : Neighbors T D hn p q u v) (sel : D.Rel = Selection.nextRel T k) :
    Geometry.Edit (nextRoots T hn).family p q u v := by
  rcases h with eq|⟨L,U,R,a,S,X,G,Y,z,j,e,f,r,g,eq,hz,pz,rz,jl,el,lg,rf,b⟩
  · exact .inl eq
  obtain ⟨y,t,l,c,d,py,change,_⟩ := r.left_change sel g
  exact .inr ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,pz,py.trans eq,change,rz,hz,jl,el,lg,rf,b⟩

/-- The hypotheses concern positions of images, the two cuts at a
single turn, and coverage of long readings. In each state x, s x i
is the start in letters of the image of mark i. -/
structure Sheet (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (A : Chain) (w : State → Wd m) (s : State → ℕ → ℕ) (hn : 229 ≤ n) : Prop where
  selected : D.Rel = Selection.nextRel T k
  initial : Strip T D 84 (w zero)
  large : ∀ i, live A i → 45 * (site A i true).p ≤ len A zero i
  same : ∀ x y, (∀ i, live A i → x i = y i) → w x = w y
  pair : ∀ x i, live A i →
    let y := Function.update x i false
    let z := Function.update x i true
    ∃ L U R a S X G Y : Wd m, Ready T D L U R a S ∧ Corresponds T D L R S X G Y ∧
      (site A i true).p = a.length ∧ w y = L++U++R ∧ w z = X++G++Y ∧
      s y i = L.length ∧ s z i = X.length ∧
      len A y i = (U.length:ℤ) ∧ len A z i = (G.length:ℤ)
  neighbor : ∀ i, live A i → ∀ d l b r r',
    let t := site A i d
    Neighbors T D (by omega) t.p t.q (t.F l b r) (t.F l b r')
  boost : ∀ i, live A i → (Descending.entry A i).bonus = true → (n:ℤ) ≤ 191
  ends : ∀ i, live A i → ∀ d, ¬live A (next i d) → flat (site A i d)
  order : ∀ x i, live A i → s x i ≤ s x A.length
  cover : ∀ x u, u ∈ Marks.all (nextRoots T (by omega)).family (w x) →
    95*u.line.p < u.width → ∃ i, live A i ∧ s x i = u.start ∧
      (site A i true).p = u.line.p ∧ len A x i = (u.width:ℤ)

namespace Sheet
variable {hn : 229 ≤ n}

theorem length_update (hi : live A i) (x : State) (b : Bool) :
    len A (Function.update x i b) i = (site A i true).F (x (i-1)) b (x (i+1)) := by
  have := hi.1
  unfold len
  rw [Function.update_self, Function.update_of_ne (show i-1 ≠ i by omega),
    Function.update_of_ne (show i+1 ≠ i by omega)]

theorem good (h : Sheet T D A w s hn) : Descending.Good A n := by
  refine Descending.of_edits (S:=(nextRoots T (by omega)).family) ?_ ?_ ?_ h.ends h.boost
  · intro j hj
    obtain ⟨_,_,_,_,_,_,_,_,r,_,p,_⟩ := h.pair zero j hj
    change 0 < (site A j true).p
    rw [p]; exact r.root.prim.length_pos
  · intro j hj l b r
    let x : State := fun i => if i = j-1 then l else r
    obtain ⟨L,U,R,a,S,X,G,Y,t,g,p,_,_,_,_,u,v⟩ := h.pair x j hj
    have e : x (j-1) = l := by simp [x]
    have f : x (j+1) = r := by simp [x,show j+1 ≠ j-1 by omega]
    rw [length_update hj,e,f] at u v
    obtain ⟨lo,up,_⟩ := t.cost h.selected g
    have lower : (n:ℤ)*a.length+2 ≤ (U.length:ℤ)+G.length+20*a.length := by exact_mod_cast lo
    have upper : (U.length:ℤ)+G.length+2 ≤ (n:ℤ)*a.length+20*a.length := by exact_mod_cast up
    cases b <;> simp only [Adaptive.Site.H,Bool.not_false,Bool.not_true,u,v,p] <;> omega
  · intro j hj d l b r r'
    exact (h.neighbor j hj d l b r r').edit h.selected

theorem valid (h : Sheet T D A w s hn) : Incoming.Valid A n := ⟨h.good⟩

theorem locate (h : Sheet T D A w s hn) (x : State) (hi : live A i) :
    ∃ L U R a : Wd m, w x = L++U++R ∧ s x i = L.length ∧
      (site A i true).p = a.length ∧ len A x i = (U.length:ℤ) ∧ Selection.Root T k a ∧
      ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R ∧ FracPower a U ∧ w x ∈ T.Can k := by
  obtain ⟨L,U,R,a,S,X,G,Y,t,g,p,b,c,d,e,u,v⟩ := h.pair x i hi
  cases eq : x i
  · rw [← eq,Function.update_eq_self] at b d u
    exact ⟨L,U,R,a,b,d,p,u,t.root,t.maximal,⟨n,(show U <+: _ from ⟨S,t.eq⟩).isInfix⟩,
      by rw [b]; exact t.can⟩
  · rw [← eq,Function.update_eq_self] at c e v
    refine ⟨X,G,Y,FreeGroup.invRev a,c,e,by rwa [FreeGroup.invRev_length],v,
      t.root.inverse le_rfl,g.1,(t.cost h.selected g).2.2.2,?_⟩
    rw [c,← g.result]
    exact T.toTower.can_mem _ le_rfl _

theorem reads (h : Sheet T D A w s hn) : ChartWords.Reads D n A w := by
  intro x i hi
  obtain ⟨L,U,R,a,b,_,p,u,ra,_,fr,_⟩ := h.locate x hi
  exact ⟨a,by rw [← rt_eq T D];exact (at_root h.selected (by omega)).mpr ra,
    U,⟨L,R,b.symm⟩,fr,p,u.le⟩

theorem can (h : Sheet T D A w s hn) (x : State) : w x ∈ T.Can k := by
  by_cases hi : ∃ i, live A i
  · obtain ⟨i,hj⟩ := hi
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hc⟩ := h.locate x hj
    exact hc
  · rw [h.same x zero (fun i a => (hi ⟨i,a⟩).elim)]
    exact h.initial.1

theorem turn_at (h : Sheet T D A w s hn) (hx : Width A n n x) (hi : live A i) :
    ∃ L U R a S : Wd m, w x = L++U++R ∧ s x i = L.length ∧
      (site A i true).p = a.length ∧ len A x i = (U.length:ℤ) ∧ Selection.Root T k a ∧
      ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R ∧ U++S = (List.replicate n a).flatten ∧
      T.can k (L++FreeGroup.invRev S++R) = w (Function.update x i (!(x i))) := by
  obtain ⟨L,U,R,a,S,X,G,Y,t,g,p,b,c,d,e,u,v⟩ := h.pair x i hi
  cases eq : x i
  · rw [← eq,Function.update_eq_self] at b d u
    exact ⟨L,U,R,a,S,b,d,p,u,t.root,t.maximal,t.eq,g.result.trans c.symm⟩
  · rw [← eq,Function.update_eq_self] at c e v
    have bd := hx _ hi
    unfold bound at bd
    rw [v,p,add_mul] at bd
    have sm : (G.length:ℤ) ≤ (n:ℤ)*a.length := by omega
    obtain ⟨a',W,ra,per,eq',ret⟩ := t.reverse_at h.selected g (by exact_mod_cast sm)
    exact ⟨X,G,Y,a',W,c,e,p.trans per.symm,v,ra,g.1,eq',ret.trans b.symm⟩

theorem covered (h : Sheet T D A w s hn) {a U : Wd m} (x : State)
    (ha : a ∈ roots D n) (sub : U <:+: w x) (fr : FracPower a U)
    (long : 95*a.length < U.length) :
    ∃ i, live A i ∧ (site A i true).p = a.length ∧ (U.length:ℤ) ≤ len A x i := by
  obtain ⟨L,R,eq⟩ := sub
  rw [← nextRoots_eq T D (by omega) h.selected] at ha
  obtain ⟨u,hu,p,_,_,le⟩ := Marks.cover ha fr eq.symm (by omega)
  obtain ⟨i,hi,_,per,len⟩ := h.cover x u hu (by omega)
  exact ⟨_,hi,per.trans p,by omega⟩

theorem fit (h : Sheet T D A w s hn) (x : State) (q : ℕ) (_ : 41 ≤ q)
    (hx : Width A n q x) : Strip T D q (w x) := by
  refine ⟨h.can x,?_⟩
  intro a ha U sub fr
  by_cases long : 95*a.length < U.length
  · obtain ⟨j,hj,p,le⟩ := h.covered x ha sub fr long
    have b := hx j hj
    unfold bound at b
    rw [p] at b
    have t : 2*(U.length:ℤ) ≤ ((n:ℤ)+q)*a.length := by omega
    exact_mod_cast t
  · have := Nat.mul_le_mul_right a.length (show 190 ≤ n+q by omega)
    omega

/-- Only one neighbour of the final image can move. Thus both sides
stay longer than 31 periods at n ≥ 229. -/
theorem last_large (h : Sheet T D A w s hn) (x : State)
    (hi : live A A.length) :
    24 * (site A A.length true).p < len A x A.length := by
  let i := A.length
  let t := site A i true
  have g : t.Good n := h.good.table i hi true
  have small : 2*t.F false false false ≤ (n:ℤ)*t.p+84*t.p := by
    have b := h.reads.width (q:=84) h.initial i hi
    unfold bound at b
    rw [add_mul] at b; exact b
  have big : 45 * t.p ≤ t.F false false false := h.large i hi
  have same : ∀ l b, t.F l b (x (i+1)) = t.F l b false := by
    intro l b
    cases x (i+1)
    · rfl
    · exact (h.ends i hi true (by simp [Descending.next,Descending.live,i]) l b).symm
  change 24 * t.p < t.F (x (i-1)) (x i) (x (i+1))
  rw [same]
  have b := g.row false (x (i-1)) false false
  have a := g.row (x (i-1)) false false false
  have c := (g.sum (x (i-1)) false false).1
  change (n:ℤ)*t.p - 20*t.p < t.F (x (i-1)) false false + t.F (x (i-1)) true false at c
  have e := mul_le_mul_of_nonneg_right (show (229:ℤ) ≤ n by exact_mod_cast hn)
    (Int.natCast_nonneg t.p)
  cases x i <;> omega

theorem last (h : Sheet T D A w s hn) (x : State) (b : Guard A n 62 x) :
    Last (nextRoots T (by omega)).family n (w x) := by
  intro y l r cy ry lg
  let z : Marks.Mark _ := ⟨y,l,r⟩
  have hit : z ∈ Marks.all (nextRoots T (by omega)).family (w x) :=
    Marks.mem_iff.mpr ⟨cy,ry,y.rich45_of_long (by change l+52*y.p ≤ r; omega)⟩
  obtain ⟨i,hi,st,_,_⟩ := h.cover x z hit (by change 95*y.p < r-l;omega)
  have fin : live A A.length := ⟨hi.1.trans_le hi.2,le_rfl⟩
  obtain ⟨L,U,R,a,eq,atL,per,lu,root,occ,fr,_⟩ := h.locate x fin
  obtain ⟨t,ht,pt,run⟩ := run_of_maxOcc (nextRoots_ctx T D (by omega) h.selected)
    occ ((at_root h.selected (by omega)).mpr root) fr
  rw [← eq] at run
  have big := h.last_large x fin
  have sm := b.2 _ fin rfl
  unfold bound at sm
  rw [lu,per] at big sm
  have ord := h.order x i hi
  change s x i = l at st
  refine ⟨t,_,_,ht,run,by omega,by omega,?_⟩
  rw [Nat.add_sub_cancel_left,pt]
  have e : 2*(U.length:ℤ) ≤ ((n:ℤ)+62)*a.length := by
    rw [add_mul] at sm ⊢;omega
  exact_mod_cast e

theorem chart (h : Sheet T D A w s hn) : ChartWords T D A w hn := by
  refine ⟨h.good,h.same,h.fit,fun x b => h.last x ⟨b.1,fun i hi e => (b.2 i hi e).mono (by decide)⟩,?_⟩
  intro x y hx e
  obtain ⟨i,hi,big,rfl⟩ := e
  obtain ⟨L,U,R,a,S,eq,_,per,u,root,occ,pow,out⟩ := h.turn_at hx hi
  refine ⟨L,U,R,a,S,eq,root,occ,pow,?_,out⟩
  rw [u,per] at big
  rw [show n-(n-22)=22 by omega]
  omega

theorem source (h : Sheet T D A w s hn) {y : State}
    (hx : Width A n 86 x) (f : Flip A 190 x y) : ChartWords.LongTurn T D (w x) (w y) := by
  obtain ⟨i,hi,big,rfl⟩ := f
  obtain ⟨L,U,R,a,S,eq,_,per,u,root,occ,pow,out⟩ := h.turn_at (hx.mono (by omega)) hi
  rw [u,per] at big
  exact ⟨L,U,R,a,S,eq,root,occ,pow,by omega,out⟩

theorem models (h : Sheet T D A w s hn) :
    Models (roots D n) n (w zero) (w (Incoming.solve A n)) := by
  refine ⟨A,h.valid,?_,fun _ ha _ sub fr lg => h.covered _ ha sub fr lg,?_⟩
  · intro j hj
    obtain ⟨L,U,R,a,b,_,p,u,ra,_,fr,_⟩ := h.locate zero hj
    exact ⟨a,by rw [← rt_eq T D];exact (at_root h.selected (by omega)).mpr ra,
      U,⟨L,R,b.symm⟩,fr,p,u⟩
  · intro eq; exact h.same _ _ (fun j _ => eq j)

end Sheet
end Burnside253.Paths
end

-- Burnside253/Orbit
section
-- SPDX-License-Identifier: GPL-3.0-only



/-! Long turns lift to *any* family containing their source.
Thus a common value gives guarded travel between the two inputs. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State live site)
open Sweep (Width len bound Flip)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B : Chain} {w v : State → Wd m} {s t : State → ℕ → ℕ}
    {x : State} {hn : 229 ≤ n}

namespace Sheet
theorem closure (h : Sheet T D A w s hn) {Y : Wd m} (hx : Strip T D 86 (w x))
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

theorem lift (h : Sheet T D A w s hn) (g : Sheet T D B v t hn) :
    ChartWords.Lift n B v w :=
  ChartWords.Lift.of_long (fun _ _ => g.source) (fun _ _ => h.closure) g.chart

/-- The common word can be swept in the first family itself. -/
theorem common (h : Sheet T D A w s hn) (g : Sheet T D B v t hn)
    (hx : Core T D (w zero)) (hy : Core T D (v zero))
    (eq : w (Incoming.solve A n) = v (Incoming.solve B n)) :
    Travel T D (w zero) (v zero) := by
  have fit : Strip T D 44 (w (Incoming.solve A n)) :=
    ⟨h.can _,h.models.output (by omega)⟩
  exact h.chart.common g.chart h.chart h.selected h.reads g.reads (h.lift h) (g.lift h)
    hx hy (h.reads.width fit) ⟨_,rfl⟩ ⟨_,eq.symm⟩

theorem trajectory (h : Sheet T D A w s hn) :
    Connected T D (n-40) (w zero) (w (Incoming.solve A n)) :=
  h.chart.trajectory (h.reads.width h.initial) h.large

end Sheet

/-- A witnessed word family for a single input and its chosen value. -/
def Orbit (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 229 ≤ n)
    (X Y : Wd m) : Prop :=
  ∃ A w s, Sheet T D A w s hn ∧ X = w zero ∧ Y = w (Incoming.solve A n)

theorem Orbit.common {X Y Z : Wd m} (a : Orbit T D hn X Z) (b : Orbit T D hn Y Z)
    (hx : Core T D X) (hy : Core T D Y) : Travel T D X Y := by
  obtain ⟨_,_,_,h,rfl,rfl⟩ := a
  obtain ⟨_,_,_,g,rfl,eq⟩ := b
  exact h.common g hx hy eq

end Burnside253.Paths
end

-- Burnside253/Atlas
section
-- SPDX-License-Identifier: GPL-3.0-only





/-! A local realization on all marked inputs, stable under changes
of the starting word in the strip. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry Action
open Descending (Chain State live site)
open Sweep (Width len bound Flip)
open Marks (chain Frame)
variable {m n k : ℕ}

/-- Local requirements at an old canonical rank. Stability is required
only at the states in the strip, with no assumption on paths between
different families or on words resulting from appending a letter. -/
structure Atlas (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (f : Wd m → D.Can) (hn : 229 ≤ n) : Prop where
  selected : D.Rel = Selection.nextRel T k
  onto : ∀ q, ∃ X, Strip T D 83 X ∧ f X = q
  inverse : ∀ X, Strip T D 83 X → (f (FreeGroup.invRev X)).val = FreeGroup.invRev (f X).val
  build : ∀ X, Strip T D 83 X →
    ∃ F w s, let A := chain (nextRoots T (by omega)) X F
             Sheet T D A w s hn ∧ X = w zero ∧
             ∀ x, Strip T D 83 (w x) → (f (w x)).val = w (Incoming.solve A n)

variable {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {f : Wd m → D.Can} {hn : 229 ≤ n} {X Y Z P U V : Wd m}

namespace Atlas
theorem orbit (h : Atlas T D f hn) (hx : Strip T D 83 X) :
    Orbit T D hn X (f X).val := by
  obtain ⟨F,w,s,g,e,b⟩ := h.build X hx
  exact ⟨_,_,_,g,e,by rw [← b zero (by rw [← e];exact hx)];exact congrArg (fun z => (f z).val) e⟩

theorem tables (h : Atlas T D f hn) : Tables T D f := by
  intro X hx
  obtain ⟨_,_,_,g,e,b⟩ := h.orbit hx
  rw [b,e];exact g.models

theorem trajectory (h : Atlas T D f hn) (hx : Strip T D 83 X) :
    Connected T D (n-40) X (f X).val := by
  obtain ⟨_,_,_,g,e,b⟩ := h.orbit hx
  rw [b,e];exact g.trajectory

theorem common (h : Atlas T D f hn) (hx : Core T D X) (hy : Core T D Y) (eq : f X = f Y) :
    Travel T D X Y := by
  have a := h.orbit (widen (p:=41) (q:=83) hx (by decide))
  rw [eq] at a
  exact a.common (h.orbit (widen (p:=41) hy (by decide))) hx hy

theorem constant_long (h : Atlas T D f hn) (hx : Strip T D 83 X) (hy : Strip T D 83 Y)
    (ins : Insertion T 20 X Y) : f X = f Y := by
  obtain ⟨F,w,s,g,e,b⟩ := h.build X hx
  have turn : ChartWords.LongTurn T D (w zero) Y := by
    obtain ⟨L,U,R,a,S,eq,rt,occ,pow,len,out⟩ :=
      realize h.selected (by omega) (by omega) hx ins
    have := Nat.mul_le_mul_right a.length (show 191 ≤ n-20 by omega)
    have := rt.prim.length_pos
    exact ⟨L,U,R,a,S,e.symm.trans eq,rt,occ,pow,by omega,out⟩
  obtain ⟨x,eq⟩ := g.closure (widen g.initial (by decide)) turn
  apply Subtype.ext
  exact (congrArg (fun z => (f z).val) e).trans ((b zero (by rw [← e];exact hx)).trans
    ((b x (by rw [eq];exact hy)).symm.trans (congrArg (fun z => (f z).val) eq)))

theorem const (h : Atlas T D f hn) : ConstantOnTurns T D f := by
  intro X Y hx hy turn
  rcases orient h.selected (by omega) (by omega) hx turn with l|r
  · exact h.constant_long hx hy l
  · exact (h.constant_long hy hx r).symm

theorem core (h : Atlas T D f hn) (q : D.Can) : ∃ X, Core T D X ∧ f X = q := by
  obtain ⟨X,hx,eq⟩ := h.onto q
  obtain ⟨F,w,s,g,e,b⟩ := h.build X hx
  obtain ⟨y,hy,_⟩ := g.chart.core zero
  refine ⟨_,hy,Eq.trans ?_ eq⟩
  apply Subtype.ext
  exact (b y (widen (p:=41) hy (by decide))).trans ((b zero (by rw [← e];exact hx)).symm.trans
    (congrArg (fun z => (f z).val) e.symm))

/-- In a short suffix replacement all initial cells except possibly
the final one still have their old core bound. -/
theorem before_last (h : Atlas T D f hn) (p : Fits (roots D n) (n+41) P)
    (v : Fits (roots D n) 20 V)
    (F : Marks.Mark (Fin m × Bool) → Frame) :
    let A := chain (nextRoots T (by omega)) (P++V) F
    ∀ i, live A i → i ≠ A.length → bound A n 41 zero i := by
  intro A i hi ne
  have fin : live A A.length := ⟨hi.1.trans_le hi.2,le_rfl⟩
  have order := Marks.head_order hi fin (lt_of_le_of_ne hi.2 ne)
  let u := Marks.head hi
  let z := Marks.head fin
  have hu := Marks.mem_iff.mp (Marks.head_mem hi)
  have hz := Marks.mem_iff.mp (Marks.head_mem fin)
  have ov := (hu.overlap hz order.1).2
  have cut : u.stop < P.length := by
    by_contra! bad
    have hit : z ∈ Marks.touching P.length (Marks.all (nextRoots T (by omega)).family (P++V)) :=
      List.mem_filter.mpr ⟨Marks.head_mem fin,by
        have : P.length ≤ z.stop := bad.trans order.2.le
        simpa using this⟩
    have hv : Fits (nextRoots T (by omega)).set 20 V := by
      rw [nextRoots_eq T D _ h.selected];exact v
    have a := (Marks.reach hv hit).2.1
    change u.stop < z.start + 11*z.line.p at ov
    omega
  obtain ⟨L,U,R,a,e,_,sp,wid,ha,per,fr,_⟩ :=
    Marks.literal (nextRoots_ctx T D (by omega) h.selected) (Marks.head_mem hi)
  have pre : L++U <+: P := by
    apply List.prefix_of_prefix_length_le (show L++U <+: P++V from ⟨R,e.symm⟩)
      (List.prefix_append _ _)
    rw [List.length_append,sp];exact cut.le
  change a ∈ Rt (setData T D).toTower (k+1) at ha
  rw [rt_eq T D] at ha
  have b := p _ ha U (List.infix_append_right.trans pre.isInfix) fr
  unfold bound
  have e0 : len A zero i = ((Marks.head hi).width:ℤ) := Marks.head_base hi
  rw [e0,(Marks.head_site hi).1,← per,← wid]
  exact_mod_cast b

theorem safe (h : Atlas T D f hn) (e : T.can k Z = P++V)
    (p : Fits (roots D n) (n+41) P) (v : Fits (roots D n) 20 V) :
    Safe T D Z := by
  have strip : Strip T D 61 (P++V) :=
    ⟨by rw [← e];exact T.toTower.can_mem _ le_rfl _,p.append v⟩
  obtain ⟨F,w,s,g,base,_⟩ := h.build _ (widen strip (by decide))
  refine g.chart.safe h.selected (x:=zero) ?_ (e.trans base)
  intro j hj
  split
  · exact g.reads.width (q:=61) (by rwa [← base]) j hj
  · exact h.before_last p v F j hj (by assumption)

theorem append (h : Atlas T D f hn) (hx : Core T D X) (x : Fin m × Bool) :
    Safe T D (X++[x]) := by
  obtain ⟨P,U,V,ep,e,_,v⟩ := tails T D (by omega) h.selected hx.1 x
  exact h.safe e (hx.2.infix (by rw [ep];exact List.infix_append_left)) v

theorem prefixes (h : Atlas T D f hn) (hx : Core T D X) (pre : Z <+: X) :
    Safe T D Z := by
  have hc : X ∈ (setData T D).Can k := by rw [setData_Can_of_le T D le_rfl];exact hx.1
  obtain ⟨P,U,V,tri,eq,e⟩ := (setData T D).ih12 k le_rfl X Z hc pre
  rw [setData_can_of_le T D le_rfl] at e
  refine h.safe e (hx.2.infix ((show P <+: Z from ⟨U,eq.symm⟩).trans pre).isInfix) ?_
  rw [← rt_eq T D]
  have h3 := selected_ih3 T D (by omega) h.selected
  have hv := ((setData T D).toTower.sideFree_zero k h3 _ _ _ tri).2.2
  intro a ha W sub fr
  have := Sec72.Free.bnd (rt_rot _ h3) ha ((tfree_iff _ _ _).mp hv) W sub fr
  omega

end Atlas
end Burnside253.Paths
end

-- Burnside253/Representative
section
-- SPDX-License-Identifier: GPL-3.0-only




/-! Choosing a representative with a bounded final mark and controlling
both one-letter products. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State live site)
open Sweep (Width len bound Flip Guard)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {f : Wd m → D.Can} {hn : 229 ≤ n} {X Z P U V : Wd m}
    {A : Chain} {w : State → Wd m} {s : State → ℕ → ℕ} {x y : State}

namespace Sheet
theorem travel62 (h : Sheet T D A w s hn)
    (path : Relation.EqvGen (Sweep.Edge A 22 (Guard A n 62)) x y) :
    Travel T D (w x) (w y) := by
  induction path with
  | rel a b e =>
    exact .rel _ _ (link_of_last (by omega) h.selected
      ⟨h.fit a 83 (by decide) e.1.1,h.fit b 83 (by decide) e.2.1.1,
        h.chart.turn _ _ (e.1.1.mono (by omega)) e.2.2⟩
      (h.last a e.1) (h.last b e.2.1))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem safe_left (h : Sheet T D A w s hn) (e : T.can k Z = w x)
    (inpt : Sweep.LeftInput A n x) : Safe T D Z := by
  obtain ⟨y,b,path⟩ := Sweep.extend_left h.good (by omega) inpt
  unfold Safe
  rw [e]
  refine ⟨h.fit x 61 (by decide) ?_,_,h.fit y 41 (by decide) b,h.travel62 path⟩
  intro j hj
  exact (inpt.1 j hj).mono (by split <;> decide)

theorem thin (h : Sheet T D A w s hn)
    (last : ∀ i, live A i → i = A.length →
      52 * (site A i true).p ≤ len A x i ∧ bound A n 20 x i) :
    Marks.Thin (nextRoots T (by omega)) n (w x) := by
  intro u hit
  obtain ⟨hu,endmost⟩ := Marks.last_iff.mp hit
  by_cases lg : 95*u.line.p < u.width
  · obtain ⟨i,hi,st,_,_⟩ := h.cover x u hu lg
    have hl : live A A.length := ⟨hi.1.trans_le hi.2,le_rfl⟩
    obtain ⟨big,sm⟩ := last _ hl rfl
    obtain ⟨L,U,R,a,eq,l,p,su,root,occ,fr,_⟩ := h.locate x hl
    rw [p,su] at big
    obtain ⟨v,⟨hv,left,right,period⟩,_⟩ :=
      Marks.of_maxOcc (nextRoots_ctx T D (by omega) h.selected) eq occ
        ((at_root h.selected (by omega)).mpr root) fr (by exact_mod_cast big)
    have le := endmost v hv
    have ord := h.order x i hi
    have same := (Marks.mem_iff.mp hu).start_inj (Marks.mem_iff.mp hv) (by omega)
    subst v
    unfold bound at sm
    rw [p,su] at sm
    have width : u.width = U.length := by unfold Marks.Mark.width;omega
    rw [width,period]
    exact_mod_cast sm
  · have := Nat.mul_le_mul_right u.line.p (show 190 ≤ n+20 by omega)
    omega
end Sheet

namespace Atlas
theorem thin_rep (h : Atlas T D f hn) (q : D.Can) :
    ∃ X, Core T D X ∧ f X = q ∧ Marks.Thin (nextRoots T (by omega)) n X := by
  obtain ⟨B,hb,eq⟩ := h.core q
  obtain ⟨F,w,s,g,e,b⟩ := h.build B (widen (p:=41) hb (by decide))
  have co : Core T D (w zero) := e ▸ hb
  by_cases thin : Marks.Thin (nextRoots T (by omega)) n B
  · exact ⟨B,hb,eq,thin⟩
  have wide (i : ℕ) (hi : live (Marks.chain (nextRoots T (by omega)) B F) i)
      (endpt : i = (Marks.chain (nextRoots T (by omega)) B F).length) :
      52 * (site (Marks.chain (nextRoots T (by omega)) B F) i true).p ≤
        len (Marks.chain (nextRoots T (by omega)) B F) zero i := by
    simp only [len,zero,Marks.head_base hi,(Marks.head_site hi).1]
    by_contra! bad
    apply thin
    intro u hu
    obtain ⟨mem,top⟩ := Marks.last_iff.mp hu
    obtain ⟨j,hj,rfl⟩ := Marks.head_surj F mem
    have hji := hj.2
    have ji : j = i := by
      by_contra ne
      exact (Marks.head_order hj hi (by omega)).1.not_ge (top _ (Marks.head_mem hi))
    subst j
    have b : (Marks.head hi).width < 52*(Marks.head hi).line.p := by exact_mod_cast bad
    have := Nat.mul_le_mul_right (Marks.head hi).line.p (show 104 ≤ n+20 by omega)
    omega
  obtain ⟨y,hy,last,_⟩ := Sweep.right_rep_marked g.good (by omega) (g.reads.core co)
    wide
  have cy : Core T D (w y) := g.fit y 41 le_rfl hy
  refine ⟨_,cy,Eq.trans ?_ eq,g.thin last⟩
  apply Subtype.ext
  exact (b y (widen (p:=41) cy (by decide))).trans ((b zero (widen (p:=41) co (by decide))).symm.trans
    (congrArg (fun z => (f z).val) e.symm))

theorem pre_strip (h : Atlas T D f hn) (hx : Core T D X) (x : Fin m × Bool) :
    Strip T D 61 (T.can k (x::X)) := by
  let y : Fin m × Bool := (x.1,!x.2)
  have hy : FreeGroup.invRev [y] = [x] := by
    change [(x.1,!(!x.2))] = [x];simp
  have co : Core T D (FreeGroup.invRev X) := strip_inv T D (by omega) h.selected (q:=41) hx
  have b := strip_inv T D (by omega) h.selected (h.append co y).1
  rw [← T.ih7 k le_rfl,FreeGroup.invRev_append,FreeGroup.invRev_invRev,hy] at b
  exact b

theorem right_rep (h : Atlas T D f hn) (q : D.Can) :
    ∃ B, Core T D B ∧ f B = q ∧
      ∀ x : Fin m × Bool, Core T D (T.can k (B++[x])) ∧ Safe T D (x::B) := by
  obtain ⟨B,hb,eq,thin⟩ := h.thin_rep q
  refine ⟨B,hb,eq,fun x => ⟨thin.post_core (by omega) h.selected hb x,?_⟩⟩
  obtain ⟨F,w,s,g,e,_⟩ := h.build _ (widen (h.pre_strip hb x) (by decide))
  exact g.safe_left e (thin.pre_input (by omega) h.selected hb x F)

theorem laws (h : Atlas T D f hn) : Laws T D f :=
  ⟨h.selected,h.const,h.inverse,fun _ _ => h.common,fun _ hx _ => h.prefixes hx,
   fun _ => h.append,h.right_rep,fun _ => h.trajectory⟩

theorem data (h : Atlas T D f hn) : Data T D f := h.tables.data (by omega) h.laws

end Atlas
end Burnside253.Paths
end
