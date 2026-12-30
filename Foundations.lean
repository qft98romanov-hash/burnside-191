module
public import Std
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.PeriodicityLemma
public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring

@[expose] public section

-- BurnsideOdd/Burnside
section
/-!
# The free Burnside group

`Burnside m n` is the free group on `m` generators modulo the normal closure of all `n`-th powers.
-/

namespace BurnsideOdd

/-- The set of `n`-th powers in the free group on `m` generators. -/
def powers (m n : ℕ) : Set (FreeGroup (Fin m)) := {g | ∃ x, g = x ^ n}

/-- The free Burnside group `B(m, n)`: the free group on `m` generators modulo
the normal closure of all `n`-th powers. -/
abbrev Burnside (m n : ℕ) : Type :=
  FreeGroup (Fin m) ⧸ Subgroup.normalClosure (powers m n)

end BurnsideOdd
end

-- BurnsideOdd/Periodic
section
namespace BurnsideOdd

variable {α : Type*}

theorem periodic_add_mul {x : ℕ → α} {p : ℕ} (hx : ∀ i, x (i + p) = x i) (i n : ℕ) :
    x (i + n * p) = x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show i + (n + 1) * p = i + n * p + p by ring, hx, ih]

theorem periodic_mod {x : ℕ → α} {p : ℕ} (hx : ∀ i, x (i + p) = x i) (i : ℕ) :
    x i = x (i % p) := by
  have hi : i = i % p + (i / p) * p := by
    have := Nat.mod_add_div i p
    rw [Nat.mul_comm] at this
    omega
  conv_lhs => rw [hi]
  exact periodic_add_mul hx _ _

theorem eq_of_shift_agree {x : ℕ → α} {p d : ℕ} (hp : 0 < p) (hx : ∀ i, x (i + p) = x i)
    (h : ∀ i, i < p → x i = x (i + d)) : ∀ i, x (i + d) = x i := by
  intro i
  have h2 : x (i + d) = x (i % p + d) := by
    have e : i + d = (i % p + d) + (i / p) * p := by
      have := Nat.mod_add_div i p
      rw [Nat.mul_comm] at this
      omega
    rw [e]
    exact periodic_add_mul hx _ _
  rw [periodic_mod hx i, h2]
  exact (h (i % p) (Nat.mod_lt i hp)).symm

theorem fine_wilf_fun {f : ℕ → α} {p q N : ℕ}
    (hp : ∀ i, i + p < N → f i = f (i + p)) (hq : ∀ i, i + q < N → f i = f (i + q))
    (hN : p + q - Nat.gcd p q ≤ N) :
    ∀ i, i + Nat.gcd p q < N → f i = f (i + Nat.gcd p q) := by
  have hlen : ((List.range N).map f).length = N := by simp
  have hget : ∀ i, i < N → ((List.range N).map f)[i]? = some (f i) := by
    intro i h
    simp [List.getElem?_range h]
  have per : ∀ d, (∀ i, i + d < N → f i = f (i + d)) →
      ((List.range N).map f).HasPeriod d := by
    intro d hd
    rw [List.hasPeriod_iff_getElem?]
    intro i hi
    rw [hlen] at hi
    rw [hget i (by omega), hget (i + d) (by omega), hd i (by omega)]
  have hg := List.HasPeriod.gcd (per p hp) (per q hq) (by rw [hlen]; exact hN)
  rw [List.hasPeriod_iff_getElem?] at hg
  intro i hi
  have := hg i (by rw [hlen]; omega)
  rw [hget i (by omega), hget _ hi] at this
  exact Option.some.inj this

theorem eq_mod_of_period_on {f : ℕ → α} {g P : ℕ} (hg : 0 < g)
    (h : ∀ i, i + g < P → f i = f (i + g)) : ∀ a, a < P → f a = f (a % g) := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro ha
    by_cases hlt : a < g
    · rw [Nat.mod_eq_of_lt hlt]
    · have h1 := h (a - g) (by omega)
      rw [show a - g + g = a by omega] at h1
      rw [← h1, ih (a - g) (by omega) (by omega)]
      have e : (a - g) % g = a % g := by
        conv_rhs => rw [show a = (a - g) + g by omega]
        rw [Nat.add_mod_right]
      rw [e]

theorem period_of_dvd {f : ℕ → α} {P g N : ℕ} (hP : 0 < P) (hg : 0 < g) (hdvd : g ∣ P)
    (hf : ∀ i, f (i + P) = f i) (hPN : P ≤ N) (h : ∀ i, i + g < N → f i = f (i + g)) :
    ∀ i, f (i + g) = f i := by
  intro i
  rw [periodic_mod hf (i + g), periodic_mod hf i]
  have ha : (i + g) % P < N := Nat.lt_of_lt_of_le (Nat.mod_lt _ hP) hPN
  have hb : i % P < N := Nat.lt_of_lt_of_le (Nat.mod_lt _ hP) hPN
  rw [eq_mod_of_period_on hg h _ ha, eq_mod_of_period_on hg h _ hb,
    Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]

theorem lemma_4_9 {x y : ℕ → α} {p q N : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hx : ∀ i, x (i + p) = x i) (hy : ∀ i, y (i + q) = y i)
    (hagree : ∀ i, i < N → x i = y i) (hN : p + q - Nat.gcd p q ≤ N) :
    (∀ i, x (i + Nat.gcd p q) = x i) ∧ ∀ i, x i = y i := by
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  have hgp : Nat.gcd p q ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
  have hgq : Nat.gcd p q ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)
  have hxp : ∀ i, i + p < N → x i = x (i + p) := fun i _ => (hx i).symm
  have hxq : ∀ i, i + q < N → x i = x (i + q) := fun i hi => by
    rw [hagree i (by omega), hagree (i + q) hi, hy]
  have fw := fine_wilf_fun hxp hxq hN
  have hxg : ∀ i, x (i + Nat.gcd p q) = x i :=
    period_of_dvd hp hg (Nat.gcd_dvd_left p q) hx (by omega) fw
  have fwy : ∀ i, i + Nat.gcd p q < N → y i = y (i + Nat.gcd p q) := fun i hi => by
    rw [← hagree i (by omega), ← hagree (i + Nat.gcd p q) hi]
    exact fw i hi
  have hyg : ∀ i, y (i + Nat.gcd p q) = y i :=
    period_of_dvd hq hg (Nat.gcd_dvd_right p q) hy (by omega) fwy
  refine ⟨hxg, fun i => ?_⟩
  rw [periodic_mod hxg i, periodic_mod hyg i]
  exact hagree _ (by have := Nat.mod_lt i hg; omega)

theorem lemma_4_9_primitive {x y : ℕ → α} {p q N : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hx : ∀ i, x (i + p) = x i) (hy : ∀ i, y (i + q) = y i)
    (hminx : ∀ d, 0 < d → d < p → ¬ ∀ i, x (i + d) = x i)
    (hminy : ∀ d, 0 < d → d < q → ¬ ∀ i, y (i + d) = y i)
    (hagree : ∀ i, i < N → x i = y i) (hN : p + q - Nat.gcd p q ≤ N) :
    p = q ∧ ∀ i, x i = y i := by
  obtain ⟨hxg, hxy⟩ := lemma_4_9 hp hq hx hy hagree hN
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  have hgp : Nat.gcd p q ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
  have hgq : Nat.gcd p q ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)
  have e1 : Nat.gcd p q = p := by
    by_contra hne
    exact hminx _ hg (by omega) hxg
  have e2 : Nat.gcd p q = q := by
    by_contra hne
    refine hminy _ hg (by omega) (fun i => ?_)
    rw [← hxy, ← hxy]
    exact hxg i
  exact ⟨by omega, hxy⟩

theorem lemma_4_10 {x y : ℕ → α} {p q N v : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hx : ∀ i, x (i + p) = x i) (hy : ∀ i, y (i + q) = y i)
    (hne : ¬ ∀ i, x i = y i) (hagree : ∀ i, i < N → x i = y i) :
    N < 2 * q ∧ (v * p + p ≤ N → v * p < q) := by
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  have hlt : N < p + q - Nat.gcd p q := by
    by_contra h
    exact hne (lemma_4_9 hp (by omega) hx hy hagree (by omega)).2
  exact ⟨by omega, fun h => by omega⟩

end BurnsideOdd
end

-- BurnsideOdd/Threshold
section
namespace BurnsideOdd

def tm (n : ℕ) : Bool :=
  if h : n = 0 then false else xor (n % 2 == 1) (tm (n / 2))
decreasing_by omega

theorem tm_zero : tm 0 = false := by
  rw [tm]; simp

theorem tm_two_mul (n : ℕ) : tm (2 * n) = tm n := by
  by_cases h : n = 0
  · subst h; rfl
  · conv_lhs => rw [tm]
    have h2 : 2 * n ≠ 0 := by omega
    have h3 : 2 * n / 2 = n := by omega
    have h4 : 2 * n % 2 = 0 := by omega
    simp [h2, h3, h4]

theorem tm_two_mul_add_one (n : ℕ) : tm (2 * n + 1) = !tm n := by
  conv_lhs => rw [tm]
  have h1 : (2 * n + 1) / 2 = n := by omega
  have h2 : (2 * n + 1) % 2 = 1 := by omega
  simp [h1, h2]

theorem odd_of_tm_eq_succ {k : ℕ} (h : tm k = tm (k + 1)) : k % 2 = 1 := by
  by_contra hk
  obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
  rw [tm_two_mul, tm_two_mul_add_one] at h
  cases hn : tm n <;> simp [hn] at h

theorem tm_no_cube (k : ℕ) : ¬ (tm k = tm (k + 1) ∧ tm (k + 1) = tm (k + 2)) := by
  rintro ⟨h1, h2⟩
  have a := odd_of_tm_eq_succ h1
  have b := odd_of_tm_eq_succ h2
  omega

theorem exists_tm_eq_succ (k : ℕ) : ∃ j, k ≤ j ∧ j ≤ k + 3 ∧ tm j = tm (j + 1) := by
  by_contra hcon
  have hne : ∀ j, k ≤ j → j ≤ k + 3 → tm j ≠ tm (j + 1) := fun j h1 h2 h3 =>
    hcon ⟨j, h1, h2, h3⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 * n + 1 = k ∨ 2 * n + 1 = k + 1 := ⟨k / 2, by omega⟩
  have h1 : tm (2 * n + 1) ≠ tm (2 * n + 1 + 1) := hne _ (by omega) (by omega)
  have h2 : tm (2 * n + 3) ≠ tm (2 * n + 3 + 1) := hne _ (by omega) (by omega)
  have e1 : tm (2 * n + 1 + 1) = tm (n + 1) := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]; exact tm_two_mul _
  have e2 : tm (2 * n + 3) = !tm (n + 1) := by
    rw [show 2 * n + 3 = 2 * (n + 1) + 1 by omega]; exact tm_two_mul_add_one _
  have e3 : tm (2 * n + 3 + 1) = tm (n + 2) := by
    rw [show 2 * n + 3 + 1 = 2 * (n + 2) by omega]; exact tm_two_mul _
  rw [tm_two_mul_add_one, e1] at h1
  rw [e2, e3] at h2
  have a : tm n = tm (n + 1) := by
    cases h : tm n <;> cases h' : tm (n + 1) <;> simp_all
  have b : tm (n + 1) = tm (n + 1 + 1) := by
    show tm (n + 1) = tm (n + 2)
    cases h : tm (n + 1) <;> cases h' : tm (n + 2) <;> simp_all
  exact tm_no_cube n ⟨a, b⟩

def Overlap (f : ℕ → Bool) (i p : ℕ) : Prop :=
  0 < p ∧ ∀ j, j ≤ p → f (i + j) = f (i + j + p)

theorem tm_overlapFree : ∀ p i, ¬ Overlap tm i p := by
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
    rintro i ⟨hp, h⟩
    obtain ⟨r, rfl | rfl⟩ : ∃ r, p = 2 * r ∨ p = 2 * r + 1 := ⟨p / 2, by omega⟩
    ·
      have hr : 0 < r := by omega
      obtain ⟨s, rfl | rfl⟩ : ∃ s, i = 2 * s ∨ i = 2 * s + 1 := ⟨i / 2, by omega⟩
      · apply ih r (by omega) s
        refine ⟨hr, fun j hj => ?_⟩
        have := h (2 * j) (by omega)
        rw [show 2 * s + 2 * j = 2 * (s + j) by omega,
          show 2 * (s + j) + 2 * r = 2 * (s + j + r) by omega, tm_two_mul, tm_two_mul] at this
        exact this
      · apply ih r (by omega) s
        refine ⟨hr, fun j hj => ?_⟩
        have := h (2 * j) (by omega)
        rw [show 2 * s + 1 + 2 * j = 2 * (s + j) + 1 by omega,
          show 2 * (s + j) + 1 + 2 * r = 2 * (s + j + r) + 1 by omega,
          tm_two_mul_add_one, tm_two_mul_add_one] at this
        simpa using this
    ·
      by_cases hr0 : r = 0
      ·
        subst hr0
        have a0 := h 0 (by omega)
        have a1 := h 1 (by omega)
        have a0' : tm i = tm (i + 1) := by simpa using a0
        have a1' : tm (i + 1) = tm (i + 2) := by simpa using a1
        exact tm_no_cube i ⟨a0', a1'⟩
      obtain ⟨j, hj1, hj2, hj⟩ := exists_tm_eq_succ i
      obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
      have hjodd := odd_of_tm_eq_succ hj
      by_cases hd : d + 1 ≤ 2 * r + 1
      ·
        have a := h d (by omega)
        have b := h (d + 1) hd
        have c : tm (i + d + (2 * r + 1)) = tm (i + d + (2 * r + 1) + 1) := by
          rw [← a, hj]
          rw [show i + d + (2 * r + 1) + 1 = i + (d + 1) + (2 * r + 1) by omega]
          exact b
        have := odd_of_tm_eq_succ c
        omega
      ·
        have hd3 : d = 3 := by omega
        have hr1 : r = 1 := by omega
        subst hd3
        subst hr1
        have a0 := h 0 (by omega)
        have a1 := h 1 (by omega)
        have a0' : tm i = tm (i + 3) := by simpa using a0
        have a1' : tm (i + 1) = tm (i + 3 + 1) := by simpa using a1
        have c : tm i = tm (i + 1) := by rw [a0', hj, ← a1']
        have := odd_of_tm_eq_succ c
        omega

def m (i : ℕ) : ℕ := if tm (i + 2) then 2 else 1

theorem m_mem (i : ℕ) : m i = 1 ∨ m i = 2 := by
  unfold m; split <;> simp

theorem m_eq_iff (i j : ℕ) : m i = m j ↔ tm (i + 2) = tm (j + 2) := by
  unfold m
  cases tm (i + 2) <;> cases tm (j + 2) <;> simp

theorem m_BBb_free (i p : ℕ) (hp : 0 < p) : ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p) := by
  intro h
  apply tm_overlapFree p (i + 2)
  refine ⟨hp, fun j hj => ?_⟩
  have := (m_eq_iff _ _).1 (h j hj)
  rw [show i + 2 + j = i + j + 2 by omega, show i + j + 2 + p = i + j + p + 2 by omega]
  exact this

theorem tm_values :
    tm 3 = false ∧ tm 4 = true ∧ tm 5 = false ∧ tm 6 = false ∧ tm 7 = true ∧ tm 8 = true ∧
    tm 9 = false ∧ tm 10 = false ∧ tm 11 = true ∧ tm 12 = false ∧ tm 13 = true ∧
    tm 14 = true ∧ tm 15 = false ∧ tm 16 = true := by
  have t1 : tm 1 = true := by simpa [tm_zero] using tm_two_mul_add_one 0
  have t2 : tm 2 = true := by simpa [t1] using tm_two_mul 1
  have t3 : tm 3 = false := by simpa [t1] using tm_two_mul_add_one 1
  have t4 : tm 4 = true := by simpa [t2] using tm_two_mul 2
  have t5 : tm 5 = false := by simpa [t2] using tm_two_mul_add_one 2
  have t6 : tm 6 = false := by simpa [t3] using tm_two_mul 3
  have t7 : tm 7 = true := by simpa [t3] using tm_two_mul_add_one 3
  have t8 : tm 8 = true := by simpa [t4] using tm_two_mul 4
  refine ⟨t3, t4, t5, t6, t7, t8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [t4] using tm_two_mul_add_one 4
  · simpa [t5] using tm_two_mul 5
  · simpa [t5] using tm_two_mul_add_one 5
  · simpa [t6] using tm_two_mul 6
  · simpa [t6] using tm_two_mul_add_one 6
  · simpa [t7] using tm_two_mul 7
  · simpa [t7] using tm_two_mul_add_one 7
  · simpa [t8] using tm_two_mul 8

theorem m_values :
    m 1 = 1 ∧ m 2 = 2 ∧ m 3 = 1 ∧ m 4 = 1 ∧ m 5 = 2 ∧ m 6 = 2 ∧ m 7 = 1 ∧ m 8 = 1 ∧
    m 9 = 2 ∧ m 10 = 1 ∧ m 11 = 2 ∧ m 12 = 2 ∧ m 13 = 1 ∧ m 14 = 2 := by
  obtain ⟨h3, h4, h5, h6, h7, h8, hBase, hMid, h11, h12, hUpper, hTop, h15, hLarge⟩ := tm_values
  unfold m
  simp [h3, h4, h5, h6, h7, h8, hBase, hMid, h11, h12, hUpper, hTop, h15, hLarge]

end BurnsideOdd
end

-- BurnsideOdd/CubeFree
section
namespace BurnsideOdd

def CubeFree {α : Type*} (w : List α) : Prop :=
  ∀ u : List α, u ≠ [] → ¬ (u ++ u ++ u) <:+: w

def tmWord (n : ℕ) : List Bool := (List.range n).map tm

theorem tmWord_length (n : ℕ) : (tmWord n).length = n := by
  simp [tmWord]

theorem tmWord_getElem? {n k : ℕ} (hk : k < n) : (tmWord n)[k]? = some (tm k) := by
  simp [tmWord, List.getElem?_range hk]

theorem getElem?_cube {α : Type*} (u : List α) (j : ℕ) (hj : j < 2 * u.length) :
    (u ++ u ++ u)[j]? = (u ++ u ++ u)[j + u.length]? := by
  have h1 : (u ++ u ++ u)[j]? = (u ++ u)[j]? := by
    rw [List.getElem?_append_left (by simp; omega)]
  have h2 : (u ++ u ++ u)[j + u.length]? = (u ++ u)[j]? := by
    rw [List.append_assoc, List.getElem?_append_right (by omega)]
    simp
  rw [h1, h2]

theorem tmWord_cubeFree (n : ℕ) : CubeFree (tmWord n) := by
  rintro u hu ⟨s, t, hst⟩
  have hp : 0 < u.length := List.length_pos_iff.mpr hu
  apply tm_overlapFree u.length s.length
  refine ⟨hp, fun j hj => ?_⟩
  have hn : s.length + 3 * u.length + t.length = n := by
    have := congrArg List.length hst
    simp [tmWord_length] at this
    omega
  have key : ∀ k, k < 3 * u.length →
      (tmWord n)[s.length + k]? = (u ++ u ++ u)[k]? := by
    intro k hk
    rw [← hst, List.append_assoc, List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simp; omega)]
  have a := key j (by omega)
  have b := key (j + u.length) (by omega)
  rw [tmWord_getElem? (by omega)] at a
  rw [show s.length + (j + u.length) = s.length + j + u.length by omega,
    tmWord_getElem? (by omega)] at b
  rw [getElem?_cube u j (by omega), ← b] at a
  exact Option.some.inj a

end BurnsideOdd
end

-- BurnsideOdd/Intrusion
section
namespace BurnsideOdd

variable {α : Type*}

theorem intrusion_le {x T : ℕ → α} {p c s₂ u V ι : ℕ}
    (hp : 0 < p) (hx : ∀ i, x (i + p) = x i)
    (hmin : ∀ d, 0 < d → d < p → ¬ ∀ i, x (i + d) = x i)
    (hu : 1 ≤ u) (hs₂ : s₂ < p)
    (hw : ∀ i, i < (u + 1) * p + c → T i = x i)
    (hmax : T ((u + 1) * p + c) ≠ x ((u + 1) * p + c))
    (hV : (u + 1) * p + c < V)
    (hlast : T (V - 1) ≠ x (p - 1))
    (hnext : ∀ i, i < (u + 1) * p + c → T (V + i) = x i)
    (hper : ∀ i, i + (u * p + s₂) < V + ι → T i = T (i + (u * p + s₂)))
    (hndvd : V % (u * p + s₂) ≠ 0) :
    ι ≤ p + c := by
  by_contra hcon
  have hι : p + c < ι := by omega
  have hw_len : (u + 1) * p + c = u * p + p + c := by ring
  simp only [hw_len] at hw hmax hV hnext
  have hup : p ≤ u * p := Nat.le_mul_of_pos_left p (by omega)
  obtain ⟨q, hq⟩ : ∃ q, q = u * p + s₂ := ⟨_, rfl⟩
  rw [← hq] at hper hndvd
  have hqpos : 0 < q := by omega
  have hperN : ∀ n i, i + n * q < V + ι → T i = T (i + n * q) := by
    intro n
    induction n with
    | zero => intro i _; simp
    | succ n ih =>
      intro i hi
      have e : i + (n + 1) * q = i + n * q + q := by ring
      rw [e] at hi ⊢
      rw [ih i (by omega)]
      exact hper _ hi
  obtain ⟨k, hk⟩ : ∃ k, k = V / q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = V % q := ⟨_, rfl⟩
  have hVkr : V = r + k * q := by
    have := Nat.mod_add_div V q
    rw [← hr, ← hk, Nat.mul_comm] at this
    omega
  have hrq : r < q := by rw [hr]; exact Nat.mod_lt V hqpos
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by rw [hr]; exact hndvd)
  have h1 : ∀ j, j < r → T (j + k * q) = x j := by
    intro j hj
    rw [← hperN k j (by omega)]
    exact hw j (by omega)
  have h2 : r % p ≠ 0 := by
    intro h0
    apply hlast
    have hV1 : V - 1 = (r - 1) + k * q := by omega
    rw [hV1, h1 (r - 1) (by omega)]
    obtain ⟨e', he'⟩ : ∃ e', r = e' * p := by
      refine ⟨r / p, ?_⟩
      have := Nat.mod_add_div r p
      rw [h0, Nat.mul_comm] at this
      omega
    obtain ⟨e'', rfl⟩ : ∃ e'', e' = e'' + 1 := by
      refine ⟨e' - 1, ?_⟩
      rcases Nat.eq_zero_or_pos e' with h | h
      · subst h; simp at he'; omega
      · omega
    have hr1 : r - 1 = (p - 1) + e'' * p := by
      have : (e'' + 1) * p = e'' * p + p := by ring
      omega
    rw [hr1]
    exact periodic_add_mul hx _ _
  have h3 : ∀ i, i < ι → r + i < u * p + p + c → x i = x (r + i) := by
    intro i hi hri
    have a := hnext i (by omega)
    have b := hperN k (r + i) (by omega)
    have e : r + i + k * q = V + i := by omega
    rw [e] at b
    rw [← a, ← b]
    exact hw (r + i) hri
  have h4 : u * p + c < r := by
    by_contra hlt
    have hall : ∀ i, i < p → x i = x (i + r % p) := by
      intro i hi
      rw [h3 i (by omega) (by omega)]
      have hr' : r + i = (i + r % p) + (r / p) * p := by
        have := Nat.mod_add_div r p
        rw [Nat.mul_comm] at this
        omega
      rw [hr']
      exact periodic_add_mul hx _ _
    exact hmin (r % p) (Nat.pos_of_ne_zero h2) (Nat.mod_lt r hp) (eq_of_shift_agree hp hx hall)
  obtain ⟨s', hs'⟩ : ∃ s', r = u * p + s' := ⟨r - u * p, by omega⟩
  have hs'1 : c + 1 ≤ s' := by omega
  have hs'2 : s' < s₂ := by omega
  have h5 : ∀ i, i + s' < p + c → x i = x (i + s') := by
    intro i hi
    rw [h3 i (by omega) (by omega)]
    have : r + i = (i + s') + u * p := by omega
    rw [this]
    exact periodic_add_mul hx _ _
  have h6 : T (u * p + p + c) = x (p + c - s₂ + s') := by
    have a := hper (p + c - s₂) (by omega)
    have e : p + c - s₂ + q = u * p + p + c := by omega
    rw [e] at a
    rw [← a, hw _ (by omega)]
    exact h5 _ (by omega)
  have h7 : x (p + c) = x (p + c - s₂ + s') := by
    have a := hnext (p + c) (by omega)
    have b := hperN k (r + (p + c)) (by omega)
    have e : r + (p + c) + k * q = V + (p + c) := by omega
    rw [e, a] at b
    have d := hper (p + c - s₂ + s') (by omega)
    have e2 : p + c - s₂ + s' + q = r + (p + c) := by omega
    rw [e2, b, hw _ (by omega)] at d
    exact d.symm
  apply hmax
  rw [h6, ← h7]
  have : u * p + p + c = (p + c) + u * p := by omega
  rw [this]
  exact (periodic_add_mul hx _ _).symm

end BurnsideOdd
end

-- BurnsideOdd/WordLemmas
section
namespace BurnsideOdd

variable {α : Type*}

theorem lemma_5_14 (inv : α → α) (W : ℕ → α) (L m s : ℕ)
    (hinv : ∀ i, i < 2 * L → inv (W i) ≠ W i)
    (hLm : L ≤ 2 * m) (hmL : m ≤ L) (hm : 0 < m)
    (hper : ∀ i, i < L → W (i + L) = W i)
    (hred : ∀ i, i + 1 < 2 * L → W (i + 1) ≠ inv (W i))
    (hs : s + m ≤ 2 * L)
    (hocc : ∀ i, i < m → W (s + i) = inv (W (m - 1 - i))) : False := by
  rcases Nat.lt_or_ge s m with hsm | hsm
  ·
    obtain ⟨j, hj | hj⟩ : ∃ j, s + m - 1 = 2 * j ∨ s + m - 1 = 2 * j + 1 :=
      ⟨(s + m - 1) / 2, by omega⟩
    · have h := hocc (j - s) (by omega)
      rw [show s + (j - s) = j by omega, show m - 1 - (j - s) = j by omega] at h
      exact hinv j (by omega) h.symm
    · have h := hocc (j + 1 - s) (by omega)
      rw [show s + (j + 1 - s) = j + 1 by omega, show m - 1 - (j + 1 - s) = j by omega] at h
      exact hred j (by omega) h
  · rcases Nat.eq_or_lt_of_le hsm with hseq | hslt
    ·
      have h := hocc 0 hm
      rw [show s + 0 = m - 1 + 1 by omega, show m - 1 - 0 = m - 1 by omega] at h
      exact hred (m - 1) (by omega) h
    ·
      have hocc' : ∀ i, i < m → W (s + i) = inv (W (L + m - 1 - i)) := by
        intro i hi
        rw [hocc i hi, ← hper (m - 1 - i) (by omega)]
        rw [show m - 1 - i + L = L + m - 1 - i by omega]
      obtain ⟨j, hj | hj⟩ : ∃ j, s + m - 1 + L = 2 * j ∨ s + m - 1 + L + 1 = 2 * j :=
        ⟨(s + m - 1 + L + 1) / 2, by omega⟩
      · have h := hocc' (j - s) (by omega)
        rw [show s + (j - s) = j by omega, show L + m - 1 - (j - s) = j by omega] at h
        exact hinv j (by omega) h.symm
      · have h := hocc' (j - s) (by omega)
        rw [show s + (j - s) = j - 1 + 1 by omega,
          show L + m - 1 - (j - s) = j - 1 by omega] at h
        exact hred (j - 1) (by omega) h

theorem lemma_7_7 {x β γ : ℕ → α} {p s t s₁ s₂ d : ℕ}
    (hp : 0 < p) (hx : ∀ i, x (i + p) = x i)
    (hmin : ∀ e, 0 < e → e < p → ¬ ∀ i, x (i + e) = x i)
    (hs : 3 ≤ s) (hts : t ≤ s + 1)
    (hs₁0 : 0 < s₁) (hs₁ : s₁ < p) (hs₂ : s₂ < p)
    (hβ : ∀ i, β (i + (s * p + s₁)) = β i) (hβ0 : ∀ i, i < s * p + s₁ → β i = x i)
    (hγ : ∀ i, γ (i + (t * p + s₂)) = γ i) (hγ0 : ∀ i, i < t * p + s₂ → γ i = x i)
    (hBC : s * p + s₁ < t * p + s₂)
    (hD : ∀ i, i < d → β i = γ i) : d < t * p + s₂ + p := by
  by_contra hcon
  have hd : t * p + s₂ + p ≤ d := by omega
  have hsp : 3 * p ≤ s * p := Nat.mul_le_mul_right p hs
  have htp : t * p ≤ s * p + p := by
    have := Nat.mul_le_mul_right p hts
    rw [show (s + 1) * p = s * p + p by ring] at this
    exact this
  obtain ⟨δ, hδ⟩ : ∃ δ, t * p + s₂ = s * p + s₁ + δ := ⟨t * p + s₂ - (s * p + s₁), by omega⟩
  have hδ0 : 0 < δ := by omega
  have hδ2 : δ < 2 * p := by omega
  have R2 : ∀ i, i < p → x i = x (i + δ) := by
    intro i hi
    have a := hD (t * p + s₂ + i) (by omega)
    have b : γ (t * p + s₂ + i) = x i := by
      rw [show t * p + s₂ + i = i + (t * p + s₂) by omega, hγ]
      exact hγ0 i (by omega)
    have c : β (t * p + s₂ + i) = x (i + δ) := by
      rw [show t * p + s₂ + i = (i + δ) + (s * p + s₁) by omega, hβ]
      exact hβ0 _ (by omega)
    rw [← b, ← c, a]
  by_cases hmod : δ % p = 0
  ·
    have hδp : δ = p := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
      rcases Nat.lt_or_ge k 1 with h | h
      · have hk0 : k = 0 := by omega
        subst hk0
        omega
      · rcases Nat.lt_or_ge k 2 with h' | h'
        · have hk1 : k = 1 := by omega
          subst hk1
          omega
        · have : p * 2 ≤ p * k := Nat.mul_le_mul_left p h'
          omega
    have R1 : ∀ i, i < p → x i = x (i + s₁) := by
      intro i hi
      have a := hD (s * p + s₁ + i) (by omega)
      have b : β (s * p + s₁ + i) = x i := by
        rw [show s * p + s₁ + i = i + (s * p + s₁) by omega, hβ]
        exact hβ0 i (by omega)
      have c : γ (s * p + s₁ + i) = x (i + s₁) := by
        rw [hγ0 _ (by omega), show s * p + s₁ + i = (i + s₁) + s * p by omega]
        exact periodic_add_mul hx _ _
      rw [← b, ← c, a]
    exact hmin s₁ hs₁0 hs₁ (eq_of_shift_agree hp hx R1)
  · have R3 : ∀ i, i < p → x i = x (i + δ % p) := by
      intro i hi
      rw [R2 i hi]
      have e : i + δ = (i + δ % p) + (δ / p) * p := by
        have := Nat.mod_add_div δ p
        rw [Nat.mul_comm] at this
        omega
      rw [e]
      exact periodic_add_mul hx _ _
    exact hmin (δ % p) (Nat.pos_of_ne_zero hmod) (Nat.mod_lt δ hp) (eq_of_shift_agree hp hx R3)

theorem lemma_7_6_1 {p c q m v : ℕ} (hm : v + 1 ≤ m)
    (h49 : m * p + c < q + p) (h46 : q < (v + 1) * p) :
    m = v + 1 ∧ ∃ s₂, q = v * p + s₂ ∧ c < s₂ ∧ s₂ < p := by
  have e1 : (v + 1) * p = v * p + p := by ring
  have e2 : (v + 1 + 1) * p = v * p + p + p := by ring
  have hlt : m * p < (v + 1 + 1) * p := by omega
  have hm' : m < v + 1 + 1 := Nat.lt_of_mul_lt_mul_right hlt
  have hmv : m = v + 1 := by omega
  subst hmv
  exact ⟨rfl, q - v * p, by omega, by omega, by omega⟩

end BurnsideOdd
end

-- BurnsideOdd/ListForms
section
namespace BurnsideOdd

variable {α : Type*}

def pw (w : List α) (i : ℕ) : Option α := w[i % w.length]?

theorem pw_add_length (w : List α) (i : ℕ) : pw w (i + w.length) = pw w i := by
  unfold pw
  rw [Nat.add_mod_right]

theorem pw_of_lt {w : List α} {i : ℕ} (h : i < w.length) : pw w i = w[i]? := by
  unfold pw
  rw [Nat.mod_eq_of_lt h]

theorem length_flatten_replicate (n : ℕ) (x : List α) :
    (List.replicate n x).flatten.length = n * x.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    ring

theorem getElem?_flatten_replicate {x : List α} {a : α} :
    ∀ (n i : ℕ), (List.replicate n x).flatten[i]? = some a → pw x i = some a := by
  intro n
  induction n with
  | zero =>
    intro i h
    simp at h
  | succ n ih =>
    intro i h
    rw [List.replicate_succ, List.flatten_cons] at h
    rcases Nat.lt_or_ge i x.length with hi | hi
    · rw [List.getElem?_append_left hi] at h
      rw [pw_of_lt hi]
      exact h
    · rw [List.getElem?_append_right hi] at h
      have e := pw_add_length x (i - x.length)
      rw [show i - x.length + x.length = i by omega] at e
      rw [e]
      exact ih _ h

theorem pw_eq_of_prefix {x c : List α} {n i : ℕ} (hc : c <+: (List.replicate n x).flatten)
    (hi : i < c.length) : pw x i = some c[i] := by
  obtain ⟨t, ht⟩ := hc
  apply getElem?_flatten_replicate n i
  rw [← ht, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem getElem?_append_pw {x y : List α} (hxy : ∀ i, pw x i = pw y i) (i : ℕ)
    (hi : i < x.length + y.length) : (x ++ y)[i]? = pw x i := by
  rcases Nat.lt_or_ge i x.length with h | h
  · rw [List.getElem?_append_left h, pw_of_lt h]
  · have h2 : i - x.length < y.length := by omega
    have e := pw_add_length x (i - x.length)
    rw [show i - x.length + x.length = i by omega] at e
    rw [List.getElem?_append_right h, ← pw_of_lt h2, ← hxy, e]

theorem lemma_4_9_list {x y c : List α} {n k : ℕ}
    (hcx : c <+: (List.replicate n x).flatten) (hcy : c <+: (List.replicate k y).flatten)
    (hlen : x.length + y.length - Nat.gcd x.length y.length ≤ c.length) :
    x ++ y = y ++ x := by
  by_cases hx : x = []
  · subst hx
    simp
  by_cases hy : y = []
  · subst hy
    simp
  have hxl : 0 < x.length := List.length_pos_iff.mpr hx
  have hyl : 0 < y.length := List.length_pos_iff.mpr hy
  have agree : ∀ i, i < c.length → pw x i = pw y i := by
    intro i hi
    rw [pw_eq_of_prefix hcx hi, pw_eq_of_prefix hcy hi]
  obtain ⟨-, hxy⟩ := lemma_4_9 (x := pw x) (y := pw y) (p := x.length) (q := y.length)
    (N := c.length) hxl hyl (pw_add_length x) (pw_add_length y) agree hlen
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i (x.length + y.length) with hi | hi
  · have hi' : i < y.length + x.length := by omega
    rw [getElem?_append_pw hxy i hi, getElem?_append_pw (fun j => (hxy j).symm) i hi']
    exact hxy i
  · have h1 : (x ++ y).length ≤ i := by rw [List.length_append]; omega
    have h2 : (y ++ x).length ≤ i := by rw [List.length_append]; omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem lemma_4_9_list' {x y c : List α} {n k : ℕ} (hne : x ++ y ≠ y ++ x)
    (hcx : c <+: (List.replicate n x).flatten) (hcy : c <+: (List.replicate k y).flatten) :
    c.length < x.length + y.length - Nat.gcd x.length y.length := by
  by_contra h
  exact hne (lemma_4_9_list hcx hcy (by omega))

def Primitive (a : List α) : Prop :=
  ∀ (u : List α) (k : ℕ), a = (List.replicate k u).flatten → k = 1

theorem getElem?_take_lt (a : List α) {g j : ℕ} (hj : j < g) (hg : g ≤ a.length) :
    (a.take g)[j]? = a[j]? := by
  have h : j < (a.take g).length := by rw [List.length_take]; omega
  have e : (a.take g ++ a.drop g)[j]? = (a.take g)[j]? := List.getElem?_append_left h
  rw [List.take_append_drop] at e
  exact e.symm

theorem Primitive.minimal_period {a : List α} (ha : Primitive a) :
    ∀ d, 0 < d → d < a.length → ¬ ∀ i, pw a (i + d) = pw a i := by
  intro d hd hda hper
  have hal : 0 < a.length := by omega
  obtain ⟨hg, -⟩ := lemma_4_9 (x := pw a) (y := pw a) (p := d) (q := a.length)
    (N := d + a.length) hd hal hper (pw_add_length a) (fun _ _ => rfl) (Nat.sub_le _ _)
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd d a.length := ⟨_, rfl⟩
  rw [← hgdef] at hg
  have hgpos : 0 < g := by rw [hgdef]; exact Nat.gcd_pos_of_pos_left _ hd
  have hgd : g ≤ d := by rw [hgdef]; exact Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)
  obtain ⟨k, hk⟩ : g ∣ a.length := by rw [hgdef]; exact Nat.gcd_dvd_right _ _
  have hu : (a.take g).length = g := by rw [List.length_take]; omega
  have hlenF : (List.replicate k (a.take g)).flatten.length = a.length := by
    rw [length_flatten_replicate, hu, hk, Nat.mul_comm]
  have key : a = (List.replicate k (a.take g)).flatten := by
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i a.length with hi | hi
    · have hlt : i < (List.replicate k (a.take g)).flatten.length := by rw [hlenF]; exact hi
      have h1 := getElem?_flatten_replicate k i (List.getElem?_eq_getElem hlt)
      have e1 : pw (a.take g) i = a[i % g]? := by
        unfold pw
        rw [hu]
        exact getElem?_take_lt a (Nat.mod_lt i hgpos) (by omega)
      have e2 : pw a i = a[i % g]? := by
        rw [periodic_mod (x := pw a) hg i]
        exact pw_of_lt (by have := Nat.mod_lt i hgpos; omega)
      rw [List.getElem?_eq_getElem hlt, ← h1, e1, ← e2, pw_of_lt hi]
    · have h2 : (List.replicate k (a.take g)).flatten.length ≤ i := by rw [hlenF]; exact hi
      rw [List.getElem?_eq_none hi, List.getElem?_eq_none h2]
  have hk1 := ha _ _ key
  rw [hk1] at hk
  omega

theorem getElem?_power_prefix {a a₁ : List α} (s : ℕ) (h₁ : a₁ <+: a) {i : ℕ}
    (hi : i < s * a.length + a₁.length) :
    ((List.replicate s a).flatten ++ a₁)[i]? = pw a i := by
  rcases Nat.lt_or_ge i (s * a.length) with h | h
  · have hlt : i < (List.replicate s a).flatten.length := by
      rw [length_flatten_replicate]; exact h
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    exact (getElem?_flatten_replicate s i (List.getElem?_eq_getElem hlt)).symm
  · have hge : (List.replicate s a).flatten.length ≤ i := by
      rw [length_flatten_replicate]; exact h
    have h2 : i - s * a.length < a₁.length := by omega
    obtain ⟨r, hr⟩ := h₁
    have h3 : ∀ j, j < a₁.length → a[j]? = a₁[j]? := by
      intro j hj
      rw [← hr, List.getElem?_append_left hj]
    have h4 : i - s * a.length < a.length := by
      have := congrArg List.length hr
      rw [List.length_append] at this
      omega
    have e := periodic_add_mul (x := pw a) (pw_add_length a) (i - s * a.length) s
    rw [show i - s * a.length + s * a.length = i by omega] at e
    rw [List.getElem?_append_right hge, length_flatten_replicate, ← h3 _ h2, ← pw_of_lt h4, e]

theorem lemma_7_7_list {a a₁ a₂ B C D : List α} {s t n k : ℕ}
    (ha : Primitive a)
    (hB : B = (List.replicate s a).flatten ++ a₁) (hC : C = (List.replicate t a).flatten ++ a₂)
    (h₁ : a₁ <+: a) (h₁ne : a₁ ≠ []) (h₁lt : a₁.length < a.length)
    (h₂ : a₂ <+: a) (h₂lt : a₂.length < a.length)
    (hs : 3 ≤ s) (hts : t ≤ s + 1) (hBC : B ≠ C) (hlen : B.length ≤ C.length)
    (hDB : D <+: (List.replicate n B).flatten) (hDC : D <+: (List.replicate k C).flatten) :
    D.length < C.length + a.length := by
  have hBl : B.length = s * a.length + a₁.length := by
    rw [hB, List.length_append, length_flatten_replicate]
  have hCl : C.length = t * a.length + a₂.length := by
    rw [hC, List.length_append, length_flatten_replicate]
  have hB0 : ∀ i, i < s * a.length + a₁.length → pw B i = pw a i := by
    intro i hi
    have hi' : i < B.length := by rw [hBl]; exact hi
    rw [pw_of_lt hi', hB]
    exact getElem?_power_prefix s h₁ hi
  have hC0 : ∀ i, i < t * a.length + a₂.length → pw C i = pw a i := by
    intro i hi
    have hi' : i < C.length := by rw [hCl]; exact hi
    rw [pw_of_lt hi', hC]
    exact getElem?_power_prefix t h₂ hi
  have hlt : B.length < C.length := by
    rcases Nat.lt_or_ge B.length C.length with h | h
    · exact h
    · exfalso
      apply hBC
      apply List.ext_getElem?
      intro i
      rcases Nat.lt_or_ge i B.length with hi | hi
      · have hiC : i < C.length := by omega
        rw [← pw_of_lt hi, ← pw_of_lt hiC, hB0 i (by omega), hC0 i (by omega)]
      · have hiC : C.length ≤ i := by omega
        rw [List.getElem?_eq_none hi, List.getElem?_eq_none hiC]
  have hagree : ∀ i, i < D.length → pw B i = pw C i := by
    intro i hi
    rw [pw_eq_of_prefix hDB hi, pw_eq_of_prefix hDC hi]
  have hpB : ∀ i, pw B (i + (s * a.length + a₁.length)) = pw B i := by
    intro i
    rw [← hBl]
    exact pw_add_length B i
  have hpC : ∀ i, pw C (i + (t * a.length + a₂.length)) = pw C i := by
    intro i
    rw [← hCl]
    exact pw_add_length C i
  have hal : 0 < a.length := by omega
  have key := lemma_7_7 (x := pw a) (β := pw B) (γ := pw C) (p := a.length) (s := s) (t := t)
    (s₁ := a₁.length) (s₂ := a₂.length) (d := D.length) hal (pw_add_length a)
    ha.minimal_period hs hts (List.length_pos_iff.mpr h₁ne) h₁lt h₂lt hpB hB0 hpC hC0
    (by omega) hagree
  omega

theorem Primitive.length_pos {a : List α} (ha : Primitive a) : 0 < a.length := by
  by_cases h0 : a = []
  · have := ha [] 0 (by simp [h0])
    omega
  · exact List.length_pos_iff.mpr h0

theorem Primitive.minimal_period_shift {a : List α} (ha : Primitive a) (r : ℕ) :
    ∀ d, 0 < d → d < a.length → ¬ ∀ i, pw a (r + (i + d)) = pw a (r + i) := by
  intro d hd hda hper
  apply ha.minimal_period d hd hda
  intro j
  have hra : r ≤ r * a.length := Nat.le_mul_of_pos_right r ha.length_pos
  have e1 := periodic_add_mul (x := pw a) (pw_add_length a) (j + d) r
  have e2 := periodic_add_mul (x := pw a) (pw_add_length a) j r
  have e3 := hper (j + r * a.length - r)
  rw [show r + (j + r * a.length - r + d) = j + r * a.length + d by omega,
    show r + (j + r * a.length - r) = j + r * a.length by omega] at e3
  rw [show j + d + r * a.length = j + r * a.length + d by omega] at e1
  rw [← e1, e3, e2]

theorem remark_5_13 {a Z : List α} {n : ℕ} (ha : Primitive a) (hn : n % 2 = 1) :
    (List.replicate n a).flatten ≠ Z ++ Z := by
  intro h
  have hal := ha.length_pos
  have hlen : n * a.length = Z.length + Z.length := by
    have := congrArg List.length h
    rw [length_flatten_replicate, List.length_append] at this
    exact this
  have hval : ∀ i, i < Z.length + Z.length → pw a i = (Z ++ Z)[i]? := by
    intro i hi
    have hlt : i < (Z ++ Z).length := by rw [List.length_append]; exact hi
    have h1 : (List.replicate n a).flatten[i]? = some (Z ++ Z)[i] := by
      rw [h, List.getElem?_eq_getElem hlt]
    rw [getElem?_flatten_replicate n i h1, List.getElem?_eq_getElem hlt]
  have hq : ∀ i, i + Z.length < Z.length + Z.length → pw a i = pw a (i + Z.length) := by
    intro i hi
    have hi0 : i < Z.length + Z.length := by omega
    have hi1 : i < Z.length := by omega
    have hi2 : Z.length ≤ i + Z.length := by omega
    rw [hval i hi0, hval (i + Z.length) hi, List.getElem?_append_left hi1,
      List.getElem?_append_right hi2, Nat.add_sub_cancel]
  have hp : ∀ i, i + a.length < Z.length + Z.length → pw a i = pw a (i + a.length) :=
    fun i _ => (pw_add_length a i).symm
  have hn1 : a.length ≤ n * a.length := Nat.le_mul_of_pos_left _ (by omega)
  have hg : 0 < Nat.gcd a.length Z.length := Nat.gcd_pos_of_pos_left _ hal
  have hN : a.length + Z.length - Nat.gcd a.length Z.length ≤ Z.length + Z.length := by
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have hn1' : n = 1 := by omega
      subst hn1'
      have hd : Z.length ∣ a.length := ⟨2, by omega⟩
      have := Nat.le_of_dvd hg (Nat.dvd_gcd hd (Nat.dvd_refl _))
      omega
    · have := Nat.mul_le_mul_right a.length h2
      omega
  have fw := fine_wilf_fun (f := pw a) hp hq hN
  have hgper : ∀ i, pw a (i + Nat.gcd a.length Z.length) = pw a i :=
    period_of_dvd (f := pw a) hal hg (Nat.gcd_dvd_left _ _) (pw_add_length a) (by omega) fw
  have hga : Nat.gcd a.length Z.length = a.length := by
    by_contra hne
    have hle := Nat.le_of_dvd hal (Nat.gcd_dvd_left a.length Z.length)
    exact ha.minimal_period _ hg (by omega) hgper
  obtain ⟨k, hk⟩ : a.length ∣ Z.length := by
    have := Nat.gcd_dvd_right a.length Z.length
    rw [hga] at this
    exact this
  have e : n * a.length = (2 * k) * a.length := by
    rw [hlen, hk]
    ring
  have := Nat.eq_of_mul_eq_mul_right hal e
  omega

def FracPower (a u : List α) : Prop := ∃ n, u <:+: (List.replicate n a).flatten

theorem FracPower.letters {a u : List α} (h : FracPower a u) :
    ∃ r, ∀ i, i < u.length → u[i]? = pw a (r + i) := by
  obtain ⟨n, s, t, hst⟩ := h
  refine ⟨s.length, fun i hi => ?_⟩
  have h1 : s.length + i < (s ++ u).length := by rw [List.length_append]; omega
  have h2 : s.length ≤ s.length + i := by omega
  have e : (List.replicate n a).flatten[s.length + i]? = some u[i] := by
    rw [← hst, List.getElem?_append_left h1, List.getElem?_append_right h2,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]
  rw [getElem?_flatten_replicate n _ e, List.getElem?_eq_getElem hi]

theorem FracPower.period {a u : List α} (h : FracPower a u) (i : ℕ)
    (hi : i + a.length < u.length) : u[i]? = u[i + a.length]? := by
  obtain ⟨r, hr⟩ := h.letters
  have hi0 : i < u.length := by omega
  rw [hr i hi0, hr _ hi, ← Nat.add_assoc, pw_add_length]

theorem common_frac_power {a b u : List α} (ha : Primitive a) (hb : Primitive b)
    (hua : FracPower a u) (hub : FracPower b u)
    (hlen : a.length + b.length - Nat.gcd a.length b.length ≤ u.length) :
    ∃ k, b = a.rotate k := by
  obtain ⟨r, hr⟩ := hua.letters
  obtain ⟨r', hr'⟩ := hub.letters
  have hal := ha.length_pos
  have hbl := hb.length_pos
  obtain ⟨hL, hxy⟩ := lemma_4_9_primitive (x := fun i => pw a (r + i))
    (y := fun i => pw b (r' + i)) (p := a.length) (q := b.length) (N := u.length) hal hbl
    (fun i => by
      show pw a (r + (i + a.length)) = pw a (r + i)
      rw [← Nat.add_assoc, pw_add_length])
    (fun i => by
      show pw b (r' + (i + b.length)) = pw b (r' + i)
      rw [← Nat.add_assoc, pw_add_length])
    (ha.minimal_period_shift r) (hb.minimal_period_shift r')
    (fun i hi => (hr i hi).symm.trans (hr' i hi)) hlen
  have hxy' : ∀ i, pw a (r + i) = pw b (r' + i) := hxy
  refine ⟨r + r' * (b.length - 1), ?_⟩
  apply List.ext_getElem?
  intro j
  rcases Nat.lt_or_ge j b.length with hj | hj
  · have hja : j < a.length := by omega
    have hmul : r' * b.length = r' * (b.length - 1) + r' := by
      have h : b.length = (b.length - 1) + 1 := by omega
      conv_lhs => rw [h]
      ring
    have e1 := hxy' (j + r' * (b.length - 1))
    have e2 := periodic_add_mul (x := pw b) (pw_add_length b) j r'
    rw [show r' + (j + r' * (b.length - 1)) = j + r' * b.length by omega, e2] at e1
    rw [List.getElem?_rotate hja, ← pw_of_lt hj, ← e1]
    unfold pw
    rw [show r + (j + r' * (b.length - 1)) = j + (r + r' * (b.length - 1)) by omega]
  · have h2 : (a.rotate (r + r' * (b.length - 1))).length ≤ j := by
      rw [List.length_rotate]
      omega
    rw [List.getElem?_eq_none hj, List.getElem?_eq_none h2]

end BurnsideOdd
end

-- BurnsideOdd/Section72Words
section
namespace BurnsideOdd

namespace Sec72

variable {α : Type*}

theorem getElem?_pow {x : List α} {k j : ℕ} (hj : j < k * x.length) :
    (List.replicate k x).flatten[j]? = pw x j := by
  have hlt : j < (List.replicate k x).flatten.length := by
    rw [length_flatten_replicate]
    exact hj
  rw [List.getElem?_eq_getElem hlt]
  exact (getElem?_flatten_replicate k j (List.getElem?_eq_getElem hlt)).symm

theorem pw_rotate (a : List α) (c j : ℕ) : pw (a.rotate c) j = pw a (j + c) := by
  unfold pw
  rw [List.length_rotate]
  rcases Nat.eq_zero_or_pos a.length with h | h
  · have : a = [] := List.length_eq_zero_iff.mp h
    subst this
    simp
  · rw [List.getElem?_rotate (Nat.mod_lt _ h), Nat.mod_add_mod]

theorem eq_pow_of_reads {l y : List α} {k : ℕ} (hlen : l.length = k * y.length)
    (h : ∀ i, i < l.length → l[i]? = pw y i) : l = (List.replicate k y).flatten := by
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i l.length with hi | hi
  · have hj : i < k * y.length := by omega
    rw [h i hi, getElem?_pow hj]
  · have h2 : (List.replicate k y).flatten.length ≤ i := by
      rw [length_flatten_replicate, ← hlen]
      exact hi
    rw [List.getElem?_eq_none hi, List.getElem?_eq_none h2]

theorem fracPower_infix {a w w' : List α} (h : FracPower a w) (hi : w' <:+: w) :
    FracPower a w' := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hi.trans hn⟩

theorem eq_rotate_pow_of_frac {a v : List α} {k : ℕ} (hv : FracPower a v)
    (hlen : v.length = k * a.length) : ∃ c, v = (List.replicate k (a.rotate c)).flatten := by
  obtain ⟨r, hr⟩ := hv.letters
  refine ⟨r, eq_pow_of_reads (by rw [List.length_rotate]; exact hlen) fun i hi => ?_⟩
  rw [hr i hi, pw_rotate, Nat.add_comm]

theorem prefix_rotate_of_infix_pow {X v : List α} {N : ℕ}
    (hv : v <:+: (List.replicate N X).flatten) (hvl : v.length ≤ X.length) :
    ∃ r, v <+: X.rotate r := by
  obtain ⟨r, hr⟩ := FracPower.letters (a := X) (u := v) ⟨N, hv⟩
  refine ⟨r, List.prefix_iff_eq_take.mpr ?_⟩
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i v.length with hi | hi
  · rw [hr i hi, List.getElem?_take_of_lt hi,
      List.getElem?_rotate (by omega)]
    unfold pw
    rw [Nat.add_comm]
  · have h2 : ((X.rotate r).take v.length).length ≤ i := by
      rw [List.length_take]
      omega
    rw [List.getElem?_eq_none hi, List.getElem?_eq_none h2]

theorem rotate_append_le {P Q : List α} {j : ℕ} (hj : j ≤ P.length) :
    (P ++ Q).rotate j = P.drop j ++ Q ++ P.take j := by
  rw [List.rotate_eq_drop_append_take (by rw [List.length_append]; omega),
    List.drop_append_of_le_length hj, List.take_append_of_le_length hj]

theorem rotate_append_ge {P Q : List α} {j : ℕ} (hj : P.length ≤ j) :
    (P ++ Q).rotate j = (Q ++ P).rotate (j - P.length) := by
  conv_lhs => rw [show j = P.length + (j - P.length) by omega]
  rw [← List.rotate_rotate, List.rotate_append_length_eq]

def Bnd (a : List α) (c : ℕ) (w : List α) : Prop :=
  ∀ v, v <:+: w → FracPower a v → v.length < c

theorem Bnd.pos {a w : List α} {c : ℕ} (h : Bnd a c w) : 0 < c :=
  h [] List.nil_infix ⟨0, List.nil_infix⟩

theorem Bnd.mono_infix {a w w' : List α} {c : ℕ} (h : Bnd a c w) (hw : w' <:+: w) :
    Bnd a c w' :=
  fun v hv hf => h v (hv.trans hw) hf

theorem Bnd.mono {a w : List α} {c c' : ℕ} (h : Bnd a c w) (hc : c ≤ c') : Bnd a c' w :=
  fun v hv hf => Nat.lt_of_lt_of_le (h v hv hf) hc

theorem Bnd.append {a A B : List α} {c d : ℕ} (hA : Bnd a c A) (hB : Bnd a d B) :
    Bnd a (c + d) (A ++ B) := by
  intro v ⟨s, t, hst⟩ hf
  have hc := hA.pos
  have hd := hB.pos
  rw [List.append_assoc] at hst
  rcases List.append_eq_append_iff.mp hst with ⟨a', hA', hvt⟩ | ⟨c', hs', hB'⟩
  · rcases List.append_eq_append_iff.mp hvt with ⟨a'', ha', -⟩ | ⟨c', hv', hB'⟩
    · have : v <:+: A := ⟨s, a'', by rw [hA', ha', List.append_assoc]⟩
      have := hA v this hf
      omega
    · have h1 : a' <:+: A := ⟨s, [], by rw [hA', List.append_nil]⟩
      have h2 : c' <:+: B := ⟨[], t, by rw [hB', List.nil_append]⟩
      have l1 := hA a' h1 (fracPower_infix hf ⟨[], c', by rw [hv', List.nil_append]⟩)
      have l2 := hB c' h2 (fracPower_infix hf ⟨a', [], by rw [hv', List.append_nil]⟩)
      rw [hv', List.length_append]
      omega
  · have : v <:+: B := ⟨c', t, by rw [hB', List.append_assoc]⟩
    have := hB v this hf
    omega

theorem Bnd.rotate_head {a P Q : List α} {c d j : ℕ} (hP : Bnd a c P) (hQ : Bnd a d Q)
    (hj : j ≤ P.length) : Bnd a (2 * c + d) ((P ++ Q).rotate j) := by
  rw [rotate_append_le hj]
  have h1 : Bnd a c (P.drop j) := hP.mono_infix (List.drop_suffix _ _).isInfix
  have h2 : Bnd a c (P.take j) := hP.mono_infix (List.take_prefix _ _).isInfix
  exact ((h1.append hQ).append h2).mono (by omega)

theorem Bnd.rotate4 {a P₁ P₂ P₃ P₄ : List α} {c₁ c₂ c₃ c₄ K : ℕ}
    (h₁ : Bnd a c₁ P₁) (h₂ : Bnd a c₂ P₂) (h₃ : Bnd a c₃ P₃) (h₄ : Bnd a c₄ P₄)
    (k₁ : 2 * c₁ + c₂ + c₃ + c₄ ≤ K) (k₂ : c₁ + 2 * c₂ + c₃ + c₄ ≤ K)
    (k₃ : c₁ + c₂ + 2 * c₃ + c₄ ≤ K) (k₄ : c₁ + c₂ + c₃ + 2 * c₄ ≤ K) (i : ℕ) :
    Bnd a K ((P₁ ++ P₂ ++ P₃ ++ P₄).rotate i) := by
  have p₁ := h₁.pos
  have p₂ := h₂.pos
  have p₃ := h₃.pos
  have p₄ := h₄.pos
  obtain ⟨X, hX⟩ : ∃ X, X = P₁ ++ P₂ ++ P₃ ++ P₄ := ⟨_, rfl⟩
  rw [← hX]
  have hXl : X.length = P₁.length + P₂.length + P₃.length + P₄.length := by
    rw [hX]
    simp only [List.length_append]
  rcases Nat.eq_zero_or_pos X.length with h0 | hpos
  · have : X = [] := List.length_eq_zero_iff.mp h0
    rw [this, List.rotate_nil]
    exact (h₁.mono_infix List.nil_infix).mono (by omega)
  rw [← List.rotate_mod]
  obtain ⟨j, hj⟩ : ∃ j, j = i % X.length := ⟨_, rfl⟩
  rw [← hj]
  have hjX : j < X.length := by rw [hj]; exact Nat.mod_lt _ hpos
  by_cases c1 : j ≤ P₁.length
  · rw [show X = P₁ ++ (P₂ ++ P₃ ++ P₄) by rw [hX]; simp only [List.append_assoc]]
    exact (h₁.rotate_head ((h₂.append h₃).append h₄) c1).mono (by omega)
  by_cases c2 : j ≤ P₁.length + P₂.length
  · rw [show X = P₁ ++ (P₂ ++ P₃ ++ P₄) by rw [hX]; simp only [List.append_assoc],
      rotate_append_ge (by omega),
      show P₂ ++ P₃ ++ P₄ ++ P₁ = P₂ ++ (P₃ ++ P₄ ++ P₁) by simp only [List.append_assoc]]
    exact (h₂.rotate_head ((h₃.append h₄).append h₁) (by omega)).mono (by omega)
  by_cases c3 : j ≤ P₁.length + P₂.length + P₃.length
  · rw [show X = (P₁ ++ P₂) ++ (P₃ ++ P₄) by rw [hX]; simp only [List.append_assoc],
      rotate_append_ge (by rw [List.length_append]; omega),
      show P₃ ++ P₄ ++ (P₁ ++ P₂) = P₃ ++ (P₄ ++ P₁ ++ P₂) by simp only [List.append_assoc]]
    exact (h₃.rotate_head ((h₄.append h₁).append h₂)
      (by rw [List.length_append]; omega)).mono (by omega)
  · rw [show X = (P₁ ++ P₂ ++ P₃) ++ P₄ by rw [hX],
      rotate_append_ge (by simp only [List.length_append]; omega),
      show P₄ ++ (P₁ ++ P₂ ++ P₃) = P₄ ++ (P₁ ++ P₂ ++ P₃) from rfl]
    exact (h₄.rotate_head ((h₁.append h₂).append h₃)
      (by simp only [List.length_append]; omega)).mono (by omega)

theorem Bnd.of_infix_pow {a X v : List α} {N K : ℕ} (hX : ∀ i, Bnd a K (X.rotate i))
    (hv : v <:+: (List.replicate N X).flatten) (hvl : v.length ≤ X.length)
    (hf : FracPower a v) : v.length < K := by
  obtain ⟨r, hr⟩ := prefix_rotate_of_infix_pow hv hvl
  exact hX r v hr.isInfix hf

def Free (Rt : Set (List α)) (k : ℕ) (w : List α) : Prop :=
  ∀ b ∈ Rt, ¬ (List.replicate k b).flatten <:+: w

theorem Free.bnd {Rt : Set (List α)} (hrot : ∀ b ∈ Rt, ∀ k, b.rotate k ∈ Rt)
    {a w : List α} {k : ℕ} (ha : a ∈ Rt) (hw : Free Rt k w) : Bnd a (k * a.length) w := by
  intro v hv hfv
  by_contra hlt
  have hle : k * a.length ≤ v.length := by omega
  have hv'len : (v.take (k * a.length)).length = k * a.length := by
    rw [List.length_take]
    omega
  have hv'inf : v.take (k * a.length) <:+: v := (List.take_prefix _ _).isInfix
  obtain ⟨c, hc⟩ := eq_rotate_pow_of_frac (fracPower_infix hfv hv'inf) hv'len
  rw [hc] at hv'inf
  exact hw _ (hrot a ha c) (hv'inf.trans hv)

theorem lemma_7_22_gen {Rt : Set (List α)} (hprim : ∀ b ∈ Rt, Primitive b)
    (hrot : ∀ b ∈ Rt, ∀ k, b.rotate k ∈ Rt)
    {E W₁ D W₂ u a : List α} {e w₁ d w₂ K N : ℕ}
    (hE : Free Rt e E) (hW₁ : Free Rt w₁ W₁) (hD : Free Rt d D) (hW₂ : Free Rt w₂ W₂)
    (k₁ : 2 * e + w₁ + d + w₂ ≤ K) (k₂ : e + 2 * w₁ + d + w₂ ≤ K)
    (k₃ : e + w₁ + 2 * d + w₂ ≤ K) (k₄ : e + w₁ + d + 2 * w₂ ≤ K)
    (ha : a ∈ Rt) (hu : FracPower a u) (hlen : (K + 1) * a.length ≤ u.length)
    (hocc : u <:+: (List.replicate N (E ++ W₁ ++ D ++ W₂)).flatten) :
    ∃ c s, a.rotate c ∈ Rt ∧
      E ++ W₁ ++ D ++ W₂ = (List.replicate s (a.rotate c)).flatten := by
  have hpa := hprim a ha
  have hp := hpa.length_pos
  obtain ⟨p, hpdef⟩ : ∃ p, p = a.length := ⟨_, rfl⟩
  rw [← hpdef] at hp hlen
  obtain ⟨X, hX⟩ : ∃ X, X = E ++ W₁ ++ D ++ W₂ := ⟨_, rfl⟩
  rw [← hX] at hocc ⊢
  have hrotX : ∀ i, Bnd a (K * p) (X.rotate i) := by
    intro i
    rw [hX]
    have bE := hE.bnd hrot ha
    have bW₁ := hW₁.bnd hrot ha
    have bD := hD.bnd hrot ha
    have bW₂ := hW₂.bnd hrot ha
    rw [← hpdef] at bE bW₁ bD bW₂
    have m : ∀ x y : ℕ, x ≤ y → x * p ≤ y * p := fun x y h => Nat.mul_le_mul_right p h
    exact Bnd.rotate4 bE bW₁ bD bW₂
      (by have := m _ _ k₁; rw [show (2 * e + w₁ + d + w₂) * p
          = 2 * (e * p) + w₁ * p + d * p + w₂ * p by ring] at this; exact this)
      (by have := m _ _ k₂; rw [show (e + 2 * w₁ + d + w₂) * p
          = e * p + 2 * (w₁ * p) + d * p + w₂ * p by ring] at this; exact this)
      (by have := m _ _ k₃; rw [show (e + w₁ + 2 * d + w₂) * p
          = e * p + w₁ * p + 2 * (d * p) + w₂ * p by ring] at this; exact this)
      (by have := m _ _ k₄; rw [show (e + w₁ + d + 2 * w₂) * p
          = e * p + w₁ * p + d * p + 2 * (w₂ * p) by ring] at this; exact this) i
  have hKp : (K + 1) * p = K * p + p := by ring
  have hlong : X.length + p ≤ u.length := by
    by_cases hXu : X.length ≤ u.length
    · have hinf : u.take X.length <:+: u := (List.take_prefix _ _).isInfix
      have hl : (u.take X.length).length = X.length := by
        rw [List.length_take]
        omega
      have := Bnd.of_infix_pow hrotX (hinf.trans hocc) (by omega) (fracPower_infix hu hinf)
      omega
    · have := Bnd.of_infix_pow hrotX hocc (by omega) hu
      omega
  have hXpos : 0 < X.length := by
    rcases Nat.eq_zero_or_pos X.length with h0 | h0
    · exfalso
      have hle := hocc.length_le
      rw [length_flatten_replicate, h0, Nat.mul_zero] at hle
      omega
    · exact h0
  obtain ⟨r, hr⟩ := hu.letters
  obtain ⟨r', hr'⟩ := FracPower.letters (a := X) (u := u) ⟨N, hocc⟩
  have hg0 : 0 < Nat.gcd p X.length := Nat.gcd_pos_of_pos_left _ hp
  obtain ⟨hxg, hxy⟩ := lemma_4_9 (x := fun i => pw a (r + i)) (y := fun i => pw X (r' + i))
    (p := p) (q := X.length) (N := u.length) hp hXpos
    (fun i => by
      show pw a (r + (i + p)) = pw a (r + i)
      rw [← Nat.add_assoc, hpdef, pw_add_length])
    (fun i => by
      show pw X (r' + (i + X.length)) = pw X (r' + i)
      rw [← Nat.add_assoc, pw_add_length])
    (fun i hi => (hr i hi).symm.trans (hr' i hi)) (by omega)
  have hgp : Nat.gcd p X.length = p := by
    by_contra hne
    have hle := Nat.le_of_dvd hp (Nat.gcd_dvd_left p X.length)
    exact hpa.minimal_period_shift r _ hg0 (by omega) hxg
  obtain ⟨s, hs⟩ : p ∣ X.length := by
    have := Nat.gcd_dvd_right p X.length
    rw [hgp] at this
    exact this
  have hxy' : ∀ i, pw a (r + i) = pw X (r' + i) := hxy
  refine ⟨r + r' * (X.length - 1), s, hrot a ha _, ?_⟩
  apply eq_pow_of_reads (by rw [List.length_rotate, ← hpdef, hs, Nat.mul_comm])
  intro j hj
  have hmul : r' * X.length = r' * (X.length - 1) + r' := by
    have h : X.length = (X.length - 1) + 1 := by omega
    conv_lhs => rw [h]
    ring
  have e1 := hxy' (j + r' * (X.length - 1))
  have e2 := periodic_add_mul (x := pw X) (pw_add_length X) j r'
  rw [show r' + (j + r' * (X.length - 1)) = j + r' * X.length by omega, e2] at e1
  rw [← pw_of_lt hj, ← e1, pw_rotate]
  congr 1
  omega

theorem flatten_replicate_succ (a : List α) (s : ℕ) :
    (List.replicate (s + 1) a).flatten = (List.replicate s a).flatten ++ a := by
  rw [List.replicate_succ', List.flatten_append]
  simp

theorem pow_split (P S : List α) (n : ℕ) :
    (List.replicate (n + 1) (P ++ S)).flatten = P ++ (List.replicate n (S ++ P)).flatten ++ S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [flatten_replicate_succ, ih, flatten_replicate_succ]
    simp only [List.append_assoc]

end Sec72

end BurnsideOdd
end

-- BurnsideOdd/Turns
section
namespace BurnsideOdd

variable {α : Type*}

def winv (inv : α → α) (w : List α) : List α := (w.reverse).map inv

theorem winv_length (inv : α → α) (w : List α) : (winv inv w).length = w.length := by
  simp [winv]

theorem winv_append (inv : α → α) (x y : List α) :
    winv inv (x ++ y) = winv inv y ++ winv inv x := by
  simp [winv]

theorem flatten_replicate_succ' (n : ℕ) (x : List α) :
    (List.replicate (n + 1) x).flatten = (List.replicate n x).flatten ++ x := by
  rw [List.replicate_succ', List.flatten_append]
  simp

theorem flatten_replicate_add (m n : ℕ) (x : List α) :
    (List.replicate (m + n) x).flatten =
      (List.replicate m x).flatten ++ (List.replicate n x).flatten := by
  rw [List.replicate_add, List.flatten_append]

theorem winv_pow (inv : α → α) (a : List α) (n : ℕ) :
    winv inv (List.replicate n a).flatten = (List.replicate n (winv inv a)).flatten := by
  induction n with
  | zero => simp [winv]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, winv_append, ih, flatten_replicate_succ']

structure RankCtx (α : Type*) where
  inv : α → α
  n : ℕ
  τ : ℕ
  S : ℕ
  Root : Set (List α)
  Can : Set (List α)
  can : List α → List α
  Tri : List α → List α → List α → Prop
  G : Type
  grp : Group G
  cls : List α → G

namespace RankCtx

variable (C : RankCtx α)

instance instGroup : Group C.G := C.grp

def Side (D : List α) : Prop :=
  ∃ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ ∧ (D = D₁ ∨ D = D₂ ∨ D = D₃)

def IsFrac (u : List α) : Prop := ∃ a ∈ C.Root, FracPower a u

def MaxOcc (L u R : List α) : Prop :=
  C.IsFrac u ∧ ∀ x y L₀ R₀, L = L₀ ++ x → R = y ++ R₀ → C.IsFrac (x ++ u ++ y) →
    x = [] ∧ y = []

def IsCompl (a u v : List α) : Prop :=
  ∃ w, u ++ w = (List.replicate C.n a).flatten ∧ v = winv C.inv w

structure Type2 (L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α) : Prop where
  hL : L = L' ++ D₁
  hR : R = E₂ ++ R'
  hv : v = D₂ ++ v' ++ E₁
  hres : C.can (L ++ v ++ R) = L' ++ D₃ ++ v' ++ E₃ ++ R'
  hne : v' ≠ []
  triD : C.Tri D₁ D₂ D₃
  triE : C.Tri E₁ E₂ E₃

structure Axioms : Prop where
  inv_inv : ∀ x, C.inv (C.inv x) = x
  inv_ne : ∀ x, C.inv x ≠ x
  root_primitive : ∀ a ∈ C.Root, Primitive a
  root_rotate : ∀ a ∈ C.Root, ∀ k, a.rotate k ∈ C.Root
  root_inv : ∀ a ∈ C.Root, winv C.inv a ∈ C.Root
  cor_4_6 : ∀ x ∈ C.Root, ∀ y ∈ C.Root, ¬ ((List.replicate C.τ x).flatten <:+: y)
  side_runs : ∀ D, C.Side D → ∀ a ∈ C.Root,
    ¬ ((List.replicate C.S a).flatten <:+: D)
  lemma_4_25 : ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R →
    C.IsCompl a u v → C.τ * a.length ≤ u.length →
    u.length + 2 * (C.τ * a.length) ≤ C.n * a.length →
    ∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R'
  lemma_4_35_left : ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R →
    C.IsCompl a u v → C.τ * a.length ≤ u.length → u.length < C.n * a.length →
    ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
    ∀ x N, x <:+ L' ++ D₃ → x <:+ (List.replicate N (winv C.inv a)).flatten ++ D₂ →
      x.length ≤ max D₂.length D₃.length
  lemma_4_35_right : ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R →
    C.IsCompl a u v → C.τ * a.length ≤ u.length → u.length < C.n * a.length →
    ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
    ∀ y N, y <+: E₃ ++ R' →
      y <+: E₁ ++ winv C.inv u ++ (List.replicate N (winv C.inv a)).flatten →
      y.length ≤ max E₁.length E₃.length
  cls_nil : C.cls [] = 1
  cls_append : ∀ x y, C.cls (x ++ y) = C.cls x * C.cls y
  cls_inv : ∀ x, C.cls [C.inv x] = (C.cls [x])⁻¹
  can_cls : ∀ A, C.cls (C.can A) = C.cls A
  can_eq_of_cls : ∀ A B, C.cls A = C.cls B → C.can A = C.can B
  can_of_mem : ∀ A ∈ C.Can, C.can A = A
  tri_cls : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.cls D₁ * C.cls D₂ = C.cls D₃
  can_mem : ∀ A, C.can A ∈ C.Can
  ih_11 : ∀ a ∈ C.Root, ∀ L₁ R₁ L₂ R₂ N, C.τ ≤ N →
    L₁ ++ (List.replicate C.τ a).flatten ++ R₁ ∈ C.Can →
    L₂ ++ (List.replicate C.τ a).flatten ++ R₂ ∈ C.Can →
    L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ C.Can

end RankCtx

end BurnsideOdd
end

-- BurnsideOdd/Cost
section
namespace BurnsideOdd

variable {α : Type*}

theorem prefix_of_getElem? {p x : List α} (hlen : p.length ≤ x.length)
    (h : ∀ i, i < p.length → p[i]? = x[i]?) : p <+: x := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i p.length with hi | hi
  · rw [getElem?_take_lt x hi hlen]
    exact h i hi
  · have h2 : (x.take p.length).length ≤ i := by rw [List.length_take]; omega
    rw [List.getElem?_eq_none hi, List.getElem?_eq_none h2]

theorem pw_rotate {a : List α} (ha : 0 < a.length) (r i : ℕ) :
    pw (a.rotate r) i = pw a (r + i) := by
  unfold pw
  rw [List.length_rotate, List.getElem?_rotate (Nat.mod_lt i ha), Nat.mod_add_mod,
    Nat.add_comm i r]

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem IsCompl.length (h : C.IsCompl a u v) : u.length + v.length = C.n * a.length := by
  obtain ⟨w, hw, rfl⟩ := h
  have := congrArg List.length hw
  rw [List.length_append, length_flatten_replicate] at this
  rw [winv_length]
  exact this

theorem IsCompl.append_winv (h : C.IsCompl a u v) :
    v ++ winv C.inv u = (List.replicate C.n (winv C.inv a)).flatten := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [← winv_append, hw, winv_pow]

theorem Type2.length_v (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') :
    v.length = D₂.length + v'.length + E₁.length := by
  have := congrArg List.length T.hv
  simp only [List.length_append] at this
  exact this

theorem Type2.side_D₂ (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') : C.Side D₂ :=
  ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inl rfl)⟩

theorem Type2.side_D₃ (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') : C.Side D₃ :=
  ⟨D₁, D₂, D₃, T.triD, Or.inr (Or.inr rfl)⟩

theorem Type2.side_E₁ (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') : C.Side E₁ :=
  ⟨E₁, E₂, E₃, T.triE, Or.inl rfl⟩

theorem Type2.side_E₃ (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') : C.Side E₃ :=
  ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inr rfl)⟩

theorem Axioms.runs (hC : C.Axioms) {D x : List α} (hD : C.Side D) (ha : a ∈ C.Root)
    (hx : FracPower a x) (hxD : x <:+: D) : x.length < C.S * a.length := by
  by_contra hcon
  have hlen : C.S * a.length ≤ x.length := by omega
  have hal := (hC.root_primitive a ha).length_pos
  obtain ⟨r, hr⟩ := hx.letters
  have hl : (List.replicate C.S (a.rotate r)).flatten.length = C.S * a.length := by
    rw [length_flatten_replicate, List.length_rotate]
  have hpre : (List.replicate C.S (a.rotate r)).flatten <+: x := by
    refine prefix_of_getElem? ?_ ?_
    · rw [hl]
      exact hlen
    · intro i hi
      have hix : i < x.length := by
        rw [hl] at hi
        omega
      rw [List.getElem?_eq_getElem hi, hr i hix, ← pw_rotate hal]
      exact (getElem?_flatten_replicate _ i (List.getElem?_eq_getElem hi)).symm
  exact hC.side_runs D hD _ (hC.root_rotate a ha r) (hpre.isInfix.trans hxD)

theorem Axioms.cost_remainder (hC : C.Axioms) (ha : a ∈ C.Root) (hv : C.IsCompl a u v)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') :
    v.length < v'.length + 2 * (C.S * a.length) := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have i1 : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have i2 : E₁ <:+: v := ⟨D₂ ++ v', [], by simp [T.hv]⟩
  have hD : FracPower (winv C.inv a) D₂ := ⟨C.n, i1.trans hvb.isInfix⟩
  have hE : FracPower (winv C.inv a) E₁ := ⟨C.n, i2.trans hvb.isInfix⟩
  have h1 := hC.runs T.side_D₂ hb hD ⟨[], [], by simp⟩
  have h2 := hC.runs T.side_E₁ hb hE ⟨[], [], by simp⟩
  rw [hbl] at h1 h2
  have := T.length_v
  omega

theorem Axioms.cost_sides (hC : C.Axioms) (ha : a ∈ C.Root) (hv : C.IsCompl a u v)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') :
    D₂.length < C.S * a.length ∧ E₁.length < C.S * a.length ∧
      v.length = D₂.length + v'.length + E₁.length := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have i1 : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have i2 : E₁ <:+: v := ⟨D₂ ++ v', [], by simp [T.hv]⟩
  have hD : FracPower (winv C.inv a) D₂ := ⟨C.n, i1.trans hvb.isInfix⟩
  have hE : FracPower (winv C.inv a) E₁ := ⟨C.n, i2.trans hvb.isInfix⟩
  have h1 := hC.runs T.side_D₂ hb hD ⟨[], [], by simp⟩
  have h2 := hC.runs T.side_E₁ hb hE ⟨[], [], by simp⟩
  rw [hbl] at h1 h2
  exact ⟨h1, h2, T.length_v⟩

theorem Axioms.lemma_cost_a (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length + 2 * (C.τ * a.length) ≤ C.n * a.length) :
    ∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
      C.n * a.length < u.length + v'.length + 2 * (C.S * a.length) := by
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ := hC.lemma_4_25 a ha L u R v hA hmax hv h1 h2
  refine ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T, ?_⟩
  have h3 := hC.cost_remainder ha hv T
  have h4 := hv.length
  omega

theorem Axioms.cost_left (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') {x : List α} {N : ℕ}
    (hx1 : x <:+ L' ++ D₃)
    (hx2 : x <:+ (List.replicate N (winv C.inv a)).flatten ++ D₂) :
    x.length < C.S * a.length := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hmaxlen := hC.lemma_4_35_left a ha L u R v hA hmax hv h1 h2 L' D₁ D₂ D₃ v' E₁ E₂ E₃ R'
    T x N hx1 hx2
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have i1 : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have hD2 : FracPower (winv C.inv a) D₂ := ⟨C.n, i1.trans hvb.isInfix⟩
  have hD2len := hC.runs T.side_D₂ hb hD2 ⟨[], [], by simp⟩
  rw [hbl] at hD2len
  rcases Nat.lt_or_ge D₃.length x.length with hgt | hle
  · omega
  · have hsuf : x <:+ D₃ := List.suffix_of_suffix_length_le hx1 (List.suffix_append L' D₃) hle
    have hpow : (List.replicate N (winv C.inv a)).flatten ++ D₂ <+:
        (List.replicate (N + C.n) (winv C.inv a)).flatten := by
      refine ⟨v' ++ E₁ ++ winv C.inv u, ?_⟩
      rw [flatten_replicate_add, ← hv.append_winv, T.hv]
      simp
    have hxf : FracPower (winv C.inv a) x := ⟨N + C.n, hx2.isInfix.trans hpow.isInfix⟩
    have h3 := hC.runs T.side_D₃ hb hxf hsuf.isInfix
    rw [hbl] at h3
    exact h3

theorem Axioms.cost_right (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') {y : List α} {N : ℕ}
    (hy1 : y <+: E₃ ++ R')
    (hy2 : y <+: E₁ ++ winv C.inv u ++ (List.replicate N (winv C.inv a)).flatten) :
    y.length < C.S * a.length := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hmaxlen := hC.lemma_4_35_right a ha L u R v hA hmax hv h1 h2 L' D₁ D₂ D₃ v' E₁ E₂ E₃ R'
    T y N hy1 hy2
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have i2 : E₁ <:+: v := ⟨D₂ ++ v', [], by simp [T.hv]⟩
  have hE1 : FracPower (winv C.inv a) E₁ := ⟨C.n, i2.trans hvb.isInfix⟩
  have hE1len := hC.runs T.side_E₁ hb hE1 ⟨[], [], by simp⟩
  rw [hbl] at hE1len
  rcases Nat.lt_or_ge E₃.length y.length with hgt | hle
  · omega
  · have hpre : y <+: E₃ := List.prefix_of_prefix_length_le hy1 (List.prefix_append E₃ R') hle
    have hpow : E₁ ++ winv C.inv u ++ (List.replicate N (winv C.inv a)).flatten <:+
        (List.replicate (C.n + N) (winv C.inv a)).flatten := by
      refine ⟨D₂ ++ v', ?_⟩
      rw [flatten_replicate_add, ← hv.append_winv, T.hv]
      simp
    have hyf : FracPower (winv C.inv a) y := ⟨C.n + N, hy2.isInfix.trans hpow.isInfix⟩
    have h3 := hC.runs T.side_E₃ hb hyf hpre.isInfix
    rw [hbl] at h3
    exact h3

theorem Axioms.pw_ne (hC : C.Axioms) {x y : List α} (hx : x ∈ C.Root) (hy : y ∈ C.Root)
    (hne : x ≠ y) (hle : x.length ≤ y.length) : ¬ ∀ i, pw x i = pw y i := by
  intro h
  have px := hC.root_primitive x hx
  have py := hC.root_primitive y hy
  rcases Nat.lt_or_ge x.length y.length with hlt | hge
  · refine py.minimal_period x.length px.length_pos hlt (fun i => ?_)
    rw [← h, ← h, pw_add_length]
  · apply hne
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i x.length with hi | hi
    · have hiy : i < y.length := by omega
      rw [← pw_of_lt hi, ← pw_of_lt hiy]
      exact h i
    · have hiy : y.length ≤ i := by omega
      rw [List.getElem?_eq_none hi, List.getElem?_eq_none hiy]

theorem Axioms.common_prefix_roots (hC : C.Axioms) {x y c : List α} {N M : ℕ}
    (hx : x ∈ C.Root) (hy : y ∈ C.Root) (hne : x ≠ y) (hle : x.length ≤ y.length)
    (hcx : c <+: (List.replicate N x).flatten) (hcy : c <+: (List.replicate M y).flatten) :
    c.length < 2 * y.length ∧ c.length < (C.τ + 1) * x.length := by
  have hxl := (hC.root_primitive x hx).length_pos
  have hagree : ∀ i, i < c.length → pw x i = pw y i := by
    intro i hi
    rw [pw_eq_of_prefix hcx hi, pw_eq_of_prefix hcy hi]
  obtain ⟨h2, hτ⟩ := BurnsideOdd.lemma_4_10 (x := pw x) (y := pw y) (p := x.length)
    (q := y.length) (N := c.length) (v := C.τ) hxl hle (pw_add_length x) (pw_add_length y)
    (hC.pw_ne hx hy hne hle) hagree
  refine ⟨h2, ?_⟩
  by_contra hcon
  have e : (C.τ + 1) * x.length = C.τ * x.length + x.length := by ring
  have hlt := hτ (by omega)
  have hl : (List.replicate C.τ x).flatten.length = C.τ * x.length :=
    length_flatten_replicate _ _
  have hpre : (List.replicate C.τ x).flatten <+: y := by
    refine prefix_of_getElem? ?_ ?_
    · rw [hl]
      omega
    · intro i hi
      have hi' : i < C.τ * x.length := by
        rw [hl] at hi
        exact hi
      have hiy : i < y.length := by omega
      have hic : i < c.length := by omega
      rw [List.getElem?_eq_getElem hi, ← pw_of_lt hiy, ← hagree i hic]
      exact (getElem?_flatten_replicate _ i (List.getElem?_eq_getElem hi)).symm
  exact hC.cor_4_6 x hx y hy hpre.isInfix

end RankCtx

end BurnsideOdd
end

-- BurnsideOdd/Influence
section
namespace BurnsideOdd

variable {α : Type*}

theorem prefix_pow_of_letters {x c : List α} (hx : 0 < x.length)
    (h : ∀ i, i < c.length → c[i]? = pw x i) :
    c <+: (List.replicate c.length x).flatten := by
  have hle : c.length ≤ c.length * x.length := Nat.le_mul_of_pos_right _ hx
  refine prefix_of_getElem? ?_ ?_
  · rw [length_flatten_replicate]
    exact hle
  · intro i hi
    have hlt : i < (List.replicate c.length x).flatten.length := by
      rw [length_flatten_replicate]
      omega
    rw [h i hi, List.getElem?_eq_getElem hlt]
    exact getElem?_flatten_replicate _ i (List.getElem?_eq_getElem hlt)

theorem fracPower_of_letters {b u : List α} (hb : 0 < b.length) {ρ : ℕ}
    (h : ∀ i, i < u.length → u[i]? = pw b (ρ + i)) : FracPower b u := by
  refine ⟨ρ + u.length, ?_⟩
  have hF : (List.replicate (ρ + u.length) b).flatten.length = (ρ + u.length) * b.length :=
    length_flatten_replicate _ _
  have hge : ρ + u.length ≤ (ρ + u.length) * b.length := Nat.le_mul_of_pos_right _ hb
  have hpre : u <+: ((List.replicate (ρ + u.length) b).flatten).drop ρ := by
    refine prefix_of_getElem? ?_ ?_
    · rw [List.length_drop, hF]
      omega
    · intro i hi
      have hlt : ρ + i < (List.replicate (ρ + u.length) b).flatten.length := by
        rw [hF]
        omega
      rw [h i hi, List.getElem?_drop, List.getElem?_eq_getElem hlt]
      exact getElem?_flatten_replicate _ _ (List.getElem?_eq_getElem hlt)
  exact hpre.isInfix.trans (List.drop_suffix _ _).isInfix

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.tau_pos (hC : C.Axioms) {b : List α} (hb : b ∈ C.Root) : 1 ≤ C.τ := by
  by_contra h
  have h0 : C.τ = 0 := by omega
  apply hC.cor_4_6 b hb b hb
  rw [h0]
  exact ⟨[], b, by simp⟩

theorem Axioms.overlap_lt (hC : C.Axioms) {X p c q Y a b : List α}
    (hmax : C.MaxOcc X (p ++ c) (q ++ Y)) (hq : q ≠ [])
    (ha : a ∈ C.Root) (hza : FracPower a (p ++ c))
    (hb : b ∈ C.Root) (hub : FracPower b (c ++ q)) :
    c.length < 2 * max a.length b.length ∧
      c.length < (C.τ + 1) * min a.length b.length := by
  have hal := (hC.root_primitive a ha).length_pos
  have hbl := (hC.root_primitive b hb).length_pos
  obtain ⟨ρ, hρ⟩ := hza.letters
  obtain ⟨r, hr⟩ := hub.letters
  have hc1 : ∀ i, i < c.length → c[i]? = pw a (ρ + p.length + i) := by
    intro i hi
    have h1 : p.length ≤ p.length + i := by omega
    have h2 : p.length + i < (p ++ c).length := by rw [List.length_append]; omega
    have e := hρ (p.length + i) h2
    rw [List.getElem?_append_right h1, Nat.add_sub_cancel_left] at e
    rw [e, Nat.add_assoc]
  have hc2 : ∀ i, i < c.length → c[i]? = pw b (r + i) := by
    intro i hi
    have h2 : i < (c ++ q).length := by rw [List.length_append]; omega
    have e := hr i h2
    rw [List.getElem?_append_left hi] at e
    exact e
  obtain ⟨x', hx'def⟩ : ∃ x', x' = a.rotate (ρ + p.length) := ⟨_, rfl⟩
  obtain ⟨y', hy'def⟩ : ∃ y', y' = b.rotate r := ⟨_, rfl⟩
  have hx'l : x'.length = a.length := by rw [hx'def, List.length_rotate]
  have hy'l : y'.length = b.length := by rw [hy'def, List.length_rotate]
  have hx' : x' ∈ C.Root := by rw [hx'def]; exact hC.root_rotate a ha _
  have hy' : y' ∈ C.Root := by rw [hy'def]; exact hC.root_rotate b hb _
  have hcx : ∀ i, i < c.length → c[i]? = pw x' i := by
    intro i hi
    rw [hc1 i hi, hx'def, pw_rotate hal]
  have hcy : ∀ i, i < c.length → c[i]? = pw y' i := by
    intro i hi
    rw [hc2 i hi, hy'def, pw_rotate hbl]
  have hpx : c <+: (List.replicate c.length x').flatten :=
    prefix_pow_of_letters (by rw [hx'l]; exact hal) hcx
  have hpy : c <+: (List.replicate c.length y').flatten :=
    prefix_pow_of_letters (by rw [hy'l]; exact hbl) hcy
  by_cases hxy : x' = y'
  ·
    exfalso
    have hfrac : FracPower a (p ++ (c ++ q)) := by
      refine fracPower_of_letters hal (ρ := ρ) ?_
      intro i hi
      rcases Nat.lt_or_ge i p.length with h | h
      · have h2 : i < (p ++ c).length := by rw [List.length_append]; omega
        have e := hρ i h2
        rw [List.getElem?_append_left h] at e
        rw [List.getElem?_append_left h, e]
      · have h2 : i - p.length < (c ++ q).length := by
          rw [List.length_append] at hi
          omega
        rw [List.getElem?_append_right h, hr _ h2, ← pw_rotate hbl, ← hy'def, ← hxy,
          hx'def, pw_rotate hal,
          show ρ + p.length + (i - p.length) = ρ + i by omega]
    have hfr : C.IsFrac ([] ++ (p ++ c) ++ q) := by
      refine ⟨a, ha, ?_⟩
      rw [List.nil_append, List.append_assoc]
      exact hfrac
    exact hq (hmax.2 [] q X Y (by simp) rfl hfr).2
  · rcases Nat.le_total x'.length y'.length with hle | hle
    · obtain ⟨h1, h2⟩ := hC.common_prefix_roots hx' hy' hxy hle hpx hpy
      rw [hy'l] at h1
      rw [hx'l] at h2
      rw [hx'l, hy'l] at hle
      rw [Nat.max_eq_right hle, Nat.min_eq_left hle]
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := hC.common_prefix_roots hy' hx' (Ne.symm hxy) hle hpy hpx
      rw [hx'l] at h1
      rw [hy'l] at h2
      rw [hx'l, hy'l] at hle
      rw [Nat.max_eq_left hle, Nat.min_eq_right hle]
      exact ⟨h1, h2⟩

end RankCtx

end BurnsideOdd
end

-- BurnsideOdd/Mirror
section
namespace BurnsideOdd

variable {α : Type*}

theorem winv_winv {inv : α → α} (h : ∀ x, inv (inv x) = x) (w : List α) :
    winv inv (winv inv w) = w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    have e : a :: t = [a] ++ t := rfl
    rw [e, winv_append, winv_append, ih]
    simp [winv, h]

theorem fracPower_winv {a u : List α} (inv : α → α) (h : FracPower a u) :
    FracPower (winv inv a) (winv inv u) := by
  obtain ⟨n, s, t, hst⟩ := h
  refine ⟨n, winv inv t, winv inv s, ?_⟩
  rw [← winv_pow, ← hst, winv_append, winv_append, List.append_assoc]

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.isFrac_winv (hC : C.Axioms) {u : List α} (h : C.IsFrac u) :
    C.IsFrac (winv C.inv u) := by
  obtain ⟨a, ha, hu⟩ := h
  exact ⟨winv C.inv a, hC.root_inv a ha, fracPower_winv C.inv hu⟩

theorem Axioms.maxOcc_winv (hC : C.Axioms) {L u R : List α} (h : C.MaxOcc L u R) :
    C.MaxOcc (winv C.inv R) (winv C.inv u) (winv C.inv L) := by
  refine ⟨hC.isFrac_winv h.1, ?_⟩
  intro x y L₀ R₀ hL hR hfr
  have hR' : R = winv C.inv x ++ winv C.inv L₀ := by
    rw [← winv_append, ← hL, winv_winv hC.inv_inv]
  have hL' : L = winv C.inv R₀ ++ winv C.inv y := by
    rw [← winv_append, ← hR, winv_winv hC.inv_inv]
  have hfr' : C.IsFrac (winv C.inv y ++ u ++ winv C.inv x) := by
    have h3 := hC.isFrac_winv hfr
    rw [winv_append, winv_append, winv_winv hC.inv_inv, ← List.append_assoc] at h3
    exact h3
  have h2 := h.2 (winv C.inv y) (winv C.inv x) (winv C.inv R₀) (winv C.inv L₀) hL' hR' hfr'
  constructor
  · have hl := winv_length C.inv x
    rw [h2.2] at hl
    exact List.eq_nil_of_length_eq_zero hl.symm
  · have hl := winv_length C.inv y
    rw [h2.1] at hl
    exact List.eq_nil_of_length_eq_zero hl.symm

theorem Axioms.overlap_lt_left (hC : C.Axioms) {Y q c p X a b : List α}
    (hmax : C.MaxOcc (Y ++ q) (c ++ p) X) (hq : q ≠ [])
    (ha : a ∈ C.Root) (hza : FracPower a (c ++ p))
    (hb : b ∈ C.Root) (hub : FracPower b (q ++ c)) :
    c.length < 2 * max a.length b.length ∧
      c.length < (C.τ + 1) * min a.length b.length := by
  have hm := hC.maxOcc_winv hmax
  rw [winv_append, winv_append] at hm
  have hq' : winv C.inv q ≠ [] := by
    intro h
    have hl := winv_length C.inv q
    rw [h] at hl
    exact hq (List.eq_nil_of_length_eq_zero hl.symm)
  have h1 : FracPower (winv C.inv a) (winv C.inv p ++ winv C.inv c) := by
    rw [← winv_append]
    exact fracPower_winv C.inv hza
  have h2 : FracPower (winv C.inv b) (winv C.inv c ++ winv C.inv q) := by
    rw [← winv_append]
    exact fracPower_winv C.inv hub
  have h3 := hC.overlap_lt hm hq' (hC.root_inv a ha) h1 (hC.root_inv b hb) h2
  rw [winv_length, winv_length, winv_length] at h3
  exact h3

theorem Axioms.root_length_eq (hC : C.Axioms) {y b c : List α} (hb : b ∈ C.Root)
    (hc : c ∈ C.Root) (hyb : FracPower b y) (hyc : FracPower c y)
    (hlen : (C.τ + 1) * b.length ≤ y.length) : c.length = b.length := by
  have hbp := hC.root_primitive b hb
  have hcp := hC.root_primitive c hc
  have hbl := hbp.length_pos
  have hcl := hcp.length_pos
  have e : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  rcases Nat.lt_or_ge (C.τ * b.length) c.length with hbig | hsmall
  ·
    exfalso
    obtain ⟨ρ, hρ⟩ := hyb.letters
    obtain ⟨r, hr⟩ := hyc.letters
    have hl : (List.replicate C.τ (b.rotate ρ)).flatten.length = C.τ * b.length := by
      rw [length_flatten_replicate, List.length_rotate]
    have hpre : (List.replicate C.τ (b.rotate ρ)).flatten <+: c.rotate r := by
      refine prefix_of_getElem? ?_ ?_
      · rw [hl, List.length_rotate]
        omega
      · intro i hi
        have hi' : i < C.τ * b.length := by
          rw [hl] at hi
          exact hi
        have hiy : i < y.length := by omega
        have hic : i < (c.rotate r).length := by
          rw [List.length_rotate]
          omega
        rw [List.getElem?_eq_getElem hi, ← pw_of_lt hic, pw_rotate hcl, ← hr i hiy, hρ i hiy,
          ← pw_rotate hbl]
        exact (getElem?_flatten_replicate _ i (List.getElem?_eq_getElem hi)).symm
    exact hC.cor_4_6 (b.rotate ρ) (hC.root_rotate b hb ρ) (c.rotate r) (hC.root_rotate c hc r)
      hpre.isInfix
  · obtain ⟨k, hk⟩ := common_frac_power hbp hcp hyb hyc (by omega)
    rw [hk, List.length_rotate]

end RankCtx

end BurnsideOdd
end

-- BurnsideOdd/Tower
section
-- Modified for the 253 project, Dec 2026. See CHANGES.md. GPL-3.0-only.






namespace BurnsideOdd

abbrev Wd (m : ℕ) : Type := List (Fin m × Bool)

theorem rk_mono {i j : ℕ} {R : ℕ∞} (h : i ≤ j) (hj : (j : ℕ∞) ≤ R) : (i : ℕ∞) ≤ R :=
  le_trans (ENat.natCast_le_natCast.mpr h) hj

theorem rk_pred {i : ℕ} {R : ℕ∞} (h : ((i + 1 : ℕ) : ℕ∞) ≤ R) : (i : ℕ∞) ≤ R :=
  rk_mono (Nat.le_succ i) h

theorem rk_add_left {i k : ℕ} {R : ℕ∞} (h : ((i + k : ℕ) : ℕ∞) ≤ R) : (i : ℕ∞) ≤ R :=
  rk_mono (Nat.le_add_right i k) h

theorem rk_top (i : ℕ) : (i : ℕ∞) ≤ ⊤ := le_top

def relN {m : ℕ} (Rel : ℕ → Set (Wd m)) (i : ℕ) : Subgroup (FreeGroup (Fin m)) :=
  Subgroup.normalClosure (FreeGroup.mk '' {w | ∃ j, j ≤ i ∧ w ∈ Rel j})

def FreeMod {m : ℕ} (n : ℕ) (Rel : ℕ → Set (Wd m)) (α i : ℕ) (A : Wd m) : Prop :=
  FreeGroup.IsReduced A ∧ ∀ a : Wd m, Primitive a →
    (∀ j, 1 ≤ j → j ≤ i → (List.replicate n a).flatten ∉ Rel j) →
    ¬ (List.replicate α a).flatten <:+: A

def CanTriAt {m : ℕ} (n τ : ℕ) (Rel : ℕ → Set (Wd m)) (i k : ℕ) (D₁ D₂ D₃ : Wd m) : Prop :=
  FreeMod n Rel τ k D₁ ∧ FreeMod n Rel τ k D₂ ∧ FreeMod n Rel τ k D₃ ∧
    FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹ ∈ relN Rel i

structure Dec10 (m : ℕ) where
  A' : Wd m
  D₁ : Wd m
  D₂ : Wd m
  D₃ : Wd m
  B' : Wd m
  X : Wd m

def Dec10.Holds {m : ℕ} (d : Dec10 m) (n τ δ : ℕ) (Rel : ℕ → Set (Wd m))
    (c : Wd m → Wd m) (i : ℕ) (A B : Wd m) : Prop :=
  CanTriAt n τ Rel i (i + δ) d.D₁ d.D₂ d.D₃ ∧ A = d.A' ++ d.D₁ ++ d.X ∧
    B = FreeGroup.invRev d.X ++ d.D₂ ++ d.B' ∧
    FreeGroup.reduce (A ++ B) = (d.A' ++ d.D₁) ++ (d.D₂ ++ d.B') ∧
    c (A ++ B) = d.A' ++ d.D₃ ++ d.B'

def Dec10.Refines {m : ℕ} (d e : Dec10 m) : Prop :=
  d.A' <+: e.A' ∧ d.B' <:+ e.B' ∧ (d.D₁ = e.D₁ → d.D₂ = e.D₂ → d.D₃ = e.D₃)

structure Tower (m n τ δ : ℕ) (R : ℕ∞) where
  Rel : ℕ → Set (Wd m)
  Can : ℕ → Set (Wd m)
  can : ℕ → Wd m → Wd m
  can_zero : ∀ A, can 0 A = FreeGroup.reduce A
  can_succ : ∀ i, ((i + 1 : ℕ) : ℕ∞) ≤ R → ∀ A, can (i + 1) A = can (i + 1) (can i A)
  ih1_zero : Can 0 = Set.range (can 0)
  ih1 : ∀ i, ((i + 1 : ℕ) : ℕ∞) ≤ R → Can (i + 1) = can (i + 1) '' Can i
  ih2 : ∀ i, ((i + 1 : ℕ) : ℕ∞) ≤ R → Can (i + 1) ⊆ Can i
  ih3_zero : Rel 0 = {[]}
  ih3_pow : ∀ i : ℕ, (i : ℕ∞) ≤ R → 1 ≤ i → ∀ w ∈ Rel i, ∃ a : Wd m, Primitive a ∧
    FreeGroup.IsReduced (a ++ a) ∧ w = (List.replicate n a).flatten
  ih3_shift : ∀ i : ℕ, (i : ℕ∞) ≤ R → ∀ w ∈ Rel i, ∀ k, w.rotate k ∈ Rel i
  ih3_inv : ∀ i : ℕ, (i : ℕ∞) ≤ R → ∀ w ∈ Rel i, FreeGroup.invRev w ∈ Rel i
  ih3_disj : ∀ i j : ℕ, (i : ℕ∞) ≤ R → (j : ℕ∞) ≤ R → i ≠ j → Disjoint (Rel i) (Rel j)
  ih4 : ∀ i, ((i + 1 : ℕ) : ℕ∞) ≤ R → ∀ A, A ∈ Can i →
    (∀ a u : Wd m, (List.replicate n a).flatten ∈ Rel (i + 1) → FracPower a u → u <:+: A →
      2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) → A ∈ Can (i + 1)
  ih6 : ∀ i : ℕ, (i : ℕ∞) ≤ R → ∀ A, A ∈ Can i → can i A = A
  ih8 : ∀ i : ℕ, (i : ℕ∞) ≤ R → ∀ A B,
    (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN Rel i ↔ can i A = can i B
  dec : ℕ → Wd m → Wd m → Dec10 m
  ih10 : ∀ i : ℕ, (i : ℕ∞) ≤ R → ∀ A B, A ∈ Can i → B ∈ Can i →
    (dec i A B).Holds n τ δ Rel (can i) i A B

namespace Tower

variable {m n τ δ : ℕ} {R : ℕ∞}

def restrict (T : Tower m n τ δ R) {R' : ℕ∞} (h : R' ≤ R) : Tower m n τ δ R' where
  Rel := T.Rel
  Can := T.Can
  can := T.can
  can_zero := T.can_zero
  can_succ := fun i hi => T.can_succ i (hi.trans h)
  ih1_zero := T.ih1_zero
  ih1 := fun i hi => T.ih1 i (hi.trans h)
  ih2 := fun i hi => T.ih2 i (hi.trans h)
  ih3_zero := T.ih3_zero
  ih3_pow := fun i hi => T.ih3_pow i (hi.trans h)
  ih3_shift := fun i hi => T.ih3_shift i (hi.trans h)
  ih3_inv := fun i hi => T.ih3_inv i (hi.trans h)
  ih3_disj := fun i j hi hj => T.ih3_disj i j (hi.trans h) (hj.trans h)
  ih4 := fun i hi => T.ih4 i (hi.trans h)
  ih6 := fun i hi => T.ih6 i (hi.trans h)
  ih8 := fun i hi => T.ih8 i (hi.trans h)
  dec := T.dec
  ih10 := fun i hi => T.ih10 i (hi.trans h)

def N (T : Tower m n τ δ R) (i : ℕ) : Subgroup (FreeGroup (Fin m)) := relN T.Rel i

instance (T : Tower m n τ δ R) (i : ℕ) : (T.N i).Normal := by
  unfold Tower.N relN
  infer_instance

theorem N_mono (T : Tower m n τ δ R) {i j : ℕ} (h : i ≤ j) : T.N i ≤ T.N j := by
  apply Subgroup.normalClosure_mono
  apply Set.image_mono
  rintro w ⟨k, hk, hw⟩
  exact ⟨k, hk.trans h, hw⟩

def K (T : Tower m n τ δ R) : Subgroup (FreeGroup (Fin m)) where
  carrier := {x | ∃ r, x ∈ T.N r}
  mul_mem' := by
    rintro x y ⟨r, hx⟩ ⟨s, hy⟩
    exact ⟨max r s, mul_mem (T.N_mono (Nat.le_max_left r s) hx)
      (T.N_mono (Nat.le_max_right r s) hy)⟩
  one_mem' := ⟨0, one_mem _⟩
  inv_mem' := by
    rintro x ⟨r, hx⟩
    exact ⟨r, inv_mem hx⟩

instance (T : Tower m n τ δ R) : (T.K).Normal :=
  ⟨fun x hx g => by
    obtain ⟨r, hr⟩ := hx
    exact ⟨r, Subgroup.Normal.conj_mem inferInstance x hr g⟩⟩

def Tri (T : Tower m n τ δ R) (i : ℕ) (D₁ D₂ D₃ : Wd m) : Prop :=
  CanTriAt n τ T.Rel i (i + δ) D₁ D₂ D₃

def IH3At (T : Tower m n τ δ R) (r : ℕ) : Prop :=
  (∀ w ∈ T.Rel r, ∃ a : Wd m, Primitive a ∧ FreeGroup.IsReduced (a ++ a) ∧
      w = (List.replicate n a).flatten) ∧
    (∀ w ∈ T.Rel r, ∀ k, w.rotate k ∈ T.Rel r) ∧
    (∀ w ∈ T.Rel r, FreeGroup.invRev w ∈ T.Rel r) ∧
    (∀ j, j < r → Disjoint (T.Rel j) (T.Rel r))

theorem ih3At (T : Tower m n τ δ R) {r : ℕ} (hr : 1 ≤ r) (hR : (r : ℕ∞) ≤ R) : T.IH3At r :=
  ⟨T.ih3_pow r hR hr, T.ih3_shift r hR, T.ih3_inv r hR,
    fun j hj => T.ih3_disj j r (rk_mono (Nat.le_of_lt hj) hR) hR (Nat.ne_of_lt hj)⟩

theorem can_mem (T : Tower m n τ δ R) : ∀ i : ℕ, (i : ℕ∞) ≤ R → ∀ A, T.can i A ∈ T.Can i := by
  intro i
  induction i with
  | zero =>
    intro _ A
    rw [T.ih1_zero]
    exact ⟨A, rfl⟩
  | succ i ih =>
    intro hi A
    rw [T.can_succ i hi, T.ih1 i hi]
    exact ⟨T.can i A, ih (rk_pred hi) A, rfl⟩

theorem can_can (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (A : Wd m) :
    T.can i (T.can i A) = T.can i A :=
  T.ih6 i hi _ (T.can_mem i hi A)

theorem can_equiv (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (A : Wd m) :
    (FreeGroup.mk A)⁻¹ * FreeGroup.mk (T.can i A) ∈ T.N i :=
  (T.ih8 i hi A (T.can i A)).mpr (T.can_can hi A).symm

theorem can_mono_mem (T : Tower m n τ δ R) {A : Wd m} {i j : ℕ} (h : i ≤ j)
    (hj : (j : ℕ∞) ≤ R) (hA : A ∈ T.Can j) : A ∈ T.Can i := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    rw [e]
    exact hA
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h1 | h1
    · exact ih (by omega) (rk_pred hj) (T.ih2 j hj hA)
    · have e : i = j + 1 := by omega
      rw [e]
      exact hA

theorem can_append_left (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (A B : Wd m) :
    T.can i (T.can i A ++ B) = T.can i (A ++ B) := by
  apply (T.ih8 i hi _ _).mp
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  have h := T.can_equiv hi A
  have h2 : (FreeGroup.mk (T.can i A) * FreeGroup.mk B)⁻¹ * (FreeGroup.mk A * FreeGroup.mk B) =
      (FreeGroup.mk B)⁻¹ * ((FreeGroup.mk A)⁻¹ * FreeGroup.mk (T.can i A))⁻¹ *
        (FreeGroup.mk B)⁻¹⁻¹ := by
    group
  rw [h2]
  exact Subgroup.Normal.conj_mem inferInstance _ (inv_mem h) _

theorem ih10_exists (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A B : Wd m}
    (hA : A ∈ T.Can i) (hB : B ∈ T.Can i) :
    ∃ A' D₁ D₂ D₃ B' X : Wd m, T.Tri i D₁ D₂ D₃ ∧ A = A' ++ D₁ ++ X ∧
      B = FreeGroup.invRev X ++ D₂ ++ B' ∧
      FreeGroup.reduce (A ++ B) = (A' ++ D₁) ++ (D₂ ++ B') ∧
      T.can i (A ++ B) = A' ++ D₃ ++ B' :=
  ⟨_, _, _, _, _, _, T.ih10 i hi A B hA hB⟩

end Tower

theorem Dec10.length_X {m n τ δ : ℕ} {Rel : ℕ → Set (Wd m)} {c : Wd m → Wd m} {i : ℕ}
    {A B : Wd m} {d : Dec10 m} (h : d.Holds n τ δ Rel c i A B) :
    2 * d.X.length + (FreeGroup.reduce (A ++ B)).length = A.length + B.length := by
  obtain ⟨-, hAe, hBe, hred, -⟩ := h
  have h1 := congrArg List.length hAe
  have h2 := congrArg List.length hBe
  have h3 := congrArg List.length hred
  simp only [List.length_append, FreeGroup.invRev_length] at h1 h2 h3
  omega

namespace Tower

variable {m n τ δ : ℕ} {R : ℕ∞}

theorem fracPower_cube {α : Type*} {a u : List α} (ha : 0 < a.length) (hf : FracPower a u)
    (hu : 3 * a.length ≤ u.length) : ∃ d : List α, d ≠ [] ∧ (d ++ d ++ d) <:+: u := by
  obtain ⟨r, hr⟩ := hf.letters
  obtain ⟨d, hd⟩ : ∃ d, d = a.rotate r := ⟨_, rfl⟩
  have hl' : d.length = a.length := by rw [hd, List.length_rotate]
  obtain ⟨w, hw⟩ : ∃ w, w = u.take (3 * a.length) := ⟨_, rfl⟩
  have hwl : w.length = 3 * a.length := by
    rw [hw, List.length_take]
    omega
  have hpre : w <+: (List.replicate w.length d).flatten := by
    refine prefix_pow_of_letters (by rw [hl']; exact ha) (fun i hi => ?_)
    have h3 := hr i (by omega)
    have h4 : w[i]? = u[i]? := by
      rw [hw]
      exact getElem?_take_lt u (by omega) hu
    rw [h4, h3, hd, pw_rotate ha]
  have hp1 : (List.replicate 3 d).flatten <+: (List.replicate w.length d).flatten := by
    obtain ⟨e, he⟩ : ∃ e, w.length = 3 + e := ⟨w.length - 3, by omega⟩
    rw [he, flatten_replicate_add 3 e]
    exact List.prefix_append _ _
  have hlen : w.length = (List.replicate 3 d).flatten.length := by
    rw [length_flatten_replicate, hl', hwl]
  have hw3 : w = (List.replicate 3 d).flatten :=
    (List.prefix_of_prefix_length_le hpre hp1 (Nat.le_of_eq hlen)).eq_of_length hlen
  refine ⟨d, ?_, ?_⟩
  · intro e
    rw [e] at hl'
    simp only [List.length_nil] at hl'
    omega
  · have e3 : d ++ d ++ d = (List.replicate 3 d).flatten := by
      simp [List.replicate_succ]
    have i1 : w <:+: u := by
      rw [hw]
      exact (List.take_prefix _ _).isInfix
    rw [e3, ← hw3]
    exact i1

theorem mem_can_of_cubeFree (T : Tower m n τ δ R) (hn : 10 * τ + 10 ≤ n) {A : Wd m}
    (hr : FreeGroup.IsReduced A) (hc : CubeFree A) : ∀ i : ℕ, (i : ℕ∞) ≤ R → A ∈ T.Can i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [T.ih1_zero]
    exact ⟨A, by rw [T.can_zero, hr.reduce_eq]⟩
  | succ i ih =>
    intro hi
    apply T.ih4 i hi A (ih (rk_pred hi))
    intro a u _ hf hu
    by_cases ha : a.length = 0
    · obtain ⟨k, hk⟩ := hf
      have h1 := hk.length_le
      rw [length_flatten_replicate, ha] at h1
      rw [ha]
      omega
    · by_contra hcon
      have h1 : (10 * τ + 10) * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hn
      have e1 : (10 * τ + 10) * a.length = (10 * τ + 4) * a.length + 6 * a.length := by ring
      obtain ⟨d, hd, hd3⟩ := fracPower_cube (by omega) hf (by omega)
      exact hc d hd (hd3.trans hu)

def posWord (hm : 2 ≤ m) (w : List Bool) : Wd m :=
  w.map (fun b => ((if b then (⟨1, by omega⟩ : Fin m) else ⟨0, by omega⟩), true))

theorem posWord_injective (hm : 2 ≤ m) : Function.Injective (posWord (m := m) hm) := by
  apply List.map_injective_iff.mpr
  intro b c h
  have h1 := congrArg (fun p : Fin m × Bool => p.1.val) h
  cases b <;> cases c <;> simp at h1 <;> rfl

theorem posWord_isReduced (hm : 2 ≤ m) (w : List Bool) :
    FreeGroup.IsReduced (posWord (m := m) hm w) := by
  induction w with
  | nil => exact FreeGroup.IsReduced.nil
  | cons b w ih =>
    cases w with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons c w =>
      have e : posWord (m := m) hm (b :: c :: w) =
          ((if b then (⟨1, by omega⟩ : Fin m) else ⟨0, by omega⟩), true) ::
            ((if c then (⟨1, by omega⟩ : Fin m) else ⟨0, by omega⟩), true) ::
              posWord (m := m) hm w := rfl
      rw [e, FreeGroup.isReduced_cons_cons]
      exact ⟨fun _ => rfl, ih⟩

theorem posWord_cubeFree (hm : 2 ≤ m) {w : List Bool} (h : CubeFree w) :
    CubeFree (posWord (m := m) hm w) := by
  rintro u hu ⟨s, t, hst⟩
  have h1 : List.map (fun b => ((if b then (⟨1, by omega⟩ : Fin m) else ⟨0, by omega⟩), true)) w =
      s ++ (u ++ u ++ u) ++ t := hst.symm
  obtain ⟨w₁, t', hw, hw₁, -⟩ := List.map_eq_append_iff.mp h1
  obtain ⟨s', w₂, hw', -, hw₂⟩ := List.map_eq_append_iff.mp hw₁
  obtain ⟨w₃, u₃, hw'', hw₃, hu₃⟩ := List.map_eq_append_iff.mp hw₂
  obtain ⟨u₁, u₂, hw''', hu₁, hu₂⟩ := List.map_eq_append_iff.mp hw₃
  have inj := posWord_injective (m := m) hm
  have e12 : u₁ = u₂ := inj (hu₁.trans hu₂.symm)
  have eUpper : u₁ = u₃ := inj (hu₁.trans hu₃.symm)
  have hne : u₁ ≠ [] := by
    intro e
    rw [e] at hu₁
    exact hu (by simpa using hu₁.symm)
  apply h u₁ hne
  refine ⟨s', t', ?_⟩
  rw [hw, hw', hw'', hw''', ← e12, ← eUpper]

theorem infinite_burnside (T : Tower m n τ δ ⊤) (hm : 2 ≤ m) (hn : 10 * τ + 10 ≤ n)
    (h86 : ∀ w : FreeGroup (Fin m), ∃ r, w ^ n ∈ T.N r) : Infinite (Burnside m n) := by
  apply Infinite.of_injective
    (fun k : ℕ => (QuotientGroup.mk (FreeGroup.mk (posWord (m := m) hm (tmWord k))) :
      Burnside m n))
  intro k l h
  have h1 : (FreeGroup.mk (posWord (m := m) hm (tmWord k)))⁻¹ *
      FreeGroup.mk (posWord (m := m) hm (tmWord l)) ∈ Subgroup.normalClosure (powers m n) :=
    QuotientGroup.eq.mp h
  have hle : Subgroup.normalClosure (powers m n) ≤ T.K := by
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨x, rfl⟩
    exact h86 x
  obtain ⟨r, hr⟩ := hle h1
  have h2 := (T.ih8 r le_top _ _).mp hr
  have hk := T.mem_can_of_cubeFree hn (posWord_isReduced hm (tmWord k))
    (posWord_cubeFree hm (tmWord_cubeFree k)) r le_top
  have hl := T.mem_can_of_cubeFree hn (posWord_isReduced hm (tmWord l))
    (posWord_cubeFree hm (tmWord_cubeFree l)) r le_top
  rw [T.ih6 r le_top _ hk, T.ih6 r le_top _ hl] at h2
  have h3 := posWord_injective hm h2
  have h4 := congrArg List.length h3
  simpa [tmWord_length] using h4

end Tower

end BurnsideOdd
end

-- BurnsideOdd/Corresponding
section
namespace BurnsideOdd

variable {α : Type*}

theorem getElem?_pow_append_prefix {c₀ D : List α} {M : ℕ} (N : ℕ)
    (hD : D <+: (List.replicate M c₀).flatten) {j : ℕ}
    (hj : j < N * c₀.length + D.length) :
    ((List.replicate N c₀).flatten ++ D)[j]? = pw c₀ j := by
  rcases Nat.lt_or_ge j (N * c₀.length) with h | h
  · have hlt : j < (List.replicate N c₀).flatten.length := by
      rw [length_flatten_replicate]
      exact h
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    exact (getElem?_flatten_replicate N j (List.getElem?_eq_getElem hlt)).symm
  · have hge : (List.replicate N c₀).flatten.length ≤ j := by
      rw [length_flatten_replicate]
      exact h
    have h2 : j - N * c₀.length < D.length := by omega
    have e := periodic_add_mul (x := pw c₀) (pw_add_length c₀) (j - N * c₀.length) N
    rw [show j - N * c₀.length + N * c₀.length = j by omega] at e
    rw [List.getElem?_append_right hge, length_flatten_replicate,
      List.getElem?_eq_getElem h2, ← pw_eq_of_prefix hD h2, e]

theorem suffix_of_getElem? {x G : List α} (hlen : x.length ≤ G.length)
    (h : ∀ i, i < x.length → x[i]? = G[G.length - x.length + i]?) : x <:+ G := by
  have hpre : x <+: G.drop (G.length - x.length) := by
    refine prefix_of_getElem? ?_ ?_
    · rw [List.length_drop]
      omega
    · intro i hi
      rw [h i hi, List.getElem?_drop]
  have hl : x.length = (G.drop (G.length - x.length)).length := by
    rw [List.length_drop]
    omega
  have e := List.IsPrefix.eq_of_length hpre hl
  rw [e]
  exact List.drop_suffix _ _

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.influence_b_left (hC : C.Axioms) {P z' X₀ X₁ q Y D a b : List α}
    (hmax : C.MaxOcc P (z' ++ X₀ ++ X₁) (q ++ Y)) (hq : q ≠ [])
    (hD : C.Side D) (hX₀ : X₀ <:+: D)
    (hb : b ∈ C.Root) (hz : FracPower b (z' ++ X₀ ++ X₁))
    (ha : a ∈ C.Root) (hu : FracPower a (X₁ ++ q)) :
    X₀.length + X₁.length < C.S * b.length + (C.τ + 1) * b.length := by
  have i1 : X₀ <:+: z' ++ X₀ ++ X₁ := ⟨z', X₁, rfl⟩
  obtain ⟨nz, hnz⟩ := hz
  have h1 := hC.runs hD hb (⟨nz, i1.trans hnz⟩ : FracPower b X₀) hX₀
  have h2 := (hC.overlap_lt hmax hq hb ⟨nz, hnz⟩ ha hu).2
  have h3 : (C.τ + 1) * min b.length a.length ≤ (C.τ + 1) * b.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  omega

theorem Axioms.no_left_extension (hC : C.Axioms) {P₀ x z' X S b : List α}
    (hmax : C.MaxOcc (P₀ ++ x) (z' ++ X) S) (hb : b ∈ C.Root)
    (hz : FracPower b (z' ++ X)) (hlen : (C.τ + 1) * b.length ≤ z'.length)
    (hfr : C.IsFrac (x ++ z')) : x = [] := by
  by_contra hx
  obtain ⟨c, hc, hxc⟩ := hfr
  have h := (hC.overlap_lt_left hmax hx hb hz hc hxc).2
  have h3 : (C.τ + 1) * min b.length c.length ≤ (C.τ + 1) * b.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  omega

theorem Axioms.phase (hC : C.Axioms) {c₀ c x v' : List α} {d ρ : ℕ}
    (hc₀ : c₀ ∈ C.Root) (hlenc : c.length = c₀.length)
    (hv : ∀ i, i < v'.length → v'[i]? = pw c₀ (d + i))
    (hxv : ∀ i, i < (x ++ v').length → (x ++ v')[i]? = pw c (ρ + i))
    (hlen : c₀.length ≤ v'.length) :
    ∀ i, i < x.length →
      x[i]? = pw c₀ (d + (x.length * c₀.length - x.length + i)) := by
  have hm := (hC.root_primitive c₀ hc₀).length_pos
  have hfg0 : ∀ i, i < v'.length → pw c (ρ + x.length + i) = pw c₀ (d + i) := by
    intro i hi
    have h1 : x.length ≤ x.length + i := by omega
    have h2 : x.length + i < (x ++ v').length := by
      rw [List.length_append]
      omega
    have e := hxv (x.length + i) h2
    rw [List.getElem?_append_right h1, Nat.add_sub_cancel_left, hv i hi] at e
    rw [Nat.add_assoc, ← e]
  have hpf : ∀ i, pw c (ρ + x.length + (i + c₀.length)) = pw c (ρ + x.length + i) := by
    intro i
    rw [← Nat.add_assoc, ← hlenc, pw_add_length]
  have hpg : ∀ i, pw c₀ (d + (i + c₀.length)) = pw c₀ (d + i) := by
    intro i
    rw [← Nat.add_assoc, pw_add_length]
  have hfg : ∀ i, pw c (ρ + x.length + i) = pw c₀ (d + i) := by
    intro i
    have e1 : pw c (ρ + x.length + i) = pw c (ρ + x.length + i % c₀.length) :=
      periodic_mod (x := fun j => pw c (ρ + x.length + j)) hpf i
    have e2 : pw c₀ (d + i) = pw c₀ (d + i % c₀.length) :=
      periodic_mod (x := fun j => pw c₀ (d + j)) hpg i
    have hlt : i % c₀.length < v'.length := by
      have := Nat.mod_lt i hm
      omega
    rw [e1, e2]
    exact hfg0 _ hlt
  intro i hi
  have hge : x.length ≤ x.length * c₀.length := Nat.le_mul_of_pos_right _ hm
  have h2 : i < (x ++ v').length := by
    rw [List.length_append]
    omega
  have e1 := hxv i h2
  rw [List.getElem?_append_left hi] at e1
  have e2 := periodic_add_mul (x := pw c) (pw_add_length c) (ρ + i) x.length
  have e3 := hfg (x.length * c₀.length - x.length + i)
  have e4 : ρ + x.length + (x.length * c₀.length - x.length + i) =
      ρ + i + x.length * c.length := by
    rw [hlenc]
    omega
  rw [e4, e2] at e3
  rw [e1, e3]

theorem Axioms.no_swallow (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v) (h1 : C.τ * a.length ≤ u.length)
    (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {x : List α}
    (hx1 : x <:+ L' ++ D₃) (hfr : C.IsFrac (x ++ v')) :
    x.length < C.S * a.length := by
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hm := (hC.root_primitive _ hc₀).length_pos
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hD₂v : D₂ <+: v := ⟨v' ++ E₁, by rw [T.hv, List.append_assoc]⟩
  have hD₂ : D₂ <+: (List.replicate C.n (winv C.inv a)).flatten := hD₂v.trans hvb
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hvl : ∀ i, i < v'.length → v'[i]? = pw (winv C.inv a) (D₂.length + i) := by
    intro i hi
    have hj : D₂.length + i < v.length := by
      rw [T.length_v]
      omega
    have h1' : D₂.length + i < (D₂ ++ v').length := by
      rw [List.length_append]
      omega
    have h2' : D₂.length ≤ D₂.length + i := by omega
    have e : v[D₂.length + i]? = v'[i]? := by
      rw [T.hv, List.getElem?_append_left h1', List.getElem?_append_right h2',
        Nat.add_sub_cancel_left]
    rw [← e, List.getElem?_eq_getElem hj, ← pw_eq_of_prefix hvb hj]
  obtain ⟨c, hc, hxc⟩ := hfr
  have hcv' : FracPower c v' := by
    obtain ⟨m, hm'⟩ := hxc
    have i1 : v' <:+: x ++ v' := ⟨x, [], by simp⟩
    exact ⟨m, i1.trans hm'⟩
  have hv'c₀ : (C.τ + 1) * (winv C.inv a).length ≤ v'.length := by
    rw [hc₀l]
    exact hv'
  have hlenc : c.length = (winv C.inv a).length :=
    hC.root_length_eq hc₀ hc hfv' hcv' hv'c₀
  obtain ⟨ρ, hρ⟩ := hxc.letters
  have hle : (winv C.inv a).length ≤ v'.length := by
    have h3 : (winv C.inv a).length ≤ (C.τ + 1) * (winv C.inv a).length :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hph := hC.phase hc₀ hlenc hvl hρ hle
  have hge : x.length ≤ x.length * (winv C.inv a).length := Nat.le_mul_of_pos_right _ hm
  have hGl : ((List.replicate x.length (winv C.inv a)).flatten ++ D₂).length =
      x.length * (winv C.inv a).length + D₂.length := by
    rw [List.length_append, length_flatten_replicate]
  have hx2 : x <:+ (List.replicate x.length (winv C.inv a)).flatten ++ D₂ := by
    refine suffix_of_getElem? ?_ ?_
    · rw [hGl]
      omega
    · intro i hi
      have hj : x.length * (winv C.inv a).length + D₂.length - x.length + i <
          x.length * (winv C.inv a).length + D₂.length := by omega
      rw [hGl, getElem?_pow_append_prefix x.length hD₂ hj, hph i hi,
        show D₂.length + (x.length * (winv C.inv a).length - x.length + i) =
          x.length * (winv C.inv a).length + D₂.length - x.length + i by omega]
  exact hC.cost_left ha hA hmax hv h1 h2 T hx1 hx2

theorem Axioms.influence_b_right (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P z' Y S' b : List α}
    (hL' : L' = P ++ z') (hB : D₃ ++ v' ++ E₃ ++ R' = Y ++ S')
    (hM : C.MaxOcc P (z' ++ Y) S') (hb : b ∈ C.Root) (hMb : FracPower b (z' ++ Y))
    (hz' : C.S * b.length ≤ z'.length) :
    Y.length < C.S * b.length + (C.τ + 1) * b.length := by
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hv'c₀ : (C.τ + 1) * (winv C.inv a).length ≤ v'.length := by
    rw [hc₀l]
    exact hv'
  obtain ⟨nb, hnb⟩ := hMb
  have hswallow : ∀ cs, Y = D₃ ++ (v' ++ cs) → False := by
    intro cs hY
    have hinf : z' ++ D₃ ++ v' <:+: z' ++ Y := ⟨[], cs, by rw [hY]; simp⟩
    have i2 : v' <:+: z' ++ D₃ ++ v' := ⟨z' ++ D₃, [], by simp⟩
    have hfrb : FracPower b (z' ++ D₃ ++ v') := ⟨nb, hinf.trans hnb⟩
    have hv'b : FracPower b v' := ⟨nb, (i2.trans hinf).trans hnb⟩
    have hbl : b.length = (winv C.inv a).length :=
      hC.root_length_eq hc₀ hb hfv' hv'b hv'c₀
    have hx1 : z' ++ D₃ <:+ L' ++ D₃ := ⟨P, by rw [hL']; simp⟩
    have h3 := hC.no_swallow ha hA hmax hv h1 h2 T hv' hx1 ⟨b, hb, hfrb⟩
    rw [List.length_append] at h3
    rw [hbl, hc₀l] at hz'
    omega
  rw [List.append_assoc, List.append_assoc] at hB
  rcases List.append_eq_append_iff.mp hB with ⟨as, hY, hrest⟩ | ⟨bs, hD, -⟩
  · have hD₃M : D₃ <:+: z' ++ Y := ⟨z', as, by rw [hY]; simp⟩
    have hD₃len := hC.runs T.side_D₃ hb (⟨nb, hD₃M.trans hnb⟩ : FracPower b D₃)
      ⟨[], [], by simp⟩
    rcases List.append_eq_append_iff.mp hrest with ⟨cs, has, -⟩ | ⟨ds, hv'eq, hS'⟩
    · exact (hswallow cs (by rw [hY, has])).elim
    · by_cases hds : ds = []
      · exfalso
        apply hswallow []
        rw [hY, List.append_nil, hv'eq, hds, List.append_nil]
      · have hM' : C.MaxOcc P ((z' ++ D₃) ++ as) (ds ++ (E₃ ++ R')) := by
          rw [List.append_assoc, ← hY, ← hS']
          exact hM
        have hMb' : FracPower b ((z' ++ D₃) ++ as) := by
          rw [List.append_assoc, ← hY]
          exact ⟨nb, hnb⟩
        have hvo : FracPower (winv C.inv a) (as ++ ds) := by
          rw [← hv'eq]
          exact hfv'
        have h3 := (hC.overlap_lt hM' hds hb hMb' hc₀ hvo).2
        have h4 : (C.τ + 1) * min b.length (winv C.inv a).length ≤ (C.τ + 1) * b.length :=
          Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
        have hYl : Y.length = D₃.length + as.length := by rw [hY, List.length_append]
        omega
  · have hYD : Y <:+: D₃ := ⟨[], bs, by rw [hD]; simp⟩
    have hYM : Y <:+: z' ++ Y := ⟨z', [], by simp⟩
    have h3 := hC.runs T.side_D₃ hb (⟨nb, hYM.trans hnb⟩ : FracPower b Y) hYD
    omega

end RankCtx

end BurnsideOdd
end

-- BurnsideOdd/Lemma515
section
namespace BurnsideOdd

variable {α : Type*}

namespace L515

def CycRed (inv : α → α) (a : List α) : Prop :=
  ∀ (i : ℕ) (x y : α), (a ++ a)[i]? = some x → (a ++ a)[i + 1]? = some y → y ≠ inv x

def PwRed (inv : α → α) (a : List α) : Prop :=
  ∀ (i : ℕ) (x y : α), pw a i = some x → pw a (i + 1) = some y → y ≠ inv x

theorem pw_eq_some {a : List α} (h : 0 < a.length) (i : ℕ) :
    pw a i = some (a[i % a.length]'(Nat.mod_lt i h)) := by
  unfold pw
  exact List.getElem?_eq_getElem (Nat.mod_lt i h)

theorem getElem?_pow {a : List α} {n i : ℕ} (hi : i < n * a.length) :
    (List.replicate n a).flatten[i]? = pw a i := by
  have hlt : i < (List.replicate n a).flatten.length := by
    rw [length_flatten_replicate]
    exact hi
  have h := List.getElem?_eq_getElem hlt
  exact h.trans (getElem?_flatten_replicate n i h).symm

theorem PwRed.of_cycRed {inv : α → α} {a : List α} (h : CycRed inv a) : PwRed inv a := by
  intro i x y hx hy
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · have ha : a = [] := List.length_eq_zero_iff.mp h0
    subst ha
    simp [pw] at hx
  · have hj : i % a.length < a.length := Nat.mod_lt i hpos
    have e1 : pw a i = pw a (i % a.length) := periodic_mod (pw_add_length a) i
    have e2 : pw a (i + 1) = pw a (i % a.length + 1) := by
      have hi : i + 1 = i % a.length + 1 + (i / a.length) * a.length := by
        have := Nat.mod_add_div i a.length
        rw [Nat.mul_comm] at this
        omega
      rw [hi]
      exact periodic_add_mul (pw_add_length a) _ _
    rw [e1, pw_of_lt hj] at hx
    rw [e2] at hy
    apply h (i % a.length) x y
    · rw [List.getElem?_append_left hj]
      exact hx
    · rcases Nat.lt_or_ge (i % a.length + 1) a.length with h1 | h1
      · rw [List.getElem?_append_left h1, ← pw_of_lt h1]
        exact hy
      · have h2 : i % a.length + 1 = a.length := by omega
        have e3 : pw a a.length = pw a 0 := by
          have := pw_add_length a 0
          rw [Nat.zero_add] at this
          exact this
        rw [h2, e3, pw_of_lt hpos] at hy
        rw [h2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        exact hy

theorem PwRed.rotate {inv : α → α} {a : List α} (h : PwRed inv a) (k : ℕ) :
    PwRed inv (a.rotate k) := by
  intro i x y hx hy
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · have ha : a = [] := List.length_eq_zero_iff.mp h0
    subst ha
    simp [pw] at hx
  · rw [pw_rotate hpos] at hx
    rw [pw_rotate hpos, ← Nat.add_assoc] at hy
    exact h (k + i) x y hx hy

theorem pow_rotate {a : List α} (hpos : 0 < a.length) (n k : ℕ) :
    ((List.replicate n a).flatten).rotate k = (List.replicate n (a.rotate k)).flatten := by
  apply List.ext_getElem?
  intro i
  have hlen : (List.replicate n a).flatten.length = n * a.length :=
    length_flatten_replicate n a
  rcases Nat.lt_or_ge i (n * a.length) with hi | hi
  · have hi1 : i < (List.replicate n a).flatten.length := by
      rw [hlen]
      exact hi
    have hi2 : i < n * (a.rotate k).length := by
      rw [List.length_rotate]
      exact hi
    have hmod : (i + k) % (n * a.length) < n * a.length := Nat.mod_lt _ (by omega)
    rw [List.getElem?_rotate hi1, hlen, getElem?_pow hmod, getElem?_pow hi2, pw_rotate hpos]
    unfold pw
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left a.length n), Nat.add_comm i k]
  · have h1 : ((List.replicate n a).flatten.rotate k).length ≤ i := by
      rw [List.length_rotate, hlen]
      exact hi
    have h2 : (List.replicate n (a.rotate k)).flatten.length ≤ i := by
      rw [length_flatten_replicate, List.length_rotate]
      exact hi
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem primitive_rotate {a : List α} (ha : Primitive a) (k : ℕ) : Primitive (a.rotate k) := by
  intro u m hm
  obtain ⟨j, hj⟩ : a.rotate k ~r a := List.IsRotated.symm ⟨k, rfl⟩
  rcases Nat.eq_zero_or_pos u.length with hu0 | hupos
  · have hl := congrArg List.length hm
    rw [List.length_rotate, length_flatten_replicate, hu0, Nat.mul_zero] at hl
    have := ha.length_pos
    omega
  · apply ha (u.rotate j) m
    rw [← hj, hm, pow_rotate hupos]

theorem not_winv_infix_pow (inv : α → α) (hinv : ∀ x, inv x ≠ x) {a : List α}
    (hpos : 0 < a.length) (hred : PwRed inv a) (k : ℕ) :
    ¬ winv inv a <:+: (List.replicate k a).flatten := by
  rintro ⟨s, t, hst⟩
  have hocc0 : ∀ i, i < a.length →
      pw a (s.length + i) = Option.map inv (pw a (a.length - 1 - i)) := by
    intro i hi
    have hl : (s ++ winv inv a).length = s.length + a.length := by
      rw [List.length_append, winv_length]
    have h1 : s.length + i < (s ++ winv inv a).length := by
      rw [hl]
      omega
    have h2 : s.length ≤ s.length + i := by omega
    have h5 : a.length - 1 - i < a.length := by omega
    have e0 : (winv inv a)[i]? = some (inv a[a.length - 1 - i]) := by
      unfold winv
      rw [List.getElem?_map, List.getElem?_reverse hi, List.getElem?_eq_getElem h5,
        Option.map_some]
    have e1 : (List.replicate k a).flatten[s.length + i]? = some (inv a[a.length - 1 - i]) := by
      rw [← hst, List.getElem?_append_left h1, List.getElem?_append_right h2,
        Nat.add_sub_cancel_left]
      exact e0
    rw [getElem?_flatten_replicate k _ e1, pw_of_lt h5, List.getElem?_eq_getElem h5,
      Option.map_some]
  have hocc : ∀ i, i < a.length →
      pw a (s.length % a.length + i) = Option.map inv (pw a (a.length - 1 - i)) := by
    intro i hi
    rw [← hocc0 i hi]
    have e : s.length + i = s.length % a.length + i + (s.length / a.length) * a.length := by
      have := Nat.mod_add_div s.length a.length
      rw [Nat.mul_comm] at this
      omega
    rw [e]
    exact (periodic_add_mul (pw_add_length a) _ _).symm
  have hsome : ∀ i, ∃ x, pw a i = some x := fun i => ⟨_, pw_eq_some hpos i⟩
  refine lemma_5_14 (Option.map inv) (pw a) a.length a.length (s.length % a.length)
    ?_ (by omega) (Nat.le_refl _) hpos (fun i _ => pw_add_length a i) ?_ ?_ hocc
  · intro i _ h
    obtain ⟨x, hx⟩ := hsome i
    rw [hx, Option.map_some] at h
    exact hinv x (Option.some.inj h)
  · intro i _ h
    obtain ⟨x, hx⟩ := hsome i
    obtain ⟨y, hy⟩ := hsome (i + 1)
    rw [hx, hy, Option.map_some] at h
    exact hred i x y hx hy (Option.some.inj h)
  · have := Nat.mod_lt s.length hpos
    omega

theorem winv_nil (inv : α → α) : winv inv ([] : List α) = [] := rfl

theorem winv_infix (inv : α → α) {x y : List α} (h : x <:+: y) :
    winv inv x <:+: winv inv y := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨winv inv t, winv inv s, by rw [winv_append, winv_append, List.append_assoc]⟩

theorem eq_of_comm_singleton {x : α} :
    ∀ (u : List α), u ++ [x] = [x] ++ u → ∀ y ∈ u, y = x
  | [], _ => by
    intro y hy
    simp at hy
  | z :: u, h => by
    have h' : z :: (u ++ [x]) = x :: z :: u := h
    have hz : z = x := (List.cons.inj h').1
    have ht : u ++ [x] = z :: u := (List.cons.inj h').2
    rw [hz] at ht
    intro y hy
    rcases List.mem_cons.mp hy with e | hy
    · rw [e]
      exact hz
    · exact eq_of_comm_singleton u ht y hy

theorem pow_singleton (k : ℕ) (x : α) :
    (List.replicate k [x]).flatten = List.replicate k x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem not_primitive_of_letters {a : List α} {x : α} (hal : 1 < a.length)
    (h : ∀ y ∈ a, y = x) : ¬ Primitive a := by
  intro ha
  have e : a = (List.replicate a.length [x]).flatten := by
    rw [pow_singleton]
    exact List.eq_replicate_iff.mpr ⟨rfl, h⟩
  have := ha [x] a.length e
  omega

end L515

def sideSetU [DecidableEq (List α)] (inv : α → α) (u₀ c d : List α) : Finset (List α) :=
  {u₀, winv inv u₀, c ++ u₀, u₀ ++ d, winv inv u₀ ++ winv inv c, winv inv d ++ winv inv u₀}

def sideSetV [DecidableEq (List α)] (inv : α → α) (v₀ c d : List α) : Finset (List α) :=
  {v₀, winv inv v₀, winv inv c ++ v₀, v₀ ++ winv inv d, winv inv v₀ ++ c, d ++ winv inv v₀}

namespace L515

local macro "len_contra " h:ident : tactic =>
  `(tactic| (have hl' := congrArg List.length $h
             simp only [List.length_append, List.length_cons, List.length_nil,
               winv_length] at hl'
             omega))

theorem core [DecidableEq (List α)] (inv : α → α) (hinv : ∀ x, inv x ≠ x)
    (hinv2 : ∀ x, inv (inv x) = x) {a u₀ v₀ c d : List α} {n : ℕ}
    (ha : Primitive a) (hn : n % 2 = 1) (hal : 1 < a.length) (hred : PwRed inv a)
    (hc : c.length ≤ 1) (hd : d.length ≤ 1) (hu : 3 ≤ n ∨ a.length ≤ u₀.length)
    (hw : (List.replicate n a).flatten = u₀ ++ d ++ winv inv v₀ ++ c) :
    sideSetU inv u₀ c d ≠ sideSetV inv v₀ c d := by
  intro hUV
  have hpos : 0 < a.length := by omega
  have hmem := Finset.ext_iff.mp hUV
  simp only [sideSetU, sideSetV, Finset.mem_insert, Finset.mem_singleton] at hmem
  have hV := (hmem u₀).mp (Or.inl rfl)
  have hU := (hmem v₀).mpr (Or.inl rfl)
  have hlen : u₀.length = v₀.length := by
    have h1 : v₀.length ≤ u₀.length := by
      rcases hV with h | h | h | h | h | h <;>
      · have hl := congrArg List.length h
        try simp only [List.length_append, winv_length] at hl
        omega
    have h2 : u₀.length ≤ v₀.length := by
      rcases hU with h | h | h | h | h | h <;>
      · have hl := congrArg List.length h
        try simp only [List.length_append, winv_length] at hl
        omega
    omega
  have hu' : a.length ≤ u₀.length := by
    rcases hu with h | h
    · have htot := congrArg List.length hw
      rw [length_flatten_replicate] at htot
      simp only [List.length_append, winv_length] at htot
      have h3 : 3 * a.length ≤ n * a.length := Nat.mul_le_mul_right _ h
      omega
    · exact h
  have hau : a <+: u₀ := by
    have h1 : a <+: (List.replicate n a).flatten := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [List.replicate_succ, List.flatten_cons]
      exact List.prefix_append _ _
    have h2 : u₀ <+: (List.replicate n a).flatten :=
      ⟨d ++ winv inv v₀ ++ c, by rw [hw]; simp only [List.append_assoc]⟩
    exact List.prefix_of_prefix_length_le h1 h2 hu'
  have key : ∀ k, ¬ winv inv u₀ <:+: (List.replicate k a).flatten := by
    intro k h
    exact not_winv_infix_pow inv hinv hpos hred k ((winv_infix inv hau.isInfix).trans h)
  have hcase : u₀ = v₀ ∨ u₀ = winv inv v₀ := by
    rcases hV with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have hl := congrArg List.length h
      simp only [List.length_append, winv_length] at hl
      have hc0 : c = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hc0, winv_nil, List.nil_append] at h
      exact Or.inl h
    · have hl := congrArg List.length h
      simp only [List.length_append, winv_length] at hl
      have hd0 : d = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hd0, winv_nil, List.append_nil] at h
      exact Or.inl h
    · have hl := congrArg List.length h
      simp only [List.length_append, winv_length] at hl
      have hc0 : c = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hc0, List.append_nil] at h
      exact Or.inr h
    · have hl := congrArg List.length h
      simp only [List.length_append, winv_length] at hl
      have hd0 : d = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hd0, List.nil_append] at h
      exact Or.inr h
  have hne : u₀ ≠ v₀ := by
    intro h
    apply key n
    rw [h, hw]
    exact ⟨u₀ ++ d, c, rfl⟩
  have hv : winv inv v₀ = u₀ := (hcase.resolve_left hne).symm
  have hv' : v₀ = winv inv u₀ := by rw [← hv, winv_winv hinv2]
  rw [hv] at hw
  rw [hv', winv_winv hinv2] at hmem
  rcases d with _ | ⟨δ, _ | ⟨δ', d'⟩⟩
  · rcases c with _ | ⟨γ, _ | ⟨γ', c'⟩⟩
    ·
      apply remark_5_13 (Z := u₀) ha hn
      rw [hw]
      simp only [List.append_nil]
    ·
      have h := (hmem ([γ] ++ u₀)).mp (Or.inr (Or.inr (Or.inl rfl)))
      rcases h with h | h | h | h | h | h
      · len_contra h
      · len_contra h
      · have h' : γ :: u₀ = inv γ :: winv inv u₀ := h
        exact hinv γ (List.cons.inj h').1.symm
      · len_contra h
      · have hall := eq_of_comm_singleton u₀ h.symm
        exact not_primitive_of_letters hal (fun y hy => hall y (hau.subset hy)) ha
      · len_contra h
    · simp only [List.length_cons] at hc
      omega
  ·
    have h := (hmem (u₀ ++ [δ])).mp (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hpre : u₀ ++ [δ] <:+: (List.replicate n a).flatten :=
      ⟨[], u₀ ++ c, by rw [hw]; simp only [List.append_assoc, List.nil_append]⟩
    rcases h with h | h | h | h | h | h
    · len_contra h
    · len_contra h
    · have h1 : winv inv u₀ <:+: u₀ ++ [δ] := by
        rw [h]
        exact (List.suffix_append _ _).isInfix
      exact key n (h1.trans hpre)
    · have h1 : winv inv u₀ <:+: u₀ ++ [δ] := by
        rw [h]
        exact (List.prefix_append _ _).isInfix
      exact key n (h1.trans hpre)
    · have hcd : [δ] = c := List.append_cancel_left h
      apply remark_5_13 (Z := u₀ ++ [δ]) ha hn
      rw [hw, ← hcd]
      simp only [List.append_assoc]
    · have hall := eq_of_comm_singleton u₀ h
      exact not_primitive_of_letters hal (fun y hy => hall y (hau.subset hy)) ha
  · simp only [List.length_cons] at hd
    omega

end L515

theorem lemma_5_15 [DecidableEq (List α)] (inv : α → α) (hinv : ∀ x, inv x ≠ x)
    (hinv2 : ∀ x, inv (inv x) = x) {a u₀ v₀ c d : List α} {n : ℕ}
    (ha : Primitive a) (hn : n % 2 = 1) (hal : 1 < a.length) (hred : L515.CycRed inv a)
    (hc : c.length ≤ 1) (hd : d.length ≤ 1) (hu : a.length ≤ u₀.length)
    (hw : (List.replicate n a).flatten = u₀ ++ d ++ winv inv v₀ ++ c) :
    sideSetU inv u₀ c d ≠ sideSetV inv v₀ c d :=
  L515.core inv hinv hinv2 ha hn hal (L515.PwRed.of_cycRed hred) hc hd (Or.inr hu) hw

theorem lemma_5_15_cyclic_aux [DecidableEq (List α)] (inv : α → α) (hinv : ∀ x, inv x ≠ x)
    (hinv2 : ∀ x, inv (inv x) = x) {a u₀ v₀ c d : List α} {n : ℕ} (k : ℕ)
    (ha : Primitive a) (hn : n % 2 = 1) (hal : 1 < a.length) (hred : L515.CycRed inv a)
    (hc : c.length ≤ 1) (hd : d.length ≤ 1) (hu : 3 ≤ n ∨ a.length ≤ u₀.length)
    (hw : ((List.replicate n a).flatten).rotate k = u₀ ++ d ++ winv inv v₀ ++ c) :
    sideSetU inv u₀ c d ≠ sideSetV inv v₀ c d := by
  have hpos : 0 < a.length := by omega
  refine L515.core inv hinv hinv2 (a := a.rotate k) (L515.primitive_rotate ha k) hn
    (by rw [List.length_rotate]; exact hal) ((L515.PwRed.of_cycRed hred).rotate k) hc hd
    (by rw [List.length_rotate]; exact hu) ?_
  rw [← L515.pow_rotate hpos, hw]

theorem lemma_5_15_cyclic_of_three_le [DecidableEq (List α)] (inv : α → α)
    (hinv : ∀ x, inv x ≠ x) (hinv2 : ∀ x, inv (inv x) = x) {a u₀ v₀ c d : List α} {n : ℕ}
    (k : ℕ) (ha : Primitive a) (hn : n % 2 = 1) (hn3 : 3 ≤ n) (hal : 1 < a.length)
    (hred : L515.CycRed inv a) (hc : c.length ≤ 1) (hd : d.length ≤ 1)
    (hw : ((List.replicate n a).flatten).rotate k = u₀ ++ d ++ winv inv v₀ ++ c) :
    sideSetU inv u₀ c d ≠ sideSetV inv v₀ c d :=
  lemma_5_15_cyclic_aux inv hinv hinv2 k ha hn hal hred hc hd (Or.inl hn3) hw

section Deglex

def deglexKey (C : List α) : ℕ ×ₗ List α := toLex (C.length, C)

theorem deglexKey_injective : Function.Injective (deglexKey (α := α)) := by
  intro C₁ C₂ h
  have h2 := congrArg (fun p => (ofLex p).2) h
  exact h2

variable [LinearOrder α]

def DeglexLT (C₁ C₂ : List α) : Prop :=
  C₁.length < C₂.length ∨ (C₁.length = C₂.length ∧ C₁ < C₂)

theorem deglexLT_iff_key {C₁ C₂ : List α} :
    DeglexLT C₁ C₂ ↔ deglexKey C₁ < deglexKey C₂ := by
  unfold DeglexLT deglexKey
  exact (Prod.Lex.toLex_lt_toLex (α := ℕ) (β := List α) (x := (C₁.length, C₁))
    (y := (C₂.length, C₂))).symm

theorem DeglexLT.trans {C₁ C₂ C₃ : List α} (h₁ : DeglexLT C₁ C₂) (h₂ : DeglexLT C₂ C₃) :
    DeglexLT C₁ C₃ :=
  deglexLT_iff_key.mpr (lt_trans (deglexLT_iff_key.mp h₁) (deglexLT_iff_key.mp h₂))

theorem DeglexLT.asymm {C₁ C₂ : List α} (h : DeglexLT C₁ C₂) : ¬ DeglexLT C₂ C₁ :=
  fun h' => lt_asymm (deglexLT_iff_key.mp h) (deglexLT_iff_key.mp h')

def SetDeglexLT (U V : Finset (List α)) : Prop :=
  ∃ w, w ∈ U ∧ w ∉ V ∧
    ∀ w', (w' ∈ U ∧ w' ∉ V) ∨ (w' ∈ V ∧ w' ∉ U) → w' = w ∨ DeglexLT w w'

theorem SetDeglexLT.ne {U V : Finset (List α)} (h : SetDeglexLT U V) : U ≠ V := by
  obtain ⟨w, h1, h2, -⟩ := h
  intro e
  rw [e] at h1
  exact h2 h1

theorem SetDeglexLT.asymm {U V : Finset (List α)} (h : SetDeglexLT U V) :
    ¬ SetDeglexLT V U := by
  rintro ⟨w₂, h2V, h2U, hmin2⟩
  obtain ⟨w₁, h1U, h1V, hmin1⟩ := h
  have hne : w₁ ≠ w₂ := fun e => h2U (e ▸ h1U)
  rcases hmin1 w₂ (Or.inr ⟨h2V, h2U⟩) with e | h12
  · exact hne e.symm
  · rcases hmin2 w₁ (Or.inr ⟨h1U, h1V⟩) with e | h21
    · exact hne e
    · exact h12.asymm h21

theorem setDeglexLT_total {U V : Finset (List α)} (h : U ≠ V) :
    SetDeglexLT U V ∨ SetDeglexLT V U := by
  classical
  have hne : ((U \ V) ∪ (V \ U)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply h
    ext w
    have hw : w ∉ (U \ V) ∪ (V \ U) := by
      rw [hemp]
      simp
    simp only [Finset.mem_union, Finset.mem_sdiff] at hw
    tauto
  obtain ⟨w, hwD, hmin⟩ := Finset.exists_min_image _ deglexKey hne
  have hmin' : ∀ w', w' ∈ (U \ V) ∪ (V \ U) → w' = w ∨ DeglexLT w w' := by
    intro w' hw'
    rcases (hmin w' hw').eq_or_lt with e | l
    · exact Or.inl (deglexKey_injective e).symm
    · exact Or.inr (deglexLT_iff_key.mpr l)
  simp only [Finset.mem_union, Finset.mem_sdiff] at hwD hmin'
  rcases hwD with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨w, h1, h2, hmin'⟩
  · exact Or.inr ⟨w, h1, h2, fun w' hw' => hmin' w' hw'.symm⟩

theorem setDeglexLT_exactly_one {U V : Finset (List α)} (h : U ≠ V) :
    (SetDeglexLT U V ∧ ¬ SetDeglexLT V U) ∨ (SetDeglexLT V U ∧ ¬ SetDeglexLT U V) := by
  rcases setDeglexLT_total h with h1 | h1
  · exact Or.inl ⟨h1, h1.asymm⟩
  · exact Or.inr ⟨h1, h1.asymm⟩

end Deglex

end BurnsideOdd
end

-- BurnsideOdd/TowerLimit
section
-- Modified for the 253 project, Dec 2026. See CHANGES.md. GPL-3.0-only.


namespace BurnsideOdd

namespace Tower

variable {m n τ δ : ℕ}

theorem exists_argmin (g : ℕ → ℕ) : ∃ r, ∀ i, g r ≤ g i := by
  classical
  have h : ∃ v, ∃ i, g i = v := ⟨g 0, 0, rfl⟩
  obtain ⟨r, hr⟩ := Nat.find_spec h
  refine ⟨r, fun i => ?_⟩
  rw [hr]
  exact Nat.find_min' h ⟨i, rfl⟩

def Stable (T : Tower m n τ δ ⊤) (A : Wd m) (r : ℕ) : Prop :=
  ∀ i, r ≤ i → T.can i A = T.can r A

theorem stable_mem (T : Tower m n τ δ ⊤) {A : Wd m} {r : ℕ} (h : T.Stable A r) :
    ∀ i, T.can r A ∈ T.Can i := by
  intro i
  rcases Nat.le_total r i with h1 | h1
  · rw [← h i h1]
    exact T.can_mem i le_top A
  · exact T.can_mono_mem h1 le_top (T.can_mem r le_top A)

theorem stable_of_can_mem (T : Tower m n τ δ ⊤) {A : Wd m} {r : ℕ}
    (h : ∀ i, T.can r A ∈ T.Can i) : T.Stable A r := by
  have key : ∀ k, T.can (r + k) A = T.can r A := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have e : T.can (r + k + 1) A = T.can (r + k + 1) (T.can (r + k) A) :=
        T.can_succ (r + k) le_top A
      rw [ih, T.ih6 (r + k + 1) le_top _ (h (r + k + 1))] at e
      exact e
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = r + k := ⟨i - r, by omega⟩
  exact key k

theorem cubeFree_of_length_lt {α : Type*} {w : List α} (h : w.length < 3) : CubeFree w := by
  intro u hu hin
  have h1 := hin.length_le
  have h2 : 0 < u.length := List.length_pos_iff.mpr hu
  simp only [List.length_append] at h1
  omega

theorem mk_flatten_replicate (k : ℕ) (a : Wd m) :
    FreeGroup.mk (List.replicate k a).flatten = FreeGroup.mk a ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, ih, pow_succ']

end Tower

end BurnsideOdd
end

-- BurnsideOdd/Maximal
section
namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α}

theorem exists_maxOcc (C : RankCtx α) {y : List α} (hy : C.IsFrac y) (P S : List α) :
    ∃ P₀ x w S₀, P = P₀ ++ x ∧ S = w ++ S₀ ∧ C.MaxOcc P₀ (x ++ y ++ w) S₀ := by
  suffices H : ∀ k (P y S : List α), P.length + S.length = k → C.IsFrac y →
      ∃ P₀ x w S₀, P = P₀ ++ x ∧ S = w ++ S₀ ∧ C.MaxOcc P₀ (x ++ y ++ w) S₀ from
    H _ P y S rfl hy
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro P y S hk hy
    by_cases hmax : ∀ x w L₀ R₀, P = L₀ ++ x → S = w ++ R₀ → C.IsFrac (x ++ y ++ w) →
        x = [] ∧ w = []
    · refine ⟨P, [], [], S, by simp, by simp, ?_⟩
      have e : ([] : List α) ++ y ++ [] = y := by simp
      rw [e]
      exact ⟨hy, hmax⟩
    · have hex : ∃ x w L₀ R₀, P = L₀ ++ x ∧ S = w ++ R₀ ∧ C.IsFrac (x ++ y ++ w) ∧
          ¬ (x = [] ∧ w = []) := by
        by_contra hne
        apply hmax
        intro x w L₀ R₀ h1 h2 h3
        by_contra h4
        exact hne ⟨x, w, L₀, R₀, h1, h2, h3, h4⟩
      obtain ⟨x, w, L₀, R₀, h1, h2, h3, h4⟩ := hex
      have hlt : L₀.length + R₀.length < k := by
        have e1 := congrArg List.length h1
        have e2 := congrArg List.length h2
        rw [List.length_append] at e1 e2
        have h5 : 0 < x.length + w.length := by
          rcases Nat.eq_zero_or_pos (x.length + w.length) with h0 | h0
          · exfalso
            have hx0 : x.length = 0 := by omega
            have hw0 : w.length = 0 := by omega
            exact h4 ⟨List.eq_nil_of_length_eq_zero hx0, List.eq_nil_of_length_eq_zero hw0⟩
          · exact h0
        omega
      obtain ⟨P₀, x', w', S₀, e1, e2, hM⟩ := ih _ hlt L₀ (x ++ y ++ w) R₀ rfl h3
      refine ⟨P₀, x' ++ x, w ++ w', S₀, ?_, ?_, ?_⟩
      · rw [h1, e1, List.append_assoc]
      · rw [h2, e2, List.append_assoc]
      · have e : x' ++ x ++ y ++ (w ++ w') = x' ++ (x ++ y ++ w) ++ w' := by
          simp [List.append_assoc]
        rw [e]
        exact hM

theorem Axioms.maxOcc_unique_aux (hC : C.Axioms)
    {P₁ x₁ w₁ S₁ P₂ x₂ w₂ S₂ y b bs : List α}
    (h₁ : C.MaxOcc P₁ (x₁ ++ y ++ w₁) S₁) (h₂ : C.MaxOcc P₂ (x₂ ++ y ++ w₂) S₂)
    (hPb : P₁ = P₂ ++ bs) (hxb : x₂ = bs ++ x₁) (hS : w₁ ++ S₁ = w₂ ++ S₂)
    (hb : b ∈ C.Root) (hy : FracPower b y) (hlen : (C.τ + 1) * b.length ≤ y.length) :
    bs = [] := by
  rcases List.append_eq_append_iff.mp hS with ⟨cs, hw, hS₁⟩ | ⟨ds, hw, hS₂⟩
  ·
    have hfr : C.IsFrac (bs ++ (x₁ ++ y ++ w₁) ++ cs) := by
      have e : bs ++ (x₁ ++ y ++ w₁) ++ cs = x₂ ++ y ++ w₂ := by
        rw [hxb, hw]
        simp [List.append_assoc]
      rw [e]
      exact h₂.1
    exact (h₁.2 bs cs P₂ S₂ hPb hS₁ hfr).1
  · by_contra hbs
    by_cases hds : ds = []
    · have hfr : C.IsFrac (bs ++ (x₁ ++ y ++ w₁) ++ []) := by
        have e : bs ++ (x₁ ++ y ++ w₁) ++ [] = x₂ ++ y ++ w₂ := by
          rw [hxb, hw, hds]
          simp [List.append_assoc]
        rw [e]
        exact h₂.1
      have hS₁' : S₁ = [] ++ S₂ := by simp [hS₂, hds]
      exact hbs (h₁.2 bs [] P₂ S₂ hPb hS₁' hfr).1
    ·
      have e : x₁ ++ y ++ w₂ ++ ds = x₁ ++ y ++ w₁ := by
        rw [hw]
        simp [List.append_assoc]
      have h₁' : C.MaxOcc (P₂ ++ bs) ((x₁ ++ y ++ w₂) ++ ds) S₁ := by
        rw [e, ← hPb]
        exact h₁
      obtain ⟨a₁, ha₁, hf₁⟩ := h₁.1
      obtain ⟨a₂, ha₂, hf₂⟩ := h₂.1
      have hza : FracPower a₁ ((x₁ ++ y ++ w₂) ++ ds) := by
        rw [e]
        exact hf₁
      have hub : FracPower a₂ (bs ++ (x₁ ++ y ++ w₂)) := by
        have e2 : bs ++ (x₁ ++ y ++ w₂) = x₂ ++ y ++ w₂ := by
          rw [hxb]
          simp [List.append_assoc]
        rw [e2]
        exact hf₂
      have h3 := (hC.overlap_lt_left h₁' hbs ha₁ hza ha₂ hub).2
      have hya₁ : FracPower a₁ y := by
        obtain ⟨n₁, hn₁⟩ := hf₁
        have i1 : y <:+: x₁ ++ y ++ w₁ := ⟨x₁, w₁, rfl⟩
        exact ⟨n₁, i1.trans hn₁⟩
      have hla : a₁.length = b.length := hC.root_length_eq hb ha₁ hy hya₁ hlen
      have h4 : (C.τ + 1) * min a₁.length a₂.length ≤ (C.τ + 1) * a₁.length :=
        Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
      rw [hla] at h3 h4
      have hcl : (x₁ ++ y ++ w₂).length = x₁.length + y.length + w₂.length := by
        simp only [List.length_append]
      omega

theorem Axioms.maxOcc_unique (hC : C.Axioms) {P₁ x₁ w₁ S₁ P₂ x₂ w₂ S₂ y b : List α}
    (h₁ : C.MaxOcc P₁ (x₁ ++ y ++ w₁) S₁) (h₂ : C.MaxOcc P₂ (x₂ ++ y ++ w₂) S₂)
    (hP : P₁ ++ x₁ = P₂ ++ x₂) (hS : w₁ ++ S₁ = w₂ ++ S₂)
    (hb : b ∈ C.Root) (hy : FracPower b y) (hlen : (C.τ + 1) * b.length ≤ y.length) :
    x₁ = x₂ ∧ w₁ = w₂ := by
  have hx : x₁ = x₂ := by
    rcases List.append_eq_append_iff.mp hP with ⟨as, hP₂, hx₁⟩ | ⟨bs, hP₁, hx₂⟩
    · have h0 := hC.maxOcc_unique_aux h₂ h₁ hP₂ hx₁ hS.symm hb hy hlen
      simp [hx₁, h0]
    · have h0 := hC.maxOcc_unique_aux h₁ h₂ hP₁ hx₂ hS hb hy hlen
      simp [hx₂, h0]
  refine ⟨hx, ?_⟩
  rw [← hx] at h₂
  rcases List.append_eq_append_iff.mp hS with ⟨cs, hw, hS₁⟩ | ⟨ds, hw, hS₂⟩
  · have hfr : C.IsFrac ([] ++ (x₁ ++ y ++ w₁) ++ cs) := by
      have e : [] ++ (x₁ ++ y ++ w₁) ++ cs = x₁ ++ y ++ w₂ := by
        rw [hw]
        simp [List.append_assoc]
      rw [e]
      exact h₂.1
    have hP₁ : P₁ = P₁ ++ [] := by simp
    have h0 := (h₁.2 [] cs P₁ S₂ hP₁ hS₁ hfr).2
    simp [hw, h0]
  · have hfr : C.IsFrac ([] ++ (x₁ ++ y ++ w₂) ++ ds) := by
      have e : [] ++ (x₁ ++ y ++ w₂) ++ ds = x₁ ++ y ++ w₁ := by
        rw [hw]
        simp [List.append_assoc]
      rw [e]
      exact h₁.1
    have hP₂ : P₂ = P₂ ++ [] := by simp
    have h0 := (h₂.2 [] ds P₂ S₁ hP₂ hS₂ hfr).2
    simp [hw, h0]

end RankCtx

end BurnsideOdd
end

-- BurnsideOdd/TowerFull
section
namespace BurnsideOdd

variable {m n τ δ : ℕ} {R : ℕ∞}

def CycRed {m : ℕ} (A : Wd m) : Prop := FreeGroup.IsReduced (A ++ A)

def FreeOf {m : ℕ} (n : ℕ) (Rel : ℕ → Set (Wd m)) (α i : ℕ) (A : Wd m) : Prop :=
  FreeGroup.IsReduced A ∧ ∀ a : Wd m, (List.replicate n a).flatten ∈ Rel i →
    ¬ (List.replicate α a).flatten <:+: A

def CycContains {m : ℕ} (w A : Wd m) : Prop := ∃ k : ℕ, A <:+: w.rotate k

theorem cycRed_of_isCyclicallyReduced {A : Wd m} (h : FreeGroup.IsCyclicallyReduced A) :
    CycRed A := by
  have h2 := h.flatten_replicate 2
  have e : (List.replicate 2 A).flatten = A ++ A := by simp [List.replicate_succ]
  rw [e] at h2
  exact h2.isReduced

structure TowerFull (m n τ δ : ℕ) (R : ℕ∞) extends Tower m n τ δ R where
  ih5 : ∀ (i j : ℕ), (j : ℕ∞) ≤ R → ∀ (x y c : Wd m), 1 ≤ i → i ≤ j →
    (List.replicate n x).flatten ∈ Rel i → (List.replicate n y).flatten ∈ Rel j →
    c <+: (List.replicate n x).flatten → c <+: (List.replicate n y).flatten →
    (i < j → c.length < 2 * y.length) ∧
      (i = j → x ≠ y → x.length ≤ y.length →
        c.length < min ((τ + 1) * x.length) (2 * y.length))
  ih7 : ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A : Wd m),
    can i (FreeGroup.invRev A) = FreeGroup.invRev (can i A)
  ih9 : ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A u : Wd m), A ∈ Can i → u <:+: A → u ≠ [] →
    FreeGroup.mk u ∉ relN Rel i
  ih11 : ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ i → (List.replicate n A).flatten ∉ Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ Can i →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ Can i →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ Can i
  ih12 : ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A A₁ : Wd m), A ∈ Can i → A₁ <+: A →
    ∃ A₁' D₁ D₃ : Wd m, CanTriAt n τ Rel i (i + δ) D₁ [] D₃ ∧ A₁ = A₁' ++ D₁ ∧
      can i A₁ = A₁' ++ D₃
  ih13 : ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A : Wd m), FreeGroup.mk A ^ n ∉ relN Rel i →
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → can i (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN Rel i

namespace Tower

def Cycl (T : Tower m n τ δ R) : ℕ → Set (Wd m)
  | 0 => {A | CycRed A}
  | (i + 1) => {A | CycRed A ∧ (∃ B ∈ T.Can (i + 1), (List.replicate τ A).flatten <:+: B) ∧
      ∃ (A₁ : Wd m) (K : ℕ), 1 ≤ K ∧ Primitive A₁ ∧ A = (List.replicate K A₁).flatten ∧
        ∀ j, j ≤ i + 1 → (List.replicate n A₁).flatten ∉ T.Rel j}

def RelSpecAt (T : Tower m n τ δ R) (r : ℕ) : Prop :=
  (r = 1 → T.Rel 1 = {w | ∃ x : Wd m, w = (List.replicate n x).flatten ∧ w ∈ T.Cycl 0 ∧
      x.length = 1}) ∧
  (r = 2 → T.Rel 2 = {w | ∃ x : Wd m, w = (List.replicate n x).flatten ∧ w ∈ T.Cycl 1 ∧
      Primitive x ∧ 1 < x.length ∧
      ∀ a : Wd m, CycRed a → a ≠ [] → ¬ CycContains x (List.replicate τ a).flatten}) ∧
  (3 ≤ r → T.Rel r = {w | ∃ x : Wd m, w = (List.replicate n x).flatten ∧
      w ∈ T.Cycl (r - 1) ∧ Primitive x ∧
      ∀ a : Wd m, CycRed a → Primitive a → CycContains x (List.replicate τ a).flatten →
        ∃ j, 1 ≤ j ∧ j ≤ r - 1 ∧ (List.replicate n a).flatten ∈ T.Rel j})

def RelSpecUpTo (T : Tower m n τ δ R) (r : ℕ) : Prop := ∀ j, j ≤ r → T.RelSpecAt j

def RelSpec (T : Tower m n τ δ R) : Prop := ∀ r, T.RelSpecAt r

def Prop86 (T : Tower m n τ δ R) : Prop :=
  ∀ w : FreeGroup (Fin m), ∃ r, w ^ n ∈ T.N r

def Prop86Lit (T : Tower m n τ δ R) : Prop :=
  ∀ X W : Wd m, X ++ W ++ FreeGroup.invRev X ∈ T.Can 0 → CycRed W →
    ∃ r, FreeGroup.mk W ^ n ∈ T.N r

def Lemma85 (T : Tower m n τ δ R) : Prop :=
  ∀ a : Wd m, Primitive a →
    (∀ i, ∃ A ∈ T.Can i, (List.replicate τ a).flatten <:+: A) →
    ∃ r, (List.replicate n a).flatten ∈ T.Rel r

theorem mem_can_zero_of_isReduced (T : Tower m n τ δ R) {A : Wd m} (h : FreeGroup.IsReduced A) :
    A ∈ T.Can 0 := by
  rw [T.ih1_zero]
  exact ⟨A, by rw [T.can_zero]; exact h.reduce_eq⟩

theorem prop86_of_lit (T : Tower m n τ δ R) (h : T.Prop86Lit) : T.Prop86 := by
  classical
  intro w
  obtain ⟨X, hX⟩ : ∃ X : Wd m, X = FreeGroup.reduceCyclically.conjugator w.toWord :=
    ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Wd m, W = FreeGroup.reduceCyclically w.toWord := ⟨_, rfl⟩
  have eq : X ++ W ++ FreeGroup.invRev X = w.toWord := by
    rw [hX, hW]
    exact FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically _
  have hred : FreeGroup.IsReduced (X ++ W ++ FreeGroup.invRev X) := by
    rw [eq]
    exact FreeGroup.isReduced_toWord
  have hcyc : CycRed W := by
    rw [hW]
    exact cycRed_of_isCyclicallyReduced
      (FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord)
  obtain ⟨r, hr⟩ := h X W (T.mem_can_zero_of_isReduced hred) hcyc
  refine ⟨r, ?_⟩
  have e : FreeGroup.mk X * FreeGroup.mk W * (FreeGroup.mk X)⁻¹ = w := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, eq, FreeGroup.mk_toWord]
  have e' : w ^ n = FreeGroup.mk X * FreeGroup.mk W ^ n * (FreeGroup.mk X)⁻¹ := by
    rw [← conj_pow, e]
  rw [e']
  exact Subgroup.Normal.conj_mem inferInstance _ hr _

end Tower

namespace TowerFull

def IH12Suffix (T : TowerFull m n τ δ R) : Prop :=
  ∀ (i : ℕ), ((i + δ : ℕ) : ℕ∞) ≤ R → ∀ (A A₂ : Wd m), A ∈ T.Can i → A₂ <:+ A →
    ∃ A₂' E₂ E₃ : Wd m, T.toTower.Tri i [] E₂ E₃ ∧ A₂ = E₂ ++ A₂' ∧
      T.can i A₂ = E₃ ++ A₂'

def Lemma724 (T : TowerFull m n τ δ R) : Prop :=
  ∀ (i : ℕ), ((i + 1 : ℕ) : ℕ∞) ≤ R → ∀ (X W : Wd m),
    X ++ W ++ FreeGroup.invRev X ∈ T.Can i → CycRed W →
    FreeOf n T.Rel (3 * τ) (i + 1) W → FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1) →
    ∀ (γ : ℕ) (Tw S At : Wd m),
      (∀ K, γ ≤ K → T.can i (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
        Tw ++ (List.replicate (K - γ) At).flatten ++ S) →
      (∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
          relN T.Rel i) →
      (∀ N, 1 ≤ N → FreeOf n T.Rel (11 * τ + 1) (i + 1) (List.replicate N At).flatten) ∧
        ∃ (γ' : ℕ) (Tw' S' : Wd m), ∀ K, γ' ≤ K →
          T.can (i + 1) (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
            Tw' ++ (List.replicate (K - γ') At).flatten ++ S'

def restrict (T : TowerFull m n τ δ R) {R' : ℕ∞} (h : R' ≤ R) : TowerFull m n τ δ R' :=
  { T.toTower.restrict h with
    ih5 := fun i j hj => T.ih5 i j (hj.trans h)
    ih7 := fun i hi => T.ih7 i (hi.trans h)
    ih9 := fun i hi => T.ih9 i (hi.trans h)
    ih11 := fun i hi => T.ih11 i (hi.trans h)
    ih12 := fun i hi => T.ih12 i (hi.trans h)
    ih13 := fun i hi => T.ih13 i (hi.trans h) }

theorem invRev_mem_can (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A : Wd m}
    (h : A ∈ T.Can i) : FreeGroup.invRev A ∈ T.Can i := by
  have h1 := T.toTower.can_mem i hi (FreeGroup.invRev A)
  rw [T.ih7 i hi, T.ih6 i hi A h] at h1
  exact h1

theorem pow_mem_can (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A L Rw : Wd m}
    (hA : Primitive A)
    (hc : CycRed A) (hrel : ∀ j, j ≤ i → (List.replicate n A).flatten ∉ T.Rel j)
    (h : L ++ (List.replicate τ A).flatten ++ Rw ∈ T.Can i) {N : ℕ} (hN : τ ≤ N) :
    L ++ (List.replicate N A).flatten ++ Rw ∈ T.Can i :=
  T.ih11 i hi A L Rw L Rw hA hc hrel h h N hN

end TowerFull

end BurnsideOdd
end

-- BurnsideOdd/Isolation
section
namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α} {L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem isFrac_infix {w w' : List α} (h : C.IsFrac w) (hi : w' <:+: w) : C.IsFrac w' := by
  obtain ⟨a, ha, n, hn⟩ := h
  exact ⟨a, ha, n, hi.trans hn⟩

theorem MaxOcc.change_left {A₀ Q M' u₂ R₂ : List α} (h : C.MaxOcc (A₀ ++ M') u₂ R₂)
    (hM' : M' ≠ []) : C.MaxOcc (Q ++ M') u₂ R₂ := by
  refine ⟨h.1, ?_⟩
  intro x y L₀ R₀ hL hR hfr
  rcases List.append_eq_append_iff.mp hL with ⟨as, -, hM⟩ | ⟨bs, -, hx⟩
  · exact h.2 x y (A₀ ++ as) R₀ (by rw [hM, List.append_assoc]) hR hfr
  · exfalso
    have hi : M' ++ u₂ ++ y <:+: x ++ u₂ ++ y := ⟨bs, [], by simp [hx, List.append_assoc]⟩
    exact hM' (h.2 M' y A₀ R₀ rfl hR (isFrac_infix hfr hi)).1

theorem MaxOcc.change_right {A₀ Q M' u₂ P : List α} (h : C.MaxOcc P u₂ (M' ++ A₀))
    (hM' : M' ≠ []) : C.MaxOcc P u₂ (M' ++ Q) := by
  refine ⟨h.1, ?_⟩
  intro x y L₀ R₀ hL hR hfr
  rcases List.append_eq_append_iff.mp hR with ⟨as, hy, -⟩ | ⟨bs, hM, -⟩
  · exfalso
    have hi : [] ++ u₂ ++ M' <:+: x ++ u₂ ++ y := ⟨x, as, by simp [hy, List.append_assoc]⟩
    have hP : P = P ++ [] := by simp
    exact hM' (h.2 [] M' P A₀ hP rfl (isFrac_infix hfr hi)).2
  · exact h.2 x y L₀ (bs ++ A₀) hL (by rw [hM, List.append_assoc]) hfr

theorem Axioms.isolated_right (hC : C.Axioms) {M rest w b : List α}
    (T : C.Type2 L (M ++ rest) v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hb : b ∈ C.Root) (hw : FracPower b w) (hwM : w <:+: M)
    (hlen : C.S * b.length ≤ w.length) :
    ∃ M', M' ≠ [] ∧ M = E₂ ++ M' ∧ R' = M' ++ rest := by
  have hside : C.Side E₂ := ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inl rfl)⟩
  rcases List.append_eq_append_iff.mp T.hR with ⟨as, hE, -⟩ | ⟨bs, hM, hR'⟩
  · exfalso
    have hME : M <:+: E₂ := ⟨[], as, by simp [hE]⟩
    have h3 := hC.runs hside hb hw (hwM.trans hME)
    omega
  · refine ⟨bs, ?_, hM, hR'⟩
    intro hbs
    rw [hM, hbs, List.append_nil] at hwM
    have h3 := hC.runs hside hb hw hwM
    omega

theorem Axioms.isolated_left (hC : C.Axioms) {M rest w b : List α}
    (T : C.Type2 (rest ++ M) R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hb : b ∈ C.Root) (hw : FracPower b w) (hwM : w <:+: M)
    (hlen : C.S * b.length ≤ w.length) :
    ∃ M', M' ≠ [] ∧ M = M' ++ D₁ ∧ L' = rest ++ M' := by
  have hside : C.Side D₁ := ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩
  rcases List.append_eq_append_iff.mp T.hL with ⟨as, hL', hM⟩ | ⟨bs, -, hD⟩
  · refine ⟨as, ?_, hM, hL'⟩
    intro has
    rw [hM, has, List.nil_append] at hwM
    have h3 := hC.runs hside hb hw hwM
    omega
  · exfalso
    have hMD : M <:+: D₁ := ⟨bs, [], by simp [hD]⟩
    have h3 := hC.runs hside hb hw (hwM.trans hMD)
    omega

end RankCtx

end BurnsideOdd
end

-- BurnsideOdd/Commute
section
namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.cls_winv (hC : C.Axioms) (w : List α) :
    C.cls (winv C.inv w) = (C.cls w)⁻¹ := by
  induction w with
  | nil =>
    have e : winv C.inv ([] : List α) = [] := rfl
    rw [e, hC.cls_nil, inv_one]
  | cons a t ih =>
    have e : a :: t = [a] ++ t := rfl
    have e2 : winv C.inv [a] = [C.inv a] := rfl
    rw [e, winv_append, hC.cls_append, hC.cls_append, ih, e2, hC.cls_inv, mul_inv_rev]

theorem Axioms.cls_compl (hC : C.Axioms) {a u v : List α} (h : C.IsCompl a u v) :
    C.cls v = (C.cls (List.replicate C.n a).flatten)⁻¹ * C.cls u := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [hC.cls_winv, ← hw, hC.cls_append]
  group

theorem Axioms.cls_turn (hC : C.Axioms) {a u v : List α} (h : C.IsCompl a u v)
    (L R : List α) :
    C.cls (C.can (L ++ v ++ R)) =
      C.cls L * (C.cls (List.replicate C.n a).flatten)⁻¹ * C.cls u * C.cls R := by
  rw [hC.can_cls, hC.cls_append, hC.cls_append, hC.cls_compl h]
  group

end RankCtx

end BurnsideOdd
end

-- BurnsideOdd/InverseTurn
section
namespace BurnsideOdd

variable {α : Type*}

theorem append_rotate_pow {c₀ t : List α} {M : ℕ} (hc₀ : 0 < c₀.length)
    (ht : t <+: (List.replicate M c₀).flatten) (n : ℕ) :
    t ++ (List.replicate n (c₀.rotate t.length)).flatten =
      (List.replicate n c₀).flatten ++ t := by
  have hl1 : (List.replicate n (c₀.rotate t.length)).flatten.length = n * c₀.length := by
    rw [length_flatten_replicate, List.length_rotate]
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i (n * c₀.length + t.length) with hi | hi
  · rw [getElem?_pow_append_prefix n ht hi]
    rcases Nat.lt_or_ge i t.length with h | h
    · rw [List.getElem?_append_left h, List.getElem?_eq_getElem h, pw_eq_of_prefix ht h]
    · have h2 : i - t.length < (List.replicate n (c₀.rotate t.length)).flatten.length := by
        rw [hl1]
        omega
      rw [List.getElem?_append_right h, List.getElem?_eq_getElem h2,
        ← getElem?_flatten_replicate n _ (List.getElem?_eq_getElem h2), pw_rotate hc₀,
        show t.length + (i - t.length) = i by omega]
  · have h1 : (t ++ (List.replicate n (c₀.rotate t.length)).flatten).length ≤ i := by
      rw [List.length_append, hl1]
      omega
    have h2 : ((List.replicate n c₀).flatten ++ t).length ≤ i := by
      rw [List.length_append, length_flatten_replicate]
      omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.cls_pow (hC : C.Axioms) (c : List α) (k : ℕ) :
    C.cls (List.replicate k c).flatten = C.cls c ^ k := by
  induction k with
  | zero =>
    have e : (List.replicate 0 c).flatten = [] := rfl
    rw [e, hC.cls_nil, pow_zero]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, hC.cls_append, ih, pow_succ']

theorem Axioms.inverse_turn (hC : C.Axioms) (ha : a ∈ C.Root) (hA : L ++ u ++ R ∈ C.Can)
    (hv : C.IsCompl a u v) (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    {P x y S t ŵ : List α} {N : ℕ}
    (hPx : L' ++ D₃ = P ++ x) (hyS : E₃ ++ R' = y ++ S)
    (ht : t ++ x = (List.replicate N (winv C.inv a)).flatten ++ D₂)
    (hŵ : C.IsCompl ((winv C.inv a).rotate t.length) (x ++ v' ++ y) ŵ) :
    C.can (P ++ ŵ ++ S) = L ++ u ++ R := by
  have hc₀l := (hC.root_primitive _ (hC.root_inv a ha)).length_pos
  have hpow : (List.replicate N (winv C.inv a)).flatten ++ D₂ <+:
      (List.replicate (N + C.n) (winv C.inv a)).flatten := by
    refine ⟨v' ++ E₁ ++ winv C.inv u, ?_⟩
    rw [flatten_replicate_add, ← hv.append_winv, T.hv]
    simp
  have htx : t <+: (List.replicate N (winv C.inv a)).flatten ++ D₂ := ⟨x, ht⟩
  have htp : t <+: (List.replicate (N + C.n) (winv C.inv a)).flatten := htx.trans hpow
  have hword := append_rotate_pow hc₀l htp C.n
  have F1 := congrArg C.cls hPx
  have F2 := congrArg C.cls hyS
  have F3 := congrArg C.cls T.hL
  have F3' := congrArg C.cls T.hR
  have F4 := hC.tri_cls _ _ _ T.triD
  have F4' := hC.tri_cls _ _ _ T.triE
  have F5 := congrArg C.cls T.hv
  have F5' := hC.cls_compl hv
  have F6 := congrArg C.cls ht
  have F7 := congrArg C.cls hword
  have F8 : C.cls (winv C.inv a) ^ C.n = (C.cls (List.replicate C.n a).flatten)⁻¹ := by
    rw [← hC.cls_pow, ← winv_pow, hC.cls_winv]
  have FBase := hC.cls_compl hŵ
  simp only [hC.cls_append, hC.cls_pow] at F1 F2 F3 F3' F5 F6 F7 FBase
  have hp : C.cls P = C.cls L' * C.cls D₃ * (C.cls x)⁻¹ := eq_mul_inv_of_mul_eq F1.symm
  have hS : C.cls S = (C.cls y)⁻¹ * (C.cls E₃ * C.cls R') := eq_inv_mul_of_mul_eq F2.symm
  have hX : C.cls x = (C.cls t)⁻¹ * (C.cls (winv C.inv a) ^ N * C.cls D₂) :=
    eq_inv_mul_of_mul_eq F6
  have hq : C.cls ((winv C.inv a).rotate t.length) ^ C.n =
      (C.cls t)⁻¹ * (C.cls (winv C.inv a) ^ C.n * C.cls t) := eq_inv_mul_of_mul_eq F7
  have hU : C.cls u =
      (C.cls (winv C.inv a) ^ C.n)⁻¹ * (C.cls D₂ * C.cls v' * C.cls E₁) := by
    rw [← F5, F5', F8]
    group
  rw [← hC.can_of_mem _ hA]
  apply hC.can_eq_of_cls
  simp only [hC.cls_append]
  rw [FBase, hS, hp, hq, hX, F3, F3', hU, ← F4, ← F4']
  group

end RankCtx

end BurnsideOdd
end

-- BurnsideOdd/RankOfTower
section
namespace BurnsideOdd

namespace TowerGlue

variable {α : Type*}

theorem flatten_replicate_inj {a b : List α} {n : ℕ} (hn : 1 ≤ n)
    (h : (List.replicate n a).flatten = (List.replicate n b).flatten) : a = b := by
  have hl := congrArg List.length h
  rw [length_flatten_replicate, length_flatten_replicate] at hl
  have hab : a.length = b.length := Nat.eq_of_mul_eq_mul_left (by omega) hl
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [hk, List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons] at h
  exact (List.append_inj h hab).1

theorem flatten_replicate_nil (n : ℕ) : (List.replicate n ([] : List α)).flatten = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, List.nil_append]

theorem exists_rotate_pow (a : List α) (n k : ℕ) :
    ∃ j, (List.replicate n (a.rotate k)).flatten = ((List.replicate n a).flatten).rotate j := by
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · have ha : a = [] := List.eq_nil_of_length_eq_zero h0
    refine ⟨0, ?_⟩
    rw [ha, List.rotate_nil, flatten_replicate_nil, List.rotate_nil]
  · rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · refine ⟨0, ?_⟩
      rw [hn0]
      simp
    · obtain ⟨t, ht⟩ : ∃ t, t = a.take (k % a.length) := ⟨_, rfl⟩
      have hmod : k % a.length < a.length := Nat.mod_lt _ hpos
      have htl : t.length = k % a.length := by
        rw [ht, List.length_take]
        omega
      have hta : t <+: a := by
        rw [ht]
        exact List.take_prefix _ _
      obtain ⟨q, hq⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
      have hpa : a <+: (List.replicate n a).flatten := by
        rw [hq, List.replicate_succ, List.flatten_cons]
        exact List.prefix_append _ _
      have hpre : t <+: (List.replicate n a).flatten := hta.trans hpa
      have h := append_rotate_pow hpos hpre n
      obtain ⟨R, hR⟩ := hpre
      refine ⟨t.length, ?_⟩
      have e1 : a.rotate k = a.rotate t.length := by
        rw [htl, List.rotate_mod]
      rw [← hR, List.append_assoc] at h
      have h2 := List.append_cancel_left h
      rw [e1, h2, ← hR, List.rotate_append_length_eq]

def linv {m : ℕ} (p : Fin m × Bool) : Fin m × Bool := (p.1, !p.2)

theorem linv_linv {m : ℕ} (p : Fin m × Bool) : linv (linv p) = p := by
  obtain ⟨x, b⟩ := p
  simp [linv]

theorem linv_ne {m : ℕ} (p : Fin m × Bool) : linv p ≠ p := by
  obtain ⟨x, b⟩ := p
  intro h
  cases b <;> simp [linv] at h

theorem winv_linv {m : ℕ} (w : Wd m) : winv linv w = FreeGroup.invRev w := by
  have e : (linv : Fin m × Bool → Fin m × Bool) = fun g => (g.1, !g.2) := rfl
  unfold winv FreeGroup.invRev
  rw [e, List.map_reverse]

end TowerGlue

namespace Tower

variable {m n τ δ : ℕ} {R : ℕ∞}

noncomputable def ctxWith (T : Tower m n τ δ R) (r : ℕ) (S : ℕ)
    (Tri : Wd m → Wd m → Wd m → Prop) : RankCtx (Fin m × Bool) where
  inv := TowerGlue.linv
  n := n
  τ := τ
  S := S
  Root := {a | (List.replicate n a).flatten ∈ T.Rel r}
  Can := T.Can (r - 1)
  can := T.can (r - 1)
  Tri := Tri
  G := FreeGroup (Fin m) ⧸ T.N (r - 1)
  grp := inferInstance
  cls := fun w => QuotientGroup.mk (FreeGroup.mk w)

noncomputable def ctxS (T : Tower m n τ δ R) (r S : ℕ) : RankCtx (Fin m × Bool) :=
  T.ctxWith r S (T.Tri (r - 1))

noncomputable def ctx (T : Tower m n τ δ R) (r : ℕ) : RankCtx (Fin m × Bool) :=
  T.ctxS r (τ - 1)

theorem root_primitive (T : Tower m n τ δ R) {r : ℕ} (h3 : T.IH3At r) (hn : 1 ≤ n) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel r) : Primitive a := by
  obtain ⟨b, hb, -, e⟩ := h3.1 _ ha
  rw [TowerGlue.flatten_replicate_inj hn e]
  exact hb

theorem root_not_mem (T : Tower m n τ δ R) {r j : ℕ} (h3 : T.IH3At r) (hj : j < r) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel r) : (List.replicate n a).flatten ∉ T.Rel j :=
  fun hmem => Set.disjoint_left.mp (h3.2.2.2 j hj) hmem ha

theorem freeMod_no_root_pow (T : Tower m n τ δ R) (hn : 1 ≤ n) {r j : ℕ} (h3 : T.IH3At r)
    (hj : j < r) {D a : Wd m} (hD : FreeMod n T.Rel τ j D)
    (ha : (List.replicate n a).flatten ∈ T.Rel r) :
    ¬ (List.replicate τ a).flatten <:+: D := by
  apply hD.2 a (T.root_primitive h3 hn ha)
  intro i _ hij
  exact T.root_not_mem h3 (by omega) ha

theorem side_free_tau (T : Tower m n τ δ R) (hn : 1 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (h3 : T.IH3At r) {S : ℕ} (Tri : Wd m → Wd m → Wd m → Prop)
    (hfree : ∀ D₁ D₂ D₃, Tri D₁ D₂ D₃ → FreeMod n T.Rel τ (r - 1) D₁ ∧
      FreeMod n T.Rel τ (r - 1) D₂ ∧ FreeMod n T.Rel τ (r - 1) D₃) :
    ∀ D, (T.ctxWith r S Tri).Side D → ∀ a ∈ (T.ctxWith r S Tri).Root,
      ¬ ((List.replicate τ a).flatten <:+: D) := by
  rintro D ⟨D₁, D₂, D₃, h, hD⟩ a ha
  obtain ⟨f1, f2, f3⟩ := hfree D₁ D₂ D₃ h
  have hj : r - 1 < r := by omega
  rcases hD with e | e | e
  · rw [e]
    exact T.freeMod_no_root_pow hn h3 hj f1 ha
  · rw [e]
    exact T.freeMod_no_root_pow hn h3 hj f2 ha
  · rw [e]
    exact T.freeMod_no_root_pow hn h3 hj f3 ha

theorem side_free_tau_zero (T : Tower m n τ 0 R) (hn : 1 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (h3 : T.IH3At r) {S : ℕ} :
    ∀ D, (T.ctxS r S).Side D → ∀ a ∈ (T.ctxS r S).Root,
      ¬ ((List.replicate τ a).flatten <:+: D) :=
  T.side_free_tau hn r hr h3 _ (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)

theorem ctxWith_axioms (T : Tower m n τ δ R) (r : ℕ) (_hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (h3 : T.IH3At r)
    (S : ℕ) (Tri : Wd m → Wd m → Wd m → Prop)
    (htri : ∀ D₁ D₂ D₃, Tri D₁ D₂ D₃ →
      FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹ ∈ T.N (r - 1))
    (h46 : ∀ x ∈ (T.ctxWith r S Tri).Root, ∀ y ∈ (T.ctxWith r S Tri).Root,
      ¬ ((List.replicate (T.ctxWith r S Tri).τ x).flatten <:+: y))
    (hside : ∀ D, (T.ctxWith r S Tri).Side D → ∀ a ∈ (T.ctxWith r S Tri).Root,
      ¬ ((List.replicate (T.ctxWith r S Tri).S a).flatten <:+: D))
    (h425 : ∀ a ∈ (T.ctxWith r S Tri).Root, ∀ L u R v, L ++ u ++ R ∈ (T.ctxWith r S Tri).Can →
      (T.ctxWith r S Tri).MaxOcc L u R → (T.ctxWith r S Tri).IsCompl a u v →
      (T.ctxWith r S Tri).τ * a.length ≤ u.length →
      u.length + 2 * ((T.ctxWith r S Tri).τ * a.length) ≤ (T.ctxWith r S Tri).n * a.length →
      ∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', (T.ctxWith r S Tri).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (h435l : ∀ a ∈ (T.ctxWith r S Tri).Root, ∀ L u R v, L ++ u ++ R ∈ (T.ctxWith r S Tri).Can →
      (T.ctxWith r S Tri).MaxOcc L u R → (T.ctxWith r S Tri).IsCompl a u v →
      (T.ctxWith r S Tri).τ * a.length ≤ u.length →
      u.length < (T.ctxWith r S Tri).n * a.length →
      ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
        (T.ctxWith r S Tri).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
      ∀ x N, x <:+ L' ++ D₃ →
        x <:+ (List.replicate N (winv (T.ctxWith r S Tri).inv a)).flatten ++ D₂ →
        x.length ≤ max D₂.length D₃.length)
    (h435r : ∀ a ∈ (T.ctxWith r S Tri).Root, ∀ L u R v, L ++ u ++ R ∈ (T.ctxWith r S Tri).Can →
      (T.ctxWith r S Tri).MaxOcc L u R → (T.ctxWith r S Tri).IsCompl a u v →
      (T.ctxWith r S Tri).τ * a.length ≤ u.length →
      u.length < (T.ctxWith r S Tri).n * a.length →
      ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
        (T.ctxWith r S Tri).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
      ∀ y N, y <+: E₃ ++ R' →
        y <+: E₁ ++ winv (T.ctxWith r S Tri).inv u ++
          (List.replicate N (winv (T.ctxWith r S Tri).inv a)).flatten →
        y.length ≤ max E₁.length E₃.length)
    (h11 : ∀ a ∈ (T.ctxWith r S Tri).Root, ∀ L₁ R₁ L₂ R₂ N, (T.ctxWith r S Tri).τ ≤ N →
      L₁ ++ (List.replicate (T.ctxWith r S Tri).τ a).flatten ++ R₁ ∈ (T.ctxWith r S Tri).Can →
      L₂ ++ (List.replicate (T.ctxWith r S Tri).τ a).flatten ++ R₂ ∈ (T.ctxWith r S Tri).Can →
      L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ (T.ctxWith r S Tri).Can) :
    (T.ctxWith r S Tri).Axioms where
  inv_inv := fun x => TowerGlue.linv_linv x
  inv_ne := fun x => TowerGlue.linv_ne x
  root_primitive := by
    intro a ha
    exact T.root_primitive h3 hn ha
  root_rotate := by
    intro a ha k
    obtain ⟨j, hj⟩ := TowerGlue.exists_rotate_pow a n k
    show (List.replicate n (a.rotate k)).flatten ∈ T.Rel r
    rw [hj]
    exact h3.2.1 _ ha j
  root_inv := by
    intro a ha
    show (List.replicate n (winv TowerGlue.linv a)).flatten ∈ T.Rel r
    rw [← winv_pow, TowerGlue.winv_linv]
    exact h3.2.2.1 _ ha
  cor_4_6 := h46
  side_runs := hside
  lemma_4_25 := h425
  lemma_4_35_left := h435l
  lemma_4_35_right := h435r
  cls_nil := by
    show (QuotientGroup.mk (FreeGroup.mk []) : FreeGroup (Fin m) ⧸ T.N (r - 1)) = 1
    rw [← FreeGroup.one_eq_mk]
    rfl
  cls_append := by
    intro x y
    show (QuotientGroup.mk (FreeGroup.mk (x ++ y)) : FreeGroup (Fin m) ⧸ T.N (r - 1)) =
      QuotientGroup.mk (FreeGroup.mk x) * QuotientGroup.mk (FreeGroup.mk y)
    rw [← FreeGroup.mul_mk]
    rfl
  cls_inv := by
    intro x
    show (QuotientGroup.mk (FreeGroup.mk [TowerGlue.linv x]) :
        FreeGroup (Fin m) ⧸ T.N (r - 1)) = (QuotientGroup.mk (FreeGroup.mk [x]))⁻¹
    have e : FreeGroup.mk [TowerGlue.linv x] = (FreeGroup.mk [x])⁻¹ := by
      rw [FreeGroup.inv_mk]
      rfl
    rw [e]
    rfl
  can_cls := by
    intro A
    show (QuotientGroup.mk (FreeGroup.mk (T.can (r - 1) A)) :
        FreeGroup (Fin m) ⧸ T.N (r - 1)) = QuotientGroup.mk (FreeGroup.mk A)
    exact (QuotientGroup.eq.mpr (T.can_equiv hR A)).symm
  can_eq_of_cls := by
    intro A B h
    have h' : (QuotientGroup.mk (FreeGroup.mk A) : FreeGroup (Fin m) ⧸ T.N (r - 1)) =
        QuotientGroup.mk (FreeGroup.mk B) := h
    exact (T.ih8 (r - 1) hR A B).mp (QuotientGroup.eq.mp h')
  can_of_mem := fun A hA => T.ih6 (r - 1) hR A hA
  tri_cls := by
    intro D₁ D₂ D₃ h
    have h1 := (QuotientGroup.eq_one_iff (N := T.N (r - 1)) _).mpr (htri D₁ D₂ D₃ h)
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    show (QuotientGroup.mk (FreeGroup.mk D₁) : FreeGroup (Fin m) ⧸ T.N (r - 1)) *
      QuotientGroup.mk (FreeGroup.mk D₂) = QuotientGroup.mk (FreeGroup.mk D₃)
    exact mul_inv_eq_one.mp h1
  can_mem := fun A => T.can_mem (r - 1) hR A
  ih_11 := h11

theorem ctx_axioms (T : Tower m n τ δ R) (r : ℕ) (S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (h3 : T.IH3At r)
    (h46 : ∀ x ∈ (T.ctxS r S).Root, ∀ y ∈ (T.ctxS r S).Root,
      ¬ ((List.replicate (T.ctxS r S).τ x).flatten <:+: y))
    (hside : ∀ D, (T.ctxS r S).Side D → ∀ a ∈ (T.ctxS r S).Root,
      ¬ ((List.replicate (T.ctxS r S).S a).flatten <:+: D))
    (h425 : ∀ a ∈ (T.ctxS r S).Root, ∀ L u R v, L ++ u ++ R ∈ (T.ctxS r S).Can →
      (T.ctxS r S).MaxOcc L u R → (T.ctxS r S).IsCompl a u v →
      (T.ctxS r S).τ * a.length ≤ u.length →
      u.length + 2 * ((T.ctxS r S).τ * a.length) ≤ (T.ctxS r S).n * a.length →
      ∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', (T.ctxS r S).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (h435l : ∀ a ∈ (T.ctxS r S).Root, ∀ L u R v, L ++ u ++ R ∈ (T.ctxS r S).Can →
      (T.ctxS r S).MaxOcc L u R → (T.ctxS r S).IsCompl a u v →
      (T.ctxS r S).τ * a.length ≤ u.length → u.length < (T.ctxS r S).n * a.length →
      ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', (T.ctxS r S).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
      ∀ x N, x <:+ L' ++ D₃ →
        x <:+ (List.replicate N (winv (T.ctxS r S).inv a)).flatten ++ D₂ →
        x.length ≤ max D₂.length D₃.length)
    (h435r : ∀ a ∈ (T.ctxS r S).Root, ∀ L u R v, L ++ u ++ R ∈ (T.ctxS r S).Can →
      (T.ctxS r S).MaxOcc L u R → (T.ctxS r S).IsCompl a u v →
      (T.ctxS r S).τ * a.length ≤ u.length → u.length < (T.ctxS r S).n * a.length →
      ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', (T.ctxS r S).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
      ∀ y N, y <+: E₃ ++ R' →
        y <+: E₁ ++ winv (T.ctxS r S).inv u ++
          (List.replicate N (winv (T.ctxS r S).inv a)).flatten →
        y.length ≤ max E₁.length E₃.length)
    (h11 : ∀ a ∈ (T.ctxS r S).Root, ∀ L₁ R₁ L₂ R₂ N, (T.ctxS r S).τ ≤ N →
      L₁ ++ (List.replicate (T.ctxS r S).τ a).flatten ++ R₁ ∈ (T.ctxS r S).Can →
      L₂ ++ (List.replicate (T.ctxS r S).τ a).flatten ++ R₂ ∈ (T.ctxS r S).Can →
      L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ (T.ctxS r S).Can) :
    (T.ctxS r S).Axioms :=
  T.ctxWith_axioms r hr hR hn h3 S (T.Tri (r - 1)) (fun _ _ _ h => h.2.2.2)
    h46 hside h425 h435l h435r h11

end Tower

end BurnsideOdd
end

-- BurnsideOdd/Section3
section
namespace BurnsideOdd

variable {m n τ δ : ℕ} {R : ℕ∞}

theorem invRev_flatten_replicate (k : ℕ) (a : Wd m) :
    FreeGroup.invRev (List.replicate k a).flatten =
      (List.replicate k (FreeGroup.invRev a)).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, FreeGroup.invRev_append, ih,
      flatten_replicate_succ']

theorem primitive_invRev {a : Wd m} (ha : Primitive a) : Primitive (FreeGroup.invRev a) := by
  intro u k h
  apply ha (FreeGroup.invRev u) k
  have h2 := congrArg FreeGroup.invRev h
  rw [FreeGroup.invRev_invRev, invRev_flatten_replicate] at h2
  exact h2

theorem infix_invRev {X D : Wd m} (h : X <:+: FreeGroup.invRev D) :
    FreeGroup.invRev X <:+: D := by
  obtain ⟨s, t, e⟩ := h
  refine ⟨FreeGroup.invRev t, FreeGroup.invRev s, ?_⟩
  have h2 := congrArg FreeGroup.invRev e
  rw [FreeGroup.invRev_invRev, FreeGroup.invRev_append, FreeGroup.invRev_append] at h2
  rw [List.append_assoc]
  exact h2

theorem isReduced_invRev {D : Wd m} (h : FreeGroup.IsReduced D) :
    FreeGroup.IsReduced (FreeGroup.invRev D) := by
  apply FreeGroup.IsReduced.of_reduce_eq
  rw [FreeGroup.reduce_invRev, h.reduce_eq]

theorem prefix_invRev_of_suffix {A₂ A : Wd m} (h : A₂ <:+ A) :
    FreeGroup.invRev A₂ <+: FreeGroup.invRev A := by
  obtain ⟨s, e⟩ := h
  exact ⟨FreeGroup.invRev s, by rw [← e, FreeGroup.invRev_append]⟩

theorem suffix_pow_split {L A₁' D₁ a : Wd m} {N t : ℕ} (hN : t ≤ N)
    (e : L ++ (List.replicate N a).flatten = A₁' ++ D₁)
    (hfree : ¬ (List.replicate t a).flatten <:+: D₁) :
    ∃ P, P ++ D₁ = (List.replicate t a).flatten ∧
      A₁' = L ++ (List.replicate (N - t) a).flatten ++ P := by
  obtain ⟨q, rfl⟩ : ∃ q, N = q + t := ⟨N - t, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [flatten_replicate_add, ← List.append_assoc] at e
  have s1 : (List.replicate t a).flatten <:+ A₁' ++ D₁ := ⟨_, e⟩
  have s2 : D₁ <:+ A₁' ++ D₁ := List.suffix_append _ _
  rcases Nat.lt_or_ge (List.replicate t a).flatten.length D₁.length with hlt | hge
  · exfalso
    exact hfree (List.suffix_of_suffix_length_le s1 s2 (Nat.le_of_lt hlt)).isInfix
  · obtain ⟨P, hP⟩ := List.suffix_of_suffix_length_le s2 s1 hge
    refine ⟨P, hP, ?_⟩
    rw [← hP, ← List.append_assoc] at e
    exact (List.append_cancel_right e).symm

theorem FreeMod.no_pow {Rel : ℕ → Set (Wd m)} {α k : ℕ} {D a : Wd m}
    (h : FreeMod n Rel α k D) (ha : Primitive a)
    (hrel : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n a).flatten ∉ Rel j) :
    ¬ (List.replicate α a).flatten <:+: D := h.2 a ha hrel

theorem FreeMod.infix {Rel : ℕ → Set (Wd m)} {α k : ℕ} {D D' : Wd m}
    (h : FreeMod n Rel α k D) (hi : D' <:+: D) : FreeMod n Rel α k D' :=
  ⟨h.1.infix hi, fun a ha hrel hin => h.2 a ha hrel (hin.trans hi)⟩

namespace Tower

def cls (T : Tower m n τ δ R) (i : ℕ) (A : Wd m) : FreeGroup (Fin m) ⧸ T.N i :=
  QuotientGroup.mk' (T.N i) (FreeGroup.mk A)

theorem cls_append (T : Tower m n τ δ R) (i : ℕ) (A B : Wd m) :
    T.cls i (A ++ B) = T.cls i A * T.cls i B := by
  unfold cls
  rw [← FreeGroup.mul_mk, map_mul]

theorem cls_nil (T : Tower m n τ δ R) (i : ℕ) : T.cls i [] = 1 := by
  unfold cls
  rw [← FreeGroup.one_eq_mk, map_one]

theorem cls_invRev (T : Tower m n τ δ R) (i : ℕ) (A : Wd m) :
    T.cls i (FreeGroup.invRev A) = (T.cls i A)⁻¹ := by
  unfold cls
  rw [← FreeGroup.inv_mk, map_inv]

theorem cls_pow (T : Tower m n τ δ R) (i k : ℕ) (a : Wd m) :
    T.cls i (List.replicate k a).flatten = T.cls i a ^ k := by
  unfold cls
  rw [mk_flatten_replicate, map_pow]

theorem cls_eq_one_iff (T : Tower m n τ δ R) (i : ℕ) (A : Wd m) :
    T.cls i A = 1 ↔ FreeGroup.mk A ∈ T.N i :=
  QuotientGroup.eq_one_iff _

theorem cls_eq_iff (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A B : Wd m} :
    T.cls i A = T.cls i B ↔ T.can i A = T.can i B :=
  QuotientGroup.eq.trans (T.ih8 i hi A B)

theorem cls_can (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (A : Wd m) :
    T.cls i (T.can i A) = T.cls i A :=
  (T.cls_eq_iff hi).mpr (T.can_can hi A)

theorem can_eq_of_cls_mem (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A B : Wd m}
    (hA : A ∈ T.Can i) (h : T.cls i B = T.cls i A) : T.can i B = A := by
  rw [(T.cls_eq_iff hi).mp h, T.ih6 i hi A hA]

theorem mem_can_isReduced (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {W : Wd m}
    (h : W ∈ T.Can i) : FreeGroup.IsReduced W := by
  have h0 := T.can_mono_mem (Nat.zero_le i) hi h
  rw [T.ih1_zero] at h0
  obtain ⟨B, hB⟩ := h0
  apply FreeGroup.IsReduced.of_reduce_eq
  rw [← hB, T.can_zero, FreeGroup.reduce.idem]

theorem isReduced_append_self_of_pow (T : Tower m n τ δ R) (hτ : 2 ≤ τ) {i : ℕ}
    (hi : (i : ℕ∞) ≤ R) {a W : Wd m}
    (hin : (List.replicate τ a).flatten <:+: W) (hW : W ∈ T.Can i) :
    FreeGroup.IsReduced (a ++ a) := by
  obtain ⟨q, rfl⟩ : ∃ q, τ = 2 + q := ⟨τ - 2, by omega⟩
  rw [flatten_replicate_add] at hin
  have e : (List.replicate 2 a).flatten = a ++ a := by simp [List.replicate_succ]
  rw [e] at hin
  have i1 : a ++ a <:+: a ++ a ++ (List.replicate q a).flatten :=
    ⟨[], (List.replicate q a).flatten, by simp⟩
  exact (T.mem_can_isReduced hi hW).infix (i1.trans hin)

def H7 (T : Tower m n τ δ R) : Prop :=
  ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A : Wd m),
    T.can i (FreeGroup.invRev A) = FreeGroup.invRev (T.can i A)

def H11 (T : Tower m n τ δ R) : Prop :=
  ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A →
    FreeGroup.IsReduced (A ++ A) →
    (∀ j, j ≤ i → (List.replicate n A).flatten ∉ T.Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ T.Can i →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ T.Can i →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ T.Can i

def H12 (T : Tower m n τ δ R) (ε : ℕ) : Prop :=
  ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A A₁ : Wd m), A ∈ T.Can i → A₁ <+: A →
    ∃ A₁' D₁ D₃ : Wd m, CanTriAt n τ T.Rel i (i + ε) D₁ [] D₃ ∧ A₁ = A₁' ++ D₁ ∧
      T.can i A₁ = A₁' ++ D₃

theorem nil_mem_can (T : Tower m n τ δ R) (hn : 10 * τ + 10 ≤ n) {i : ℕ} (hi : (i : ℕ∞) ≤ R) :
    ([] : Wd m) ∈ T.Can i :=
  T.mem_can_of_cubeFree hn FreeGroup.IsReduced.nil (cubeFree_of_length_lt (by simp)) i hi

theorem can_nil (T : Tower m n τ δ R) (hn : 10 * τ + 10 ≤ n) {i : ℕ} (hi : (i : ℕ∞) ≤ R) :
    T.can i [] = [] :=
  T.ih6 i hi [] (T.nil_mem_can hn hi)

theorem invRev_mem_can (T : Tower m n τ δ R) (h7 : T.H7) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A : Wd m}
    (hA : A ∈ T.Can i) : FreeGroup.invRev A ∈ T.Can i := by
  have h := T.can_mem i hi (FreeGroup.invRev A)
  rw [h7 i hi A, T.ih6 i hi A hA] at h
  exact h

theorem can_append_right (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (A B : Wd m) :
    T.can i (A ++ T.can i B) = T.can i (A ++ B) := by
  apply (T.cls_eq_iff hi).mp
  rw [T.cls_append, T.cls_append, T.cls_can hi]

theorem can_append_can (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (A B : Wd m) :
    T.can i (T.can i A ++ T.can i B) = T.can i (A ++ B) := by
  rw [T.can_append_left hi, T.can_append_right hi]

theorem triAt_cls (T : Tower m n τ δ R) {i k : ℕ} {D₁ D₂ D₃ : Wd m}
    (h : CanTriAt n τ T.Rel i k D₁ D₂ D₃) : T.cls i D₁ * T.cls i D₂ = T.cls i D₃ := by
  have h4 : FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹ ∈ T.N i := h.2.2.2
  have h5 : QuotientGroup.mk' (T.N i)
      (FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr h4
  rw [map_mul, map_mul, map_inv] at h5
  exact mul_inv_eq_one.mp h5

theorem freeMod_invRev (T : Tower m n τ δ R) {α k : ℕ} (hk : (k : ℕ∞) ≤ R) {D : Wd m}
    (h : FreeMod n T.Rel α k D) : FreeMod n T.Rel α k (FreeGroup.invRev D) := by
  refine ⟨isReduced_invRev h.1, fun a ha hrel hin => ?_⟩
  have h1 := infix_invRev hin
  rw [invRev_flatten_replicate] at h1
  refine h.2 (FreeGroup.invRev a) (primitive_invRev ha) (fun j hj1 hj2 hmem => ?_) h1
  have h2 := T.ih3_inv j (rk_mono hj2 hk) _ hmem
  rw [invRev_flatten_replicate, FreeGroup.invRev_invRev] at h2
  exact hrel j hj1 hj2 h2

theorem ih12_suffix (T : Tower m n τ δ R) {ε : ℕ} (h7 : T.H7) (h12 : T.H12 ε) {i : ℕ}
    (hk : ((i + ε : ℕ) : ℕ∞) ≤ R)
    {A A₂ : Wd m} (hA : A ∈ T.Can i) (hs : A₂ <:+ A) :
    ∃ E₂ E₃ A₂' : Wd m, CanTriAt n τ T.Rel i (i + ε) [] E₂ E₃ ∧ A₂ = E₂ ++ A₂' ∧
      T.can i A₂ = E₃ ++ A₂' := by
  have hi : (i : ℕ∞) ≤ R := rk_add_left hk
  obtain ⟨A₁', D₁, D₃, tri, e1, e2⟩ :=
    h12 i hi _ _ (T.invRev_mem_can h7 hi hA) (prefix_invRev_of_suffix hs)
  have hc := T.triAt_cls tri
  rw [T.cls_nil, mul_one] at hc
  refine ⟨FreeGroup.invRev D₁, FreeGroup.invRev D₃, FreeGroup.invRev A₁',
    ⟨tri.2.1, T.freeMod_invRev hk tri.1, T.freeMod_invRev hk tri.2.2.1, ?_⟩, ?_, ?_⟩
  · have h5 : QuotientGroup.mk' (T.N i) (FreeGroup.mk [] *
        FreeGroup.mk (FreeGroup.invRev D₁) * (FreeGroup.mk (FreeGroup.invRev D₃))⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv]
      have c1 : QuotientGroup.mk' (T.N i) (FreeGroup.mk ([] : Wd m)) = 1 := T.cls_nil i
      have c2 : QuotientGroup.mk' (T.N i) (FreeGroup.mk (FreeGroup.invRev D₁)) =
          (T.cls i D₁)⁻¹ := T.cls_invRev i D₁
      have c3 : QuotientGroup.mk' (T.N i) (FreeGroup.mk (FreeGroup.invRev D₃)) =
          (T.cls i D₃)⁻¹ := T.cls_invRev i D₃
      rw [c1, c2, c3, hc, one_mul, inv_inv, inv_mul_cancel]
    have h6 : FreeGroup.mk [] * FreeGroup.mk (FreeGroup.invRev D₁) *
        (FreeGroup.mk (FreeGroup.invRev D₃))⁻¹ ∈ T.N i := (QuotientGroup.eq_one_iff _).mp h5
    exact h6
  · have h2 := congrArg FreeGroup.invRev e1
    rw [FreeGroup.invRev_invRev, FreeGroup.invRev_append] at h2
    exact h2
  · rw [h7 i hi] at e2
    have h2 := congrArg FreeGroup.invRev e2
    rw [FreeGroup.invRev_invRev, FreeGroup.invRev_append] at h2
    exact h2

theorem cor_3_7_aux (T : Tower m n τ δ R) {ε : ℕ} (h12 : T.H12 ε) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    {a L W : Wd m} {N : ℕ}
    (ha : Primitive a) (hrel : ∀ j, j ≤ i + ε → (List.replicate n a).flatten ∉ T.Rel j)
    (hN : τ ≤ N) (hpre : L ++ (List.replicate N a).flatten <+: W) (hW : W ∈ T.Can i) :
    ∃ X, T.cls i X = T.cls i (List.replicate τ a).flatten ∧
      T.can i (L ++ (List.replicate N a).flatten) =
        L ++ (List.replicate (N - τ) a).flatten ++ X := by
  obtain ⟨A₁', D₁, D₃, tri, e1, e2⟩ := h12 i hi W _ hW hpre
  obtain ⟨P, hP, hA⟩ := suffix_pow_split hN e1 (tri.1.no_pow ha (fun j _ h2 => hrel j h2))
  have ht := T.triAt_cls tri
  rw [T.cls_nil, mul_one] at ht
  refine ⟨P ++ D₃, ?_, ?_⟩
  · rw [T.cls_append, ← ht, ← T.cls_append, hP]
  · rw [e2, hA]
    simp only [List.append_assoc]

theorem cor_3_7_left (T : Tower m n τ δ R) {ε : ℕ} (h11 : T.H11) (h12 : T.H12 ε) (i : ℕ)
    (hi : (i : ℕ∞) ≤ R) {a : Wd m} (ha : Primitive a) (hcr : FreeGroup.IsReduced (a ++ a))
    (hrel : ∀ j, j ≤ i + ε → (List.replicate n a).flatten ∉ T.Rel j) :
    ∃ X, T.cls i X = T.cls i (List.replicate τ a).flatten ∧
      ∀ (L W : Wd m) (N : ℕ), 2 * τ ≤ N → L ++ (List.replicate N a).flatten <+: W →
        W ∈ T.Can i →
        T.can i (L ++ (List.replicate N a).flatten) =
          L ++ (List.replicate (N - τ) a).flatten ++ X := by
  by_cases hex : ∃ (L₀ W₀ : Wd m) (N₀ : ℕ), 2 * τ ≤ N₀ ∧
      L₀ ++ (List.replicate N₀ a).flatten <+: W₀ ∧ W₀ ∈ T.Can i
  · obtain ⟨L₀, W₀, N₀, hN₀, hpre₀, hW₀⟩ := hex
    obtain ⟨X, hX, e₀⟩ := T.cor_3_7_aux h12 hi ha hrel (by omega) hpre₀ hW₀
    refine ⟨X, hX, ?_⟩
    intro L W N hN hpre hW
    have m0 : L₀ ++ (List.replicate (N₀ - τ) a).flatten ++ X ∈ T.Can i := by
      rw [← e₀]
      exact T.can_mem i hi _
    obtain ⟨q₀, hq₀⟩ : ∃ q₀, N₀ - τ = q₀ + τ := ⟨N₀ - 2 * τ, by omega⟩
    rw [hq₀, flatten_replicate_add, ← List.append_assoc] at m0
    obtain ⟨t, ht⟩ := hpre
    obtain ⟨q, hq⟩ : ∃ q, N = τ + q := ⟨N - τ, by omega⟩
    have hW' : L ++ (List.replicate τ a).flatten ++ ((List.replicate q a).flatten ++ t) ∈
        T.Can i := by
      have e : L ++ (List.replicate τ a).flatten ++ ((List.replicate q a).flatten ++ t) = W := by
        rw [← ht, hq, flatten_replicate_add]
        simp only [List.append_assoc]
      rw [e]
      exact hW
    have hNq : N - τ = q := by omega
    have m1 := h11 i hi a L _ _ X ha hcr (fun j hj => hrel j (by omega)) hW' m0 q (by omega)
    rw [hNq]
    apply T.can_eq_of_cls_mem hi m1
    simp only [T.cls_append, T.cls_pow, hX]
    have eN : N = q + τ := by omega
    rw [eN, pow_add, mul_assoc]
  · refine ⟨(List.replicate τ a).flatten, rfl, ?_⟩
    intro L W N hN hpre hW
    exact absurd ⟨L, W, N, hN, hpre, hW⟩ hex

theorem cor_3_7_right (T : Tower m n τ δ R) {ε : ℕ} (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 ε)
    (i : ℕ) (hk : ((i + ε : ℕ) : ℕ∞) ≤ R) {a : Wd m} (ha : Primitive a)
    (hcr : FreeGroup.IsReduced (a ++ a))
    (hrel : ∀ j, j ≤ i + ε → (List.replicate n a).flatten ∉ T.Rel j) :
    ∃ Y, T.cls i Y = T.cls i (List.replicate τ a).flatten ∧
      ∀ (R W : Wd m) (N : ℕ), 2 * τ ≤ N → (List.replicate N a).flatten ++ R <:+ W →
        W ∈ T.Can i →
        T.can i ((List.replicate N a).flatten ++ R) =
          Y ++ (List.replicate (N - τ) a).flatten ++ R := by
  have hi : (i : ℕ∞) ≤ R := rk_add_left hk
  have ha' := primitive_invRev ha
  have hcr' : FreeGroup.IsReduced (FreeGroup.invRev a ++ FreeGroup.invRev a) := by
    rw [← FreeGroup.invRev_append]
    exact isReduced_invRev hcr
  have hrel' : ∀ j, j ≤ i + ε →
      (List.replicate n (FreeGroup.invRev a)).flatten ∉ T.Rel j := by
    intro j hj hmem
    have h2 := T.ih3_inv j (rk_mono hj hk) _ hmem
    rw [invRev_flatten_replicate, FreeGroup.invRev_invRev] at h2
    exact hrel j hj h2
  obtain ⟨X', hX', hall⟩ := T.cor_3_7_left h11 h12 i hi ha' hcr' hrel'
  refine ⟨FreeGroup.invRev X', ?_, ?_⟩
  · rw [T.cls_invRev, hX', ← invRev_flatten_replicate, T.cls_invRev, inv_inv]
  · intro R W N hN hsuf hW
    have hW' := T.invRev_mem_can h7 hi hW
    have hpre : FreeGroup.invRev R ++ (List.replicate N (FreeGroup.invRev a)).flatten <+:
        FreeGroup.invRev W := by
      have h1 := prefix_invRev_of_suffix hsuf
      rw [FreeGroup.invRev_append, invRev_flatten_replicate] at h1
      exact h1
    have e := hall (FreeGroup.invRev R) (FreeGroup.invRev W) N hN hpre hW'
    have e2 : FreeGroup.invRev R ++ (List.replicate N (FreeGroup.invRev a)).flatten =
        FreeGroup.invRev ((List.replicate N a).flatten ++ R) := by
      rw [FreeGroup.invRev_append, invRev_flatten_replicate]
    rw [e2, h7 i hi] at e
    have e3 := congrArg FreeGroup.invRev e
    rw [FreeGroup.invRev_invRev] at e3
    rw [e3]
    simp only [FreeGroup.invRev_append, invRev_flatten_replicate, FreeGroup.invRev_invRev,
      List.append_assoc]

theorem cor_3_7 (T : Tower m n τ δ R) {ε : ℕ} (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 ε) (i : ℕ)
    (hk : ((i + ε : ℕ) : ℕ∞) ≤ R)
    {a : Wd m} (ha : Primitive a) (hcr : FreeGroup.IsReduced (a ++ a))
    (hrel : ∀ j, j ≤ i + ε → (List.replicate n a).flatten ∉ T.Rel j) :
    ∃ X Y, T.cls i X = T.cls i (List.replicate τ a).flatten ∧
      T.cls i Y = T.cls i (List.replicate τ a).flatten ∧
      (∀ (L W : Wd m) (N : ℕ), 2 * τ ≤ N → L ++ (List.replicate N a).flatten <+: W →
        W ∈ T.Can i →
        T.can i (L ++ (List.replicate N a).flatten) =
          L ++ (List.replicate (N - τ) a).flatten ++ X) ∧
      (∀ (R W : Wd m) (N : ℕ), 2 * τ ≤ N → (List.replicate N a).flatten ++ R <:+ W →
        W ∈ T.Can i →
        T.can i ((List.replicate N a).flatten ++ R) =
          Y ++ (List.replicate (N - τ) a).flatten ++ R) ∧
      ∀ (L A R : Wd m) (N₁ N₂ : ℕ), 2 * τ ≤ N₁ → 2 * τ ≤ N₂ →
        L ++ (List.replicate N₁ a).flatten ++ A ++ (List.replicate N₂ a).flatten ++ R ∈
          T.Can i →
        T.can i ((List.replicate N₁ a).flatten ++ A ++ (List.replicate N₂ a).flatten) =
          Y ++ (List.replicate (N₁ - τ) a).flatten ++ A ++
            (List.replicate (N₂ - τ) a).flatten ++ X := by
  have hi : (i : ℕ∞) ≤ R := rk_add_left hk
  obtain ⟨X, hX, hl⟩ := T.cor_3_7_left h11 h12 i hi ha hcr hrel
  obtain ⟨Y, hY, hr⟩ := T.cor_3_7_right h7 h11 h12 i hk ha hcr hrel
  refine ⟨X, Y, hX, hY, hl, hr, ?_⟩
  intro L A R N₁ N₂ h1 h2 hW
  have e1 := hl (L ++ (List.replicate N₁ a).flatten ++ A) _ N₂ h2 ⟨R, rfl⟩ hW
  have m1 : L ++ (List.replicate N₁ a).flatten ++ A ++ (List.replicate (N₂ - τ) a).flatten ++ X ∈
      T.Can i := by
    rw [← e1]
    exact T.can_mem i hi _
  have hs : (List.replicate N₁ a).flatten ++ (A ++ (List.replicate (N₂ - τ) a).flatten ++ X) <:+
      L ++ (List.replicate N₁ a).flatten ++ A ++ (List.replicate (N₂ - τ) a).flatten ++ X :=
    ⟨L, by simp only [List.append_assoc]⟩
  have e2 := hr (A ++ (List.replicate (N₂ - τ) a).flatten ++ X) _ N₁ h1 hs m1
  have e3 : T.can i ((List.replicate N₁ a).flatten ++ A ++ (List.replicate N₂ a).flatten) =
      T.can i ((List.replicate N₁ a).flatten ++
        (A ++ (List.replicate (N₂ - τ) a).flatten ++ X)) := by
    apply (T.cls_eq_iff hi).mp
    obtain ⟨q, hq⟩ : ∃ q, N₂ = q + τ := ⟨N₂ - τ, by omega⟩
    have hq' : N₂ - τ = q := by omega
    rw [hq']
    simp only [T.cls_append, T.cls_pow, hX, mul_assoc]
    rw [hq, pow_add]
  rw [e3, e2]
  simp only [List.append_assoc]

theorem can_block_right (T : Tower m n τ δ R) (h11 : T.H11) {i : ℕ}
    (hi : (i : ℕ∞) ≤ R) {a U W V Z Z' : Wd m}
    (ha : Primitive a) (hcr : FreeGroup.IsReduced (a ++ a))
    (hrel : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j)
    (h₁ : T.can i (U ++ (List.replicate τ a).flatten ++ Z) =
      W ++ (List.replicate τ a).flatten ++ Z)
    (h₂ : V ++ (List.replicate τ a).flatten ++ Z' ∈ T.Can i) :
    T.can i (U ++ (List.replicate τ a).flatten ++ Z') =
      W ++ (List.replicate τ a).flatten ++ Z' := by
  have m1 : W ++ (List.replicate τ a).flatten ++ Z ∈ T.Can i := by
    rw [← h₁]
    exact T.can_mem i hi _
  have m3 := h11 i hi a W Z V Z' ha hcr hrel m1 h₂ τ (Nat.le_refl _)
  apply T.can_eq_of_cls_mem hi m3
  have c1 : T.cls i (W ++ (List.replicate τ a).flatten ++ Z) =
      T.cls i (U ++ (List.replicate τ a).flatten ++ Z) := by
    rw [← h₁, T.cls_can hi]
  simp only [T.cls_append] at c1
  have hWU : T.cls i W = T.cls i U := mul_right_cancel (mul_right_cancel c1)
  simp only [T.cls_append, hWU]

theorem can_block_left (T : Tower m n τ δ R) (h11 : T.H11) {i : ℕ}
    (hi : (i : ℕ∞) ≤ R) {a U W V Z Z' : Wd m}
    (ha : Primitive a) (hcr : FreeGroup.IsReduced (a ++ a))
    (hrel : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j)
    (h₁ : T.can i (Z ++ (List.replicate τ a).flatten ++ U) =
      Z ++ (List.replicate τ a).flatten ++ W)
    (h₂ : Z' ++ (List.replicate τ a).flatten ++ V ∈ T.Can i) :
    T.can i (Z' ++ (List.replicate τ a).flatten ++ U) =
      Z' ++ (List.replicate τ a).flatten ++ W := by
  have m1 : Z ++ (List.replicate τ a).flatten ++ W ∈ T.Can i := by
    rw [← h₁]
    exact T.can_mem i hi _
  have m3 := h11 i hi a Z' V Z W ha hcr hrel h₂ m1 τ (Nat.le_refl _)
  apply T.can_eq_of_cls_mem hi m3
  have c1 : T.cls i (Z ++ (List.replicate τ a).flatten ++ W) =
      T.cls i (Z ++ (List.replicate τ a).flatten ++ U) := by
    rw [← h₁, T.cls_can hi]
  simp only [T.cls_append] at c1
  have hWU : T.cls i W = T.cls i U := mul_left_cancel c1
  simp only [T.cls_append, hWU]

theorem cor_3_9_left (T : Tower m n τ δ R) (h11 : T.H11) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    {a B' D₁ D₂ D₃ X M L L₁ : Wd m} (ha : Primitive a) (hcr : FreeGroup.IsReduced (a ++ a))
    (hrel : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j)
    (hcan : T.can i ((L ++ (List.replicate τ a).flatten ++ M ++ D₁ ++ X) ++
        (FreeGroup.invRev X ++ D₂ ++ B')) =
      L ++ (List.replicate τ a).flatten ++ M ++ D₃ ++ B')
    (hA₂ : L₁ ++ (List.replicate τ a).flatten ++ M ++ D₁ ++ X ∈ T.Can i) :
    T.can i ((L₁ ++ (List.replicate τ a).flatten ++ M ++ D₁ ++ X) ++
        (FreeGroup.invRev X ++ D₂ ++ B')) =
      L₁ ++ (List.replicate τ a).flatten ++ M ++ D₃ ++ B' := by
  have e : ∀ Z : Wd m, (Z ++ (List.replicate τ a).flatten ++ M ++ D₁ ++ X) ++
      (FreeGroup.invRev X ++ D₂ ++ B') =
      Z ++ (List.replicate τ a).flatten ++ (M ++ D₁ ++ X ++ (FreeGroup.invRev X ++ D₂ ++ B')) := by
    intro Z
    simp only [List.append_assoc]
  have e2 : ∀ Z : Wd m, Z ++ (List.replicate τ a).flatten ++ M ++ D₃ ++ B' =
      Z ++ (List.replicate τ a).flatten ++ (M ++ D₃ ++ B') := by
    intro Z
    simp only [List.append_assoc]
  have e3 : L₁ ++ (List.replicate τ a).flatten ++ M ++ D₁ ++ X =
      L₁ ++ (List.replicate τ a).flatten ++ (M ++ D₁ ++ X) := by
    simp only [List.append_assoc]
  rw [e L, e2 L] at hcan
  rw [e3] at hA₂
  rw [e L₁, e2 L₁]
  exact T.can_block_left h11 hi ha hcr hrel hcan hA₂

end Tower

end BurnsideOdd
end

-- BurnsideOdd/Section41
section
namespace BurnsideOdd

namespace S41

variable {α : Type*}

theorem pow_one (a : List α) : (List.replicate 1 a).flatten = a := by simp

theorem pow_two (a : List α) : (List.replicate 2 a).flatten = a ++ a := by
  simp [List.replicate_succ]

theorem pow_prefix_pow (a : List α) {j k : ℕ} (h : j ≤ k) :
    (List.replicate j a).flatten <+: (List.replicate k a).flatten := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  rw [flatten_replicate_add]
  exact List.prefix_append _ _

theorem pow_mul (a : List α) (j k : ℕ) :
    (List.replicate k (List.replicate j a).flatten).flatten =
      (List.replicate (k * j) a).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (k + 1) * j = j + k * j := by ring
    rw [List.replicate_succ, List.flatten_cons, ih, e, flatten_replicate_add]

theorem pow_ne_nil {a : List α} (ha : a ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    (List.replicate k a).flatten ≠ [] := by
  intro h
  have hl := congrArg List.length h
  rw [length_flatten_replicate, List.length_nil] at hl
  have hal : 0 < a.length := List.length_pos_iff.mpr ha
  have h2 : 1 * a.length ≤ k * a.length := Nat.mul_le_mul_right _ hk
  omega

theorem comm_common_pow : ∀ (N : ℕ) (a b : List α), a.length + b.length ≤ N →
    a ++ b = b ++ a →
    ∃ (u : List α) (i j : ℕ), a = (List.replicate i u).flatten ∧
      b = (List.replicate j u).flatten := by
  intro N
  induction N with
  | zero =>
    intro a b hN _
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], 0, 0, by simp [ha], by simp [hb]⟩
  | succ N ih =>
    intro a b hN hab
    by_cases ha : a = []
    · exact ⟨b, 0, 1, by simp [ha], by simp⟩
    by_cases hb : b = []
    · exact ⟨a, 1, 0, by simp, by simp [hb]⟩
    have hal : 0 < a.length := List.length_pos_iff.mpr ha
    have hbl : 0 < b.length := List.length_pos_iff.mpr hb
    rcases Nat.le_total a.length b.length with hle | hle
    · have p1 : a <+: a ++ b := List.prefix_append a b
      have p2 : b <+: a ++ b := by
        rw [hab]
        exact List.prefix_append b a
      obtain ⟨b', rfl⟩ := List.prefix_of_prefix_length_le p1 p2 hle
      have h3 : a ++ (a ++ b') = a ++ (b' ++ a) := by
        rw [← List.append_assoc a b' a]
        exact hab
      have h2 : a ++ b' = b' ++ a := List.append_cancel_left h3
      have hN' : a.length + b'.length ≤ N := by
        simp only [List.length_append] at hN
        omega
      obtain ⟨u, i, j, hi, hj⟩ := ih a b' hN' h2
      exact ⟨u, i, i + j, hi, by rw [flatten_replicate_add, ← hi, ← hj]⟩
    · have p1 : b <+: b ++ a := List.prefix_append b a
      have p2 : a <+: b ++ a := by
        rw [← hab]
        exact List.prefix_append a b
      obtain ⟨a', rfl⟩ := List.prefix_of_prefix_length_le p1 p2 hle
      have h3 : b ++ (a' ++ b) = b ++ (b ++ a') := by
        rw [← List.append_assoc b a' b]
        exact hab
      have h2 : a' ++ b = b ++ a' := List.append_cancel_left h3
      have hN' : a'.length + b.length ≤ N := by
        simp only [List.length_append] at hN
        omega
      obtain ⟨u, i, j, hi, hj⟩ := ih a' b hN' h2
      exact ⟨u, j + i, j, by rw [flatten_replicate_add, ← hi, ← hj], hj⟩

theorem primitive_comm_eq {a b : List α} (ha : Primitive a) (hb : Primitive b)
    (hab : a ++ b = b ++ a) : a = b := by
  obtain ⟨u, i, j, hi, hj⟩ := comm_common_pow _ a b (Nat.le_refl _) hab
  have h1 := ha u i hi
  have h2 := hb u j hj
  rw [hi, hj, h1, h2]

theorem primitive_root_unique {a b : List α} (ha : Primitive a) (hb : Primitive b)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h : (List.replicate k a).flatten = (List.replicate l b).flatten) : a = b := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have e : k = 1 := by omega
    rw [e, pow_one] at h
    have h1 := ha b l h
    rw [h1, pow_one] at h
    exact h
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · have e : l = 1 := by omega
    rw [e, pow_one] at h
    have h1 := hb a k h.symm
    rw [h1, pow_one] at h
    exact h
  apply primitive_comm_eq ha hb
  have hcx : (List.replicate k a).flatten <+: (List.replicate k a).flatten := List.prefix_refl _
  have hcy : (List.replicate k a).flatten <+: (List.replicate l b).flatten := by
    rw [h]
  have l1 : (List.replicate k a).flatten.length = k * a.length := length_flatten_replicate _ _
  have l2 : (List.replicate k a).flatten.length = l * b.length := by
    rw [h, length_flatten_replicate]
  have m1 : 2 * a.length ≤ k * a.length := Nat.mul_le_mul_right _ hk2
  have m2 : 2 * b.length ≤ l * b.length := Nat.mul_le_mul_right _ hl2
  exact lemma_4_9_list hcx hcy (by omega)

theorem exists_primitive_root : ∀ (N : ℕ) (w : List α), w.length ≤ N → w ≠ [] →
    ∃ (a : List α) (k : ℕ), Primitive a ∧ 1 ≤ k ∧ w = (List.replicate k a).flatten := by
  intro N
  induction N with
  | zero =>
    intro w hN hw
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hw
  | succ N ih =>
    intro w hN hw
    by_cases hp : Primitive w
    · exact ⟨w, 1, hp, Nat.le_refl _, (pow_one w).symm⟩
    · unfold Primitive at hp
      push_neg at hp
      obtain ⟨u, k, hwk, hk1⟩ := hp
      have hu : u ≠ [] := by
        intro e
        rw [e, TowerGlue.flatten_replicate_nil] at hwk
        exact hw hwk
      have hk2 : 2 ≤ k := by
        rcases Nat.lt_or_ge k 2 with h | h
        · exfalso
          have h0 : k = 0 := by omega
          rw [h0] at hwk
          exact hw (by simpa using hwk)
        · exact h
      have hl := congrArg List.length hwk
      rw [length_flatten_replicate] at hl
      have hul : 0 < u.length := List.length_pos_iff.mpr hu
      have m1 : 2 * u.length ≤ k * u.length := Nat.mul_le_mul_right _ hk2
      obtain ⟨a, j, hpa, hj, hua⟩ := ih u (by omega) hu
      refine ⟨a, k * j, hpa, Nat.mul_pos (by omega) hj, ?_⟩
      rw [hwk, hua, pow_mul]

theorem pow_eq_pow_primitive {A A₁ : List α} {N K : ℕ} (hA : A ≠ []) (hN : 1 ≤ N)
    (hp : Primitive A₁)
    (h : (List.replicate N A).flatten = (List.replicate K A₁).flatten) :
    ∃ t, 1 ≤ t ∧ A = (List.replicate t A₁).flatten := by
  obtain ⟨a, j, hpa, hj, hAa⟩ := exists_primitive_root _ A (Nat.le_refl _) hA
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · exfalso
      rw [h0] at h
      exact pow_ne_nil hA hN (by simpa using h)
    · exact h0
  have h2 : (List.replicate (N * j) a).flatten = (List.replicate K A₁).flatten := by
    rw [← pow_mul, ← hAa]
    exact h
  have e : a = A₁ := primitive_root_unique hpa hp (Nat.mul_pos hN hj) hK h2
  exact ⟨j, hj, by rw [← e]; exact hAa⟩

theorem primitive_of_length_one {a : List α} (h : a.length = 1) : Primitive a := by
  intro u k hk
  have hl := congrArg List.length hk
  rw [length_flatten_replicate, h] at hl
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0] at hl
    omega
  · rcases Nat.lt_or_ge k 2 with h2 | h2
    · omega
    · exfalso
      rcases Nat.eq_zero_or_pos u.length with hu | hu
      · rw [hu] at hl
        omega
      · have m1 : 2 * u.length ≤ k * u.length := Nat.mul_le_mul_right _ h2
        omega

end S41

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace S41

theorem cycRed_pow_isReduced {A : Wd m} (h : CycRed A) (k : ℕ) :
    FreeGroup.IsReduced (List.replicate k A).flatten := by
  by_cases hA : A = []
  · rw [hA, TowerGlue.flatten_replicate_nil]
    exact FreeGroup.IsReduced.nil
  · have h1 : ∀ j, FreeGroup.IsReduced (List.replicate (j + 1) A).flatten := by
      intro j
      induction j with
      | zero =>
        rw [pow_one]
        have i1 : A <:+: A ++ A := ⟨[], A, by simp⟩
        exact FreeGroup.IsReduced.infix h i1
      | succ j ih =>
        rw [flatten_replicate_succ', flatten_replicate_succ']
        exact FreeGroup.IsReduced.append_overlap
          (by rw [← flatten_replicate_succ']; exact ih) h hA
    cases k with
    | zero => exact FreeGroup.IsReduced.nil
    | succ k => exact h1 k

theorem cycRed_pow {A : Wd m} (h : CycRed A) (k : ℕ) : CycRed (List.replicate k A).flatten := by
  unfold CycRed
  rw [← flatten_replicate_add]
  exact cycRed_pow_isReduced h (k + k)

theorem cycRed_of_pow {A : Wd m} {k : ℕ} (hk : 1 ≤ k) (h : CycRed (List.replicate k A).flatten) :
    CycRed A := by
  unfold CycRed at h ⊢
  rw [← flatten_replicate_add] at h
  have p : (List.replicate 2 A).flatten <+: (List.replicate (k + k) A).flatten :=
    pow_prefix_pow A (by omega)
  rw [pow_two] at p
  exact FreeGroup.IsReduced.infix h p.isInfix

end S41

namespace Tower

theorem cycl_cycRed (T : Tower m n τ δ R) {i : ℕ} {A : Wd m} (h : A ∈ T.Cycl i) : CycRed A := by
  cases i with
  | zero => exact h
  | succ i => exact h.1

end Tower

namespace S41

variable {α : Type*}

theorem rotate_infix_double (l : List α) (k : ℕ) : l.rotate k <:+: l ++ l := by
  rw [List.rotate_eq_drop_append_take_mod]
  refine ⟨l.take (k % l.length), l.drop (k % l.length), ?_⟩
  have e : l.take (k % l.length) ++ (l.drop (k % l.length) ++ l.take (k % l.length)) ++
      l.drop (k % l.length) =
      (l.take (k % l.length) ++ l.drop (k % l.length)) ++
        (l.take (k % l.length) ++ l.drop (k % l.length)) := by
    simp only [List.append_assoc]
  rw [e, List.take_append_drop]

end S41

theorem CycContains.infix_double {w A : Wd m} (h : CycContains w A) : A <:+: w ++ w := by
  obtain ⟨k, hk⟩ := h
  exact hk.trans (S41.rotate_infix_double w k)

theorem CycContains.length_le {w A : Wd m} (h : CycContains w A) : A.length ≤ w.length := by
  obtain ⟨k, hk⟩ := h
  have hl := hk.length_le
  rw [List.length_rotate] at hl
  exact hl

theorem cycContains_trans {τ : ℕ} (hτ : 2 ≤ τ) {x a u : Wd m}
    (h1 : CycContains x (List.replicate τ a).flatten) (h2 : CycContains a u) :
    CycContains x u := by
  obtain ⟨k, hk⟩ := h1
  have i1 := h2.infix_double
  have p : (List.replicate 2 a).flatten <+: (List.replicate τ a).flatten :=
    S41.pow_prefix_pow a hτ
  rw [S41.pow_two] at p
  exact ⟨k, (i1.trans p.isInfix).trans hk⟩

namespace Tower

theorem mem_cycl_succ (T : Tower m n τ δ R) (i : ℕ) (A : Wd m) :
    A ∈ T.Cycl (i + 1) ↔ (CycRed A ∧
      (∃ B ∈ T.Can (i + 1), (List.replicate τ A).flatten <:+: B) ∧
      ∃ (A₁ : Wd m) (K : ℕ), 1 ≤ K ∧ Primitive A₁ ∧ A = (List.replicate K A₁).flatten ∧
        ∀ j, j ≤ i + 1 → (List.replicate n A₁).flatten ∉ T.Rel j) :=
  Iff.rfl

theorem cycl_succ_subset (T : Tower m n τ δ R) (i : ℕ) (hi : ((i + 1 : ℕ) : ℕ∞) ≤ R) :
    T.Cycl (i + 1) ⊆ T.Cycl i := by
  intro A h
  cases i with
  | zero => exact h.1
  | succ i =>
    obtain ⟨hc, ⟨B, hB, hAB⟩, A₁, K, hK, hp, hA, hrel⟩ := h
    exact (T.mem_cycl_succ i A).mpr
      ⟨hc, ⟨B, T.ih2 (i + 1) hi hB, hAB⟩, A₁, K, hK, hp, hA, fun j hj => hrel j (by omega)⟩

theorem cycl_not_rel (T : Tower m n τ δ R) (hn : 1 ≤ n) {i j : ℕ}
    (hi : ((i + 1 : ℕ) : ℕ∞) ≤ R) {A : Wd m}
    (hA : A ∈ T.Cycl (i + 1)) (hj : j ≤ i + 1) : A ∉ T.Rel j := by
  obtain ⟨-, -, A₁, K, hK, hp, hA1, hrel⟩ := hA
  have hA₁ne : A₁ ≠ [] := List.length_pos_iff.mp hp.length_pos
  intro hm
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · rw [h0, T.ih3_zero] at hm
    have hnil : A = [] := Set.mem_singleton_iff.mp hm
    rw [hnil] at hA1
    exact S41.pow_ne_nil hA₁ne hK hA1.symm
  · obtain ⟨a, hpa, -, ha⟩ := T.ih3_pow j (rk_mono hj hi) h0 A hm
    have e : A₁ = a := S41.primitive_root_unique hp hpa hK hn (by rw [← hA1, ha])
    apply hrel j hj
    rw [e, ← ha]
    exact hm

theorem mem_cycl_of_cycContains (T : Tower m n τ δ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) {i : ℕ}
    {x a : Wd m} (hx : x ∈ T.Cycl (i + 1))
    (hcc : CycContains x (List.replicate τ a).flatten) (hca : CycRed a) (hpa : Primitive a)
    (hrel : ∀ j, 1 ≤ j → j ≤ i + 1 → (List.replicate n a).flatten ∉ T.Rel j) :
    a ∈ T.Cycl (i + 1) := by
  obtain ⟨-, ⟨B, hB, hxB⟩, -⟩ := hx
  have hane : a ≠ [] := List.length_pos_iff.mp hpa.length_pos
  refine (T.mem_cycl_succ i a).mpr
    ⟨hca, ⟨B, hB, ?_⟩, a, 1, Nat.le_refl 1, hpa, (S41.pow_one a).symm, ?_⟩
  · have i1 := hcc.infix_double
    have p : (List.replicate 2 x).flatten <+: (List.replicate τ x).flatten :=
      S41.pow_prefix_pow x hτ
    rw [S41.pow_two] at p
    exact (i1.trans p.isInfix).trans hxB
  · intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, T.ih3_zero]
      intro hm
      exact S41.pow_ne_nil hane hn (Set.mem_singleton_iff.mp hm)
    · exact hrel j h0 hj

theorem RelSpecUpTo.mono {T : Tower m n τ δ R} {j k : ℕ} (h : T.RelSpecUpTo j) (hk : k ≤ j) :
    T.RelSpecUpTo k :=
  fun t ht => h t (ht.trans hk)

theorem relSpec_ge3 (T : Tower m n τ δ R) (i : ℕ) (hspec : T.RelSpecAt (i + 3)) (w : Wd m) :
    w ∈ T.Rel (i + 3) ↔ ∃ x : Wd m, w = (List.replicate n x).flatten ∧ w ∈ T.Cycl (i + 2) ∧
      Primitive x ∧
      ∀ a : Wd m, CycRed a → Primitive a → CycContains x (List.replicate τ a).flatten →
        ∃ j, 1 ≤ j ∧ j ≤ i + 2 ∧ (List.replicate n a).flatten ∈ T.Rel j := by
  rw [hspec.2.2 (by omega)]
  exact Iff.rfl

theorem lemma_4_5_pow (T : Tower m n τ δ R) {r : ℕ} (hspec : T.RelSpecAt r) (hn : 1 ≤ n)
    (hr : 1 ≤ r) {w : Wd m} (hw : w ∈ T.Rel r) :
    ∃ a : Wd m, Primitive a ∧ CycRed a ∧ w = (List.replicate n a).flatten := by
  obtain ⟨h1, h2, h3⟩ := hspec
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have e : r = 1 := by omega
      subst e
      rw [h1 rfl] at hw
      obtain ⟨x, ex, hc, hl⟩ := hw
      refine ⟨x, S41.primitive_of_length_one hl, S41.cycRed_of_pow hn ?_, ex⟩
      rw [← ex]
      exact hc
    · have e : r = 2 := by omega
      subst e
      rw [h2 rfl] at hw
      obtain ⟨x, ex, hc, hp, -, -⟩ := hw
      refine ⟨x, hp, S41.cycRed_of_pow hn ?_, ex⟩
      rw [← ex]
      exact T.cycl_cycRed hc
  · rw [h3 hr3] at hw
    obtain ⟨x, ex, hc, hp, -⟩ := hw
    refine ⟨x, hp, S41.cycRed_of_pow hn ?_, ex⟩
    rw [← ex]
    exact T.cycl_cycRed hc

theorem root_primitive_of_spec (T : Tower m n τ δ R) {r : ℕ} (hspec : T.RelSpecAt r)
    (hn : 1 ≤ n) (hr : 1 ≤ r) {a : Wd m} (ha : (List.replicate n a).flatten ∈ T.Rel r) :
    Primitive a := by
  obtain ⟨b, hb, -, e⟩ := T.lemma_4_5_pow hspec hn hr ha
  rw [TowerGlue.flatten_replicate_inj hn e]
  exact hb

theorem lemma_4_5_disj (T : Tower m n τ δ R) {r j : ℕ} (hspec : T.RelSpecAt r) (hn : 1 ≤ n)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hjr : j < r) {w : Wd m} (hw : w ∈ T.Rel r) :
    w ∉ T.Rel j := by
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have e : r = 1 := by omega
      subst e
      have ej : j = 0 := by omega
      rw [hspec.1 rfl] at hw
      obtain ⟨x, ex, -, hl⟩ := hw
      rw [ej, T.ih3_zero]
      intro hm
      have hx : x ≠ [] := by
        intro e
        rw [e] at hl
        simp at hl
      rw [ex] at hm
      exact S41.pow_ne_nil hx hn (Set.mem_singleton_iff.mp hm)
    · have e : r = 2 := by omega
      subst e
      rw [hspec.2.1 rfl] at hw
      obtain ⟨x, -, hc, -⟩ := hw
      exact T.cycl_not_rel hn (rk_mono (by omega) hR) hc (by omega)
  · obtain ⟨i, rfl⟩ : ∃ i, r = i + 3 := ⟨r - 3, by omega⟩
    obtain ⟨x, -, hc, -⟩ := (T.relSpec_ge3 i hspec w).mp hw
    exact T.cycl_not_rel hn (rk_mono (by omega) hR) hc (by omega)

theorem ih3At_of_spec (T : Tower m n τ δ R) {r : ℕ} (hspec : T.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hshift : ∀ w ∈ T.Rel r, ∀ k, w.rotate k ∈ T.Rel r)
    (hinv : ∀ w ∈ T.Rel r, FreeGroup.invRev w ∈ T.Rel r) : T.IH3At r := by
  refine ⟨fun w hw => ?_, hshift, hinv, fun j hj => ?_⟩
  · obtain ⟨a, hp, hc, e⟩ := T.lemma_4_5_pow hspec hn hr hw
    exact ⟨a, hp, hc, e⟩
  · exact Set.disjoint_left.mpr fun w hwj hwr => T.lemma_4_5_disj hspec hn hR hj hwr hwj

theorem cor_4_6 (T : Tower m n τ δ R) {r : ℕ} (hspec : T.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ)
    (hr : 1 ≤ r) {x y : Wd m} (hx : (List.replicate n x).flatten ∈ T.Rel r)
    (hy : (List.replicate n y).flatten ∈ T.Rel r) :
    ¬ CycContains y (List.replicate τ x).flatten := by
  have hspec0 := hspec
  obtain ⟨h1, h2, h3⟩ := hspec
  have hx0 := hx
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have e : r = 1 := by omega
      subst e
      rw [h1 rfl] at hx hy
      obtain ⟨x', ex, -, hxl⟩ := hx
      obtain ⟨y', ey, -, hyl⟩ := hy
      have ex' := TowerGlue.flatten_replicate_inj hn ex
      have ey' := TowerGlue.flatten_replicate_inj hn ey
      rintro ⟨k, hk⟩
      have hl := hk.length_le
      rw [length_flatten_replicate, List.length_rotate, ex', ey', hxl, hyl] at hl
      omega
    · have e : r = 2 := by omega
      subst e
      rw [h2 rfl] at hx hy
      obtain ⟨x', ex, hxc, -, hxl, -⟩ := hx
      obtain ⟨y', ey, -, -, -, hyn⟩ := hy
      have ex' := TowerGlue.flatten_replicate_inj hn ex
      have ey' := TowerGlue.flatten_replicate_inj hn ey
      rw [← ex'] at hxl
      rw [← ey'] at hyn
      have hcx : CycRed x := S41.cycRed_of_pow hn (T.cycl_cycRed hxc)
      exact hyn x hcx (by
        intro e
        rw [e] at hxl
        simp at hxl)
  · rw [h3 hr3] at hx hy
    obtain ⟨x', ex, hxc, hxp, -⟩ := hx
    obtain ⟨y', ey, -, -, hyc⟩ := hy
    have ex' := TowerGlue.flatten_replicate_inj hn ex
    have ey' := TowerGlue.flatten_replicate_inj hn ey
    rw [← ex'] at hxp
    rw [← ey'] at hyc
    intro hcc
    have hcx : CycRed x := S41.cycRed_of_pow hn (T.cycl_cycRed hxc)
    obtain ⟨j, hj1, hj2, hj⟩ := hyc x hcx hxp hcc
    exact T.lemma_4_5_disj hspec0 hn hR (by omega) hx0 hj

theorem ctx_h46 (T : Tower m n τ δ R) {r : ℕ} (hspec : T.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) (hr : 1 ≤ r) :
    ∀ x ∈ (T.ctx r).Root, ∀ y ∈ (T.ctx r).Root,
      ¬ ((List.replicate (T.ctx r).τ x).flatten <:+: y) := by
  intro x hx y hy hinf
  exact T.cor_4_6 hspec hR hn hτ hr hx hy ⟨0, by rw [List.rotate_zero]; exact hinf⟩

end Tower

namespace TowerFull

theorem cycl_pow (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A : Wd m}
    {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁)
    (hN₂ : 1 ≤ N₂) (h : (List.replicate N₁ A).flatten ∈ T.toTower.Cycl i) :
    (List.replicate N₂ A).flatten ∈ T.toTower.Cycl i := by
  cases i with
  | zero => exact S41.cycRed_pow (S41.cycRed_of_pow hN₁ h) N₂
  | succ i =>
    obtain ⟨hc, ⟨B, hB, hinf⟩, A₁, K, hK, hp, hA1, hrel⟩ := h
    have hcA : CycRed A := S41.cycRed_of_pow hN₁ hc
    have hA₁ne : A₁ ≠ [] := List.length_pos_iff.mp hp.length_pos
    have hAne : A ≠ [] := by
      intro e
      rw [e, TowerGlue.flatten_replicate_nil] at hA1
      exact S41.pow_ne_nil hA₁ne hK hA1.symm
    obtain ⟨t, ht, hAt⟩ := S41.pow_eq_pow_primitive hAne hN₁ hp hA1
    have hcA₁ : CycRed A₁ := by
      apply S41.cycRed_of_pow hK
      rw [← hA1]
      exact hc
    have e1 : (List.replicate τ (List.replicate N₁ A).flatten).flatten =
        (List.replicate (τ * K) A₁).flatten := by
      rw [hA1]
      exact S41.pow_mul A₁ K τ
    rw [e1] at hinf
    obtain ⟨L, R, hLR⟩ := hinf
    have e2 : τ * K = τ + (τ * K - τ) := by
      have h2 : τ * 1 ≤ τ * K := Nat.mul_le_mul_left _ hK
      omega
    rw [e2, flatten_replicate_add] at hLR
    have hmem : L ++ (List.replicate τ A₁).flatten ++
        ((List.replicate (τ * K - τ) A₁).flatten ++ R) ∈ T.Can (i + 1) := by
      have e3 : L ++ (List.replicate τ A₁).flatten ++
          ((List.replicate (τ * K - τ) A₁).flatten ++ R) = B := by
        rw [← hLR]
        simp [List.append_assoc]
      rw [e3]
      exact hB
    have hbig := T.pow_mem_can hi hp hcA₁ hrel hmem (N := τ + τ * (N₂ * t))
      (Nat.le_add_right _ _)
    have s1 : (List.replicate N₂ A).flatten = (List.replicate (N₂ * t) A₁).flatten := by
      rw [hAt]
      exact S41.pow_mul A₁ t N₂
    refine (T.toTower.mem_cycl_succ i _).mpr
      ⟨S41.cycRed_pow hcA N₂, ⟨_, hbig, ?_⟩, A₁, N₂ * t, Nat.mul_pos hN₂ ht, hp, s1, hrel⟩
    have e4 : (List.replicate τ (List.replicate N₂ A).flatten).flatten =
        (List.replicate (τ * (N₂ * t)) A₁).flatten := by
      rw [s1]
      exact S41.pow_mul A₁ (N₂ * t) τ
    rw [e4, flatten_replicate_add]
    exact ⟨L ++ (List.replicate τ A₁).flatten,
      (List.replicate (τ * K - τ) A₁).flatten ++ R, by simp [List.append_assoc]⟩

theorem lemma_4_7_aux (T : TowerFull m n τ δ R) (i : ℕ) (hspec : T.toTower.RelSpecAt (i + 3))
    (hR : ((i + 2 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) :
    ∀ (N : ℕ) (x : Wd m), x.length ≤ N → x ∈ T.toTower.Cycl (i + 2) → Primitive x →
      (∃ j, 1 ≤ j ∧ j ≤ i + 3 ∧ (List.replicate n x).flatten ∈ T.Rel j) ∨
      (∃ a : Wd m, (List.replicate n a).flatten ∈ T.Rel (i + 3) ∧
        CycContains x (List.replicate τ a).flatten) := by
  intro N
  induction N with
  | zero =>
    intro x hN _ hp
    exfalso
    have h := hp.length_pos
    omega
  | succ N ih =>
    intro x hN hx hp
    by_cases hP : ∀ a : Wd m, CycRed a → Primitive a →
        CycContains x (List.replicate τ a).flatten →
        ∃ j, 1 ≤ j ∧ j ≤ i + 2 ∧ (List.replicate n a).flatten ∈ T.Rel j
    · left
      refine ⟨i + 3, by omega, Nat.le_refl _, ?_⟩
      apply (T.toTower.relSpec_ge3 i hspec _).mpr
      refine ⟨x, rfl, ?_, hp, hP⟩
      apply T.cycl_pow hR (Nat.le_refl 1) hn
      rw [S41.pow_one]
      exact hx
    · push_neg at hP
      obtain ⟨a, hca, hpa, hcc, hrel⟩ := hP
      have ha : a ∈ T.toTower.Cycl (i + 2) :=
        T.toTower.mem_cycl_of_cycContains hn hτ hx hcc hca hpa (fun j h1 h2 => hrel j h1 h2)
      have hlen : a.length < x.length := by
        have h1 := hcc.length_le
        rw [length_flatten_replicate] at h1
        have h2 := hpa.length_pos
        have h3 : 2 * a.length ≤ τ * a.length := Nat.mul_le_mul_right _ hτ
        omega
      rcases ih a (by omega) ha hpa with ⟨j, hj1, hj2, hj⟩ | ⟨b, hb, hbc⟩
      · right
        have ej : j = i + 3 := by
          by_contra hne
          exact hrel j hj1 (by omega) hj
        rw [ej] at hj
        exact ⟨a, hj, hcc⟩
      · right
        exact ⟨b, hb, cycContains_trans hτ hcc hbc⟩

theorem lemma_4_7 (T : TowerFull m n τ δ R) (i : ℕ) (hspec : T.toTower.RelSpecAt (i + 3))
    (hR : ((i + 2 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) {x : Wd m}
    (hx : x ∈ T.toTower.Cycl (i + 2)) (hp : Primitive x) :
    (∃ j, 1 ≤ j ∧ j ≤ i + 3 ∧ (List.replicate n x).flatten ∈ T.Rel j) ∨
    (∃ a : Wd m, (List.replicate n a).flatten ∈ T.Rel (i + 3) ∧
      CycContains x (List.replicate τ a).flatten) :=
  T.lemma_4_7_aux i hspec hR hn hτ x.length x (Nat.le_refl _) hx hp

theorem lemma_4_7_two_aux (T : TowerFull m n τ δ R) (hspec1 : T.toTower.RelSpecAt 1)
    (hspec2 : T.toTower.RelSpecAt 2) (hR : ((1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) :
    ∀ (N : ℕ) (x : Wd m), x.length ≤ N → x ∈ T.toTower.Cycl 1 → Primitive x →
      (∃ j, 1 ≤ j ∧ j ≤ 2 ∧ (List.replicate n x).flatten ∈ T.Rel j) ∨
      (∃ a : Wd m, ((List.replicate n a).flatten ∈ T.Rel 1 ∨
          (List.replicate n a).flatten ∈ T.Rel 2) ∧
        CycContains x (List.replicate τ a).flatten) := by
  have h1 := hspec1.1 rfl
  have h2 := hspec2.2.1 rfl
  have hlet : ∀ b : Wd m, b.length = 1 → CycRed b → (List.replicate n b).flatten ∈ T.Rel 1 := by
    intro b hb hcb
    rw [h1]
    exact ⟨b, rfl, S41.cycRed_pow hcb n, hb⟩
  intro N
  induction N with
  | zero =>
    intro x hN _ hp
    exfalso
    have h := hp.length_pos
    omega
  | succ N ih =>
    intro x hN hx hp
    have hcx := T.toTower.cycl_cycRed hx
    have hx1 : ∀ j, j ≤ 1 → (List.replicate n x).flatten ∉ T.Rel j := by
      obtain ⟨-, -, A₁, K, hK, hpA, hxA, hrelA⟩ := hx
      have eK : K = 1 := hp A₁ K hxA
      rw [eK, S41.pow_one] at hxA
      rw [hxA]
      exact hrelA
    by_cases hP : ∀ a : Wd m, CycRed a → a ≠ [] →
        ¬ CycContains x (List.replicate τ a).flatten
    · left
      have hxl : 1 < x.length := by
        by_contra hcon
        have e : x.length = 1 := by
          have h := hp.length_pos
          omega
        exact hx1 1 (Nat.le_refl 1) (hlet x e hcx)
      refine ⟨2, by omega, Nat.le_refl _, ?_⟩
      rw [h2]
      refine ⟨x, rfl, ?_, hp, hxl, hP⟩
      apply T.cycl_pow hR (Nat.le_refl 1) hn
      rw [S41.pow_one]
      exact hx
    · push_neg at hP
      obtain ⟨a, hca, hane, hcc⟩ := hP
      obtain ⟨b, k, hpb, hk, hab⟩ := S41.exists_primitive_root _ a (Nat.le_refl _) hane
      have hcb : CycRed b := by
        apply S41.cycRed_of_pow hk
        rw [← hab]
        exact hca
      have hccb : CycContains x (List.replicate τ b).flatten := by
        obtain ⟨q, hq⟩ := hcc
        refine ⟨q, List.IsInfix.trans ?_ hq⟩
        have e : (List.replicate τ a).flatten = (List.replicate (τ * k) b).flatten := by
          rw [hab]
          exact S41.pow_mul b k τ
        rw [e]
        exact (S41.pow_prefix_pow b (Nat.le_mul_of_pos_right τ hk)).isInfix
      have hlen : b.length < x.length := by
        have g1 := hccb.length_le
        rw [length_flatten_replicate] at g1
        have g2 := hpb.length_pos
        have g3 : 2 * b.length ≤ τ * b.length := Nat.mul_le_mul_right _ hτ
        omega
      by_cases hb1 : b.length = 1
      · right
        exact ⟨b, Or.inl (hlet b hb1 hcb), hccb⟩
      · have hbl : 1 < b.length := by
          have h := hpb.length_pos
          omega
        have hb : b ∈ T.toTower.Cycl 1 := by
          apply T.toTower.mem_cycl_of_cycContains hn hτ hx hccb hcb hpb
          intro j hj1 hj2 hm
          have ej : j = 1 := by omega
          rw [ej, h1] at hm
          obtain ⟨y, ey, -, hyl⟩ := hm
          have e := TowerGlue.flatten_replicate_inj hn ey
          rw [e] at hbl
          omega
        rcases ih b (by omega) hb hpb with ⟨j, hj1, hj2, hj⟩ | ⟨c, hc, hcc'⟩
        · right
          refine ⟨b, ?_, hccb⟩
          rcases Nat.lt_or_ge j 2 with h | h
          · left
            have ej : j = 1 := by omega
            rw [ej] at hj
            exact hj
          · right
            have ej : j = 2 := by omega
            rw [ej] at hj
            exact hj
        · right
          exact ⟨c, hc, cycContains_trans hτ hccb hcc'⟩

theorem lemma_4_7_two (T : TowerFull m n τ δ R) (hspec1 : T.toTower.RelSpecAt 1)
    (hspec2 : T.toTower.RelSpecAt 2) (hR : ((1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n)
    (hτ : 2 ≤ τ) {x : Wd m} (hx : x ∈ T.toTower.Cycl 1) (hp : Primitive x) :
    (∃ j, 1 ≤ j ∧ j ≤ 2 ∧ (List.replicate n x).flatten ∈ T.Rel j) ∨
    (∃ a : Wd m, ((List.replicate n a).flatten ∈ T.Rel 1 ∨
        (List.replicate n a).flatten ∈ T.Rel 2) ∧
      CycContains x (List.replicate τ a).flatten) :=
  T.lemma_4_7_two_aux hspec1 hspec2 hR hn hτ x.length x (Nat.le_refl _) hx hp

theorem root_mem_cycl (T : TowerFull m n τ δ R) (i : ℕ) (hspec : T.toTower.RelSpecAt (i + 2))
    (hR : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n)
    {x : Wd m} (hx : (List.replicate n x).flatten ∈ T.Rel (i + 2)) :
    x ∈ T.toTower.Cycl (i + 1) ∧ Primitive x := by
  have hc : (List.replicate n x).flatten ∈ T.toTower.Cycl (i + 1) ∧ Primitive x := by
    cases i with
    | zero =>
      rw [hspec.2.1 rfl] at hx
      obtain ⟨x', ex, hc, hp, -, -⟩ := hx
      have e := TowerGlue.flatten_replicate_inj hn ex
      rw [← e] at hp
      exact ⟨hc, hp⟩
    | succ i =>
      obtain ⟨x', ex, hc, hp, -⟩ := (T.toTower.relSpec_ge3 i hspec _).mp hx
      have e := TowerGlue.flatten_replicate_inj hn ex
      rw [← e] at hp
      exact ⟨hc, hp⟩
  refine ⟨?_, hc.2⟩
  have h1 := T.cycl_pow (N₂ := 1) hR hn (Nat.le_refl 1) hc.1
  rw [S41.pow_one] at h1
  exact h1

end TowerFull

namespace S41

variable {α : Type*}

theorem pow_three (a : List α) : (List.replicate 3 a).flatten = a ++ a ++ a := by
  simp [List.replicate_succ]

theorem rotate_sq_infix_cube (l : List α) (k : ℕ) :
    l.rotate k ++ l.rotate k <:+: l ++ l ++ l := by
  rw [List.rotate_eq_drop_append_take_mod]
  refine ⟨l.take (k % l.length), l.drop (k % l.length), ?_⟩
  have e : l.take (k % l.length) ++
      ((l.drop (k % l.length) ++ l.take (k % l.length)) ++
        (l.drop (k % l.length) ++ l.take (k % l.length))) ++ l.drop (k % l.length) =
      (l.take (k % l.length) ++ l.drop (k % l.length)) ++
        (l.take (k % l.length) ++ l.drop (k % l.length)) ++
        (l.take (k % l.length) ++ l.drop (k % l.length)) := by
    simp only [List.append_assoc]
  rw [e, List.take_append_drop]

theorem cycRed_rotate {A : Wd m} (h : CycRed A) (k : ℕ) : CycRed (A.rotate k) := by
  have h3 := cycRed_pow_isReduced h 3
  rw [pow_three] at h3
  exact FreeGroup.IsReduced.infix h3 (rotate_sq_infix_cube A k)

theorem isReduced_invRev {L : Wd m} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (FreeGroup.invRev L) := by
  apply FreeGroup.IsReduced.of_reduce_eq
  rw [FreeGroup.reduce_invRev, h.reduce_eq]

theorem cycRed_invRev {A : Wd m} (h : CycRed A) : CycRed (FreeGroup.invRev A) := by
  unfold CycRed at h ⊢
  rw [← FreeGroup.invRev_append]
  exact isReduced_invRev h

theorem invRev_pow (A : Wd m) (k : ℕ) :
    FreeGroup.invRev (List.replicate k A).flatten =
      (List.replicate k (FreeGroup.invRev A)).flatten := by
  have h := winv_pow (TowerGlue.linv (m := m)) A k
  rw [TowerGlue.winv_linv, TowerGlue.winv_linv] at h
  exact h

theorem primitive_invRev {A : Wd m} (h : Primitive A) : Primitive (FreeGroup.invRev A) := by
  intro u k hk
  apply h (FreeGroup.invRev u) k
  have h2 := congrArg FreeGroup.invRev hk
  rw [FreeGroup.invRev_invRev, invRev_pow] at h2
  exact h2

theorem infix_invRev {A B : Wd m} (h : A <:+: B) :
    FreeGroup.invRev A <:+: FreeGroup.invRev B := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨FreeGroup.invRev t, FreeGroup.invRev s, by
    simp [FreeGroup.invRev_append, List.append_assoc]⟩

end S41

theorem cycContains_rotate {x u : Wd m} {k : ℕ} (h : CycContains (x.rotate k) u) :
    CycContains x u := by
  obtain ⟨q, hq⟩ := h
  rw [List.rotate_rotate] at hq
  exact ⟨k + q, hq⟩

theorem cycContains_invRev {x u : Wd m} (h : CycContains x u) :
    CycContains (FreeGroup.invRev x) (FreeGroup.invRev u) := by
  obtain ⟨q, hq⟩ := h
  have h1 : List.IsRotated (x.rotate q) x := List.IsRotated.symm ⟨q, rfl⟩
  have h2 : List.IsRotated (FreeGroup.invRev (x.rotate q)) (FreeGroup.invRev x) :=
    (h1.map _).reverse
  obtain ⟨q', hq'⟩ := h2.symm
  exact ⟨q', by rw [hq']; exact S41.infix_invRev hq⟩

namespace TowerFull

theorem cycl_root (T : TowerFull m n τ δ R) {i : ℕ} (hi : ((i + 1 : ℕ) : ℕ∞) ≤ R) {A : Wd m}
    (h : A ∈ T.toTower.Cycl (i + 1)) :
    ∃ (A₁ : Wd m) (K : ℕ), 1 ≤ K ∧ Primitive A₁ ∧ CycRed A₁ ∧
      A = (List.replicate K A₁).flatten ∧
      (∀ j, j ≤ i + 1 → (List.replicate n A₁).flatten ∉ T.Rel j) ∧
      ∀ M, ∃ B ∈ T.Can (i + 1), (List.replicate M A₁).flatten <:+: B := by
  obtain ⟨hc, ⟨B, hB, hinf⟩, A₁, K, hK, hp, hA1, hrel⟩ := h
  have hcA₁ : CycRed A₁ := by
    apply S41.cycRed_of_pow hK
    rw [← hA1]
    exact hc
  refine ⟨A₁, K, hK, hp, hcA₁, hA1, hrel, fun M => ?_⟩
  have e1 : (List.replicate τ A).flatten = (List.replicate (τ * K) A₁).flatten := by
    rw [hA1]
    exact S41.pow_mul A₁ K τ
  rw [e1] at hinf
  obtain ⟨L, R, hLR⟩ := hinf
  have e2 : τ * K = τ + (τ * K - τ) := by
    have h2 : τ * 1 ≤ τ * K := Nat.mul_le_mul_left _ hK
    omega
  rw [e2, flatten_replicate_add] at hLR
  have hmem : L ++ (List.replicate τ A₁).flatten ++
      ((List.replicate (τ * K - τ) A₁).flatten ++ R) ∈ T.Can (i + 1) := by
    have e3 : L ++ (List.replicate τ A₁).flatten ++
        ((List.replicate (τ * K - τ) A₁).flatten ++ R) = B := by
      rw [← hLR]
      simp [List.append_assoc]
    rw [e3]
    exact hB
  have hbig := T.pow_mem_can hi hp hcA₁ hrel hmem (N := τ + M) (Nat.le_add_right _ _)
  refine ⟨_, hbig, ?_⟩
  rw [flatten_replicate_add]
  exact ⟨L ++ (List.replicate τ A₁).flatten,
    (List.replicate (τ * K - τ) A₁).flatten ++ R, by simp [List.append_assoc]⟩

theorem cycl_rotate (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A : Wd m}
    (h : A ∈ T.toTower.Cycl i) (k : ℕ) : A.rotate k ∈ T.toTower.Cycl i := by
  cases i with
  | zero => exact S41.cycRed_rotate h k
  | succ i =>
    have hc := T.toTower.cycl_cycRed h
    obtain ⟨A₁, K, hK, hp, hcA₁, hA1, hrel, hbig⟩ := T.cycl_root hi h
    have hpos := hp.length_pos
    have e_rot : A.rotate k = (List.replicate K (A₁.rotate k)).flatten := by
      rw [hA1]
      exact L515.pow_rotate hpos K k
    obtain ⟨B, hB, hinf⟩ := hbig (τ * K + τ * K)
    refine (T.toTower.mem_cycl_succ i _).mpr
      ⟨S41.cycRed_rotate hc k, ⟨B, hB, ?_⟩, A₁.rotate k, K, hK, L515.primitive_rotate hp k,
        e_rot, ?_⟩
    · have e1 : (List.replicate τ (A.rotate k)).flatten =
          ((List.replicate (τ * K) A₁).flatten).rotate k := by
        rw [e_rot, S41.pow_mul, L515.pow_rotate hpos]
      rw [e1]
      have i1 := S41.rotate_infix_double (List.replicate (τ * K) A₁).flatten k
      rw [← flatten_replicate_add] at i1
      exact i1.trans hinf
    · intro j hj hm
      apply hrel j hj
      have hr : List.IsRotated (A₁.rotate k) A₁ := List.IsRotated.symm ⟨k, rfl⟩
      obtain ⟨k', hk'⟩ := hr
      have hpos' : 0 < (A₁.rotate k).length := by
        rw [List.length_rotate]
        exact hpos
      have e2 : (List.replicate n A₁).flatten =
          ((List.replicate n (A₁.rotate k)).flatten).rotate k' := by
        rw [L515.pow_rotate hpos', hk']
      rw [e2]
      exact T.ih3_shift j (rk_mono hj hi) _ hm k'

theorem cycl_invRev (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A : Wd m}
    (h : A ∈ T.toTower.Cycl i) : FreeGroup.invRev A ∈ T.toTower.Cycl i := by
  cases i with
  | zero => exact S41.cycRed_invRev h
  | succ i =>
    obtain ⟨hc, ⟨B, hB, hinf⟩, A₁, K, hK, hp, hA1, hrel⟩ := h
    refine (T.toTower.mem_cycl_succ i _).mpr
      ⟨S41.cycRed_invRev hc, ⟨FreeGroup.invRev B, T.invRev_mem_can hi hB, ?_⟩,
        FreeGroup.invRev A₁, K, hK, S41.primitive_invRev hp, ?_, ?_⟩
    · rw [← S41.invRev_pow]
      exact S41.infix_invRev hinf
    · rw [hA1, S41.invRev_pow]
    · intro j hj hm
      apply hrel j hj
      have h2 := T.ih3_inv j (rk_mono hj hi) _ hm
      rw [S41.invRev_pow, FreeGroup.invRev_invRev] at h2
      exact h2

theorem lemma_4_5_shift (T : TowerFull m n τ δ R) {r : ℕ} (hspec : T.toTower.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R)
    (hr : 1 ≤ r) {w : Wd m} (hw : w ∈ T.Rel r) (k : ℕ) : w.rotate k ∈ T.Rel r := by
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have e : r = 1 := by omega
      subst e
      rw [hspec.1 rfl] at hw ⊢
      obtain ⟨x, ex, hc, hl⟩ := hw
      have hpos : 0 < x.length := by omega
      refine ⟨x.rotate k, ?_, ?_, ?_⟩
      · rw [ex]
        exact L515.pow_rotate hpos n k
      · exact S41.cycRed_rotate hc k
      · rw [List.length_rotate]
        exact hl
    · have e : r = 2 := by omega
      subst e
      rw [hspec.2.1 rfl] at hw ⊢
      obtain ⟨x, ex, hc, hp, hl, hno⟩ := hw
      have hpos : 0 < x.length := by omega
      refine ⟨x.rotate k, ?_, T.cycl_rotate (rk_mono (by omega) hR) hc k,
        L515.primitive_rotate hp k, ?_, ?_⟩
      · rw [ex]
        exact L515.pow_rotate hpos n k
      · rw [List.length_rotate]
        exact hl
      · intro a hca hane hcc
        exact hno a hca hane (cycContains_rotate hcc)
  · obtain ⟨i, rfl⟩ : ∃ i, r = i + 3 := ⟨r - 3, by omega⟩
    obtain ⟨x, ex, hc, hp, hcond⟩ := (T.toTower.relSpec_ge3 i hspec w).mp hw
    have hpos := hp.length_pos
    apply (T.toTower.relSpec_ge3 i hspec _).mpr
    refine ⟨x.rotate k, ?_, T.cycl_rotate (rk_mono (by omega) hR) hc k,
      L515.primitive_rotate hp k, ?_⟩
    · rw [ex]
      exact L515.pow_rotate hpos n k
    · intro a hca hpa hcc
      exact hcond a hca hpa (cycContains_rotate hcc)

theorem lemma_4_5_inv (T : TowerFull m n τ δ R) {r : ℕ} (hspec : T.toTower.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R)
    (hr : 1 ≤ r) {w : Wd m} (hw : w ∈ T.Rel r) : FreeGroup.invRev w ∈ T.Rel r := by
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have e : r = 1 := by omega
      subst e
      rw [hspec.1 rfl] at hw ⊢
      obtain ⟨x, ex, hc, hl⟩ := hw
      refine ⟨FreeGroup.invRev x, ?_, ?_, ?_⟩
      · rw [ex]
        exact S41.invRev_pow x n
      · exact S41.cycRed_invRev hc
      · rw [FreeGroup.invRev_length]
        exact hl
    · have e : r = 2 := by omega
      subst e
      rw [hspec.2.1 rfl] at hw ⊢
      obtain ⟨x, ex, hc, hp, hl, hno⟩ := hw
      refine ⟨FreeGroup.invRev x, ?_, T.cycl_invRev (rk_mono (by omega) hR) hc,
        S41.primitive_invRev hp, ?_, ?_⟩
      · rw [ex]
        exact S41.invRev_pow x n
      · rw [FreeGroup.invRev_length]
        exact hl
      · intro a hca hane hcc
        have h2 := cycContains_invRev hcc
        rw [FreeGroup.invRev_invRev, S41.invRev_pow] at h2
        have hne' : FreeGroup.invRev a ≠ [] := by
          intro e
          apply hane
          have hl' := congrArg List.length e
          rw [FreeGroup.invRev_length, List.length_nil] at hl'
          exact List.eq_nil_of_length_eq_zero hl'
        exact hno (FreeGroup.invRev a) (S41.cycRed_invRev hca) hne' h2
  · obtain ⟨i, rfl⟩ : ∃ i, r = i + 3 := ⟨r - 3, by omega⟩
    obtain ⟨x, ex, hc, hp, hcond⟩ := (T.toTower.relSpec_ge3 i hspec w).mp hw
    apply (T.toTower.relSpec_ge3 i hspec _).mpr
    refine ⟨FreeGroup.invRev x, ?_, T.cycl_invRev (rk_mono (by omega) hR) hc,
      S41.primitive_invRev hp, ?_⟩
    · rw [ex]
      exact S41.invRev_pow x n
    · intro a hca hpa hcc
      have h2 := cycContains_invRev hcc
      rw [FreeGroup.invRev_invRev, S41.invRev_pow] at h2
      obtain ⟨j, hj1, hj2, hj⟩ :=
        hcond (FreeGroup.invRev a) (S41.cycRed_invRev hca) (S41.primitive_invRev hpa) h2
      refine ⟨j, hj1, hj2, ?_⟩
      have h3 := T.ih3_inv j (rk_mono (by omega) hR) _ hj
      rw [S41.invRev_pow, FreeGroup.invRev_invRev] at h3
      exact h3

theorem ih3At_of_relSpec (T : TowerFull m n τ δ R) {r : ℕ} (hspec : T.toTower.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hr : 1 ≤ r) : T.toTower.IH3At r :=
  T.toTower.ih3At_of_spec hspec hR hn hr (fun _ hw k => T.lemma_4_5_shift hspec hR hr hw k)
    (fun _ hw => T.lemma_4_5_inv hspec hR hr hw)

end TowerFull

namespace Tower

theorem lemma_4_10 (T : Tower m n τ δ R) {r : ℕ} (hspec : T.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ)
    (hr : 1 ≤ r) {x y c : Wd m} {N M : ℕ}
    (hx : (List.replicate n x).flatten ∈ T.Rel r)
    (hy : (List.replicate n y).flatten ∈ T.Rel r) (hne : x ≠ y)
    (hle : x.length ≤ y.length) (hcx : c <+: (List.replicate N x).flatten)
    (hcy : c <+: (List.replicate M y).flatten) :
    c.length < 2 * y.length ∧ c.length < (τ + 1) * x.length := by
  have px := T.root_primitive_of_spec hspec hn hr hx
  have py := T.root_primitive_of_spec hspec hn hr hy
  have hxl := px.length_pos
  have hagree : ∀ i, i < c.length → pw x i = pw y i := by
    intro i hi
    rw [pw_eq_of_prefix hcx hi, pw_eq_of_prefix hcy hi]
  have hpwne : ¬ ∀ i, pw x i = pw y i := by
    intro h
    rcases Nat.lt_or_ge x.length y.length with hlt | hge
    · refine py.minimal_period x.length hxl hlt (fun i => ?_)
      rw [← h, ← h, pw_add_length]
    · apply hne
      apply List.ext_getElem?
      intro i
      rcases Nat.lt_or_ge i x.length with hi | hi
      · have hiy : i < y.length := by omega
        rw [← pw_of_lt hi, ← pw_of_lt hiy]
        exact h i
      · have hiy : y.length ≤ i := by omega
        rw [List.getElem?_eq_none hi, List.getElem?_eq_none hiy]
  obtain ⟨h2, hτ'⟩ := BurnsideOdd.lemma_4_10 (x := pw x) (y := pw y) (p := x.length)
    (q := y.length) (N := c.length) (v := τ) hxl hle (pw_add_length x) (pw_add_length y)
    hpwne hagree
  refine ⟨h2, ?_⟩
  by_contra hcon
  have e : (τ + 1) * x.length = τ * x.length + x.length := by ring
  have hlt := hτ' (by omega)
  have hl : (List.replicate τ x).flatten.length = τ * x.length :=
    length_flatten_replicate _ _
  have hpre : (List.replicate τ x).flatten <+: y := by
    refine prefix_of_getElem? ?_ ?_
    · rw [hl]
      omega
    · intro i hi
      have hi' : i < τ * x.length := by
        rw [hl] at hi
        exact hi
      have hiy : i < y.length := by omega
      have hic : i < c.length := by omega
      rw [List.getElem?_eq_getElem hi, ← pw_of_lt hiy, ← hagree i hic]
      exact (getElem?_flatten_replicate _ i (List.getElem?_eq_getElem hi)).symm
  exact T.cor_4_6 hspec hR hn hτ hr hx hy ⟨0, by rw [List.rotate_zero]; exact hpre.isInfix⟩

end Tower

namespace S41

variable {α : Type*}

theorem fracPower_cycle {y u : List α} (h : FracPower y u) (hl : u.length ≤ y.length) :
    ∃ q, u <+: y.rotate q := by
  obtain ⟨r, hr⟩ := h.letters
  refine ⟨r, prefix_of_getElem? (by rw [List.length_rotate]; exact hl) (fun i hi => ?_)⟩
  have hiy : i < y.length := by omega
  rw [hr i hi, List.getElem?_rotate hiy]
  unfold pw
  rw [Nat.add_comm r i]

end S41

namespace Tower

theorem cycl_mono (T : Tower m n τ δ R) {i k : ℕ} (h : i ≤ k) (hk : (k : ℕ∞) ≤ R) :
    T.Cycl k ⊆ T.Cycl i := by
  induction k with
  | zero =>
    have e : i = 0 := by omega
    subst e
    exact fun _ hA => hA
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with h1 | h1
    · exact fun A hA => ih (by omega) (rk_pred hk) (T.cycl_succ_subset k hk hA)
    · have e : i = k + 1 := by omega
      subst e
      exact fun _ hA => hA

theorem primitive_cycl_not_rel (T : Tower m n τ δ R) {i : ℕ} {x : Wd m}
    (hx : x ∈ T.Cycl (i + 1)) (hp : Primitive x) :
    ∀ j, j ≤ i + 1 → (List.replicate n x).flatten ∉ T.Rel j := by
  obtain ⟨-, -, A₁, K, hK, hpA, hxA, hrelA⟩ := hx
  have eK : K = 1 := hp A₁ K hxA
  rw [eK, S41.pow_one] at hxA
  rw [hxA]
  exact hrelA

end Tower

namespace TowerFull

theorem cor_4_11 (T : TowerFull m n τ δ R) {i k : ℕ} (hspec : T.toTower.RelSpecUpTo k)
    (hR : (k : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ)
    (hi : 1 ≤ i) (hik : i ≤ k) {x y c : Wd m} (hpx : Primitive x)
    (hx : x ∈ T.toTower.Cycl k) (hy : (List.replicate n y).flatten ∈ T.Rel i)
    (hcx : c <+: (List.replicate n x).flatten) (hcy : c <+: (List.replicate n y).flatten) :
    c.length < 2 * x.length := by
  by_contra hcon
  have hxi : x ∈ T.toTower.Cycl i := T.toTower.cycl_mono hik hR hx
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hxrel := T.toTower.primitive_cycl_not_rel hxi hpx
  have py : Primitive y :=
    T.toTower.root_primitive (T.toTower.ih3At hi (rk_mono hik hR)) hn hy
  have hxy : x ≠ y := by
    intro e
    rw [e] at hxrel
    exact hxrel (i' + 1) (Nat.le_refl _) hy
  have hnc : x ++ y ≠ y ++ x := fun h => hxy (S41.primitive_comm_eq hpx py h)
  have h49 := lemma_4_9_list' hnc hcx hcy
  have hxl := hpx.length_pos
  have hlt : x.length < y.length := by omega
  have hcl := hcx.length_le
  rw [length_flatten_replicate] at hcl
  have hn2 : 2 ≤ n := by
    by_contra h
    have e : n = 1 := by omega
    rw [e] at hcl
    omega
  have p1 : (List.replicate 2 x).flatten <+: (List.replicate n x).flatten :=
    S41.pow_prefix_pow x hn2
  rw [S41.pow_two] at p1
  have p2 : x ++ x <+: c :=
    List.prefix_of_prefix_length_le p1 hcx (by rw [List.length_append]; omega)
  have p3 : x ++ x <+: (List.replicate n y).flatten := p2.trans hcy
  have key : ∀ a : Wd m, CycContains x (List.replicate τ a).flatten →
      CycContains y (List.replicate τ a).flatten := by
    intro a hcc
    have hal := hcc.length_le
    have hf : FracPower y (List.replicate τ a).flatten :=
      ⟨n, hcc.infix_double.trans p3.isInfix⟩
    obtain ⟨q, hq⟩ := S41.fracPower_cycle hf (by omega)
    exact ⟨q, hq.isInfix⟩
  rcases Nat.lt_or_ge i' 2 with h2 | h2
  · rcases Nat.eq_zero_or_pos i' with h0 | h0
    · subst h0
      have hy1 : (List.replicate n y).flatten ∈ T.Rel 1 := hy
      rw [(hspec 1 (by omega)).1 rfl] at hy1
      obtain ⟨y', ey, -, hyl⟩ := hy1
      have e := TowerGlue.flatten_replicate_inj hn ey
      rw [← e] at hyl
      omega
    · have e2 : i' = 1 := by omega
      subst e2
      have hx1 : x ∈ T.toTower.Cycl 1 :=
        T.toTower.cycl_succ_subset 1 (rk_mono (by omega) hR) hxi
      rcases T.lemma_4_7_two (hspec 1 (by omega)) (hspec 2 (by omega)) (rk_mono (by omega) hR)
          hn hτ hx1 hpx with ⟨j, hj1, hj2, hj⟩ | ⟨a, ha, hcc⟩
      · exact hxrel j (by omega) hj
      · have hy2 : (List.replicate n y).flatten ∈ T.Rel 2 := hy
        rw [(hspec 2 (by omega)).2.1 rfl] at hy2
        obtain ⟨y', ey, -, -, -, hyno⟩ := hy2
        have e := TowerGlue.flatten_replicate_inj hn ey
        rw [← e] at hyno
        have hroot : ∃ a' : Wd m, Primitive a' ∧ CycRed a' ∧
            (List.replicate n a).flatten = (List.replicate n a').flatten := by
          rcases ha with ha | ha
          · exact T.toTower.lemma_4_5_pow (hspec 1 (by omega)) hn (Nat.le_refl 1) ha
          · exact T.toTower.lemma_4_5_pow (hspec 2 (by omega)) hn (by omega) ha
        obtain ⟨a', hpa', hca', ea⟩ := hroot
        have e' := TowerGlue.flatten_replicate_inj hn ea
        rw [← e'] at hpa' hca'
        exact hyno a hca' (List.length_pos_iff.mp hpa'.length_pos) (key a hcc)
  · obtain ⟨i'', rfl⟩ : ∃ i'', i' = i'' + 2 := ⟨i' - 2, by omega⟩
    have hx2 : x ∈ T.toTower.Cycl (i'' + 2) :=
      T.toTower.cycl_succ_subset (i'' + 2) (rk_mono (by omega) hR) hxi
    rcases T.lemma_4_7 i'' (hspec (i'' + 3) (by omega)) (rk_mono (by omega) hR) hn hτ hx2 hpx
      with ⟨j, hj1, hj2, hj⟩ | ⟨a, ha, hcc⟩
    · exact hxrel j (by omega) hj
    · exact T.toTower.cor_4_6 (hspec (i'' + 3) (by omega)) (rk_mono (by omega) hR) hn hτ
        (by omega) ha hy (key a hcc)

theorem cor_4_12 (T : TowerFull m n τ δ R) {i j : ℕ} (hspec : T.toTower.RelSpecUpTo j)
    (hR : ((j - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ)
    (hi : 1 ≤ i) (hij : i ≤ j) {x y c : Wd m}
    (hx : (List.replicate n x).flatten ∈ T.Rel i)
    (hy : (List.replicate n y).flatten ∈ T.Rel j)
    (hcx : c <+: (List.replicate n x).flatten) (hcy : c <+: (List.replicate n y).flatten) :
    (i < j → c.length < 2 * y.length) ∧
      (i = j → x ≠ y → x.length ≤ y.length →
        c.length < min ((τ + 1) * x.length) (2 * y.length)) := by
  constructor
  · intro hlt
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    obtain ⟨hyc, hpy⟩ := T.root_mem_cycl j' (hspec _ le_rfl) (rk_mono (by omega) hR) hn hy
    exact T.cor_4_11 (k := j' + 1) (hspec.mono (by omega)) (rk_mono (by omega) hR) hn hτ hi
      (by omega) hpy hyc hx hcy hcx
  · intro e hne hle
    subst e
    obtain ⟨h1, h2⟩ := T.toTower.lemma_4_10 (hspec _ le_rfl) hR hn hτ hi hx hy hne hle hcx hcy
    exact lt_min h2 h1

end TowerFull

end BurnsideOdd
end

-- BurnsideOdd/Section3Full
section
namespace BurnsideOdd

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace TowerFull

theorem h7 (T : TowerFull m n τ δ R) : T.toTower.H7 := T.ih7

theorem h11 (T : TowerFull m n τ δ R) : T.toTower.H11 := T.ih11

theorem h12 (T : TowerFull m n τ δ R) : T.toTower.H12 δ := T.ih12

theorem ih12Suffix (T : TowerFull m n τ δ R) : T.IH12Suffix := by
  intro i hk A A₂ hA hs
  obtain ⟨E₂, E₃, A₂', tri, e1, e2⟩ := T.toTower.ih12_suffix T.h7 T.h12 hk hA hs
  exact ⟨A₂', E₂, E₃, tri, e1, e2⟩

end TowerFull

end BurnsideOdd
end

-- BurnsideOdd/Section8b
section
-- Modified for the 253 project, Dec 2026. See CHANGES.md. GPL-3.0-only.





namespace BurnsideOdd

namespace S8b

theorem exists_bound {β : Type*} {S : Set β} (hS : S.Finite) (P : β → ℕ → Prop)
    (h : ∀ b ∈ S, ∃ j, P b j) : ∃ r, ∀ b ∈ S, ∃ j, j ≤ r ∧ P b j := by
  classical
  obtain ⟨r, hr⟩ :=
    (hS.image (fun b => if hb : ∃ j, P b j then Classical.choose hb else 0)).bddAbove
  refine ⟨r, fun b hb => ?_⟩
  have hex := h b hb
  refine ⟨_, hr (Set.mem_image_of_mem _ hb), ?_⟩
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem conj_pow_mem_iff {G : Type*} [Group G] {N : Subgroup G} [hN : N.Normal] (g x : G)
    (k : ℕ) : (g * x * g⁻¹) ^ k ∈ N ↔ x ^ k ∈ N := by
  rw [conj_pow]
  constructor
  · intro h
    have h2 := hN.conj_mem _ h g⁻¹
    have e : g⁻¹ * (g * x ^ k * g⁻¹) * g⁻¹⁻¹ = x ^ k := by group
    rwa [e] at h2
  · intro h
    exact hN.conj_mem _ h g

theorem pow_mem_of_equiv {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {y z : G} {k : ℕ}
    (h : y⁻¹ * z ∈ N) (hz : z ^ k ∈ N) : y ^ k ∈ N := by
  have h1 : (y : G ⧸ N) = (z : G ⧸ N) := QuotientGroup.eq.mpr h
  rw [← QuotientGroup.eq_one_iff] at hz ⊢
  rw [QuotientGroup.mk_pow] at hz ⊢
  rw [h1]
  exact hz

theorem mk_conj {m : ℕ} (X W : Wd m) :
    FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) =
      FreeGroup.mk X * FreeGroup.mk W * (FreeGroup.mk X)⁻¹ := by
  rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]

end S8b

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace TowerFull

def Lemma724Pow (T : TowerFull m n τ δ R) : Prop :=
  ∀ (i : ℕ), ((i + 1 : ℕ) : ℕ∞) ≤ R → ∀ (X W : Wd m),
    X ++ W ++ FreeGroup.invRev X ∈ T.Can i → CycRed W →
    FreeOf n T.Rel (3 * τ) (i + 1) W → FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1) →
    ∀ (γ : ℕ) (Tw S At : Wd m),
      (∀ K, γ ≤ K → T.can i (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
        Tw ++ (List.replicate (K - γ) At).flatten ++ S) →
      (∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
          relN T.Rel i) →
      ∃ (γ' : ℕ) (Tw' S' : Wd m), ∀ K, γ' ≤ K →
        T.can (i + 1) (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
          Tw' ++ (List.replicate (K - γ') At).flatten ++ S'

theorem lemma724Pow_of (T : TowerFull m n τ δ R) (h : T.Lemma724) : T.Lemma724Pow :=
  fun i hi X W hA hW hf hWn γ Tw S At hd hc => (h i hi X W hA hW hf hWn γ Tw S At hd hc).2

theorem pow_occ_big (T : TowerFull m n τ δ ⊤) {a : Wd m} (hp : Primitive a) (hcr : CycRed a)
    (hno : ∀ j, (List.replicate n a).flatten ∉ T.Rel j) {i : ℕ}
    (hocc : ∃ A ∈ T.Can i, (List.replicate τ a).flatten <:+: A) {N : ℕ} (hN : τ ≤ N) :
    ∃ B ∈ T.Can i, (List.replicate N a).flatten <:+: B := by
  obtain ⟨A, hA, s, t, hst⟩ := hocc
  rw [← hst] at hA
  exact ⟨_, T.pow_mem_can (rk_top i) hp hcr (fun j _ => hno j) hA hN, s, t, rfl⟩

theorem lemma_8_5_aux (T : TowerFull m n τ δ ⊤) (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) (hτ : 2 ≤ τ)
    (hn : 1 ≤ n) : ∀ (L : ℕ) (a : Wd m), a.length ≤ L → Primitive a →
      (∀ i, ∃ A ∈ T.Can i, (List.replicate τ a).flatten <:+: A) →
      ∃ r, (List.replicate n a).flatten ∈ T.Rel r := by
  intro L
  induction L with
  | zero =>
    intro a hL hp _
    have := hp.length_pos
    omega
  | succ L ih =>
    intro a hL hp hocc
    by_contra hno'
    have hno : ∀ j, (List.replicate n a).flatten ∉ T.Rel j := fun j hj => hno' ⟨j, hj⟩
    obtain ⟨A0, hA0, hin0⟩ := hocc 0
    have hcr : CycRed a := T.toTower.isReduced_append_self_of_pow hτ (rk_top 0) hin0 hA0
    have hpos := hp.length_pos
    rcases Nat.lt_or_ge a.length 2 with h1 | h2
    ·
      have hl : a.length = 1 := by omega
      apply hno 1
      rw [(hspec 1 (by decide)).1 rfl]
      exact ⟨a, rfl, S41.cycRed_pow hcr n, hl⟩
    ·
      let code : Fin m × Bool → Fin (2*m) := fun ⟨i,b⟩ =>
        ⟨if b then i.val+m else i.val, by split <;> omega⟩
      haveI : Finite (Fin m × Bool) := Finite.of_injective code (by
        rintro ⟨i,b⟩ ⟨j,c⟩ eq
        have hval := congrArg Fin.val eq
        cases b <;> cases c <;> simp [code] at hval ⊢ <;> omega)
      obtain ⟨r₀, hr₀⟩ := S8b.exists_bound (List.finite_length_le (Fin m × Bool) a.length)
        (fun b j => CycRed b → Primitive b → CycContains a (List.replicate τ b).flatten →
          1 ≤ j ∧ (List.replicate n b).flatten ∈ T.Rel j)
        (by
          intro b _
          by_cases hc : CycRed b ∧ Primitive b ∧ CycContains a (List.replicate τ b).flatten
          · obtain ⟨-, hpb, hcc⟩ := hc
            have hbl := hcc.length_le
            rw [length_flatten_replicate] at hbl
            have hbpos := hpb.length_pos
            have m1 : 2 * b.length ≤ τ * b.length := Nat.mul_le_mul_right _ hτ
            have hbL : b.length ≤ L := by omega
            have hoccb : ∀ i, ∃ B ∈ T.Can i, (List.replicate τ b).flatten <:+: B := by
              intro i
              obtain ⟨A, hA, hin⟩ := hocc i
              have p : (List.replicate 2 a).flatten <+: (List.replicate τ a).flatten :=
                S41.pow_prefix_pow a hτ
              rw [S41.pow_two] at p
              exact ⟨A, hA, (hcc.infix_double.trans p.isInfix).trans hin⟩
            obtain ⟨j, hj⟩ := ih b hbL hpb hoccb
            refine ⟨j, fun _ _ _ => ⟨?_, hj⟩⟩
            rcases Nat.eq_zero_or_pos j with h0 | h0
            · exfalso
              rw [h0, T.ih3_zero] at hj
              exact S41.pow_ne_nil (List.length_pos_iff.mp hbpos) hn
                (Set.mem_singleton_iff.mp hj)
            · exact h0
          · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩)
      apply hno (r₀ + 3)
      rw [T.toTower.relSpec_ge3 r₀ (hspec (r₀ + 3) (by omega))]
      refine ⟨a, rfl, ?_, hp, ?_⟩
      · refine (T.toTower.mem_cycl_succ (r₀ + 1) _).mpr
          ⟨S41.cycRed_pow hcr n, ?_, a, n, hn, hp, rfl, fun j _ => hno j⟩
        rw [S41.pow_mul]
        exact T.pow_occ_big hp hcr hno (hocc (r₀ + 1 + 1)) (Nat.le_mul_of_pos_right τ hn)
      · intro b hcb hpb hcc
        have hbl := hcc.length_le
        rw [length_flatten_replicate] at hbl
        have m1 : 1 * b.length ≤ τ * b.length := Nat.mul_le_mul_right _ (by omega)
        obtain ⟨j, hj, hP⟩ := hr₀ b (show b.length ≤ a.length by omega)
        obtain ⟨hj1, hjr⟩ := hP hcb hpb hcc
        exact ⟨j, hj1, by omega, hjr⟩

theorem lemma_8_5 (T : TowerFull m n τ δ ⊤) (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) (hτ : 2 ≤ τ)
    (hn : 1 ≤ n) : T.toTower.Lemma85 :=
  fun a hp hocc => T.lemma_8_5_aux hspec hτ hn a.length a le_rfl hp hocc

end TowerFull
end BurnsideOdd
end

-- BurnsideOdd/Section44
section
namespace BurnsideOdd

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace S44

theorem rot_pow_prefix {α : Type*} {a x : List α} (hal : 0 < a.length) (hx : FracPower a x)
    {k : ℕ} (hk : k * a.length ≤ x.length) :
    ∃ j, (List.replicate k (a.rotate j)).flatten <+: x := by
  obtain ⟨r, hr⟩ := hx.letters
  refine ⟨r, ?_⟩
  have hl : (List.replicate k (a.rotate r)).flatten.length = k * a.length := by
    rw [length_flatten_replicate, List.length_rotate]
  refine prefix_of_getElem? ?_ ?_
  · rw [hl]
    exact hk
  · intro i hi
    have hix : i < x.length := by
      rw [hl] at hi
      omega
    rw [List.getElem?_eq_getElem hi, hr i hix, ← pw_rotate hal]
    exact (getElem?_flatten_replicate _ i (List.getElem?_eq_getElem hi)).symm

theorem frac_infix {α : Type*} {a w w' : List α} (h : FracPower a w) (hi : w' <:+: w) :
    FracPower a w' := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hi.trans hk⟩

end S44

theorem TowerFull.pow_prefix_le' {α : Type*} {a : List α} {k l : ℕ} (h : k ≤ l) :
    (List.replicate k a).flatten <+: (List.replicate l a).flatten := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [flatten_replicate_add]
  exact List.prefix_append _ _

namespace Tower

theorem root_facts (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) :
    0 < a.length ∧ 1 ≤ n ∧ Primitive a ∧ FreeGroup.IsReduced (a ++ a) ∧
      (∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j) := by
  have hne : (List.replicate n a).flatten ≠ [] := by
    intro e
    have h0 : (List.replicate n a).flatten ∈ T.Rel 0 := by
      rw [T.ih3_zero, e]
      exact Set.mem_singleton _
    exact Set.disjoint_left.mp (h3.2.2.2 0 (by omega)) h0 ha
  have hlen : 0 < n * a.length := by
    rw [← length_flatten_replicate]
    exact List.length_pos_iff.mpr hne
  have hal : 0 < a.length := by
    rcases Nat.eq_zero_or_pos a.length with h | h
    · rw [h] at hlen
      simp at hlen
    · exact h
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hlen
      simp at hlen
    · exact h
  obtain ⟨b, hb, hbr, e⟩ := h3.1 _ ha
  have hab : a = b := TowerGlue.flatten_replicate_inj hn e
  subst hab
  exact ⟨hal, hn, hb, hbr, fun j hj => T.root_not_mem h3 (by omega) ha⟩

theorem root_rotate' (T : Tower m n τ δ R) {r : ℕ} (h3 : T.IH3At r) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel r) (k : ℕ) :
    (List.replicate n (a.rotate k)).flatten ∈ T.Rel r := by
  obtain ⟨j, hj⟩ := TowerGlue.exists_rotate_pow a n k
  rw [hj]
  exact h3.2.1 _ ha j

theorem root_invRev (T : Tower m n τ δ R) {r : ℕ} (h3 : T.IH3At r) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel r) :
    (List.replicate n (FreeGroup.invRev a)).flatten ∈ T.Rel r := by
  rw [← invRev_flatten_replicate]
  exact h3.2.2.1 _ ha

def Free (T : Tower m n τ δ R) (i : ℕ) (D : Wd m) : Prop :=
  ∀ c : Wd m, (List.replicate n c).flatten ∈ T.Rel (i + 1) →
    ¬ (List.replicate τ c).flatten <:+: D

def SideFree (T : Tower m n τ δ R) (i : ℕ) : Prop :=
  ∀ D₁ D₂ D₃ : Wd m, T.Tri i D₁ D₂ D₃ → T.Free i D₁ ∧ T.Free i D₂ ∧ T.Free i D₃

theorem Free.short (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) {D x c : Wd m}
    (hD : T.Free i D)
    (hc : (List.replicate n c).flatten ∈ T.Rel (i + 1)) (hx : FracPower c x) (hxD : x <:+: D) :
    x.length < τ * c.length := by
  by_contra hcon
  obtain ⟨hcl, -⟩ := T.root_facts h3 hc
  obtain ⟨j, hj⟩ := S44.rot_pow_prefix hcl hx (k := τ) (by omega)
  exact hD _ (T.root_rotate' h3 hc j) (hj.isInfix.trans hxD)

theorem sideFree_of_hside (T : Tower m n τ δ R) (i : ℕ) {S : ℕ} (hSτ : S ≤ τ)
    (hside : ∀ D, (T.ctxS (i + 1) S).Side D → ∀ a ∈ (T.ctxS (i + 1) S).Root,
      ¬ ((List.replicate (T.ctxS (i + 1) S).S a).flatten <:+: D)) : T.SideFree i := by
  intro D₁ D₂ D₃ h
  have hp : ∀ c : Wd m, (List.replicate S c).flatten <:+: (List.replicate τ c).flatten :=
    fun c => (TowerFull.pow_prefix_le' hSτ).isInfix
  exact ⟨fun c hc hin => hside D₁ ⟨D₁, D₂, D₃, h, Or.inl rfl⟩ c hc ((hp c).trans hin),
    fun c hc hin => hside D₂ ⟨D₁, D₂, D₃, h, Or.inr (Or.inl rfl)⟩ c hc ((hp c).trans hin),
    fun c hc hin => hside D₃ ⟨D₁, D₂, D₃, h, Or.inr (Or.inr rfl)⟩ c hc ((hp c).trans hin)⟩

theorem sideFree_of_reading (T : Tower m n τ δ R) (i : ℕ) (h3 : T.IH3At (i + 1))
    (hread : ∀ D₁ D₂ D₃ : Wd m, T.Tri i D₁ D₂ D₃ →
      FreeMod n T.Rel τ i D₁ ∧ FreeMod n T.Rel τ i D₂ ∧ FreeMod n T.Rel τ i D₃) :
    T.SideFree i := by
  intro D₁ D₂ D₃ h
  obtain ⟨f1, f2, f3⟩ := hread D₁ D₂ D₃ h
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · exact T.freeMod_no_root_pow (T.root_facts h3 hc).2.1 h3 (by omega) f1 hc
  · exact T.freeMod_no_root_pow (T.root_facts h3 hc).2.1 h3 (by omega) f2 hc
  · exact T.freeMod_no_root_pow (T.root_facts h3 hc).2.1 h3 (by omega) f3 hc

theorem sideFree_zero (T : Tower m n τ 0 R) (i : ℕ) (h3 : T.IH3At (i + 1)) : T.SideFree i :=
  T.sideFree_of_reading i h3 (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)

theorem invRev_pow_eq {a u w : Wd m} (hw : u ++ w = (List.replicate n a).flatten) :
    (List.replicate n (FreeGroup.invRev a)).flatten =
      FreeGroup.invRev w ++ FreeGroup.invRev u := by
  have h := congrArg FreeGroup.invRev hw
  rw [FreeGroup.invRev_append, invRev_flatten_replicate] at h
  exact h.symm

end Tower

namespace TowerFull

theorem lemma_4_35_left_tw (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i)
    {a L u R w L' D₁ D₂ D₃ x : Wd m} {N : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) (hA : L ++ u ++ R ∈ T.Can i)
    (hw : u ++ w = (List.replicate n a).flatten) (hu : τ * a.length ≤ u.length)
    (hL : L = L' ++ D₁) (htri : T.toTower.Tri i D₁ D₂ D₃)
    (hx1 : x <:+ L' ++ D₃)
    (hx2 : x <:+ (List.replicate N (FreeGroup.invRev a)).flatten ++ D₂) :
    x.length ≤ max D₂.length D₃.length := by
  by_contra hcon
  have hbn := Tower.invRev_pow_eq hw
  have hxS : x <:+ (List.replicate n (FreeGroup.invRev a)).flatten ++
      ((List.replicate N (FreeGroup.invRev a)).flatten ++ D₂) :=
    hx2.trans (List.suffix_append _ _)
  have hyS : FreeGroup.invRev u ++ D₂ <:+ (List.replicate n (FreeGroup.invRev a)).flatten ++
      ((List.replicate N (FreeGroup.invRev a)).flatten ++ D₂) := by
    have e : (List.replicate n (FreeGroup.invRev a)).flatten ++
        (List.replicate N (FreeGroup.invRev a)).flatten =
        (List.replicate N (FreeGroup.invRev a)).flatten ++
          (List.replicate n (FreeGroup.invRev a)).flatten := by
      rw [← flatten_replicate_add, ← flatten_replicate_add, Nat.add_comm]
    refine ⟨(List.replicate N (FreeGroup.invRev a)).flatten ++ FreeGroup.invRev w, ?_⟩
    rw [← List.append_assoc (List.replicate n (FreeGroup.invRev a)).flatten, e, hbn]
    simp only [List.append_assoc]
  have hlu : (FreeGroup.invRev u).length = u.length := FreeGroup.invRev_length
  have hla : (FreeGroup.invRev a).length = a.length := FreeGroup.invRev_length
  have key : ∃ z, z <:+ FreeGroup.invRev u ∧ z ++ D₂ <:+ L' ++ D₃ ∧
      D₃.length < (z ++ D₂).length := by
    rcases le_or_gt x.length (FreeGroup.invRev u ++ D₂).length with hle | hlt
    · have hxy : x <:+ FreeGroup.invRev u ++ D₂ := List.suffix_of_suffix_length_le hxS hyS hle
      have hD2x : D₂ <:+ x :=
        List.suffix_of_suffix_length_le (List.suffix_append _ _) hxy (by omega)
      obtain ⟨z, hz⟩ := hD2x
      refine ⟨z, ?_, by rw [hz]; exact hx1, by rw [hz]; omega⟩
      obtain ⟨t, ht⟩ := hxy
      rw [← hz, ← List.append_assoc] at ht
      exact ⟨t, List.append_cancel_right ht⟩
    · have hyx : FreeGroup.invRev u ++ D₂ <:+ x :=
        List.suffix_of_suffix_length_le hyS hxS (by omega)
      have hy1 := hyx.trans hx1
      refine ⟨FreeGroup.invRev u, List.suffix_refl _, hy1, ?_⟩
      by_contra hc
      have hyD : FreeGroup.invRev u ++ D₂ <:+ D₃ :=
        List.suffix_of_suffix_length_le hy1 (List.suffix_append _ _) (by omega)
      have hfr : FracPower (FreeGroup.invRev a) (FreeGroup.invRev u) :=
        ⟨n, FreeGroup.invRev w, [], by rw [hbn, List.append_nil]⟩
      have hin : FreeGroup.invRev u <:+: D₃ :=
        (List.prefix_append _ _).isInfix.trans hyD.isInfix
      have h1 := Tower.Free.short T.toTower h3 (hS D₁ D₂ D₃ htri).2.2
        (T.toTower.root_invRev h3 ha) hfr hin
      rw [hla, hlu] at h1
      omega
  obtain ⟨z, hzu, hzL, hzlen⟩ := key
  have hD3 : D₃ <:+ z ++ D₂ :=
    List.suffix_of_suffix_length_le (List.suffix_append _ _) hzL (by omega)
  obtain ⟨z', hz'⟩ := hD3
  have hz'L : z' <:+ L' := by
    obtain ⟨t, ht⟩ := hzL
    rw [← hz', ← List.append_assoc] at ht
    exact ⟨t, List.append_cancel_right ht⟩
  have hz'ne : z' ≠ [] := by
    intro e
    rw [e, List.nil_append] at hz'
    have := congrArg List.length hz'
    rw [List.length_append] at this hzlen
    omega
  obtain ⟨t₁, ht₁⟩ := hz'L
  obtain ⟨t₂, ht₂⟩ := hzu
  have hu' : u = FreeGroup.invRev z ++ FreeGroup.invRev t₂ := by
    have h := congrArg FreeGroup.invRev ht₂
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
    exact h.symm
  have hinf : z' ++ D₁ ++ FreeGroup.invRev z <:+: L ++ u ++ R :=
    ⟨t₁, FreeGroup.invRev t₂ ++ R, by rw [hL, ← ht₁, hu']; simp only [List.append_assoc]⟩
  have hc := T.toTower.triAt_cls htri
  have hzz := congrArg (T.toTower.cls i) hz'
  rw [T.toTower.cls_append, T.toTower.cls_append, ← hc, ← mul_assoc] at hzz
  have h1 : T.toTower.cls i z' * T.toTower.cls i D₁ = T.toTower.cls i z := mul_right_cancel hzz
  have h2 : T.toTower.cls i (z' ++ D₁ ++ FreeGroup.invRev z) = 1 := by
    rw [T.toTower.cls_append, T.toTower.cls_append, T.toTower.cls_invRev, h1, mul_inv_cancel]
  have hne : z' ++ D₁ ++ FreeGroup.invRev z ≠ [] := by
    intro e
    simp only [List.append_eq_nil_iff] at e
    exact hz'ne e.1.1
  exact T.ih9 i hi _ _ hA hinf hne ((T.toTower.cls_eq_one_iff i _).mp h2)

theorem lemma_4_35_right_tw (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i)
    {a L u R w E₁ E₂ E₃ R' y : Wd m} {N : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) (hA : L ++ u ++ R ∈ T.Can i)
    (hw : u ++ w = (List.replicate n a).flatten) (hu : τ * a.length ≤ u.length)
    (hR : R = E₂ ++ R') (htri : T.toTower.Tri i E₁ E₂ E₃)
    (hy1 : y <+: E₃ ++ R')
    (hy2 : y <+: E₁ ++ FreeGroup.invRev u ++ (List.replicate N (FreeGroup.invRev a)).flatten) :
    y.length ≤ max E₁.length E₃.length := by
  by_contra hcon
  have hbn := Tower.invRev_pow_eq hw
  have hYS : E₁ ++ FreeGroup.invRev u <+:
      E₁ ++ FreeGroup.invRev u ++ (List.replicate N (FreeGroup.invRev a)).flatten :=
    List.prefix_append _ _
  have hlu : (FreeGroup.invRev u).length = u.length := FreeGroup.invRev_length
  have hla : (FreeGroup.invRev a).length = a.length := FreeGroup.invRev_length
  have key : ∃ z, z <+: FreeGroup.invRev u ∧ E₁ ++ z <+: E₃ ++ R' ∧
      E₃.length < (E₁ ++ z).length := by
    rcases le_or_gt y.length (E₁ ++ FreeGroup.invRev u).length with hle | hlt
    · have hyY : y <+: E₁ ++ FreeGroup.invRev u := List.prefix_of_prefix_length_le hy2 hYS hle
      have hE1y : E₁ <+: y :=
        List.prefix_of_prefix_length_le (List.prefix_append _ _) hyY (by omega)
      obtain ⟨z, hz⟩ := hE1y
      refine ⟨z, ?_, by rw [hz]; exact hy1, by rw [hz]; omega⟩
      obtain ⟨t, ht⟩ := hyY
      rw [← hz, List.append_assoc] at ht
      exact ⟨t, List.append_cancel_left ht⟩
    · have hYy : E₁ ++ FreeGroup.invRev u <+: y :=
        List.prefix_of_prefix_length_le hYS hy2 (by omega)
      have hY1 := hYy.trans hy1
      refine ⟨FreeGroup.invRev u, List.prefix_refl _, hY1, ?_⟩
      by_contra hc
      have hYE : E₁ ++ FreeGroup.invRev u <+: E₃ :=
        List.prefix_of_prefix_length_le hY1 (List.prefix_append _ _) (by omega)
      have hfr : FracPower (FreeGroup.invRev a) (FreeGroup.invRev u) :=
        ⟨n, FreeGroup.invRev w, [], by rw [hbn, List.append_nil]⟩
      have hin : FreeGroup.invRev u <:+: E₃ :=
        (List.suffix_append _ _).isInfix.trans hYE.isInfix
      have h1 := Tower.Free.short T.toTower h3 (hS E₁ E₂ E₃ htri).2.2
        (T.toTower.root_invRev h3 ha) hfr hin
      rw [hla, hlu] at h1
      omega
  obtain ⟨z, hzu, hzR, hzlen⟩ := key
  have hE3 : E₃ <+: E₁ ++ z :=
    List.prefix_of_prefix_length_le (List.prefix_append _ _) hzR (by omega)
  obtain ⟨z'', hz''⟩ := hE3
  have hz''R : z'' <+: R' := by
    obtain ⟨t, ht⟩ := hzR
    rw [← hz'', List.append_assoc] at ht
    exact ⟨t, List.append_cancel_left ht⟩
  have hz''ne : z'' ≠ [] := by
    intro e
    rw [e, List.append_nil] at hz''
    have := congrArg List.length hz''
    rw [List.length_append] at this hzlen
    omega
  obtain ⟨t₁, ht₁⟩ := hz''R
  obtain ⟨t₂, ht₂⟩ := hzu
  have hu' : u = FreeGroup.invRev t₂ ++ FreeGroup.invRev z := by
    have h := congrArg FreeGroup.invRev ht₂
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
    exact h.symm
  have hinf : FreeGroup.invRev z ++ E₂ ++ z'' <:+: L ++ u ++ R :=
    ⟨L ++ FreeGroup.invRev t₂, t₁, by rw [hR, ← ht₁, hu']; simp only [List.append_assoc]⟩
  have hc := T.toTower.triAt_cls htri
  have hzz := congrArg (T.toTower.cls i) hz''
  rw [T.toTower.cls_append, T.toTower.cls_append, ← hc, mul_assoc] at hzz
  have h1 : T.toTower.cls i z = T.toTower.cls i E₂ * T.toTower.cls i z'' :=
    (mul_left_cancel hzz).symm
  have h2 : T.toTower.cls i (FreeGroup.invRev z ++ E₂ ++ z'') = 1 := by
    rw [T.toTower.cls_append, T.toTower.cls_append, T.toTower.cls_invRev, h1, mul_assoc,
      inv_mul_cancel]
  have hne : FreeGroup.invRev z ++ E₂ ++ z'' ≠ [] := by
    intro e
    simp only [List.append_eq_nil_iff] at e
    exact hz''ne e.2
  exact T.ih9 i hi _ _ hA hinf hne ((T.toTower.cls_eq_one_iff i _).mp h2)

end TowerFull

namespace Tower

theorem not_isReduced_cancel {c : Fin m × Bool} {x y : Wd m} :
    ¬ FreeGroup.IsReduced (x ++ ([c] ++ FreeGroup.invRev [c]) ++ y) := by
  intro h
  have h2 : FreeGroup.IsReduced ([c] ++ FreeGroup.invRev [c]) := h.infix ⟨x, y, rfl⟩
  obtain ⟨g, β⟩ := c
  have e : [(g, β)] ++ FreeGroup.invRev [(g, β)] = [(g, β), (g, !β)] := by
    simp [FreeGroup.invRev]
  rw [e] at h2
  unfold FreeGroup.IsReduced at h2
  rw [List.isChain_pair] at h2
  have := h2 rfl
  cases β <;> simp at this

theorem ih10_step (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {P W Q : Wd m}
    (h1 : P ++ W ∈ T.Can i)
    (h2 : FreeGroup.invRev W ++ Q ∈ T.Can i)
    (hbd : ∀ (c : Fin m × Bool) (P₀ Q₀ : Wd m), P = P₀ ++ [c] →
      Q = FreeGroup.invRev [c] ++ Q₀ → False) :
    ∃ A' D₁ D₂ D₃ B' : Wd m, T.Tri i D₁ D₂ D₃ ∧ P = A' ++ D₁ ∧ Q = D₂ ++ B' ∧
      T.can i ((P ++ W) ++ (FreeGroup.invRev W ++ Q)) = A' ++ D₃ ++ B' := by
  obtain ⟨A', D₁, D₂, D₃, B', X, tri, eA, eB, ered, ecan⟩ := T.ih10_exists hi h1 h2
  have hXW : X = W := by
    rcases List.append_eq_append_iff.mp eA with ⟨a', ha1, ha2⟩ | ⟨c', hc1, hc2⟩
    · rcases List.eq_nil_or_concat a' with h0 | ⟨a'', c, hc⟩
      · rw [h0, List.nil_append] at ha2
        exact ha2.symm
      · exfalso
        rw [ha2, FreeGroup.invRev_append] at eB
        simp only [List.append_assoc] at eB
        have eB' := List.append_cancel_left eB
        have hr : FreeGroup.IsReduced
            (FreeGroup.reduce ((P ++ W) ++ (FreeGroup.invRev W ++ Q))) :=
          FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
        rw [ered, ha1, ← eB', hc, List.concat_eq_append] at hr
        apply not_isReduced_cancel (c := c) (x := P ++ a'') (y := FreeGroup.invRev a'' ++ Q)
        have e : P ++ (a'' ++ [c]) ++ (FreeGroup.invRev (a'' ++ [c]) ++ Q) =
            P ++ a'' ++ ([c] ++ FreeGroup.invRev [c]) ++ (FreeGroup.invRev a'' ++ Q) := by
          rw [FreeGroup.invRev_append]
          simp only [List.append_assoc]
        rw [← e]
        exact hr
    · rcases List.eq_nil_or_concat c' with h0 | ⟨c'', c, hc⟩
      · rw [h0, List.nil_append] at hc2
        exact hc2
      · exfalso
        rw [hc2, FreeGroup.invRev_append] at eB
        simp only [List.append_assoc] at eB
        have eB' := List.append_cancel_left eB
        rw [hc, List.concat_eq_append, FreeGroup.invRev_append] at eB'
        refine hbd c (A' ++ D₁ ++ c'') (FreeGroup.invRev c'' ++ (D₂ ++ B')) ?_ ?_
        · rw [hc1, hc, List.concat_eq_append]
          simp only [List.append_assoc]
        · rw [eB']
          simp only [List.append_assoc]
  rw [hXW] at eA eB
  refine ⟨A', D₁, D₂, D₃, B', tri, List.append_cancel_right eA, ?_, ecan⟩
  simp only [List.append_assoc] at eB
  exact List.append_cancel_left eB

end Tower

namespace TowerFull

theorem pow_prefix_le {α : Type*} {a : List α} {k l : ℕ} (h : k ≤ l) :
    (List.replicate k a).flatten <+: (List.replicate l a).flatten := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [flatten_replicate_add]
  exact List.prefix_append _ _

theorem cor37_aux (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (_h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) {a L W : Wd m} {N : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1))
    (hN : τ ≤ N) (hpre : L ++ (List.replicate N a).flatten <+: W) (hW : W ∈ T.Can i) :
    ∃ X, T.toTower.cls i X = T.toTower.cls i (List.replicate τ a).flatten ∧
      T.can i (L ++ (List.replicate N a).flatten) =
        L ++ (List.replicate (N - τ) a).flatten ++ X := by
  obtain ⟨A₁', D₁, D₃, tri, e1, e2⟩ := T.ih12 i hi W _ hW hpre
  have hfree : ¬ (List.replicate τ a).flatten <:+: D₁ := by
    intro h
    exact (hS D₁ [] D₃ tri).1 a ha h
  obtain ⟨P, hP, hA⟩ := suffix_pow_split hN e1 hfree
  have ht := T.toTower.triAt_cls tri
  rw [T.toTower.cls_nil, mul_one] at ht
  refine ⟨P ++ D₃, ?_, ?_⟩
  · rw [T.toTower.cls_append, ← ht, ← T.toTower.cls_append, hP]
  · rw [e2, hA]
    simp only [List.append_assoc]

theorem cor37_left (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) :
    ∃ X, T.toTower.cls i X = T.toTower.cls i (List.replicate τ a).flatten ∧
      ∀ (L W : Wd m) (N : ℕ), 2 * τ ≤ N → L ++ (List.replicate N a).flatten <+: W →
        W ∈ T.Can i →
        T.can i (L ++ (List.replicate N a).flatten) =
          L ++ (List.replicate (N - τ) a).flatten ++ X := by
  obtain ⟨-, -, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  by_cases hex : ∃ (L₀ W₀ : Wd m) (N₀ : ℕ), 2 * τ ≤ N₀ ∧
      L₀ ++ (List.replicate N₀ a).flatten <+: W₀ ∧ W₀ ∈ T.Can i
  · obtain ⟨L₀, W₀, N₀, hN₀, hpre₀, hW₀⟩ := hex
    obtain ⟨X, hX, e₀⟩ := T.cor37_aux hi h3 hS ha (by omega) hpre₀ hW₀
    refine ⟨X, hX, ?_⟩
    intro L W N hN hpre hW
    have m0 : L₀ ++ (List.replicate (N₀ - τ) a).flatten ++ X ∈ T.Can i := by
      rw [← e₀]
      exact T.toTower.can_mem i hi _
    obtain ⟨q₀, hq₀⟩ : ∃ q₀, N₀ - τ = q₀ + τ := ⟨N₀ - 2 * τ, by omega⟩
    rw [hq₀, flatten_replicate_add, ← List.append_assoc] at m0
    obtain ⟨t, ht⟩ := hpre
    obtain ⟨q, hq⟩ : ∃ q, N = τ + q := ⟨N - τ, by omega⟩
    have hW' : L ++ (List.replicate τ a).flatten ++ ((List.replicate q a).flatten ++ t) ∈
        T.Can i := by
      have e : L ++ (List.replicate τ a).flatten ++ ((List.replicate q a).flatten ++ t) = W := by
        rw [← ht, hq, flatten_replicate_add]
        simp only [List.append_assoc]
      rw [e]
      exact hW
    have hNq : N - τ = q := by omega
    have m1 := T.h11 i hi a L _ _ X hpr hcr hrel hW' m0 q (by omega)
    rw [hNq]
    apply T.toTower.can_eq_of_cls_mem hi m1
    simp only [T.toTower.cls_append, T.toTower.cls_pow, hX]
    have eN : N = q + τ := by omega
    rw [eN, pow_add, mul_assoc]
  · refine ⟨(List.replicate τ a).flatten, rfl, ?_⟩
    intro L W N hN hpre hW
    exact absurd ⟨L, W, N, hN, hpre, hW⟩ hex

theorem cor37_right (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) :
    ∃ Y, T.toTower.cls i Y = T.toTower.cls i (List.replicate τ a).flatten ∧
      ∀ (R W : Wd m) (N : ℕ), 2 * τ ≤ N → (List.replicate N a).flatten ++ R <:+ W →
        W ∈ T.Can i →
        T.can i ((List.replicate N a).flatten ++ R) =
          Y ++ (List.replicate (N - τ) a).flatten ++ R := by
  obtain ⟨X', hX', hall⟩ := T.cor37_left hi h3 hS (T.toTower.root_invRev h3 ha)
  refine ⟨FreeGroup.invRev X', ?_, ?_⟩
  · rw [T.toTower.cls_invRev, hX', ← invRev_flatten_replicate, T.toTower.cls_invRev, inv_inv]
  · intro R W N hN hsuf hW
    have hW' := T.toTower.invRev_mem_can T.h7 hi hW
    have hpre : FreeGroup.invRev R ++ (List.replicate N (FreeGroup.invRev a)).flatten <+:
        FreeGroup.invRev W := by
      have h1 := prefix_invRev_of_suffix hsuf
      rw [FreeGroup.invRev_append, invRev_flatten_replicate] at h1
      exact h1
    have e := hall (FreeGroup.invRev R) (FreeGroup.invRev W) N hN hpre hW'
    have e2 : FreeGroup.invRev R ++ (List.replicate N (FreeGroup.invRev a)).flatten =
        FreeGroup.invRev ((List.replicate N a).flatten ++ R) := by
      rw [FreeGroup.invRev_append, invRev_flatten_replicate]
    rw [e2, T.ih7 i hi] at e
    have e3 := congrArg FreeGroup.invRev e
    rw [FreeGroup.invRev_invRev] at e3
    rw [e3]
    simp only [FreeGroup.invRev_append, invRev_flatten_replicate, FreeGroup.invRev_invRev,
      List.append_assoc]

theorem cor37 (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) {a : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) :
    ∃ X Y, T.toTower.cls i X = T.toTower.cls i (List.replicate τ a).flatten ∧
      T.toTower.cls i Y = T.toTower.cls i (List.replicate τ a).flatten ∧
      (∀ (L W : Wd m) (N : ℕ), 2 * τ ≤ N → L ++ (List.replicate N a).flatten <+: W →
        W ∈ T.Can i →
        T.can i (L ++ (List.replicate N a).flatten) =
          L ++ (List.replicate (N - τ) a).flatten ++ X) ∧
      (∀ (R W : Wd m) (N : ℕ), 2 * τ ≤ N → (List.replicate N a).flatten ++ R <:+ W →
        W ∈ T.Can i →
        T.can i ((List.replicate N a).flatten ++ R) =
          Y ++ (List.replicate (N - τ) a).flatten ++ R) ∧
      ∀ (L A R : Wd m) (N₁ N₂ : ℕ), 2 * τ ≤ N₁ → 2 * τ ≤ N₂ →
        L ++ (List.replicate N₁ a).flatten ++ A ++ (List.replicate N₂ a).flatten ++ R ∈
          T.Can i →
        T.can i ((List.replicate N₁ a).flatten ++ A ++ (List.replicate N₂ a).flatten) =
          Y ++ (List.replicate (N₁ - τ) a).flatten ++ A ++
            (List.replicate (N₂ - τ) a).flatten ++ X := by
  obtain ⟨X, hX, hl⟩ := T.cor37_left hi h3 hS ha
  obtain ⟨Y, hY, hr⟩ := T.cor37_right hi h3 hS ha
  refine ⟨X, Y, hX, hY, hl, hr, ?_⟩
  intro L A R N₁ N₂ h1 h2 hW
  have e1 := hl (L ++ (List.replicate N₁ a).flatten ++ A) _ N₂ h2 ⟨R, rfl⟩ hW
  have m1 : L ++ (List.replicate N₁ a).flatten ++ A ++ (List.replicate (N₂ - τ) a).flatten ++ X ∈
      T.Can i := by
    rw [← e1]
    exact T.toTower.can_mem i hi _
  have hs : (List.replicate N₁ a).flatten ++ (A ++ (List.replicate (N₂ - τ) a).flatten ++ X) <:+
      L ++ (List.replicate N₁ a).flatten ++ A ++ (List.replicate (N₂ - τ) a).flatten ++ X :=
    ⟨L, by simp only [List.append_assoc]⟩
  have e2 := hr (A ++ (List.replicate (N₂ - τ) a).flatten ++ X) _ N₁ h1 hs m1
  have e3 : T.can i ((List.replicate N₁ a).flatten ++ A ++ (List.replicate N₂ a).flatten) =
      T.can i ((List.replicate N₁ a).flatten ++
        (A ++ (List.replicate (N₂ - τ) a).flatten ++ X)) := by
    apply (T.toTower.cls_eq_iff hi).mp
    obtain ⟨q, hq⟩ : ∃ q, N₂ = q + τ := ⟨N₂ - τ, by omega⟩
    have hq' : N₂ - τ = q := by omega
    rw [hq']
    simp only [T.toTower.cls_append, T.toTower.cls_pow, hX, mul_assoc]
    rw [hq, pow_add]
  rw [e3, e2]
  simp only [List.append_assoc]

theorem lemma_4_25_tw (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i)
    {a L u R w : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) (hA : L ++ u ++ R ∈ T.Can i)
    (hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u))
    (hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]))
    (hw : u ++ w = (List.replicate n a).flatten) (h1 : τ * a.length ≤ u.length)
    (h2 : u.length + 2 * (τ * a.length) ≤ n * a.length) :
    ∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : Wd m, L = L' ++ D₁ ∧ R = E₂ ++ R' ∧
      FreeGroup.invRev w = D₂ ++ v' ++ E₁ ∧
      T.can i (L ++ FreeGroup.invRev w ++ R) = L' ++ D₃ ++ v' ++ E₃ ++ R' ∧ v' ≠ [] ∧
      T.toTower.Tri i D₁ D₂ D₃ ∧ T.toTower.Tri i E₁ E₂ E₃ := by
  obtain ⟨hal, hn, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  obtain ⟨b, hb⟩ : ∃ b, FreeGroup.invRev a = b := ⟨_, rfl⟩
  have hinvpow : ∀ k, FreeGroup.invRev (List.replicate k a).flatten =
      (List.replicate k b).flatten := by
    intro k
    rw [invRev_flatten_replicate, hb]
  have hbroot : (List.replicate n b).flatten ∈ T.Rel (i + 1) := by
    rw [← hb]
    exact T.toTower.root_invRev h3 ha
  have hbl : b.length = a.length := by
    rw [← hb]
    exact FreeGroup.invRev_length
  have hbn : (List.replicate n b).flatten = FreeGroup.invRev w ++ FreeGroup.invRev u := by
    rw [← hb]
    exact Tower.invRev_pow_eq hw
  have hlen : u.length + w.length = n * a.length := by
    have := congrArg List.length hw
    rw [List.length_append, length_flatten_replicate] at this
    exact this
  have hvl : (FreeGroup.invRev w).length = w.length := FreeGroup.invRev_length
  have h3τ : 3 * τ ≤ n := by
    have e : 3 * (τ * a.length) = (3 * τ) * a.length := by ring
    exact Nat.le_of_mul_le_mul_right (by omega) hal
  have hpre : (List.replicate τ a).flatten <+: u := by
    have p1 : (List.replicate τ a).flatten <+: (List.replicate n a).flatten :=
      pow_prefix_le (by omega)
    have p2 : u <+: (List.replicate n a).flatten := ⟨w, hw⟩
    exact List.prefix_of_prefix_length_le p1 p2 (by rw [length_flatten_replicate]; exact h1)
  obtain ⟨u₁, hu₁⟩ := hpre
  have hinvu : FreeGroup.invRev u = FreeGroup.invRev u₁ ++ (List.replicate τ b).flatten := by
    rw [← hu₁, FreeGroup.invRev_append, hinvpow]
  have hA' : L ++ (List.replicate τ a).flatten ++ (u₁ ++ R) ∈ T.Can i := by
    have e : L ++ (List.replicate τ a).flatten ++ (u₁ ++ R) = L ++ u ++ R := by
      rw [← hu₁]
      simp only [List.append_assoc]
    rw [e]
    exact hA
  have hK : ∀ K, τ ≤ K → L ++ (List.replicate K a).flatten ++ (u₁ ++ R) ∈ T.Can i :=
    fun K hK => T.h11 i hi a L _ L _ hpr hcr hrel hA' hA' K hK
  obtain ⟨X, Y, -, -, hl, hr, hmid⟩ := T.cor37 hi h3 hS ha
  have hz1 : T.can i (L ++ (List.replicate (2 * τ) a).flatten) =
      L ++ (List.replicate τ a).flatten ++ X := by
    have h := hl L _ (2 * τ) le_rfl ⟨u₁ ++ R, rfl⟩ (hK (2 * τ) (by omega))
    rw [show 2 * τ - τ = τ by omega] at h
    exact h
  have hz3 : T.can i ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ R)) =
      Y ++ (List.replicate τ a).flatten ++ (u₁ ++ R) := by
    have h := hr (u₁ ++ R) _ (2 * τ) le_rfl ⟨L, by simp only [List.append_assoc]⟩
      (hK (2 * τ) (by omega))
    rw [show 2 * τ - τ = τ by omega] at h
    exact h
  have hzm : T.can i ((List.replicate (τ + n) a).flatten ++ (List.replicate (2 * τ) a).flatten) =
      Y ++ (List.replicate n a).flatten ++ (List.replicate τ a).flatten ++ X := by
    have hmem : L ++ (List.replicate (τ + n) a).flatten ++ [] ++
        (List.replicate (2 * τ) a).flatten ++ (u₁ ++ R) ∈ T.Can i := by
      have e : L ++ (List.replicate (τ + n) a).flatten ++ [] ++
          (List.replicate (2 * τ) a).flatten ++ (u₁ ++ R) =
          L ++ (List.replicate (τ + n + 2 * τ) a).flatten ++ (u₁ ++ R) := by
        rw [flatten_replicate_add (τ + n) (2 * τ)]
        simp only [List.append_assoc, List.nil_append]
      rw [e]
      exact hK _ (by omega)
    have h := hmid L [] (u₁ ++ R) (τ + n) (2 * τ) (by omega) le_rfl hmem
    rw [show τ + n - τ = n by omega, show 2 * τ - τ = τ by omega] at h
    simp only [List.append_nil] at h
    exact h
  have hz2 : T.can i (FreeGroup.invRev ((List.replicate (τ + n) a).flatten ++
      (List.replicate (2 * τ) a).flatten)) =
      FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
        ((List.replicate n b).flatten ++ FreeGroup.invRev Y) := by
    rw [T.ih7 i hi, hzm]
    simp only [FreeGroup.invRev_append, hinvpow, List.append_assoc]
  have hZ1 : L ++ ((List.replicate τ a).flatten ++ X) ∈ T.Can i := by
    have h := T.toTower.can_mem i hi (L ++ (List.replicate (2 * τ) a).flatten)
    rw [hz1, List.append_assoc] at h
    exact h
  have hZ2 : FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
      ((List.replicate n b).flatten ++ FreeGroup.invRev Y) ∈ T.Can i := by
    rw [← hz2]
    exact T.toTower.can_mem i hi _
  have hbd1 : ∀ (c : Fin m × Bool) (P₀ Q₀ : Wd m), L = P₀ ++ [c] →
      (List.replicate n b).flatten ++ FreeGroup.invRev Y = FreeGroup.invRev [c] ++ Q₀ →
      False := by
    intro c P₀ Q₀ hL hQ
    obtain ⟨a₀, ℓ, haℓ⟩ : ∃ a₀ ℓ, a = a₀ ++ [ℓ] := by
      rcases List.eq_nil_or_concat a with h | ⟨a₀, ℓ, h⟩
      · rw [h] at hal
        simp at hal
      · exact ⟨a₀, ℓ, by rw [h, List.concat_eq_append]⟩
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hbe : (List.replicate n b).flatten =
        FreeGroup.invRev [ℓ] ++ (FreeGroup.invRev a₀ ++ (List.replicate n' b).flatten) := by
      rw [hn', List.replicate_succ, List.flatten_cons, ← hb, haℓ, FreeGroup.invRev_append,
        List.append_assoc]
    rw [hbe] at hQ
    simp only [List.append_assoc] at hQ
    have hl1 : (FreeGroup.invRev [ℓ]).length = (FreeGroup.invRev [c]).length := by
      rw [FreeGroup.invRev_length, FreeGroup.invRev_length]
      rfl
    have hc := (List.append_inj hQ hl1).1
    have hcℓ : c = ℓ := by
      have h4 := congrArg FreeGroup.invRev hc
      rw [FreeGroup.invRev_invRev, FreeGroup.invRev_invRev] at h4
      simpa using h4.symm
    apply hmL P₀ ℓ (by rw [hL, hcℓ])
    refine ⟨n + 1, a₀, w, ?_⟩
    rw [List.replicate_succ, List.flatten_cons, ← hw, haℓ]
    simp only [List.append_assoc]
  obtain ⟨A1, D₁, D₂, D₃, B1, tri1, hLA, hQ, hcan1⟩ := T.toTower.ih10_step hi hZ1 hZ2 hbd1
  have hvpre : FreeGroup.invRev w <+: (List.replicate n b).flatten := ⟨_, hbn.symm⟩
  have hvfr : FracPower b (FreeGroup.invRev w) := ⟨n, hvpre.isInfix⟩
  have hvQ : FreeGroup.invRev w <+: D₂ ++ B1 := by
    rw [← hQ]
    exact hvpre.trans (List.prefix_append _ _)
  have hD₂v : D₂.length < (FreeGroup.invRev w).length := by
    by_contra hc
    have hsub : FreeGroup.invRev w <+: D₂ :=
      List.prefix_of_prefix_length_le hvQ (List.prefix_append _ _) (by omega)
    have h4 := Tower.Free.short T.toTower h3 (hS _ _ _ tri1).2.1 hbroot hvfr hsub.isInfix
    rw [hbl] at h4
    omega
  have hD₂pre : D₂ <+: FreeGroup.invRev w :=
    List.prefix_of_prefix_length_le (List.prefix_append _ _) hvQ hD₂v.le
  obtain ⟨v0, hv0⟩ := hD₂pre
  have hD₂b : D₂ <+: (List.replicate n b).flatten :=
    (List.prefix_append D₂ v0).trans (by rw [hv0]; exact hvpre)
  have hD₂short : D₂.length < τ * a.length := by
    have h4 := Tower.Free.short T.toTower h3 (hS _ _ _ tri1).2.1 hbroot ⟨n, hD₂b.isInfix⟩
      (List.infix_refl D₂)
    rw [hbl] at h4
    exact h4
  have hv0len : D₂.length + v0.length = w.length := by
    have := congrArg List.length hv0
    rw [List.length_append, hvl] at this
    exact this
  have hB1 : B1 = v0 ++ (FreeGroup.invRev u ++ FreeGroup.invRev Y) := by
    rw [hbn, ← hv0] at hQ
    simp only [List.append_assoc] at hQ
    exact (List.append_cancel_left hQ).symm
  have hv0ne : v0 ≠ [] := by
    intro e
    rw [e] at hv0len
    simp only [List.length_nil, Nat.add_zero] at hv0len
    omega
  have hZ : (A1 ++ D₃ ++ v0) ++ (FreeGroup.invRev u₁ ++
      ((List.replicate τ b).flatten ++ FreeGroup.invRev Y)) ∈ T.Can i := by
    have h := T.toTower.can_mem i hi ((L ++ ((List.replicate τ a).flatten ++ X)) ++
      (FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
        ((List.replicate n b).flatten ++ FreeGroup.invRev Y)))
    rw [hcan1, hB1, hinvu] at h
    simp only [List.append_assoc] at h ⊢
    exact h
  have hW'inv : FreeGroup.invRev (FreeGroup.invRev u₁ ++
      ((List.replicate τ b).flatten ++ FreeGroup.invRev Y)) =
      Y ++ (List.replicate τ a).flatten ++ u₁ := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_append, FreeGroup.invRev_invRev,
      FreeGroup.invRev_invRev, ← hinvpow, FreeGroup.invRev_invRev]
  have hZ3 : FreeGroup.invRev (FreeGroup.invRev u₁ ++
      ((List.replicate τ b).flatten ++ FreeGroup.invRev Y)) ++ R ∈ T.Can i := by
    rw [hW'inv]
    have h := T.toTower.can_mem i hi ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ R))
    rw [hz3] at h
    simp only [List.append_assoc] at h ⊢
    exact h
  have hwne : w ≠ [] := by
    intro e
    rw [e] at hv0len
    simp only [List.length_nil] at hv0len
    exact hv0ne (List.eq_nil_of_length_eq_zero (by omega))
  have hbd2 : ∀ (c : Fin m × Bool) (P₀ Q₀ : Wd m), A1 ++ D₃ ++ v0 = P₀ ++ [c] →
      R = FreeGroup.invRev [c] ++ Q₀ → False := by
    intro c P₀ Q₀ hP hR
    obtain ⟨v1, c', hv1⟩ : ∃ v1 c', v0 = v1 ++ [c'] := by
      rcases List.eq_nil_or_concat v0 with h | ⟨v1, c', h⟩
      · exact absurd h hv0ne
      · exact ⟨v1, c', by rw [h, List.concat_eq_append]⟩
    have hcc : c' = c := by
      rw [hv1, ← List.append_assoc] at hP
      have h4 := (List.append_inj' hP rfl).2
      simpa using h4
    obtain ⟨d, w', hdw⟩ := List.exists_cons_of_ne_nil hwne
    have hvd : FreeGroup.invRev w = FreeGroup.invRev w' ++ FreeGroup.invRev [d] := by
      rw [hdw, show d :: w' = [d] ++ w' from rfl, FreeGroup.invRev_append]
    rw [← hv0, hv1, hcc, ← List.append_assoc] at hvd
    have h5 := (List.append_inj' hvd (by rw [FreeGroup.invRev_length]; rfl)).2
    have h6 : FreeGroup.invRev [c] = [d] := by
      rw [h5, FreeGroup.invRev_invRev]
    apply hmR Q₀ d (by rw [hR, h6])
    refine ⟨n, [], w', ?_⟩
    rw [← hw, hdw]
    simp
  obtain ⟨A2, E₁, E₂, E₃, B2, tri2, hPA, hRE, hcan2⟩ := T.toTower.ih10_step hi hZ hZ3 hbd2
  have hv0b : FracPower b v0 :=
    ⟨n, (List.suffix_append D₂ v0).isInfix.trans (by rw [hv0]; exact hvpre.isInfix)⟩
  have hv0suf : v0 <:+ A2 ++ E₁ := by
    rw [← hPA]
    exact List.suffix_append _ _
  have hE₁ : E₁.length < v0.length := by
    by_contra hc
    have hs : v0 <:+ E₁ := List.suffix_of_suffix_length_le hv0suf (List.suffix_append _ _)
      (by omega)
    have h4 := Tower.Free.short T.toTower h3 (hS _ _ _ tri2).1 hbroot hv0b hs.isInfix
    rw [hbl] at h4
    omega
  have hE₁suf : E₁ <:+ v0 :=
    List.suffix_of_suffix_length_le (by rw [hPA]; exact List.suffix_append _ _)
      (List.suffix_append (A1 ++ D₃) v0) hE₁.le
  obtain ⟨v', hv'⟩ := hE₁suf
  have hA2 : A2 = A1 ++ D₃ ++ v' := by
    rw [← hv', ← List.append_assoc] at hPA
    exact (List.append_cancel_right hPA).symm
  have hv'ne : v' ≠ [] := by
    intro e
    rw [e, List.nil_append] at hv'
    rw [hv'] at hE₁
    exact lt_irrefl _ hE₁
  refine ⟨A1, D₁, D₂, D₃, v', E₁, E₂, E₃, B2, hLA, hRE, ?_, ?_, hv'ne, tri1, tri2⟩
  · rw [← hv0, ← hv']
    simp only [List.append_assoc]
  ·
    have e1 : (A1 ++ D₃ ++ v0) ++ (FreeGroup.invRev u₁ ++
        ((List.replicate τ b).flatten ++ FreeGroup.invRev Y)) =
        T.can i ((L ++ ((List.replicate τ a).flatten ++ X)) ++
          (FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
            ((List.replicate n b).flatten ++ FreeGroup.invRev Y))) := by
      rw [hcan1, hB1, hinvu]
      simp only [List.append_assoc]
    have e2 : FreeGroup.invRev (FreeGroup.invRev u₁ ++
        ((List.replicate τ b).flatten ++ FreeGroup.invRev Y)) ++ R =
        T.can i ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ R)) := by
      rw [hW'inv, hz3]
      simp only [List.append_assoc]
    have e3 : L ++ ((List.replicate τ a).flatten ++ X) =
        T.can i (L ++ (List.replicate (2 * τ) a).flatten) := by
      rw [hz1, List.append_assoc]
    have hcw : T.toTower.cls i w = (T.toTower.cls i a ^ τ * T.toTower.cls i u₁)⁻¹ *
        T.toTower.cls i a ^ n := by
      have h := congrArg (T.toTower.cls i) hw
      rw [← hu₁, T.toTower.cls_append, T.toTower.cls_append, T.toTower.cls_pow,
        T.toTower.cls_pow] at h
      rw [← h]
      group
    have hcl : T.toTower.cls i (L ++ FreeGroup.invRev w ++ R) =
        T.toTower.cls i (((A1 ++ D₃ ++ v0) ++ (FreeGroup.invRev u₁ ++
          ((List.replicate τ b).flatten ++ FreeGroup.invRev Y))) ++
          (FreeGroup.invRev (FreeGroup.invRev u₁ ++
            ((List.replicate τ b).flatten ++ FreeGroup.invRev Y)) ++ R)) := by
      rw [T.toTower.cls_append i (A1 ++ D₃ ++ v0 ++ _) _, e1, e2, T.toTower.cls_can hi,
        T.toTower.cls_can hi, e3, ← hz2, T.toTower.cls_append i (T.can i _) _, T.toTower.cls_can hi,
        T.toTower.cls_can hi]
      simp only [T.toTower.cls_append, T.toTower.cls_invRev, T.toTower.cls_pow, hcw]
      group
    rw [(T.toTower.cls_eq_iff hi).mp hcl, hcan2, hA2]

theorem lemma_4_25_type1 (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) {a L u' R : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1))
    (hA : L ++ ((List.replicate n a).flatten ++ u') ++ R ∈ T.Can i)
    (hu' : (List.replicate τ a).flatten <+: u') :
    L ++ u' ++ R ∈ T.Can i ∧ T.can i (L ++ u' ++ R) = L ++ u' ++ R := by
  obtain ⟨-, -, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  obtain ⟨u'', rfl⟩ := hu'
  have e1 : L ++ ((List.replicate n a).flatten ++ ((List.replicate τ a).flatten ++ u'')) ++ R =
      L ++ (List.replicate τ a).flatten ++ ((List.replicate n a).flatten ++ u'' ++ R) := by
    have e : (List.replicate n a).flatten ++ (List.replicate τ a).flatten =
        (List.replicate τ a).flatten ++ (List.replicate n a).flatten := by
      rw [← flatten_replicate_add, ← flatten_replicate_add, Nat.add_comm]
    rw [← List.append_assoc (List.replicate n a).flatten, e]
    simp only [List.append_assoc]
  have e2 : L ++ ((List.replicate n a).flatten ++ ((List.replicate τ a).flatten ++ u'')) ++ R =
      (L ++ (List.replicate n a).flatten) ++ (List.replicate τ a).flatten ++ (u'' ++ R) := by
    simp only [List.append_assoc]
  have m1 := T.ih11 i hi a L _ _ _ hpr hcr hrel (e1 ▸ hA) (e2 ▸ hA) τ le_rfl
  have e3 : L ++ ((List.replicate τ a).flatten ++ u'') ++ R =
      L ++ (List.replicate τ a).flatten ++ (u'' ++ R) := by
    simp only [List.append_assoc]
  rw [e3]
  exact ⟨m1, T.ih6 i hi _ m1⟩

theorem pow_suffix_le {α : Type*} {a : List α} {k l : ℕ} (h : k ≤ l) :
    (List.replicate k a).flatten <:+ (List.replicate l a).flatten := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, flatten_replicate_add]
  exact List.suffix_append _ _

theorem lemma_4_24 (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i)
    {a a₂ a₃ L R Z W₁ : Wd m} {M K : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1))
    (ha₂ : a₂ <:+ a) (ha₃ : a₃ <:+ a) (ha₂l : a₂.length < a.length)
    (ha₃l : a₃.length < a.length)
    (hW₁ : L ++ a₂ ++ (List.replicate M a).flatten <+: W₁) (hW₁c : W₁ ∈ T.Can i)
    (hW₂ : FreeGroup.invRev R ++ (a₃ ++ (List.replicate K a).flatten) ++ Z ∈ T.Can i)
    (hmax : (T.toTower.ctx (i + 1)).MaxOcc (FreeGroup.invRev R)
      (a₃ ++ (List.replicate K a).flatten) Z)
    (hM : a₃.length + K * a.length + τ * a.length ≤ a₂.length + M * a.length)
    (hK : 2 * (τ * a.length) ≤ a₃.length + K * a.length) :
    ∃ P₀ L₁ D₁ D₂ D₃ R' w₀ : Wd m, T.toTower.Tri i D₁ D₂ D₃ ∧
      P₀ ++ a₃ ++ (List.replicate K a).flatten = a₂ ++ (List.replicate M a).flatten ∧
      L₁ ++ D₁ = L ++ P₀ ∧ R = D₂ ++ R' ∧
      T.can i (L ++ a₂ ++ (List.replicate M a).flatten ++
        FreeGroup.invRev (a₃ ++ (List.replicate K a).flatten) ++ R) = L₁ ++ D₃ ++ R' ∧
      L₁ = L ++ w₀ ∧ w₀ <+: P₀ ∧ P₀.length < w₀.length + τ * a.length := by
  obtain ⟨hal, -, -, -, -⟩ := T.toTower.root_facts h3 ha
  have hτ : 1 ≤ τ := by
    by_contra hτ
    obtain ⟨A₁', D₁, D₃, tri, -, -⟩ := T.ih12 i hi W₁ [] hW₁c List.nil_prefix
    apply (hS D₁ [] D₃ tri).1 a ha
    rw [show τ = 0 by omega]
    exact ⟨[], D₁, by simp⟩
  have hτa2 : 1 * a.length ≤ τ * a.length := Nat.mul_le_mul_right _ hτ
  have hK2 : 2 * τ ≤ K := by
    by_contra hc
    have h4 : (K + 1) * a.length ≤ (2 * τ) * a.length := Nat.mul_le_mul_right _ (by omega)
    have e4 : (K + 1) * a.length = K * a.length + a.length := by ring
    have e5 : (2 * τ) * a.length = 2 * (τ * a.length) := by ring
    omega
  have hMK : K + τ ≤ M := by
    by_contra hc
    have h4 : (M + 1) * a.length ≤ (K + τ) * a.length := Nat.mul_le_mul_right _ (by omega)
    have e4 : (M + 1) * a.length = M * a.length + a.length := by ring
    have e5 : (K + τ) * a.length = K * a.length + τ * a.length := by ring
    omega
  obtain ⟨K₁, rfl⟩ : ∃ K₁, K = K₁ + τ := ⟨K - τ, by omega⟩
  obtain ⟨M₁, rfl⟩ : ∃ M₁, M = M₁ + τ := ⟨M - τ, by omega⟩
  have eK : (K₁ + τ) * a.length = K₁ * a.length + τ * a.length := by ring
  have eM : (M₁ + τ) * a.length = M₁ * a.length + τ * a.length := by ring
  obtain ⟨X, -, hl⟩ := T.cor37_left hi h3 hS ha
  have hz1 : T.can i (L ++ a₂ ++ (List.replicate (M₁ + τ) a).flatten) =
      L ++ a₂ ++ (List.replicate M₁ a).flatten ++ X := by
    have h := hl (L ++ a₂) W₁ (M₁ + τ) (by omega) hW₁ hW₁c
    rw [show M₁ + τ - τ = M₁ by omega] at h
    exact h
  have hz2' : T.can i (FreeGroup.invRev R ++ a₃ ++ (List.replicate (K₁ + τ) a).flatten) =
      FreeGroup.invRev R ++ a₃ ++ (List.replicate K₁ a).flatten ++ X := by
    have h := hl (FreeGroup.invRev R ++ a₃) _ (K₁ + τ) (by omega)
      ⟨Z, by simp only [List.append_assoc]⟩ hW₂
    rw [show K₁ + τ - τ = K₁ by omega] at h
    exact h
  have hsuf : a₃ ++ (List.replicate K₁ a).flatten <:+ a₂ ++ (List.replicate M₁ a).flatten := by
    have s1 : a₂ ++ (List.replicate M₁ a).flatten <:+ (List.replicate (1 + M₁) a).flatten := by
      obtain ⟨t, ht⟩ := ha₂
      refine ⟨t, ?_⟩
      rw [flatten_replicate_add, ← ht]
      simp
    have s2 : a₃ ++ (List.replicate K₁ a).flatten <:+ (List.replicate (1 + M₁) a).flatten := by
      have s3 : a₃ ++ (List.replicate K₁ a).flatten <:+ (List.replicate (1 + K₁) a).flatten := by
        obtain ⟨t, ht⟩ := ha₃
        refine ⟨t, ?_⟩
        rw [flatten_replicate_add, ← ht]
        simp
      exact s3.trans (pow_suffix_le (by omega))
    refine List.suffix_of_suffix_length_le s2 s1 ?_
    simp only [List.length_append, length_flatten_replicate]
    omega
  obtain ⟨P0, hP0⟩ := hsuf
  have hP0len : P0.length + a₃.length + K₁ * a.length = a₂.length + M₁ * a.length := by
    have := congrArg List.length hP0
    simp only [List.length_append, length_flatten_replicate] at this
    omega
  have hP0fr : FracPower a P0 := by
    refine ⟨1 + M₁, ?_⟩
    have s1 : a₂ ++ (List.replicate M₁ a).flatten <:+ (List.replicate (1 + M₁) a).flatten := by
      obtain ⟨t, ht⟩ := ha₂
      refine ⟨t, ?_⟩
      rw [flatten_replicate_add, ← ht]
      simp
    exact (List.prefix_append P0 _).isInfix.trans ((by rw [hP0]; exact s1.isInfix))
  have hZ1 : (L ++ P0) ++ (a₃ ++ (List.replicate K₁ a).flatten ++ X) ∈ T.Can i := by
    have h := T.toTower.can_mem i hi (L ++ a₂ ++ (List.replicate (M₁ + τ) a).flatten)
    rw [hz1, List.append_assoc L a₂, ← hP0] at h
    simp only [List.append_assoc] at h ⊢
    exact h
  have hinvW : FreeGroup.invRev (a₃ ++ (List.replicate K₁ a).flatten ++ X) ++ R =
      FreeGroup.invRev (T.can i (FreeGroup.invRev R ++ a₃ ++
        (List.replicate (K₁ + τ) a).flatten)) := by
    rw [hz2']
    simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc]
  have hZ2 : FreeGroup.invRev (a₃ ++ (List.replicate K₁ a).flatten ++ X) ++ R ∈ T.Can i := by
    rw [hinvW, ← T.ih7 i hi]
    exact T.toTower.can_mem i hi _
  have hbd : ∀ (c : Fin m × Bool) (P₀ Q₀ : Wd m), L ++ P0 = P₀ ++ [c] →
      R = FreeGroup.invRev [c] ++ Q₀ → False := by
    intro c P₀ Q₀ hP hR
    have hP0ne : P0 ≠ [] := by
      intro e
      rw [e] at hP0len
      simp only [List.length_nil, Nat.zero_add] at hP0len
      omega
    obtain ⟨P1, c', hP1⟩ : ∃ P1 c', P0 = P1 ++ [c'] := by
      rcases List.eq_nil_or_concat P0 with h | ⟨P1, c', h⟩
      · exact absurd h hP0ne
      · exact ⟨P1, c', by rw [h, List.concat_eq_append]⟩
    have hcc : c' = c := by
      rw [hP1, ← List.append_assoc] at hP
      have h4 := (List.append_inj' hP rfl).2
      simpa using h4
    have hRinv : FreeGroup.invRev R = FreeGroup.invRev Q₀ ++ [c] := by
      rw [hR, FreeGroup.invRev_append, FreeGroup.invRev_invRev]
    have hfr : (T.toTower.ctx (i + 1)).IsFrac ([c] ++ (a₃ ++ (List.replicate (K₁ + τ) a).flatten) ++ []) := by
      refine ⟨a, ha, 1 + M₁ + τ, ?_⟩
      have s1 : a₂ ++ (List.replicate M₁ a).flatten <:+ (List.replicate (1 + M₁) a).flatten := by
        obtain ⟨t, ht⟩ := ha₂
        refine ⟨t, ?_⟩
        rw [flatten_replicate_add, ← ht]
        simp
      obtain ⟨t, ht⟩ := s1
      refine ⟨t ++ P1, [], ?_⟩
      rw [flatten_replicate_add (1 + M₁) τ, ← ht, ← hP0, hP1, ← hcc, flatten_replicate_add K₁ τ]
      simp only [List.append_assoc, List.append_nil]
    have h5 := (hmax.2 [c] [] (FreeGroup.invRev Q₀) Z hRinv (by simp) hfr).1
    exact List.cons_ne_nil _ _ h5
  obtain ⟨A', D₁, D₂, D₃, B', tri, hPA, hRD, hcan⟩ := T.toTower.ih10_step hi hZ1 hZ2 hbd
  have hD₁suf : D₁ <:+ L ++ P0 := by
    rw [hPA]
    exact List.suffix_append _ _
  have hD₁ : D₁.length < P0.length := by
    by_contra hc
    have hs : P0 <:+ D₁ := List.suffix_of_suffix_length_le (List.suffix_append L P0) hD₁suf
      (by omega)
    have h4 := Tower.Free.short T.toTower h3 (hS _ _ _ tri).1 ha hP0fr hs.isInfix
    omega
  have hD₁P : D₁ <:+ P0 := List.suffix_of_suffix_length_le hD₁suf (List.suffix_append L P0) hD₁.le
  obtain ⟨w₀, hw₀⟩ := hD₁P
  have hD₁short : D₁.length < τ * a.length :=
    Tower.Free.short T.toTower h3 (hS _ _ _ tri).1 ha
      (S44.frac_infix hP0fr ⟨w₀, [], by rw [List.append_nil, hw₀]⟩) (List.infix_refl _)
  have hA' : A' = L ++ w₀ := by
    rw [← hw₀, ← List.append_assoc] at hPA
    exact (List.append_cancel_right hPA).symm
  refine ⟨P0, A', D₁, D₂, D₃, B', w₀, tri, ?_, hPA.symm, hRD, ?_, hA', ⟨D₁, hw₀⟩, ?_⟩
  · rw [flatten_replicate_add, flatten_replicate_add, ← List.append_assoc a₂, ← hP0]
    simp only [List.append_assoc]
  · rw [← hcan]
    apply (T.toTower.cls_eq_iff hi).mp
    have c1 : T.toTower.cls i ((L ++ P0) ++ (a₃ ++ (List.replicate K₁ a).flatten ++ X)) =
        T.toTower.cls i (L ++ a₂ ++ (List.replicate (M₁ + τ) a).flatten) := by
      rw [← T.toTower.cls_can hi (L ++ a₂ ++ (List.replicate (M₁ + τ) a).flatten), hz1,
        List.append_assoc L a₂, ← hP0]
      simp only [List.append_assoc]
    have c2 : T.toTower.cls i (FreeGroup.invRev (a₃ ++ (List.replicate K₁ a).flatten ++ X) ++ R) =
        (T.toTower.cls i (FreeGroup.invRev R ++ a₃ ++
          (List.replicate (K₁ + τ) a).flatten))⁻¹ := by
      rw [hinvW, T.toTower.cls_invRev, T.toTower.cls_can hi]
    rw [T.toTower.cls_append i (L ++ P0 ++ _) _, c1, c2]
    simp only [T.toTower.cls_append, T.toTower.cls_invRev]
    group
  · have := congrArg List.length hw₀
    rw [List.length_append] at this
    omega

theorem h425 (T : TowerFull m n τ δ R) (r : ℕ) {S : ℕ} (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r)
    (hS : T.toTower.SideFree (r - 1)) :
    ∀ a ∈ (T.toTower.ctxS r S).Root, ∀ L u R v, L ++ u ++ R ∈ (T.toTower.ctxS r S).Can →
      (T.toTower.ctxS r S).MaxOcc L u R → (T.toTower.ctxS r S).IsCompl a u v →
      (T.toTower.ctxS r S).τ * a.length ≤ u.length →
      u.length + 2 * ((T.toTower.ctxS r S).τ * a.length) ≤ (T.toTower.ctxS r S).n * a.length →
      ∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
        (T.toTower.ctxS r S).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := rk_mono (by omega) hR
  have hS : T.toTower.SideFree i := hS
  intro a ha L u R v hA hmax hv h1 h2
  obtain ⟨w, hw, hvw⟩ := hv
  have hvw' : v = FreeGroup.invRev w := hvw.trans (TowerGlue.winv_linv w)
  have hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u) := by
    intro L₀ c hL hf
    have h3 := (hmax.2 [c] [] L₀ R hL (by simp) ⟨a, ha, by simpa using hf⟩).1
    exact List.cons_ne_nil _ _ h3
  have hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]) := by
    intro R₀ c hR hf
    have h3 := (hmax.2 [] [c] L R₀ (by simp) hR ⟨a, ha, by simpa using hf⟩).2
    exact List.cons_ne_nil _ _ h3
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', e1, e2, e3, e4, e5, t1, t2⟩ :=
    T.lemma_4_25_tw hi h3 hS ha hA hmL hmR hw h1 h2
  refine ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ⟨e1, e2, ?_, ?_, e5, t1, t2⟩⟩
  · rw [hvw']
    exact e3
  · rw [hvw']
    exact e4

theorem h435l (T : TowerFull m n τ δ R) (r : ℕ) {S : ℕ} (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r)
    (hS : T.toTower.SideFree (r - 1)) :
    ∀ a ∈ (T.toTower.ctxS r S).Root, ∀ L u R v, L ++ u ++ R ∈ (T.toTower.ctxS r S).Can →
      (T.toTower.ctxS r S).MaxOcc L u R → (T.toTower.ctxS r S).IsCompl a u v →
      (T.toTower.ctxS r S).τ * a.length ≤ u.length → u.length < (T.toTower.ctxS r S).n * a.length →
      ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
        (T.toTower.ctxS r S).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
      ∀ x N, x <:+ L' ++ D₃ →
        x <:+ (List.replicate N (winv (T.toTower.ctxS r S).inv a)).flatten ++ D₂ →
        x.length ≤ max D₂.length D₃.length := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := rk_mono (by omega) hR
  have hS : T.toTower.SideFree i := hS
  intro a ha L u R v hA _ hv h1 _ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' T2 x N hx1 hx2
  obtain ⟨w, hw, -⟩ := hv
  have hinv : winv (T.toTower.ctxS (i + 1) S).inv a = FreeGroup.invRev a := TowerGlue.winv_linv a
  rw [hinv] at hx2
  exact T.lemma_4_35_left_tw hi h3 hS ha hA hw h1 T2.hL T2.triD hx1 hx2

theorem h435r (T : TowerFull m n τ δ R) (r : ℕ) {S : ℕ} (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r)
    (hS : T.toTower.SideFree (r - 1)) :
    ∀ a ∈ (T.toTower.ctxS r S).Root, ∀ L u R v, L ++ u ++ R ∈ (T.toTower.ctxS r S).Can →
      (T.toTower.ctxS r S).MaxOcc L u R → (T.toTower.ctxS r S).IsCompl a u v →
      (T.toTower.ctxS r S).τ * a.length ≤ u.length → u.length < (T.toTower.ctxS r S).n * a.length →
      ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
        (T.toTower.ctxS r S).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
      ∀ y N, y <+: E₃ ++ R' →
        y <+: E₁ ++ winv (T.toTower.ctxS r S).inv u ++
          (List.replicate N (winv (T.toTower.ctxS r S).inv a)).flatten →
        y.length ≤ max E₁.length E₃.length := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := rk_mono (by omega) hR
  have hS : T.toTower.SideFree i := hS
  intro a ha L u R v hA _ hv h1 _ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' T2 y N hy1 hy2
  obtain ⟨w, hw, -⟩ := hv
  have hinv : winv (T.toTower.ctxS (i + 1) S).inv a = FreeGroup.invRev a := TowerGlue.winv_linv a
  have hinvu : winv (T.toTower.ctxS (i + 1) S).inv u = FreeGroup.invRev u := TowerGlue.winv_linv u
  rw [hinv, hinvu] at hy2
  exact T.lemma_4_35_right_tw hi h3 hS ha hA hw h1 T2.hR T2.triE hy1 hy2

theorem h11ctx (T : TowerFull m n τ δ R) (r : ℕ) {S : ℕ} (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) :
    ∀ a ∈ (T.toTower.ctxS r S).Root, ∀ L₁ R₁ L₂ R₂ N, (T.toTower.ctxS r S).τ ≤ N →
      L₁ ++ (List.replicate (T.toTower.ctxS r S).τ a).flatten ++ R₁ ∈ (T.toTower.ctxS r S).Can →
      L₂ ++ (List.replicate (T.toTower.ctxS r S).τ a).flatten ++ R₂ ∈ (T.toTower.ctxS r S).Can →
      L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ (T.toTower.ctxS r S).Can := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := rk_mono (by omega) hR
  intro a ha L₁ R₁ L₂ R₂ N hN h₁ h₂
  obtain ⟨-, -, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  exact T.ih11 i hi a L₁ R₁ L₂ R₂ hpr hcr hrel h₁ h₂ N hN

theorem ctx_axioms_of_h46 (T : TowerFull m n τ δ R) (r : ℕ) (S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hSτ : S ≤ τ) (h3 : T.toTower.IH3At r)
    (h46 : ∀ x ∈ (T.toTower.ctxS r S).Root, ∀ y ∈ (T.toTower.ctxS r S).Root,
      ¬ ((List.replicate (T.toTower.ctxS r S).τ x).flatten <:+: y))
    (hside : ∀ D, (T.toTower.ctxS r S).Side D → ∀ a ∈ (T.toTower.ctxS r S).Root,
      ¬ ((List.replicate (T.toTower.ctxS r S).S a).flatten <:+: D)) :
    (T.toTower.ctxS r S).Axioms := by
  have hS : T.toTower.SideFree (r - 1) := by
    obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
    exact T.toTower.sideFree_of_hside i hSτ hside
  exact T.toTower.ctx_axioms r S hr hR hn h3 h46 hside (T.h425 r hr hR h3 hS)
    (T.h435l r hr hR h3 hS) (T.h435r r hr hR h3 hS) (T.h11ctx r hr hR h3)

theorem ctx_axioms (T : TowerFull m n τ δ R) (r : ℕ) (S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) (hspec : T.toTower.RelSpecAt r)
    (hSτ : S ≤ τ)
    (hside : ∀ D, (T.toTower.ctxS r S).Side D → ∀ a ∈ (T.toTower.ctxS r S).Root,
      ¬ ((List.replicate (T.toTower.ctxS r S).S a).flatten <:+: D)) :
    (T.toTower.ctxS r S).Axioms :=
  T.ctx_axioms_of_h46 r S hr hR hn hSτ (T.ih3At_of_relSpec hspec hR hn hr)
    (T.toTower.ctx_h46 hspec hR hn hτ hr) hside

theorem ctx_axioms_zero (T : TowerFull m n τ 0 R) (r : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ)
    (hspec : T.toTower.RelSpecAt r) :
    (T.toTower.ctxS r τ).Axioms :=
  T.ctx_axioms r τ hr hR hn hτ hspec le_rfl
    (T.toTower.side_free_tau_zero hn r hr (T.ih3At_of_relSpec hspec hR hn hr))

end TowerFull

end BurnsideOdd
end

-- BurnsideOdd/Section44b
section
-- Modified for the 253 project, Dec 2026. See CHANGES.md. GPL-3.0-only.


namespace BurnsideOdd

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace S44b

variable {α : Type*}

theorem infix_append_split {x P M : List α} (h : x <:+: P ++ M) :
    ∃ x₁ x₂, x = x₁ ++ x₂ ∧ x₁ <:+: P ∧ x₂ <:+: M := by
  obtain ⟨s, t, hst⟩ := h
  have e : s ++ (x ++ t) = P ++ M := by rw [← List.append_assoc]; exact hst
  rcases List.append_eq_append_iff.mp e with ⟨a', hP, hxt⟩ | ⟨c', hs, hM⟩
  · rcases List.append_eq_append_iff.mp hxt with ⟨a'', ha', ht⟩ | ⟨c'', hx, hM⟩
    · exact ⟨x, [], by simp, ⟨s, a'', by simp only [hP, ha', List.append_assoc]⟩,
        List.nil_infix⟩
    · exact ⟨a', c'', hx, ⟨s, [], by simp only [hP, List.append_nil]⟩,
        ⟨[], t, by simp only [hM, List.nil_append]⟩⟩
  · exact ⟨[], x, by simp, List.nil_infix, ⟨c', t, by simp only [hM, List.append_assoc]⟩⟩

theorem frac_prefix_rot {c x : List α} (hc : 0 < c.length) (h : FracPower c x) :
    ∃ j N, x <+: (List.replicate N (c.rotate j)).flatten := by
  obtain ⟨r, hr⟩ := h.letters
  refine ⟨r, x.length, prefix_pow_of_letters (by rw [List.length_rotate]; exact hc)
    (fun k hk => ?_)⟩
  rw [hr k hk, pw_rotate hc]

theorem prefix_pow_comparable {a x y : List α} {N M : ℕ}
    (hx : x <+: (List.replicate N a).flatten) (hy : y <+: (List.replicate M a).flatten)
    (hl : x.length ≤ y.length) : x <+: y := by
  have p1 : x <+: (List.replicate (N + M) a).flatten :=
    hx.trans (TowerFull.pow_prefix_le (Nat.le_add_right N M))
  have p2 : y <+: (List.replicate (N + M) a).flatten :=
    hy.trans (TowerFull.pow_prefix_le (Nat.le_add_left M N))
  exact List.prefix_of_prefix_length_le p1 p2 hl

end S44b

namespace Tower

theorem ih10_ge (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {P W Q : Wd m}
    (h1 : P ++ W ∈ T.Can i) (h2 : FreeGroup.invRev W ++ Q ∈ T.Can i) :
    ∃ x A' D₁ D₂ D₃ B' : Wd m, T.Tri i D₁ D₂ D₃ ∧ P = A' ++ D₁ ++ x ∧
      Q = FreeGroup.invRev x ++ D₂ ++ B' ∧
      T.can i ((P ++ W) ++ (FreeGroup.invRev W ++ Q)) = A' ++ D₃ ++ B' := by
  obtain ⟨A', D₁, D₂, D₃, B', X, tri, eA, eB, ered, ecan⟩ := T.ih10_exists hi h1 h2
  have hred : FreeGroup.reduce ((P ++ W) ++ (FreeGroup.invRev W ++ Q)) =
      FreeGroup.reduce (P ++ Q) := by
    apply FreeGroup.reduce.sound
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have hle : (FreeGroup.reduce (P ++ Q)).length ≤ (P ++ Q).length :=
    FreeGroup.reduce.red.length_le
  rw [← hred, ered] at hle
  have l1 := congrArg List.length eA
  have l2 := congrArg List.length eB
  simp only [List.length_append, FreeGroup.invRev_length] at hle l1 l2
  have hWX : W <:+ X :=
    List.suffix_of_suffix_length_le (List.suffix_append P W) (by rw [eA]; exact List.suffix_append _ _)
      (by omega)
  obtain ⟨x, hx⟩ := hWX
  refine ⟨x, A', D₁, D₂, D₃, B', tri, ?_, ?_, ecan⟩
  · rw [← hx, ← List.append_assoc] at eA
    exact List.append_cancel_right eA
  · rw [← hx, FreeGroup.invRev_append] at eB
    simp only [List.append_assoc] at eB
    have e2 := List.append_cancel_left eB
    simpa only [List.append_assoc] using e2

end Tower

namespace TowerFull

structure TurnP1 (T : TowerFull m n τ δ R) (i : ℕ) (a L A₁ D₁ D₂ D₃ v₀ Y : Wd m) : Prop where
  tri : T.toTower.Tri i D₁ D₂ D₃
  hL : L = A₁ ++ D₁
  hv₀ : D₂ ++ v₀ = (List.replicate n (FreeGroup.invRev a)).flatten
  hD₂ : D₂.length < τ * a.length
  hZ : A₁ ++ D₃ ++ v₀ ++ FreeGroup.invRev Y ∈ T.Can i
  hZ3 : ∀ u Rr : Wd m, (List.replicate τ a).flatten <+: u → L ++ u ++ Rr ∈ T.Can i →
    Y ++ u ++ Rr ∈ T.Can i ∧
    T.can i (L ++ (List.replicate n (FreeGroup.invRev a)).flatten ++ u ++ Rr) =
      T.can i ((A₁ ++ D₃ ++ v₀ ++ FreeGroup.invRev Y) ++ (Y ++ u ++ Rr))

theorem turnP1_exists (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) (hτn : τ ≤ n)
    {a L Rw : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1))
    (hL : L ++ (List.replicate τ a).flatten ++ Rw ∈ T.Can i)
    (hmL : ∀ (L₀ a₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → a ≠ a₀ ++ [c]) :
    ∃ A₁ D₁ D₂ D₃ v₀ Y : Wd m, T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y := by
  obtain ⟨hal, hn, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  obtain ⟨b, hb⟩ : ∃ b, FreeGroup.invRev a = b := ⟨_, rfl⟩
  have hinvpow : ∀ k, FreeGroup.invRev (List.replicate k a).flatten =
      (List.replicate k b).flatten := by
    intro k
    rw [invRev_flatten_replicate, hb]
  have hbroot : (List.replicate n b).flatten ∈ T.Rel (i + 1) := by
    rw [← hb]
    exact T.toTower.root_invRev h3 ha
  have hbl : b.length = a.length := by
    rw [← hb]
    exact FreeGroup.invRev_length
  have hcb : T.toTower.cls i b = (T.toTower.cls i a)⁻¹ := by
    rw [← hb, T.toTower.cls_invRev]
  have hK : ∀ K, τ ≤ K → L ++ (List.replicate K a).flatten ++ Rw ∈ T.Can i :=
    fun K hK => T.ih11 i hi a L _ L _ hpr hcr hrel hL hL K hK
  obtain ⟨X, Y, -, -, hl, hr, hmid⟩ := T.cor37 hi h3 hS ha
  have hz1 : T.can i (L ++ (List.replicate (2 * τ) a).flatten) =
      L ++ (List.replicate τ a).flatten ++ X := by
    have h := hl L _ (2 * τ) le_rfl ⟨Rw, rfl⟩ (hK (2 * τ) (by omega))
    rw [show 2 * τ - τ = τ by omega] at h
    exact h
  have hzm : T.can i ((List.replicate (τ + n) a).flatten ++ (List.replicate (2 * τ) a).flatten) =
      Y ++ (List.replicate n a).flatten ++ (List.replicate τ a).flatten ++ X := by
    have hmem : L ++ (List.replicate (τ + n) a).flatten ++ [] ++
        (List.replicate (2 * τ) a).flatten ++ Rw ∈ T.Can i := by
      have e : L ++ (List.replicate (τ + n) a).flatten ++ [] ++
          (List.replicate (2 * τ) a).flatten ++ Rw =
          L ++ (List.replicate (τ + n + 2 * τ) a).flatten ++ Rw := by
        rw [flatten_replicate_add (τ + n) (2 * τ)]
        simp only [List.append_assoc, List.nil_append]
      rw [e]
      exact hK _ (by omega)
    have h := hmid L [] Rw (τ + n) (2 * τ) (by omega) le_rfl hmem
    rw [show τ + n - τ = n by omega, show 2 * τ - τ = τ by omega] at h
    simp only [List.append_nil] at h
    exact h
  have hz2 : T.can i (FreeGroup.invRev ((List.replicate (τ + n) a).flatten ++
      (List.replicate (2 * τ) a).flatten)) =
      FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
        ((List.replicate n b).flatten ++ FreeGroup.invRev Y) := by
    rw [T.ih7 i hi, hzm]
    simp only [FreeGroup.invRev_append, hinvpow, List.append_assoc]
  have hZ1 : L ++ ((List.replicate τ a).flatten ++ X) ∈ T.Can i := by
    have h := T.toTower.can_mem i hi (L ++ (List.replicate (2 * τ) a).flatten)
    rw [hz1, List.append_assoc] at h
    exact h
  have hZ2 : FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
      ((List.replicate n b).flatten ++ FreeGroup.invRev Y) ∈ T.Can i := by
    rw [← hz2]
    exact T.toTower.can_mem i hi _
  have hbd1 : ∀ (c : Fin m × Bool) (P₀ Q₀ : Wd m), L = P₀ ++ [c] →
      (List.replicate n b).flatten ++ FreeGroup.invRev Y = FreeGroup.invRev [c] ++ Q₀ →
      False := by
    intro c P₀ Q₀ hL' hQ
    obtain ⟨a₀, ℓ, haℓ⟩ : ∃ a₀ ℓ, a = a₀ ++ [ℓ] := by
      rcases List.eq_nil_or_concat a with h | ⟨a₀, ℓ, h⟩
      · rw [h] at hal
        simp at hal
      · exact ⟨a₀, ℓ, by rw [h, List.concat_eq_append]⟩
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hbe : (List.replicate n b).flatten =
        FreeGroup.invRev [ℓ] ++ (FreeGroup.invRev a₀ ++ (List.replicate n' b).flatten) := by
      rw [hn', List.replicate_succ, List.flatten_cons, ← hb, haℓ, FreeGroup.invRev_append,
        List.append_assoc]
    rw [hbe] at hQ
    simp only [List.append_assoc] at hQ
    have hl1 : (FreeGroup.invRev [ℓ]).length = (FreeGroup.invRev [c]).length := by
      rw [FreeGroup.invRev_length, FreeGroup.invRev_length]
      rfl
    have hc := (List.append_inj hQ hl1).1
    have hcℓ : c = ℓ := by
      have h4 := congrArg FreeGroup.invRev hc
      rw [FreeGroup.invRev_invRev, FreeGroup.invRev_invRev] at h4
      simpa using h4.symm
    subst hcℓ
    exact hmL P₀ a₀ c hL' haℓ
  obtain ⟨A1, D₁, D₂, D₃, B1, tri1, hLA, hQ, hcan1⟩ := T.toTower.ih10_step hi hZ1 hZ2 hbd1
  have hD₂short : D₂.length < τ * a.length := by
    by_contra hc
    have hp1 : (List.replicate τ b).flatten <+: D₂ ++ B1 := by
      rw [← hQ]
      exact (TowerFull.pow_prefix_le hτn).trans (List.prefix_append _ _)
    have hp2 : (List.replicate τ b).flatten <+: D₂ :=
      List.prefix_of_prefix_length_le hp1 (List.prefix_append _ _)
        (by rw [length_flatten_replicate, hbl]; omega)
    exact (hS _ _ _ tri1).2.1 b hbroot hp2.isInfix
  have hD₂pre : D₂ <+: (List.replicate n b).flatten := by
    have hp1 : (List.replicate n b).flatten <+: D₂ ++ B1 := by
      rw [← hQ]
      exact List.prefix_append _ _
    have hτn' : τ * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hτn
    exact List.prefix_of_prefix_length_le (List.prefix_append _ _) hp1
      (by rw [length_flatten_replicate, hbl]; omega)
  obtain ⟨v₀, hv₀⟩ := hD₂pre
  have hB1 : B1 = v₀ ++ FreeGroup.invRev Y := by
    rw [← hv₀] at hQ
    simp only [List.append_assoc] at hQ
    exact (List.append_cancel_left hQ).symm
  have hZ : A1 ++ D₃ ++ v₀ ++ FreeGroup.invRev Y ∈ T.Can i := by
    have h := T.toTower.can_mem i hi ((L ++ ((List.replicate τ a).flatten ++ X)) ++
      (FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
        ((List.replicate n b).flatten ++ FreeGroup.invRev Y)))
    rw [hcan1, hB1] at h
    simpa only [List.append_assoc] using h
  have hZ3 : ∀ u Rr : Wd m, (List.replicate τ a).flatten <+: u → L ++ u ++ Rr ∈ T.Can i →
      Y ++ u ++ Rr ∈ T.Can i ∧
      T.can i (L ++ (List.replicate n b).flatten ++ u ++ Rr) =
        T.can i ((A1 ++ D₃ ++ v₀ ++ FreeGroup.invRev Y) ++ (Y ++ u ++ Rr)) := by
    intro u Rr hpre hA
    obtain ⟨u₁, rfl⟩ := hpre
    have hA' : L ++ (List.replicate τ a).flatten ++ (u₁ ++ Rr) ∈ T.Can i := by
      simpa only [List.append_assoc] using hA
    have hK' : ∀ K, τ ≤ K → L ++ (List.replicate K a).flatten ++ (u₁ ++ Rr) ∈ T.Can i :=
      fun K hK => T.ih11 i hi a L _ L _ hpr hcr hrel hA' hA' K hK
    have hz3 : T.can i ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ Rr)) =
        Y ++ (List.replicate τ a).flatten ++ (u₁ ++ Rr) := by
      have h := hr (u₁ ++ Rr) _ (2 * τ) le_rfl ⟨L, by simp only [List.append_assoc]⟩
        (hK' (2 * τ) (by omega))
      rw [show 2 * τ - τ = τ by omega] at h
      exact h
    have hZ3 : Y ++ ((List.replicate τ a).flatten ++ u₁) ++ Rr ∈ T.Can i := by
      have h := T.toTower.can_mem i hi ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ Rr))
      rw [hz3] at h
      simpa only [List.append_assoc] using h
    refine ⟨hZ3, ?_⟩
    apply (T.toTower.cls_eq_iff hi).mp
    have e1 : A1 ++ D₃ ++ v₀ ++ FreeGroup.invRev Y =
        T.can i ((L ++ ((List.replicate τ a).flatten ++ X)) ++
          (FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
            ((List.replicate n b).flatten ++ FreeGroup.invRev Y))) := by
      rw [hcan1, hB1]
      simp only [List.append_assoc]
    have e2 : Y ++ ((List.replicate τ a).flatten ++ u₁) ++ Rr =
        T.can i ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ Rr)) := by
      rw [hz3]
      simp only [List.append_assoc]
    have c1 : T.toTower.cls i (A1 ++ D₃ ++ v₀ ++ FreeGroup.invRev Y) =
        T.toTower.cls i (L ++ (List.replicate (2 * τ) a).flatten) *
          T.toTower.cls i (FreeGroup.invRev ((List.replicate (τ + n) a).flatten ++
            (List.replicate (2 * τ) a).flatten)) := by
      rw [e1, T.toTower.cls_can hi,
        T.toTower.cls_append i (L ++ ((List.replicate τ a).flatten ++ X)) _,
        ← T.toTower.cls_can hi (L ++ (List.replicate (2 * τ) a).flatten), hz1, List.append_assoc,
        ← T.toTower.cls_can hi (FreeGroup.invRev ((List.replicate (τ + n) a).flatten ++
            (List.replicate (2 * τ) a).flatten)), hz2]
    have c2 : T.toTower.cls i (Y ++ ((List.replicate τ a).flatten ++ u₁) ++ Rr) =
        T.toTower.cls i ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ Rr)) := by
      rw [e2, T.toTower.cls_can hi]
    rw [T.toTower.cls_append i (A1 ++ D₃ ++ v₀ ++ FreeGroup.invRev Y) _, c1, c2]
    simp only [T.toTower.cls_append, T.toTower.cls_invRev, T.toTower.cls_pow, hcb]
    group
  subst hb
  exact ⟨A1, D₁, D₂, D₃, v₀, Y, ⟨tri1, hLA, hv₀, hD₂short, hZ, hZ3⟩⟩

end TowerFull

namespace TowerFull

variable {T : TowerFull m n τ δ R} {i : ℕ} {a L A₁ D₁ D₂ D₃ v₀ Y : Wd m}

theorem TurnP1.inv_v₀ (P : T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y) :
    FreeGroup.invRev v₀ <+: (List.replicate n a).flatten := by
  have h := congrArg FreeGroup.invRev P.hv₀
  rw [FreeGroup.invRev_append, invRev_flatten_replicate, FreeGroup.invRev_invRev] at h
  exact ⟨_, h⟩

theorem TurnP1.len (P : T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y) :
    D₂.length + v₀.length = n * a.length := by
  have h := congrArg List.length P.hv₀
  rw [List.length_append, length_flatten_replicate, FreeGroup.invRev_length] at h
  exact h

theorem TurnP1.caseA (hi : (i : ℕ∞) ≤ R) (P : T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y) {u Rr t : Wd m}
    (hpre : (List.replicate τ a).flatten <+: u) (hA : L ++ u ++ Rr ∈ T.Can i)
    (hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), Rr = [c] ++ R₀ → ¬ FracPower a (u ++ [c]))
    (ht : u ++ t = FreeGroup.invRev v₀) (htne : t ≠ []) :
    ∃ A' E₁ E₂ E₃ B' : Wd m, T.toTower.Tri i E₁ E₂ E₃ ∧ Rr = E₂ ++ B' ∧
      A₁ ++ D₃ ++ FreeGroup.invRev t = A' ++ E₁ ∧
      T.can i (L ++ (List.replicate n (FreeGroup.invRev a)).flatten ++ u ++ Rr) =
        A' ++ E₃ ++ B' := by
  obtain ⟨hZ3, hcan⟩ := P.hZ3 u Rr hpre hA
  have hv₀ : v₀ = FreeGroup.invRev t ++ FreeGroup.invRev u := by
    have h := congrArg FreeGroup.invRev ht
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
    exact h.symm
  have e1 : A₁ ++ D₃ ++ v₀ ++ FreeGroup.invRev Y =
      (A₁ ++ D₃ ++ FreeGroup.invRev t) ++ FreeGroup.invRev (Y ++ u) := by
    rw [hv₀, FreeGroup.invRev_append]
    simp only [List.append_assoc]
  have h1 : (A₁ ++ D₃ ++ FreeGroup.invRev t) ++ FreeGroup.invRev (Y ++ u) ∈ T.Can i := by
    rw [← e1]
    exact P.hZ
  have h2 : FreeGroup.invRev (FreeGroup.invRev (Y ++ u)) ++ Rr ∈ T.Can i := by
    rw [FreeGroup.invRev_invRev]
    exact hZ3
  obtain ⟨x, A', E₁, E₂, E₃, B', tri, hP, hQ, hc⟩ := T.toTower.ih10_ge hi h1 h2
  rw [FreeGroup.invRev_invRev] at hc
  have hx : x = [] := by
    by_contra hxne
    obtain ⟨x₀, c, hxc⟩ : ∃ x₀ c, x = x₀ ++ [c] := by
      rcases List.eq_nil_or_concat x with h | ⟨x₀, c, h⟩
      · exact absurd h hxne
      · exact ⟨x₀, c, by rw [h, List.concat_eq_append]⟩
    have htne' : FreeGroup.invRev t ≠ [] := by
      intro e
      apply htne
      have := congrArg List.length e
      rw [FreeGroup.invRev_length] at this
      exact List.eq_nil_of_length_eq_zero this
    obtain ⟨t₀, c', ht₀⟩ : ∃ t₀ c', FreeGroup.invRev t = t₀ ++ [c'] := by
      rcases List.eq_nil_or_concat (FreeGroup.invRev t) with h | ⟨t₀, c', h⟩
      · exact absurd h htne'
      · exact ⟨t₀, c', by rw [h, List.concat_eq_append]⟩
    rw [ht₀, hxc] at hP
    simp only [← List.append_assoc] at hP
    have hcc : c' = c := by
      have h4 := (List.append_inj' hP rfl).2
      simpa using h4
    rw [hcc] at ht₀
    obtain ⟨d, hd⟩ : ∃ d, FreeGroup.invRev [c] = [d] := ⟨(c.1, !c.2), by simp [FreeGroup.invRev]⟩
    have htd : t = [d] ++ FreeGroup.invRev t₀ := by
      have h := congrArg FreeGroup.invRev ht₀
      rw [FreeGroup.invRev_invRev, FreeGroup.invRev_append, hd] at h
      exact h
    have hp : u ++ t <+: (List.replicate n a).flatten := by
      rw [ht]
      exact P.inv_v₀
    have hp1 : u ++ [d] <+: u ++ t := ⟨FreeGroup.invRev t₀, by rw [htd, List.append_assoc]⟩
    have hfr : FracPower a (u ++ [d]) := ⟨n, (hp1.trans hp).isInfix⟩
    apply hmR (FreeGroup.invRev x₀ ++ E₂ ++ B') d _ hfr
    rw [hQ, hxc, FreeGroup.invRev_append, hd]
    simp only [List.append_assoc]
  subst hx
  refine ⟨A', E₁, E₂, E₃, B', tri, ?_, ?_, ?_⟩
  · rw [hQ]
    simp [FreeGroup.invRev]
  · rw [hP, List.append_nil]
  · rw [hcan, e1]
    exact hc

theorem TurnP1.caseB (hi : (i : ℕ∞) ≤ R) (P : T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y) {u Rr s : Wd m}
    (hpre : (List.replicate τ a).flatten <+: u) (hA : L ++ u ++ Rr ∈ T.Can i)
    (hs : u = FreeGroup.invRev v₀ ++ s) :
    ∃ x A' E₁ E₂ E₃ B' : Wd m, T.toTower.Tri i E₁ E₂ E₃ ∧ A₁ ++ D₃ = A' ++ E₁ ++ x ∧
      s ++ Rr = FreeGroup.invRev x ++ E₂ ++ B' ∧
      T.can i (L ++ (List.replicate n (FreeGroup.invRev a)).flatten ++ u ++ Rr) =
        A' ++ E₃ ++ B' := by
  obtain ⟨hZ3, hcan⟩ := P.hZ3 u Rr hpre hA
  have h1 : (A₁ ++ D₃) ++ (v₀ ++ FreeGroup.invRev Y) ∈ T.Can i := by
    simpa only [List.append_assoc] using P.hZ
  have h2 : FreeGroup.invRev (v₀ ++ FreeGroup.invRev Y) ++ (s ++ Rr) ∈ T.Can i := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev]
    rw [hs] at hZ3
    simpa only [List.append_assoc] using hZ3
  obtain ⟨x, A', E₁, E₂, E₃, B', tri, hP, hQ, hc⟩ := T.toTower.ih10_ge hi h1 h2
  refine ⟨x, A', E₁, E₂, E₃, B', tri, hP, hQ, ?_⟩
  have e : (A₁ ++ D₃ ++ v₀ ++ FreeGroup.invRev Y) ++ (Y ++ u ++ Rr) =
      ((A₁ ++ D₃) ++ (v₀ ++ FreeGroup.invRev Y)) ++
        (FreeGroup.invRev (v₀ ++ FreeGroup.invRev Y) ++ (s ++ Rr)) := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev, hs]
    simp only [List.append_assoc]
  rw [hcan, e]
  exact hc

end TowerFull

def TurnCompl (n : ℕ) (a u v : Wd m) : Prop :=
  u ++ FreeGroup.invRev v = (List.replicate n a).flatten ∨
    u = (List.replicate n a).flatten ++ v

def TurnTail (n τ : ℕ) (a u Rr Rt : Wd m) : Prop :=
  ∃ s, s <:+ u ∧ (s = [] ∨ s.length + n * a.length < u.length + τ * a.length) ∧ Rt <:+ s ++ Rr

namespace Tower

structure TurnT2 (T : Tower m n τ δ R) (i : ℕ) (L Rr v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : Wd m) :
    Prop where
  hL : L = L' ++ D₁
  hR : Rr = E₂ ++ R'
  hv : v = D₂ ++ v' ++ E₁
  hres : T.can i (L ++ v ++ Rr) = L' ++ D₃ ++ v' ++ E₃ ++ R'
  hne : v' ≠ []
  triD : T.Tri i D₁ D₂ D₃
  triE : T.Tri i E₁ E₂ E₃

structure TurnT3 (T : Tower m n τ δ R) (i : ℕ) (a u L Rr v L' D₁ D₃' E₃ Rt : Wd m) : Prop where
  hres : T.can i (L ++ v ++ Rr) = L' ++ D₃' ++ E₃ ++ Rt
  hL : L = L' ++ D₁
  hne : D₃' ≠ []
  triD : ∃ D₂ D₃ t, T.Tri i D₁ D₂ D₃ ∧ D₃ = D₃' ++ t
  triE : ∃ E₁ E₂, T.Tri i E₁ E₂ E₃
  tail : TurnTail n τ a u Rr Rt

structure TurnT4 (T : Tower m n τ δ R) (i : ℕ) (a u L Rr v L' E₃ Rt : Wd m) : Prop where
  hres : T.can i (L ++ v ++ Rr) = L' ++ E₃ ++ Rt
  hL : L' <+: L
  triE : ∃ E₁ E₂, T.Tri i E₁ E₂ E₃
  tail : TurnTail n τ a u Rr Rt

end Tower

namespace TowerFull

theorem can_turn_eq (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {a L u Rr v : Wd m}
    (hv : TurnCompl n a u v) :
    T.can i (L ++ v ++ Rr) =
      T.can i (L ++ (List.replicate n (FreeGroup.invRev a)).flatten ++ u ++ Rr) := by
  apply (T.toTower.cls_eq_iff hi).mp
  simp only [T.toTower.cls_append, T.toTower.cls_pow, T.toTower.cls_invRev]
  rcases hv with hv | hv
  · have h := congrArg (T.toTower.cls i) hv
    simp only [T.toTower.cls_append, T.toTower.cls_pow, T.toTower.cls_invRev] at h
    have hv' : T.toTower.cls i v = (T.toTower.cls i a ^ n)⁻¹ * T.toTower.cls i u := by
      rw [← h]
      group
    rw [hv']
    group
  · rw [hv]
    simp only [T.toTower.cls_append, T.toTower.cls_pow]
    group

theorem lemma_4_25_i_gen (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) (hτn : τ ≤ n)
    {a L u R v : Wd m} {N : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) (hA : L ++ u ++ R ∈ T.Can i)
    (hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u))
    (hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]))
    (hu : u <+: (List.replicate N a).flatten) (hτu : τ * a.length ≤ u.length)
    (hv : TurnCompl n a u v) :
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', T.toTower.TurnT2 i L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
    (∃ L' D₁ D₃' E₃ Rt, T.toTower.TurnT3 i a u L R v L' D₁ D₃' E₃ Rt) ∨
    (∃ L' E₃ Rt, T.toTower.TurnT4 i a u L R v L' E₃ Rt) := by
  obtain ⟨hal, hn, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  have hul : u.length ≤ N * a.length := by
    have h := hu.length_le
    rw [length_flatten_replicate] at h
    exact h
  have hτN : τ ≤ N := Nat.le_of_mul_le_mul_right (by omega) hal
  have hpre : (List.replicate τ a).flatten <+: u :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hτN) hu
      (by rw [length_flatten_replicate]; exact hτu)
  have hcanv := T.can_turn_eq hi (L := L) (Rr := R) hv
  have hmL' : ∀ (L₀ a₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → a ≠ a₀ ++ [c] := by
    intro L₀ a₀ c hL hac
    apply hmL L₀ c hL
    obtain ⟨t, ht⟩ := hu
    refine ⟨N + 1, a₀, t, ?_⟩
    rw [List.replicate_succ, List.flatten_cons, ← ht, hac]
    simp only [List.append_assoc]
  obtain ⟨u₁, hu₁⟩ := hpre
  have hLw : L ++ (List.replicate τ a).flatten ++ (u₁ ++ R) ∈ T.Can i := by
    rw [← hu₁] at hA
    simpa only [List.append_assoc] using hA
  have hpre : (List.replicate τ a).flatten <+: u := ⟨u₁, hu₁⟩
  obtain ⟨A₁, D₁, D₂, D₃, v₀, Y, P⟩ := T.turnP1_exists hi h3 hS hτn ha hLw hmL'
  have hlen := P.len
  have hD₂ := P.hD₂
  rcases Nat.lt_or_ge u.length v₀.length with hlt | hge
  ·
    have hpu : u <+: FreeGroup.invRev v₀ :=
      S44b.prefix_pow_comparable hu P.inv_v₀ (by rw [FreeGroup.invRev_length]; omega)
    obtain ⟨t, ht⟩ := hpu
    have htl : u.length + t.length = v₀.length := by
      have := congrArg List.length ht
      rw [List.length_append, FreeGroup.invRev_length] at this
      exact this
    have htne : t ≠ [] := by
      intro e
      rw [e] at htl
      simp only [List.length_nil] at htl
      omega
    obtain ⟨A', E₁, E₂, E₃, B', triE, hRE, hPE, hc⟩ := P.caseA hi hpre hA hmR ht htne
    have hres : T.can i (L ++ v ++ R) = A' ++ E₃ ++ B' := hcanv.trans hc
    have htl' : (FreeGroup.invRev t).length = t.length := FreeGroup.invRev_length
    rcases Nat.lt_or_ge E₁.length t.length with hE | hE
    ·
      left
      have hEs : E₁ <:+ FreeGroup.invRev t :=
        List.suffix_of_suffix_length_le (by rw [hPE]; exact List.suffix_append _ _)
          (List.suffix_append _ _) (by omega)
      obtain ⟨v', hv'⟩ := hEs
      have hv'l : v'.length + E₁.length = t.length := by
        have := congrArg List.length hv'
        rw [List.length_append] at this
        omega
      have hv'ne : v' ≠ [] := by
        intro e
        rw [e] at hv'l
        simp only [List.length_nil] at hv'l
        omega
      have hA'e : A' = A₁ ++ D₃ ++ v' := by
        rw [← hv', ← List.append_assoc] at hPE
        exact (List.append_cancel_right hPE).symm
      have hvD : v = D₂ ++ v' ++ E₁ := by
        rcases hv with hv | hv
        · have hb := Tower.invRev_pow_eq hv
          rw [FreeGroup.invRev_invRev] at hb
          have hv₀ : v₀ = FreeGroup.invRev t ++ FreeGroup.invRev u := by
            have h := congrArg FreeGroup.invRev ht
            rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
            exact h.symm
          have h5 := P.hv₀
          rw [hb, hv₀, ← hv'] at h5
          simp only [← List.append_assoc] at h5
          exact (List.append_cancel_right h5).symm
        · exfalso
          have := congrArg List.length hv
          rw [List.length_append, length_flatten_replicate] at this
          omega
      exact ⟨A₁, D₁, D₂, D₃, v', E₁, E₂, E₃, B',
        ⟨P.hL, hRE, hvD, by rw [hres, hA'e], hv'ne, P.tri, triE⟩⟩
    ·
      right
      have hts : FreeGroup.invRev t <:+ E₁ :=
        List.suffix_of_suffix_length_le (List.suffix_append _ _)
          (by rw [hPE]; exact List.suffix_append _ _) (by omega)
      obtain ⟨e, he⟩ := hts
      have hAe : A₁ ++ D₃ = A' ++ e := by
        rw [← he, ← List.append_assoc] at hPE
        exact List.append_cancel_right hPE
      have tail : TurnTail n τ a u R B' :=
        ⟨[], List.nil_suffix, Or.inl rfl, by rw [hRE, List.nil_append]; exact List.suffix_append _ _⟩
      rcases Nat.lt_or_ge e.length D₃.length with hD | hD
      · left
        have heD : e <:+ D₃ :=
          List.suffix_of_suffix_length_le (by rw [hAe]; exact List.suffix_append _ _)
            (List.suffix_append _ _) hD.le
        obtain ⟨D₃', hD₃'⟩ := heD
        have hne : D₃' ≠ [] := by
          intro h
          rw [h, List.nil_append] at hD₃'
          rw [hD₃'] at hD
          exact lt_irrefl _ hD
        have hA'e : A' = A₁ ++ D₃' := by
          rw [← hD₃', ← List.append_assoc] at hAe
          exact (List.append_cancel_right hAe).symm
        exact ⟨A₁, D₁, D₃', E₃, B', ⟨by rw [hres, hA'e], P.hL, hne,
          ⟨D₂, D₃, e, P.tri, hD₃'.symm⟩, ⟨E₁, E₂, triE⟩, tail⟩⟩
      · right
        have hDe : D₃ <:+ e :=
          List.suffix_of_suffix_length_le (List.suffix_append _ _)
            (by rw [hAe]; exact List.suffix_append _ _) hD
        obtain ⟨e', he'⟩ := hDe
        have hA1 : A₁ = A' ++ e' := by
          rw [← he', ← List.append_assoc] at hAe
          exact List.append_cancel_right hAe
        have hpreL : A' <+: L := by
          rw [P.hL, hA1, List.append_assoc]
          exact List.prefix_append _ _
        exact ⟨A', E₃, B', ⟨hres, hpreL, ⟨E₁, E₂, triE⟩, tail⟩⟩
  ·
    right
    have hpv : FreeGroup.invRev v₀ <+: u :=
      S44b.prefix_pow_comparable P.inv_v₀ hu (by rw [FreeGroup.invRev_length]; omega)
    obtain ⟨s, hs⟩ := hpv
    have hsl : v₀.length + s.length = u.length := by
      have := congrArg List.length hs
      rw [List.length_append, FreeGroup.invRev_length] at this
      exact this
    obtain ⟨x, A', E₁, E₂, E₃, B', triE, hPE, hQE, hc⟩ := P.caseB hi hpre hA hs.symm
    have hres : T.can i (L ++ v ++ R) = A' ++ E₃ ++ B' := hcanv.trans hc
    have tail : TurnTail n τ a u R B' :=
      ⟨s, ⟨_, hs⟩, Or.inr (by omega), ⟨FreeGroup.invRev x ++ E₂, hQE.symm⟩⟩
    have hsuf : E₁ ++ x <:+ A₁ ++ D₃ := by
      rw [hPE, List.append_assoc]
      exact List.suffix_append _ _
    rcases Nat.lt_or_ge (E₁ ++ x).length D₃.length with hD | hD
    · left
      have heD : E₁ ++ x <:+ D₃ :=
        List.suffix_of_suffix_length_le hsuf (List.suffix_append _ _) hD.le
      obtain ⟨D₃', hD₃'⟩ := heD
      have hne : D₃' ≠ [] := by
        intro h
        rw [h, List.nil_append] at hD₃'
        rw [hD₃'] at hD
        exact lt_irrefl _ hD
      have hA'e : A' = A₁ ++ D₃' := by
        have h' : (A₁ ++ D₃') ++ (E₁ ++ x) = A' ++ (E₁ ++ x) := by
          rw [List.append_assoc, hD₃', hPE, List.append_assoc]
        exact (List.append_cancel_right h').symm
      exact ⟨A₁, D₁, D₃', E₃, B', ⟨by rw [hres, hA'e], P.hL, hne,
        ⟨D₂, D₃, E₁ ++ x, P.tri, hD₃'.symm⟩, ⟨E₁, E₂, triE⟩, tail⟩⟩
    · right
      have hDe : D₃ <:+ E₁ ++ x :=
        List.suffix_of_suffix_length_le (List.suffix_append _ _) hsuf hD
      obtain ⟨e', he'⟩ := hDe
      have hA1 : A₁ = A' ++ e' := by
        have h' : A₁ ++ D₃ = (A' ++ e') ++ D₃ := by
          rw [hPE, List.append_assoc, ← he', List.append_assoc]
        exact List.append_cancel_right h'
      have hpreL : A' <+: L := by
        rw [P.hL, hA1, List.append_assoc]
        exact List.prefix_append _ _
      exact ⟨A', E₃, B', ⟨hres, hpreL, ⟨E₁, E₂, triE⟩, tail⟩⟩

end TowerFull

theorem TurnTail.split {a u Rr Rt : Wd m} (h : TurnTail n τ a u Rr Rt)
    (hun : u.length ≤ n * a.length) :
    Rt <:+ Rr ∨ ∃ s', s' <:+ u ∧ s'.length < τ * a.length ∧ Rt = s' ++ Rr := by
  obtain ⟨s, hsu, hs, hRt⟩ := h
  rcases le_or_gt Rt.length Rr.length with hle | hlt
  · exact Or.inl (List.suffix_of_suffix_length_le hRt (List.suffix_append s Rr) hle)
  · right
    obtain ⟨s', hs'⟩ := List.suffix_of_suffix_length_le (List.suffix_append s Rr) hRt hlt.le
    obtain ⟨p, hp⟩ := hRt
    have hps : p ++ s' = s := by
      rw [← hs', ← List.append_assoc] at hp
      exact List.append_cancel_right hp
    have hss : s' <:+ s := ⟨p, hps⟩
    refine ⟨s', hss.trans hsu, ?_, hs'.symm⟩
    have hl1 : s'.length ≤ s.length := by
      rw [← hps, List.length_append]
      omega
    rcases hs with hs | hs
    · rw [hs] at hl1
      have := congrArg List.length hs'
      rw [List.length_append] at this
      simp only [List.length_nil] at hl1
      omega
    · omega

namespace S44b

variable {α : Type*}

theorem pow_conj (P Q : List α) (N : ℕ) :
    (List.replicate (N + 1) (Q ++ P)).flatten = Q ++ (List.replicate N (P ++ Q)).flatten ++ P := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ, List.flatten_cons]
    simp only [List.append_assoc]

theorem frac_conj {P Q y : List α} (h : FracPower (P ++ Q) y) : FracPower (Q ++ P) y := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, hN.trans ?_⟩
  rw [pow_conj]
  exact ⟨Q, P, rfl⟩

theorem frac_of_rotate {b y : List α} (k : ℕ) (h : FracPower (b.rotate k) y) : FracPower b y := by
  rw [List.rotate_eq_drop_append_take_mod] at h
  have h2 := frac_conj h
  rw [List.take_append_drop] at h2
  exact h2

end S44b

theorem fracPower_invRev {a y : Wd m} (h : FracPower a y) :
    FracPower (FreeGroup.invRev a) (FreeGroup.invRev y) := by
  have h2 := fracPower_winv TowerGlue.linv h
  rwa [TowerGlue.winv_linv, TowerGlue.winv_linv] at h2

namespace Tower

theorem tri_invRev (T : Tower m n τ δ R) {i : ℕ} (hk : ((i + δ : ℕ) : ℕ∞) ≤ R) {D₁ D₂ D₃ : Wd m}
    (h : T.Tri i D₁ D₂ D₃) :
    T.Tri i (FreeGroup.invRev D₂) (FreeGroup.invRev D₁) (FreeGroup.invRev D₃) := by
  obtain ⟨f1, f2, f3, hr⟩ := h
  refine ⟨T.freeMod_invRev hk f2, T.freeMod_invRev hk f1, T.freeMod_invRev hk f3, ?_⟩
  have hr' : FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹ ∈ T.N i := hr
  have h1 := Subgroup.Normal.conj_mem (inferInstance : (T.N i).Normal) _ hr' (FreeGroup.mk D₃)⁻¹
  have h2 := inv_mem h1
  show _ ∈ T.N i
  rw [← FreeGroup.inv_mk, ← FreeGroup.inv_mk, ← FreeGroup.inv_mk]
  have e : (FreeGroup.mk D₂)⁻¹ * (FreeGroup.mk D₁)⁻¹ * (FreeGroup.mk D₃)⁻¹⁻¹ =
      ((FreeGroup.mk D₃)⁻¹ * (FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹) *
        (FreeGroup.mk D₃)⁻¹⁻¹)⁻¹ := by
    group
  rw [e]
  exact h2

end Tower

namespace Prop41

theorem exists_cancel : ∀ (A B : Wd m), FreeGroup.IsReduced A → FreeGroup.IsReduced B →
    ∃ A' X B' : Wd m, A = A' ++ X ∧ B = FreeGroup.invRev X ++ B' ∧
      FreeGroup.reduce (A ++ B) = A' ++ B' := by
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    intro B _ hB
    exact ⟨[], [], B, rfl, by simp [FreeGroup.invRev], by simpa using hB.reduce_eq⟩
  | append_singleton A₀ c ih =>
    intro B hA hB
    have hA₀ : FreeGroup.IsReduced A₀ := hA.infix ⟨[], [c], by simp⟩
    rcases c with ⟨c1, c2⟩
    rcases B with _ | ⟨⟨d1, d2⟩, B₀⟩
    · exact ⟨A₀ ++ [(c1, c2)], [], [], by simp, by simp [FreeGroup.invRev],
        by simpa using hA.reduce_eq⟩
    · by_cases hcd : (d1, d2) = (c1, !c2)
      · have hB₀ : FreeGroup.IsReduced B₀ := hB.infix ⟨[(d1, d2)], [], by simp⟩
        obtain ⟨A', X₀, B', h1, h2, h3⟩ := ih B₀ hA₀ hB₀
        refine ⟨A', X₀ ++ [(c1, c2)], B', by rw [h1, List.append_assoc], ?_, ?_⟩
        · rw [h2, FreeGroup.invRev_append, hcd]
          simp [FreeGroup.invRev]
        · rw [← h3, hcd]
          have hs : FreeGroup.Red.Step (A₀ ++ (c1, c2) :: (c1, !c2) :: B₀) (A₀ ++ B₀) :=
            FreeGroup.Red.Step.not
          have e : A₀ ++ [(c1, c2)] ++ (c1, !c2) :: B₀ = A₀ ++ (c1, c2) :: (c1, !c2) :: B₀ := by
            simp
          rw [e]
          exact FreeGroup.reduce.Step.eq hs
      · refine ⟨A₀ ++ [(c1, c2)], [], (d1, d2) :: B₀, by simp, by simp [FreeGroup.invRev], ?_⟩
        apply FreeGroup.IsReduced.reduce_eq
        have h1 : FreeGroup.IsReduced ([(c1, c2)] ++ (d1, d2) :: B₀) := by
          show FreeGroup.IsReduced ((c1, c2) :: (d1, d2) :: B₀)
          rw [FreeGroup.isReduced_cons_cons]
          refine ⟨fun h => ?_, hB⟩
          simp only at h ⊢
          subst h
          cases c2 <;> cases d2 <;> simp_all
        exact FreeGroup.IsReduced.append_overlap hA h1 (by simp)

def rel0 (m : ℕ) : ℕ → Set (Wd m) := fun i => if i = 0 then {[]} else ∅

theorem mem_rel0 {i : ℕ} {w : Wd m} (h : w ∈ rel0 m i) : i = 0 ∧ w = [] := by
  unfold rel0 at h
  split_ifs at h with hi
  · exact ⟨hi, h⟩
  · exact absurd h (Set.notMem_empty _)

theorem relN_rel0 (i : ℕ) : relN (rel0 m) i = ⊥ := by
  apply le_antisymm _ bot_le
  apply Subgroup.normalClosure_le_normal
  rintro x ⟨w, ⟨j, -, hw⟩, rfl⟩
  rw [(mem_rel0 hw).2]
  exact Subgroup.mem_bot.mpr (FreeGroup.one_eq_mk).symm

theorem rk_zero {i : ℕ} (h : (i : ℕ∞) ≤ 0) : i = 0 := by
  have h' : (i : ℕ∞) ≤ ((0 : ℕ) : ℕ∞) := h
  exact Nat.le_zero.mp (ENat.natCast_le_natCast.mp h')

theorem not_succ_le_zero (i : ℕ) : ¬ (((i + 1 : ℕ) : ℕ∞) ≤ 0) := by
  intro h
  have := rk_zero h
  omega

theorem isReduced_of_mem_range {A : Wd m} (h : A ∈ Set.range (FreeGroup.reduce (α := Fin m))) :
    FreeGroup.IsReduced A := by
  obtain ⟨B, rfl⟩ := h
  exact FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem

theorem freeMod_nil (n τ k : ℕ) (hτ : 1 ≤ τ) : FreeMod n (rel0 m) τ k [] := by
  refine ⟨FreeGroup.IsReduced.nil, fun a ha _ hin => ?_⟩
  have h1 := hin.length_le
  rw [length_flatten_replicate, List.length_nil] at h1
  have h2 := ha.length_pos
  have : 1 * a.length ≤ τ * a.length := Nat.mul_le_mul_right _ hτ
  omega

theorem tri_nil (n τ i k : ℕ) (hτ : 1 ≤ τ) : CanTriAt n τ (rel0 m) i k [] [] [] := by
  refine ⟨freeMod_nil n τ k hτ, freeMod_nil n τ k hτ, freeMod_nil n τ k hτ, ?_⟩
  rw [← FreeGroup.one_eq_mk, mul_one, inv_one, mul_one]
  exact one_mem _

noncomputable def dec0 (n τ δ : ℕ) (i : ℕ) (A B : Wd m) : Dec10 m := by
  classical
  exact if h : ∃ d : Dec10 m, d.Holds n τ δ (rel0 m) (fun w => FreeGroup.reduce w) i A B then
    h.choose else ⟨[], [], [], [], [], []⟩

theorem dec0_holds (n τ δ : ℕ) (hτ : 1 ≤ τ) (i : ℕ) {A B : Wd m} (hA : FreeGroup.IsReduced A)
    (hB : FreeGroup.IsReduced B) :
    (dec0 n τ δ i A B).Holds n τ δ (rel0 m) (fun w => FreeGroup.reduce w) i A B := by
  classical
  have hex : ∃ d : Dec10 m, d.Holds n τ δ (rel0 m) (fun w => FreeGroup.reduce w) i A B := by
    obtain ⟨A', X, B', h1, h2, h3⟩ := exists_cancel A B hA hB
    refine ⟨⟨A', [], [], [], B', X⟩, tri_nil n τ i (i + δ) hτ, ?_, ?_, ?_, ?_⟩
    · simp only [List.append_nil]
      exact h1
    · simp only [List.append_nil]
      exact h2
    · simp only [List.append_nil, List.nil_append]
      exact h3
    · simp only [List.append_nil]
      exact h3
  unfold dec0
  split
  · next h => exact h.choose_spec
  · next h => exact absurd hex h

noncomputable def towerZero (m n τ δ : ℕ) (hτ : 1 ≤ τ) : TowerFull m n τ δ 0 where
  Rel := rel0 m
  Can := fun _ => Set.range FreeGroup.reduce
  can := fun _ => FreeGroup.reduce
  can_zero := fun _ => rfl
  can_succ := fun i hi => absurd hi (not_succ_le_zero i)
  ih1_zero := rfl
  ih1 := fun i hi => absurd hi (not_succ_le_zero i)
  ih2 := fun i hi => absurd hi (not_succ_le_zero i)
  ih3_zero := by simp [rel0]
  ih3_pow := fun i hi h1 => absurd (rk_zero hi) (by omega)
  ih3_shift := by
    intro i _ w hw k
    obtain ⟨rfl, rfl⟩ := mem_rel0 hw
    simpa using hw
  ih3_inv := by
    intro i _ w hw
    obtain ⟨rfl, rfl⟩ := mem_rel0 hw
    simpa [FreeGroup.invRev] using hw
  ih3_disj := fun i j hi hj hij => absurd ((rk_zero hi).trans (rk_zero hj).symm) hij
  ih4 := fun i hi => absurd hi (not_succ_le_zero i)
  ih6 := by
    rintro i _ A ⟨B, rfl⟩
    exact FreeGroup.reduce.idem
  ih8 := by
    intro i _ A B
    rw [relN_rel0, Subgroup.mem_bot, inv_mul_eq_one]
    exact ⟨FreeGroup.reduce.sound, FreeGroup.reduce.exact⟩
  dec := dec0 n τ δ
  ih10 := fun i _ A B hA hB =>
    dec0_holds n τ δ hτ i (isReduced_of_mem_range hA) (isReduced_of_mem_range hB)
  ih5 := by
    intro i j hj x y c h1 h2
    have := rk_zero hj
    omega
  ih7 := fun _ _ A => FreeGroup.reduce_invRev
  ih9 := by
    intro i _ A u hA hu hne hmem
    rw [relN_rel0, Subgroup.mem_bot] at hmem
    have hr : FreeGroup.IsReduced u := (isReduced_of_mem_range hA).infix hu
    have h1 : FreeGroup.reduce u = FreeGroup.reduce [] := by
      apply FreeGroup.reduce.sound
      rw [hmem, FreeGroup.one_eq_mk]
    rw [hr.reduce_eq] at h1
    exact hne (by simpa using h1)
  ih11 := by
    intro i hi A L₁ R₁ L₂ R₂ hp hcr _ h1 h2 N hN
    have hτN : 1 ≤ N := by omega
    have hAne : A ≠ [] := List.length_pos_iff.mp hp.length_pos
    have r1 := isReduced_of_mem_range h1
    have r2 := isReduced_of_mem_range h2
    obtain ⟨τ', hτ'⟩ : ∃ τ', τ = τ' + 1 := ⟨τ - 1, by omega⟩
    have hLA : FreeGroup.IsReduced (L₁ ++ A) := by
      apply r1.infix
      refine ⟨[], (List.replicate τ' A).flatten ++ R₁, ?_⟩
      rw [hτ', List.replicate_succ, List.flatten_cons]
      simp only [List.append_assoc, List.nil_append]
    have hAR : FreeGroup.IsReduced (A ++ R₂) := by
      apply r2.infix
      refine ⟨L₂ ++ (List.replicate τ' A).flatten, [], ?_⟩
      rw [hτ', flatten_replicate_succ']
      simp only [List.append_assoc, List.append_nil]
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hpow : FreeGroup.IsReduced (List.replicate (N' + 1) A).flatten :=
      S41.cycRed_pow_isReduced hcr _
    have hL : FreeGroup.IsReduced (L₁ ++ (List.replicate (N' + 1) A).flatten) := by
      rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc]
      apply FreeGroup.IsReduced.append_overlap hLA _ hAne
      rw [← List.flatten_cons, ← List.replicate_succ]
      exact hpow
    have hfin : FreeGroup.IsReduced (L₁ ++ (List.replicate (N' + 1) A).flatten ++ R₂) := by
      rw [flatten_replicate_succ', ← List.append_assoc]
      apply FreeGroup.IsReduced.append_overlap _ hAR hAne
      rw [List.append_assoc, ← flatten_replicate_succ']
      exact hL
    exact ⟨_, hfin.reduce_eq⟩
  ih12 := by
    intro i _ A A₁ hA hpre
    have hr : FreeGroup.IsReduced A₁ := (isReduced_of_mem_range hA).infix hpre.isInfix
    exact ⟨A₁, [], [], tri_nil n τ i (i + δ) hτ, by rw [List.append_nil],
      by rw [List.append_nil]; exact hr.reduce_eq⟩
  ih13 := by
    intro i _ A _
    classical
    have hLr : FreeGroup.IsReduced (FreeGroup.reduce A) :=
      FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
    refine ⟨0, 1, FreeGroup.reduceCyclically.conjugator (FreeGroup.reduce A),
      FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator (FreeGroup.reduce A)),
      FreeGroup.reduceCyclically (FreeGroup.reduce A), le_of_lt Nat.one_pos, ?_, ?_⟩
    · intro M hM
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have e : FreeGroup.reduce (List.replicate (M' + 1) A).flatten =
          FreeGroup.reduce (List.replicate (M' + 1) (FreeGroup.reduce A)).flatten := by
        apply FreeGroup.reduce.sound
        rw [Tower.mk_flatten_replicate, Tower.mk_flatten_replicate, FreeGroup.reduce.self]
      show FreeGroup.reduce (List.replicate (M' + 1) A).flatten = _
      rw [e, FreeGroup.reduceCyclically.reduce_flatten_replicate_succ hLr, Nat.sub_zero]
    · refine ⟨(FreeGroup.mk (FreeGroup.reduceCyclically.conjugator (FreeGroup.reduce A)))⁻¹, ?_⟩
      rw [relN_rel0, Subgroup.mem_bot]
      have hc := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically (FreeGroup.reduce A)
      have hmk : FreeGroup.mk A = FreeGroup.mk (FreeGroup.reduceCyclically.conjugator
          (FreeGroup.reduce A)) * FreeGroup.mk (FreeGroup.reduceCyclically (FreeGroup.reduce A)) *
          (FreeGroup.mk (FreeGroup.reduceCyclically.conjugator (FreeGroup.reduce A)))⁻¹ := by
        rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, hc, FreeGroup.reduce.self]
      rw [hmk]
      group

end Prop41

end BurnsideOdd
end

-- BurnsideOdd/Section72
section
-- Modified for the 253 project, Dec 2026. See CHANGES.md. GPL-3.0-only.




namespace BurnsideOdd

namespace S72

variable {m n τ δ : ℕ} {R : ℕ∞}

section Words

variable {α : Type*}

theorem infix_append_split {u P Q : List α} (h : u <:+: P ++ Q) :
    ∃ u₁ u₂, u = u₁ ++ u₂ ∧ u₁ <:+: P ∧ u₂ <:+: Q := by
  obtain ⟨s, t, hst⟩ := h
  rw [List.append_assoc] at hst
  rcases List.append_eq_append_iff.mp hst with ⟨a', hA', hvt⟩ | ⟨c', hs', hB'⟩
  · rcases List.append_eq_append_iff.mp hvt with ⟨a'', ha', -⟩ | ⟨c', hv', hB'⟩
    · exact ⟨u, [], by simp, ⟨s, a'', by rw [hA', ha', List.append_assoc]⟩, List.nil_infix⟩
    · exact ⟨a', c', hv', ⟨s, [], by rw [hA', List.append_nil]⟩,
        ⟨[], t, by rw [hB', List.nil_append]⟩⟩
  · exact ⟨[], u, by simp, List.nil_infix, ⟨c', t, by rw [hB', List.append_assoc]⟩⟩

theorem infix_append3_split {u P₁ P₂ P₃ : List α} (h : u <:+: P₁ ++ P₂ ++ P₃) :
    ∃ u₁ u₂ u₃, u = u₁ ++ u₂ ++ u₃ ∧ u₁ <:+: P₁ ∧ u₂ <:+: P₂ ∧ u₃ <:+: P₃ := by
  obtain ⟨v, u₃, e, hv, h₃⟩ := infix_append_split h
  obtain ⟨u₁, u₂, e', h₁, h₂⟩ := infix_append_split hv
  exact ⟨u₁, u₂, u₃, by rw [e, e'], h₁, h₂, h₃⟩

theorem common_infix_left {P x Q P' y Q' : List α} (h : P ++ x ++ Q = P' ++ y ++ Q')
    (hP : P.length ≤ P'.length) :
    ∃ z, z <:+: x ∧ z <:+: y ∧ x.length ≤ z.length + P'.length + Q'.length := by
  have p1 : P <+: P' ++ y ++ Q' := by rw [← h, List.append_assoc]; exact List.prefix_append _ _
  have p2 : P' <+: P' ++ y ++ Q' := by rw [List.append_assoc]; exact List.prefix_append _ _
  obtain ⟨P₂, hP₂⟩ := List.prefix_of_prefix_length_le p1 p2 hP
  rw [← hP₂] at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have lP : P'.length = P.length + P₂.length := by rw [← hP₂, List.length_append]
  rcases Nat.le_total x.length P₂.length with hx | hx
  · exact ⟨[], List.nil_infix, List.nil_infix, by simp; omega⟩
  · have q1 : P₂ <+: P₂ ++ (y ++ Q') := List.prefix_append _ _
    have q2 : x <+: P₂ ++ (y ++ Q') := by rw [← h1]; exact List.prefix_append _ _
    obtain ⟨x₂, hx₂⟩ := List.prefix_of_prefix_length_le q1 q2 hx
    rw [← hx₂, List.append_assoc] at h1
    have h2 := List.append_cancel_left h1
    have lx : x.length = P₂.length + x₂.length := by rw [← hx₂, List.length_append]
    rcases Nat.le_total x₂.length y.length with hy | hy
    · have r1 : x₂ <+: y ++ Q' := by rw [← h2]; exact List.prefix_append _ _
      have r2 : y <+: y ++ Q' := List.prefix_append _ _
      have hxy : x₂ <+: y := List.prefix_of_prefix_length_le r1 r2 hy
      exact ⟨x₂, ⟨P₂, [], by rw [List.append_nil, hx₂]⟩, hxy.isInfix, by omega⟩
    · have r1 : x₂ <+: y ++ Q' := by rw [← h2]; exact List.prefix_append _ _
      have r2 : y <+: y ++ Q' := List.prefix_append _ _
      obtain ⟨x₃, hx₃⟩ := List.prefix_of_prefix_length_le r2 r1 hy
      rw [← hx₃, List.append_assoc] at h2
      have h3 := List.append_cancel_left h2
      have l3 := congrArg List.length h3
      simp only [List.length_append] at l3
      have lx₂ : x₂.length = y.length + x₃.length := by rw [← hx₃, List.length_append]
      exact ⟨y, ⟨P₂, x₃, by rw [← hx₂, ← hx₃, List.append_assoc]⟩, List.infix_refl _, by omega⟩

theorem common_infix {P x Q P' y Q' : List α} (h : P ++ x ++ Q = P' ++ y ++ Q') :
    ∃ z, z <:+: x ∧ z <:+: y ∧ x.length ≤ z.length + P'.length + Q'.length := by
  rcases Nat.le_total P.length P'.length with hP | hP
  · exact common_infix_left h hP
  · obtain ⟨z, h1, h2, h3⟩ := common_infix_left h.symm hP
    have l := congrArg List.length h
    simp only [List.length_append] at l
    exact ⟨z, h2, h1, by omega⟩

theorem pow_infix_rotate_pow (Y : List α) (j k : ℕ) :
    (List.replicate k Y).flatten <:+: (List.replicate (k + 1) (Y.rotate j)).flatten := by
  rw [List.rotate_eq_drop_append_take_mod, Sec72.pow_split]
  refine ⟨Y.drop (j % Y.length), Y.take (j % Y.length), ?_⟩
  rw [List.take_append_drop]

theorem pow_infix_of_long {Y z : List α} {L k : ℕ} (hY : Y ≠ [])
    (hz : z <:+: (List.replicate L Y).flatten) (hlen : (k + 1) * Y.length ≤ z.length) :
    (List.replicate k Y).flatten <:+: z := by
  obtain ⟨j, hj⟩ := S44.rot_pow_prefix (List.length_pos_iff.mpr hY) ⟨L, hz⟩ hlen
  exact (pow_infix_rotate_pow Y j k).trans hj.isInfix

theorem fw_power {a Y z : List α} {L : ℕ} (hpa : Primitive a) (hY : Y ≠ [])
    (hz : FracPower a z) (hocc : z <:+: (List.replicate L Y).flatten)
    (hlen : Y.length + a.length ≤ z.length) :
    ∃ c s, Y = (List.replicate s (a.rotate c)).flatten := by
  have hp := hpa.length_pos
  obtain ⟨p, hpdef⟩ : ∃ p, p = a.length := ⟨_, rfl⟩
  rw [← hpdef] at hp hlen
  have hXpos : 0 < Y.length := List.length_pos_iff.mpr hY
  obtain ⟨r, hr⟩ := hz.letters
  obtain ⟨r', hr'⟩ := FracPower.letters (a := Y) (u := z) ⟨L, hocc⟩
  have hg0 : 0 < Nat.gcd p Y.length := Nat.gcd_pos_of_pos_left _ hp
  obtain ⟨hxg, hxy⟩ := lemma_4_9 (x := fun i => pw a (r + i)) (y := fun i => pw Y (r' + i))
    (p := p) (q := Y.length) (N := z.length) hp hXpos
    (fun i => by
      show pw a (r + (i + p)) = pw a (r + i)
      rw [← Nat.add_assoc, hpdef, pw_add_length])
    (fun i => by
      show pw Y (r' + (i + Y.length)) = pw Y (r' + i)
      rw [← Nat.add_assoc, pw_add_length])
    (fun i hi => (hr i hi).symm.trans (hr' i hi)) (by omega)
  have hgp : Nat.gcd p Y.length = p := by
    by_contra hne
    have hle := Nat.le_of_dvd hp (Nat.gcd_dvd_left p Y.length)
    exact hpa.minimal_period_shift r _ hg0 (by omega) hxg
  obtain ⟨s, hs⟩ : p ∣ Y.length := by
    have := Nat.gcd_dvd_right p Y.length
    rw [hgp] at this
    exact this
  have hxy' : ∀ i, pw a (r + i) = pw Y (r' + i) := hxy
  refine ⟨r + r' * (Y.length - 1), s, ?_⟩
  apply Sec72.eq_pow_of_reads (by rw [List.length_rotate, ← hpdef, hs, Nat.mul_comm])
  intro j hj
  have hmul : r' * Y.length = r' * (Y.length - 1) + r' := by
    have h : Y.length = (Y.length - 1) + 1 := by omega
    conv_lhs => rw [h]
    ring
  have e1 := hxy' (j + r' * (Y.length - 1))
  have e2 := periodic_add_mul (x := pw Y) (pw_add_length Y) j r'
  rw [show r' + (j + r' * (Y.length - 1)) = j + r' * Y.length by omega, e2] at e1
  rw [← pw_of_lt hj, ← e1, Sec72.pw_rotate]
  congr 1
  omega

theorem reflect_adjacent {f : ℕ → Option α} (inv : α → α) (hinv : ∀ c, inv c ≠ c) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (hper : ∀ x, f (x + ℓ) = f x) {x₀ y₀ : ℕ} (hxy : x₀ + 2 * ℓ + 1 ≤ y₀)
    (hsome : ∀ j, j ≤ ℓ → f (x₀ + j) ≠ none)
    (hrefl : ∀ j, j ≤ ℓ → f (y₀ - j) = (f (x₀ + j)).map inv) :
    ∃ x c, x₀ ≤ x ∧ x ≤ x₀ + ℓ ∧ f x = some c ∧ f (x + 1) = some (inv c) := by
  obtain ⟨D, hD⟩ : ∃ D, D = y₀ - x₀ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = D % ℓ := ⟨_, rfl⟩
  have hrl : r < ℓ := by rw [hr]; exact Nat.mod_lt _ hℓ
  obtain ⟨q, hq⟩ : ∃ q, q = r / 2 := ⟨_, rfl⟩
  have hqℓ : q ≤ ℓ := by omega
  have hDm : D = ℓ * (D / ℓ) + r := by rw [hr]; exact (Nat.div_add_mod D ℓ).symm
  obtain ⟨c, hc⟩ : ∃ c, f (x₀ + q) = some c := Option.ne_none_iff_exists'.mp (hsome q hqℓ)
  have h1 := hrefl q hqℓ
  rw [hc] at h1
  simp only [Option.map_some] at h1
  have hpos : y₀ - q = (x₀ + q + r % 2) + ℓ * (D / ℓ) := by omega
  have hperm : ∀ k x, f (x + ℓ * k) = f x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  rw [hpos, hperm] at h1
  rcases Nat.mod_two_eq_zero_or_one r with h0 | h0
  · rw [h0, Nat.add_zero, hc] at h1
    exact absurd (Option.some.inj h1).symm (hinv c)
  · rw [h0] at h1
    exact ⟨x₀ + q, c, by omega, by omega, hc, h1⟩

end Words

def linv (p : Fin m × Bool) : Fin m × Bool := (p.1, !p.2)

theorem linv_ne (p : Fin m × Bool) : linv p ≠ p := by
  obtain ⟨x, b⟩ := p
  cases b <;> simp [linv]

theorem invRev_singleton (c : Fin m × Bool) : FreeGroup.invRev [c] = [linv c] := by
  simp [FreeGroup.invRev, linv]

theorem linv_linv (c : Fin m × Bool) : linv (linv c) = c := by
  obtain ⟨x, b⟩ := c
  simp [linv]

theorem isCyclicallyReduced_of_cycRed {W : Wd m} (h : CycRed W) :
    FreeGroup.IsCyclicallyReduced W := by
  have hW : FreeGroup.IsReduced W := FreeGroup.IsReduced.infix h ⟨[], W, by simp⟩
  refine ⟨hW, ?_⟩
  intro a ha b hb
  obtain ⟨W₀, hW₀⟩ := List.getLast?_eq_some_iff.mp ha
  obtain ⟨W₁, hW₁⟩ := List.head?_eq_some_iff.mp hb
  have h2 : FreeGroup.IsReduced (a :: b :: []) := by
    apply FreeGroup.IsReduced.infix h
    refine ⟨W₀, W₁, ?_⟩
    have e : W ++ W = (W₀ ++ [a]) ++ (b :: W₁) := by
      rw [← hW₀, ← hW₁]
    rw [e]
    simp
  rw [FreeGroup.isReduced_cons_cons] at h2
  exact h2.1

theorem exists_conj_decomp {A : Wd m} (h : FreeGroup.IsReduced A) :
    ∃ X W : Wd m, A = X ++ W ++ FreeGroup.invRev X ∧ CycRed W :=
  ⟨FreeGroup.reduceCyclically.conjugator A, FreeGroup.reduceCyclically A,
    (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically A).symm,
    cycRed_of_isCyclicallyReduced (FreeGroup.reduceCyclically.isCyclicallyReduced h)⟩

theorem reduce_sq {X W : Wd m} (hr : FreeGroup.IsReduced (X ++ W ++ FreeGroup.invRev X))
    (hW : CycRed W) :
    FreeGroup.reduce ((X ++ W ++ FreeGroup.invRev X) ++ (X ++ W ++ FreeGroup.invRev X)) =
      X ++ W ++ W ++ FreeGroup.invRev X := by
  have h2 : FreeGroup.IsReduced (X ++ (List.replicate 2 W).flatten ++ FreeGroup.invRev X) :=
    FreeGroup.IsReduced.append_flatten_replicate_append (isCyclicallyReduced_of_cycRed hW) hr
      (by norm_num)
  rw [show (List.replicate 2 W).flatten = W ++ W by simp [List.replicate_succ]] at h2
  have e : FreeGroup.mk ((X ++ W ++ FreeGroup.invRev X) ++ (X ++ W ++ FreeGroup.invRev X)) =
      FreeGroup.mk (X ++ (W ++ W) ++ FreeGroup.invRev X) := by
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  rw [FreeGroup.reduce.sound e, h2.reduce_eq]
  simp only [List.append_assoc]

theorem dec_sq {Rel : ℕ → Set (Wd m)} {c : Wd m → Wd m} {i : ℕ} {d : Dec10 m} {X W : Wd m}
    (hd : d.Holds n τ δ Rel c i (X ++ W ++ FreeGroup.invRev X) (X ++ W ++ FreeGroup.invRev X))
    (hr : FreeGroup.IsReduced (X ++ W ++ FreeGroup.invRev X)) (hW : CycRed W) :
    d.A' ++ d.D₁ = X ++ W ∧ d.D₂ ++ d.B' = W ++ FreeGroup.invRev X := by
  have hl := Dec10.length_X hd
  rw [reduce_sq hr hW] at hl
  simp only [List.length_append, FreeGroup.invRev_length] at hl
  have hXl : d.X.length = X.length := by omega
  obtain ⟨-, eA, eB, -, -⟩ := hd
  have e1 : d.A' ++ d.D₁ ++ d.X = (X ++ W) ++ FreeGroup.invRev X := eA.symm
  obtain ⟨h1, h2⟩ := List.append_inj' e1 (by rw [FreeGroup.invRev_length]; exact hXl)
  refine ⟨h1, ?_⟩
  rw [h2, FreeGroup.invRev_invRev] at eB
  simp only [List.append_assoc] at eB
  exact (List.append_cancel_left eB).symm

theorem not_reduced_adj {w : Wd m} {k : ℕ} {c : Fin m × Bool} (h1 : w[k]? = some c)
    (h2 : w[k + 1]? = some (linv c)) : ¬ FreeGroup.IsReduced w := by
  intro hw
  have hk1 : k + 1 < w.length := by
    rcases Nat.lt_or_ge (k + 1) w.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at h2
      exact absurd h2 (by simp)
  have hk : k < w.length := by omega
  have ek : w[k] = c := by
    rw [List.getElem?_eq_getElem hk] at h1
    exact Option.some.inj h1
  have ek1 : w[k + 1] = linv c := by
    rw [List.getElem?_eq_getElem hk1] at h2
    exact Option.some.inj h2
  have e : w = w.take k ++ ([c] ++ FreeGroup.invRev [c]) ++ w.drop (k + 2) := by
    conv_lhs => rw [← List.take_append_drop k w]
    rw [List.drop_eq_getElem_cons hk, List.drop_eq_getElem_cons hk1, ek, ek1,
      invRev_singleton]
    simp
  rw [e] at hw
  exact Tower.not_isReduced_cancel hw

theorem mid_infix {Y Mid X₁ W₁ : Wd m}
    (h : Y ++ Mid ++ FreeGroup.invRev Y = X₁ ++ W₁ ++ FreeGroup.invRev X₁) (hW₁ : CycRed W₁) :
    W₁ <:+: Mid := by
  have p1 : Y <+: X₁ ++ W₁ ++ FreeGroup.invRev X₁ := by
    rw [← h, List.append_assoc]; exact List.prefix_append _ _
  have p2 : X₁ <+: X₁ ++ W₁ ++ FreeGroup.invRev X₁ := by
    rw [List.append_assoc]; exact List.prefix_append _ _
  rcases Nat.lt_or_ge X₁.length Y.length with hlt | hge
  · exfalso
    obtain ⟨Z, hZ⟩ := List.prefix_of_prefix_length_le p2 p1 (Nat.le_of_lt hlt)
    rw [← hZ, FreeGroup.invRev_append] at h
    simp only [List.append_assoc] at h
    have h1 := List.append_cancel_left h
    have eW : W₁ = Z ++ Mid ++ FreeGroup.invRev Z := by
      apply List.append_cancel_right (bs := FreeGroup.invRev X₁)
      rw [← h1]
      simp only [List.append_assoc]
    have hZl : Y.length = X₁.length + Z.length := by rw [← hZ, List.length_append]
    obtain ⟨c, Z', rfl⟩ : ∃ c Z', Z = c :: Z' := by
      rcases Z with _ | ⟨c, Z'⟩
      · simp at hZl; omega
      · exact ⟨c, Z', rfl⟩
    apply Tower.not_isReduced_cancel (c := linv c)
      (x := (c :: Z') ++ Mid ++ FreeGroup.invRev Z') (y := Z' ++ Mid ++ FreeGroup.invRev (c :: Z'))
    rw [invRev_singleton, linv_linv]
    have hc : FreeGroup.invRev (c :: Z') = FreeGroup.invRev Z' ++ [linv c] := by
      rw [FreeGroup.invRev_cons, invRev_singleton]
    have hW₁' : FreeGroup.IsReduced (W₁ ++ W₁) := hW₁
    rw [eW] at hW₁'
    convert hW₁' using 1
    rw [hc]
    simp
  · obtain ⟨Z, hZ⟩ := List.prefix_of_prefix_length_le p1 p2 hge
    rw [← hZ, FreeGroup.invRev_append] at h
    simp only [List.append_assoc] at h
    have h1 := List.append_cancel_left h
    have h2 : Mid = Z ++ W₁ ++ FreeGroup.invRev Z := by
      apply List.append_cancel_right (bs := FreeGroup.invRev Y)
      rw [h1]
      simp only [List.append_assoc]
    exact ⟨Z, FreeGroup.invRev Z, h2.symm⟩

theorem getElem?_mirror {X V : Wd m} {j : ℕ} (hj : j < X.length) :
    (X ++ V ++ FreeGroup.invRev X)[(X ++ V ++ FreeGroup.invRev X).length - 1 - j]? =
      (X[j]?).map linv := by
  have hl : (X ++ V ++ FreeGroup.invRev X).length = X.length + V.length + X.length := by
    simp only [List.length_append, FreeGroup.invRev_length]
  rw [hl, List.getElem?_append_right (by simp; omega)]
  have e : X.length + V.length + X.length - 1 - j - (X ++ V).length = X.length - 1 - j := by
    simp; omega
  rw [e]
  unfold FreeGroup.invRev
  rw [List.getElem?_reverse (by simp; omega), List.getElem?_map, List.length_map]
  congr 2
  omega

theorem conj_block_bound {X V P Y Q : Wd m} {L : ℕ} (hY : Y ≠ [])
    (hr : FreeGroup.IsReduced (X ++ V ++ FreeGroup.invRev X))
    (h : X ++ V ++ FreeGroup.invRev X = P ++ (List.replicate L Y).flatten ++ Q) :
    X.length ≤ P.length + Y.length ∨ X.length ≤ Q.length + Y.length := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hP, hQ⟩ := hcon
  obtain ⟨w, hw⟩ : ∃ w, w = X ++ V ++ FreeGroup.invRev X := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Y.length := ⟨_, rfl⟩
  have hℓp : 0 < ℓ := by rw [hℓ]; exact List.length_pos_iff.mpr hY
  rw [← hℓ] at hP hQ
  have lw1 : w.length = X.length + V.length + X.length := by
    rw [hw]; simp only [List.length_append, FreeGroup.invRev_length]
  have lw2 : w.length = P.length + L * ℓ + Q.length := by
    rw [hw, h]; simp only [List.length_append, length_flatten_replicate]; rw [hℓ]
  have hblock : ∀ x, x < L * ℓ → w[P.length + x]? = pw Y x := by
    intro x hx
    rw [hw, h, List.getElem?_append_left (by simp; rw [← hℓ]; omega),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact Sec72.getElem?_pow (by rw [← hℓ]; exact hx)
  have hleft : ∀ j, j < X.length → w[j]? = X[j]? := by
    intro j hj
    rw [hw, List.append_assoc, List.getElem?_append_left hj]
  have hright : ∀ j, j < X.length → w[w.length - 1 - j]? = (X[j]?).map linv := by
    intro j hj
    rw [hw]
    exact getElem?_mirror hj
  obtain ⟨x, c, hx1, hx2, hfx, hfx1⟩ := reflect_adjacent (f := pw Y) linv linv_ne hℓp
    (fun x => by rw [hℓ]; exact pw_add_length Y x)
    (x₀ := X.length - ℓ - 1 - P.length) (y₀ := w.length - X.length + ℓ - P.length)
    (by omega)
    (fun j hj => by
      rw [← hblock _ (by omega), show P.length + (X.length - ℓ - 1 - P.length + j) =
        X.length - ℓ - 1 + j by omega, hleft _ (by omega)]
      intro hn
      rw [List.getElem?_eq_none_iff] at hn
      omega)
    (fun j hj => by
      rw [← hblock _ (by omega), ← hblock _ (by omega),
        show P.length + (w.length - X.length + ℓ - P.length - j) =
          w.length - 1 - (X.length - ℓ - 1 + j) by omega,
        show P.length + (X.length - ℓ - 1 - P.length + j) = X.length - ℓ - 1 + j by omega,
        hright _ (by omega), hleft _ (by omega)])
  exact not_reduced_adj (w := w) (k := P.length + x) (c := c)
    (by rw [hblock _ (by omega)]; exact hfx)
    (by rw [show P.length + x + 1 = P.length + (x + 1) by omega, hblock _ (by omega)]; exact hfx1)
    (by rw [hw]; exact hr)

def Rt (T : Tower m n τ δ R) (r : ℕ) : Set (Wd m) := {b | (List.replicate n b).flatten ∈ T.Rel r}

theorem rt_prim (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) :
    ∀ b ∈ Rt T (i + 1), Primitive b := fun _ hb => (T.root_facts h3 hb).2.2.1

theorem rt_rot (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) :
    ∀ b ∈ Rt T (i + 1), ∀ k, b.rotate k ∈ Rt T (i + 1) := fun _ hb k => T.root_rotate' h3 hb k

theorem rt_inv (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) :
    ∀ b ∈ Rt T (i + 1), FreeGroup.invRev b ∈ Rt T (i + 1) := fun _ hb => T.root_invRev h3 hb

theorem tfree_iff (T : Tower m n τ δ R) (i : ℕ) (D : Wd m) :
    T.Free i D ↔ Sec72.Free (Rt T (i + 1)) τ D := Iff.rfl

theorem free_infix {α : Type*} {Rt : Set (List α)} {k : ℕ} {w w' : List α}
    (h : Sec72.Free Rt k w) (hw : w' <:+: w) : Sec72.Free Rt k w' :=
  fun b hb hin => h b hb (hin.trans hw)

theorem free_mono {α : Type*} {Rt : Set (List α)} {k k' : ℕ} {w : List α}
    (h : Sec72.Free Rt k w) (hk : k ≤ k') : Sec72.Free Rt k' w :=
  fun b hb hin => h b hb ((TowerFull.pow_prefix_le hk).isInfix.trans hin)

theorem free_invRev {Rt : Set (Wd m)} (hinv : ∀ b ∈ Rt, FreeGroup.invRev b ∈ Rt) {k : ℕ}
    {D : Wd m} (h : Sec72.Free Rt k D) : Sec72.Free Rt k (FreeGroup.invRev D) := by
  intro b hb hin
  have h1 := infix_invRev hin
  rw [invRev_flatten_replicate] at h1
  exact h _ (hinv b hb) h1

def Good (W D₁ D₂ D₃ P : Wd m) : Prop :=
  P <:+: W ∨ P <:+: D₃ ∨ P <:+: FreeGroup.invRev D₁ ∨ P <:+: FreeGroup.invRev D₂

theorem good_nil (W D₁ D₂ D₃ : Wd m) : Good W D₁ D₂ D₃ [] := Or.inl List.nil_infix

theorem core_7_21 {X W X₁ W₁ A' D₁ D₂ D₃ B' : Wd m}
    (e1 : A' ++ D₁ = X ++ W) (e2 : D₂ ++ B' = W ++ FreeGroup.invRev X)
    (hQ : A' ++ D₃ ++ B' = X₁ ++ W₁ ++ FreeGroup.invRev X₁) (hW₁ : CycRed W₁) :
    ∃ P₁ P₂ P₃ : Wd m, W₁ <:+: P₁ ++ P₂ ++ P₃ ∧ (P₁ = D₃ ∨ P₂ = D₃ ∨ P₃ = D₃) ∧
      Good W D₁ D₂ D₃ P₁ ∧ Good W D₁ D₂ D₃ P₂ ∧ Good W D₁ D₂ D₃ P₃ := by
  have pA : A' <+: X ++ W := by rw [← e1]; exact List.prefix_append _ _
  have pX : X <+: X ++ W := List.prefix_append _ _
  have sB : B' <:+ W ++ FreeGroup.invRev X := by rw [← e2]; exact List.suffix_append _ _
  have sX : FreeGroup.invRev X <:+ W ++ FreeGroup.invRev X := List.suffix_append _ _
  rcases Nat.le_total X.length A'.length with hA | hA
  · obtain ⟨W', hW'⟩ := List.prefix_of_prefix_length_le pX pA hA
    rw [← hW', List.append_assoc] at e1
    have e1' := List.append_cancel_left e1
    have gW' : W' <:+: W := ⟨[], D₁, by rw [List.nil_append, e1']⟩
    rcases Nat.le_total X.length B'.length with hB | hB
    ·
      obtain ⟨W'', hW''⟩ := List.suffix_of_suffix_length_le sX sB
        (by rw [FreeGroup.invRev_length]; exact hB)
      rw [← hW'', ← List.append_assoc] at e2
      have e2' := List.append_cancel_right e2
      have gW'' : W'' <:+: W := ⟨D₂, [], by rw [List.append_nil, e2']⟩
      refine ⟨W', D₃, W'', mid_infix (Y := X) (X₁ := X₁) ?_ hW₁, Or.inr (Or.inl rfl),
        Or.inl gW', Or.inr (Or.inl (List.infix_refl _)), Or.inl gW''⟩
      rw [← hQ, ← hW', ← hW'']
      simp only [List.append_assoc]
    ·
      obtain ⟨Xd, hXd⟩ := List.suffix_of_suffix_length_le sB sX
        (by rw [FreeGroup.invRev_length]; exact hB)
      rw [← hXd, ← List.append_assoc] at e2
      have e2' := List.append_cancel_right e2
      have hX : X = FreeGroup.invRev B' ++ FreeGroup.invRev Xd := by
        rw [← FreeGroup.invRev_append, hXd, FreeGroup.invRev_invRev]
      have gXd : FreeGroup.invRev Xd <:+: FreeGroup.invRev D₂ := by
        rw [e2', FreeGroup.invRev_append]
        exact (List.prefix_append _ _).isInfix
      refine ⟨FreeGroup.invRev Xd, W', D₃, mid_infix (Y := FreeGroup.invRev B') (X₁ := X₁) ?_ hW₁,
        Or.inr (Or.inr rfl), Or.inr (Or.inr (Or.inr gXd)), Or.inl gW',
        Or.inr (Or.inl (List.infix_refl _))⟩
      rw [← hQ, ← hW', hX, FreeGroup.invRev_invRev]
      simp only [List.append_assoc]
  · obtain ⟨Xb, hXb⟩ := List.prefix_of_prefix_length_le pA pX hA
    rw [← hXb, List.append_assoc] at e1
    have e1' := List.append_cancel_left e1
    have gXb : FreeGroup.invRev Xb <:+: FreeGroup.invRev D₁ := by
      rw [e1', FreeGroup.invRev_append]
      exact (List.suffix_append _ _).isInfix
    rcases Nat.le_total X.length B'.length with hB | hB
    ·
      obtain ⟨W'', hW''⟩ := List.suffix_of_suffix_length_le sX sB
        (by rw [FreeGroup.invRev_length]; exact hB)
      rw [← hW'', ← List.append_assoc] at e2
      have e2' := List.append_cancel_right e2
      have gW'' : W'' <:+: W := ⟨D₂, [], by rw [List.append_nil, e2']⟩
      refine ⟨D₃, W'', FreeGroup.invRev Xb, mid_infix (Y := A') (X₁ := X₁) ?_ hW₁, Or.inl rfl,
        Or.inr (Or.inl (List.infix_refl _)), Or.inl gW'', Or.inr (Or.inr (Or.inl gXb))⟩
      rw [← hQ, ← hW'', ← hXb, FreeGroup.invRev_append]
      simp only [List.append_assoc]
    ·
      obtain ⟨Xd, hXd⟩ := List.suffix_of_suffix_length_le sB sX
        (by rw [FreeGroup.invRev_length]; exact hB)
      rw [← hXd, ← List.append_assoc] at e2
      have e2' := List.append_cancel_right e2
      have hX : X = FreeGroup.invRev B' ++ FreeGroup.invRev Xd := by
        rw [← FreeGroup.invRev_append, hXd, FreeGroup.invRev_invRev]
      have p1 : A' <+: X := ⟨Xb, hXb⟩
      have p2 : FreeGroup.invRev B' <+: X := ⟨FreeGroup.invRev Xd, hX.symm⟩
      rcases Nat.le_total A'.length (FreeGroup.invRev B').length with h4 | h4
      · obtain ⟨Z, hZ⟩ := List.prefix_of_prefix_length_le p1 p2 h4
        have hB' : B' = FreeGroup.invRev Z ++ FreeGroup.invRev A' := by
          rw [← FreeGroup.invRev_append, hZ, FreeGroup.invRev_invRev]
        have hZXb : Z ++ FreeGroup.invRev Xd = Xb := by
          have h5 : A' ++ (Z ++ FreeGroup.invRev Xd) = A' ++ Xb := by
            rw [← List.append_assoc, hZ, ← hX, hXb]
          exact List.append_cancel_left h5
        have gZ : FreeGroup.invRev Z <:+: FreeGroup.invRev D₁ := by
          refine List.IsInfix.trans ?_ gXb
          rw [← hZXb, FreeGroup.invRev_append]
          exact (List.suffix_append _ _).isInfix
        refine ⟨D₃, FreeGroup.invRev Z, [], mid_infix (Y := A') (X₁ := X₁) ?_ hW₁, Or.inl rfl,
          Or.inr (Or.inl (List.infix_refl _)), Or.inr (Or.inr (Or.inl gZ)), good_nil _ _ _ _⟩
        rw [← hQ, hB']
        simp only [List.append_assoc, List.append_nil]
      · obtain ⟨Z, hZ⟩ := List.prefix_of_prefix_length_le p2 p1 h4
        have hZXd : Z ++ Xb = FreeGroup.invRev Xd := by
          have h5 : FreeGroup.invRev B' ++ (Z ++ Xb) =
              FreeGroup.invRev B' ++ FreeGroup.invRev Xd := by
            rw [← List.append_assoc, hZ, hXb, ← hX]
          exact List.append_cancel_left h5
        have gZ : Z <:+: FreeGroup.invRev D₂ := by
          rw [e2', FreeGroup.invRev_append, ← hZXd]
          exact ⟨[], Xb ++ FreeGroup.invRev W, by simp⟩
        refine ⟨Z, D₃, [], mid_infix (Y := FreeGroup.invRev B') (X₁ := X₁) ?_ hW₁,
          Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr gZ)),
          Or.inr (Or.inl (List.infix_refl _)), good_nil _ _ _ _⟩
        rw [← hQ, ← hZ, FreeGroup.invRev_invRev]
        simp only [List.append_assoc, List.append_nil]

theorem good_free (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) {k : ℕ} (hk : τ ≤ k)
    {W D₁ D₂ D₃ P : Wd m} (hW : Sec72.Free (Rt T (i + 1)) k W)
    (hD₁ : T.Free i D₁) (hD₂ : T.Free i D₂) (hD₃ : T.Free i D₃)
    (hP : Good W D₁ D₂ D₃ P) : Sec72.Free (Rt T (i + 1)) k P := by
  rcases hP with h | h | h | h
  · exact free_infix hW h
  · exact free_mono (free_infix hD₃ h) hk
  · exact free_mono (free_infix (free_invRev (rt_inv T h3) hD₁) h) hk
  · exact free_mono (free_infix (free_invRev (rt_inv T h3) hD₂) h) hk

theorem ih10_sq (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {X W : Wd m}
    (hA : X ++ W ++ FreeGroup.invRev X ∈ T.Can i) (hW : CycRed W) :
    ∃ A' D₁ D₂ D₃ B' : Wd m, T.Tri i D₁ D₂ D₃ ∧ A' ++ D₁ = X ++ W ∧
      D₂ ++ B' = W ++ FreeGroup.invRev X ∧
      T.can i ((X ++ W ++ FreeGroup.invRev X) ++ (X ++ W ++ FreeGroup.invRev X)) =
        A' ++ D₃ ++ B' := by
  have hd := T.ih10 i hi _ _ hA hA
  obtain ⟨e1, e2⟩ := dec_sq hd (T.mem_can_isReduced hi hA) hW
  exact ⟨_, _, _, _, _, hd.1, e1, e2, hd.2.2.2.2⟩

theorem lemma_7_21_pieces (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {X W X₁ W₁ : Wd m}
    (hA : X ++ W ++ FreeGroup.invRev X ∈ T.Can i) (hW : CycRed W)
    (hc : T.can i ((X ++ W ++ FreeGroup.invRev X) ++ (X ++ W ++ FreeGroup.invRev X)) =
      X₁ ++ W₁ ++ FreeGroup.invRev X₁) (hW₁ : CycRed W₁) :
    ∃ D₁ D₂ D₃ P₁ P₂ P₃ : Wd m, T.Tri i D₁ D₂ D₃ ∧ W₁ <:+: P₁ ++ P₂ ++ P₃ ∧
      (P₁ = D₃ ∨ P₂ = D₃ ∨ P₃ = D₃) ∧
      Good W D₁ D₂ D₃ P₁ ∧ Good W D₁ D₂ D₃ P₂ ∧ Good W D₁ D₂ D₃ P₃ := by
  obtain ⟨A', D₁, D₂, D₃, B', tri, e1, e2, e3⟩ := ih10_sq T hi hA hW
  obtain ⟨P₁, P₂, P₃, h1, h2, h3, h4, h5⟩ := core_7_21 e1 e2 (e3.symm.trans hc) hW₁
  exact ⟨D₁, D₂, D₃, P₁, P₂, P₃, tri, h1, h2, h3, h4, h5⟩

theorem lemma_7_23 (T : Tower m n τ δ R) (h11 : T.H11) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i + 1)) (hS : T.SideFree i) {X W u b : Wd m}
    (hA : X ++ W ++ FreeGroup.invRev X ∈ T.Can i) (hW : CycRed W)
    (hb : b ∈ Rt T (i + 1)) (hu : FracPower b u) (hlen : 3 * τ * b.length ≤ u.length)
    (hin : u <:+: W) :
    ∃ D₁ D₂ D₃ M : Wd m, T.Tri i D₁ D₂ D₃ ∧ W = D₂ ++ M ++ D₁ ∧ M ≠ [] ∧
      T.cls i (M ++ D₃) = (T.cls i D₂)⁻¹ * T.cls i W * T.cls i D₂ ∧
      ∀ N, 1 ≤ N → T.can i (List.replicate N (X ++ W ++ FreeGroup.invRev X)).flatten =
        X ++ D₂ ++ (List.replicate (N - 1) (M ++ D₃)).flatten ++ M ++ D₁ ++
          FreeGroup.invRev X := by
  obtain ⟨A', D₁, D₂, D₃, B', tri, e1, e2, e3⟩ := ih10_sq T hi hA hW
  obtain ⟨f1, f2, f3⟩ := hS D₁ D₂ D₃ tri
  have bD₁ := Sec72.Free.bnd (rt_rot T h3) hb ((tfree_iff T i D₁).mp f1)
  have bD₂ := Sec72.Free.bnd (rt_rot T h3) hb ((tfree_iff T i D₂).mp f2)
  obtain ⟨t, ht⟩ : ∃ t, t = τ * b.length := ⟨_, rfl⟩
  rw [← ht] at bD₁ bD₂
  have hlen' : 3 * t ≤ u.length := by rw [ht, ← Nat.mul_assoc]; exact hlen
  have sD₁ : D₁ <:+ X ++ W := by rw [← e1]; exact List.suffix_append _ _
  have sW : W <:+ X ++ W := List.suffix_append _ _
  have hD₁W : D₁.length ≤ W.length := by
    by_contra hc
    have hWD := List.suffix_of_suffix_length_le sW sD₁ (by omega)
    have := bD₁ u (hin.trans hWD.isInfix) hu
    omega
  obtain ⟨W', hW'⟩ := List.suffix_of_suffix_length_le sD₁ sW hD₁W
  have pD₂ : D₂ <+: W ++ FreeGroup.invRev X := by rw [← e2]; exact List.prefix_append _ _
  have pW : W <+: W ++ FreeGroup.invRev X := List.prefix_append _ _
  have hD₂W : D₂.length ≤ W.length := by
    by_contra hc
    have hWD := List.prefix_of_prefix_length_le pW pD₂ (by omega)
    have := bD₂ u (hin.trans hWD.isInfix) hu
    omega
  obtain ⟨W'', hW''⟩ := List.prefix_of_prefix_length_le pD₂ pW hD₂W
  have p1 : D₂ <+: W := ⟨W'', hW''⟩
  have p2 : W' <+: W := ⟨D₁, hW'⟩
  have hD₂W' : D₂.length ≤ W'.length := by
    by_contra hc
    obtain ⟨E, hE⟩ := List.prefix_of_prefix_length_le p2 p1 (by omega)
    have hD₁' : E ++ W'' = D₁ := by
      have h5 : W' ++ (E ++ W'') = W' ++ D₁ := by rw [← List.append_assoc, hE, hW'', hW']
      exact List.append_cancel_left h5
    rw [← hW''] at hin
    obtain ⟨v₁, v₂, hv, hv₁, hv₂⟩ := infix_append_split hin
    have l1 := bD₂ v₁ hv₁ (S44.frac_infix hu ⟨[], v₂, by rw [hv, List.nil_append]⟩)
    have l2 := bD₁ v₂ (hv₂.trans ⟨E, [], by rw [List.append_nil, hD₁']⟩)
      (S44.frac_infix hu ⟨v₁, [], by rw [hv, List.append_nil]⟩)
    have := congrArg List.length hv
    rw [List.length_append] at this
    omega
  obtain ⟨M, hM⟩ := List.prefix_of_prefix_length_le p1 p2 hD₂W'
  have hWdec : W = D₂ ++ M ++ D₁ := by rw [hM, hW']
  have hin' := hin
  rw [hWdec] at hin'
  obtain ⟨v₁, v₂, v₃, hv, hv₁, hv₂, hv₃⟩ := infix_append3_split hin'
  have l1 := bD₂ v₁ hv₁ (S44.frac_infix hu ⟨[], v₂ ++ v₃, by rw [hv]; simp⟩)
  have l3 := bD₁ v₃ hv₃ (S44.frac_infix hu ⟨v₁ ++ v₂, [], by rw [hv]; simp⟩)
  have lu := congrArg List.length hv
  simp only [List.length_append] at lu
  have hb' := T.root_facts h3 hb
  have hv₂len : τ * b.length ≤ v₂.length := by rw [← ht]; omega
  obtain ⟨j, hj⟩ := S44.rot_pow_prefix hb'.1 (S44.frac_infix hu ⟨v₁, v₃, hv.symm⟩) hv₂len
  have hMne : M ≠ [] := by
    intro e
    rw [e] at hv₂
    have := hv₂.length_le
    rw [List.length_nil] at this
    omega
  obtain ⟨M₀, M'', hM₀⟩ : (List.replicate τ (b.rotate j)).flatten <:+: M :=
    hj.isInfix.trans hv₂
  have ha := T.root_facts h3 (rt_rot T h3 b hb j)
  have hA'e : A' = X ++ D₂ ++ M := by
    have h5 : A' ++ D₁ = (X ++ D₂ ++ M) ++ D₁ := by rw [e1, hWdec]; simp only [List.append_assoc]
    exact List.append_cancel_right h5
  have hB'e : B' = M ++ D₁ ++ FreeGroup.invRev X := by
    have h5 : D₂ ++ B' = D₂ ++ (M ++ D₁ ++ FreeGroup.invRev X) := by
      rw [e2, hWdec]; simp only [List.append_assoc]
    exact List.append_cancel_left h5
  refine ⟨D₁, D₂, D₃, M, tri, hWdec, hMne, ?_, ?_⟩
  · have hc := T.triAt_cls tri
    rw [T.cls_append, ← hc, hWdec, T.cls_append, T.cls_append]
    group
  obtain ⟨aτ, haτ⟩ : ∃ aτ, aτ = (List.replicate τ (b.rotate j)).flatten := ⟨_, rfl⟩
  rw [← haτ] at hM₀
  subst hM₀
  have hcan : T.can i (((X ++ D₂ ++ M₀) ++ (List.replicate τ (b.rotate j)).flatten ++ M'' ++ D₁ ++
      FreeGroup.invRev X) ++ (FreeGroup.invRev (FreeGroup.invRev X) ++ D₂ ++
      (M₀ ++ aτ ++ M'' ++ D₁ ++ FreeGroup.invRev X))) =
      (X ++ D₂ ++ M₀) ++ (List.replicate τ (b.rotate j)).flatten ++ M'' ++ D₃ ++
        (M₀ ++ aτ ++ M'' ++ D₁ ++ FreeGroup.invRev X) := by
    rw [← haτ, FreeGroup.invRev_invRev]
    have eA : (X ++ D₂ ++ M₀) ++ aτ ++ M'' ++ D₁ ++ FreeGroup.invRev X ++
        (X ++ D₂ ++ (M₀ ++ aτ ++ M'' ++ D₁ ++ FreeGroup.invRev X)) =
        (X ++ W ++ FreeGroup.invRev X) ++ (X ++ W ++ FreeGroup.invRev X) := by
      rw [hWdec]; simp only [List.append_assoc]
    rw [eA, e3, hA'e, hB'e]
    simp only [List.append_assoc]
  intro N hN
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction N' with
  | zero =>
    rw [zero_add, S41.pow_one, T.ih6 i hi _ hA, hWdec]
    simp
  | succ N' ih =>
    rw [Sec72.flatten_replicate_succ, ← T.can_append_left hi, ih (by omega)]
    have hA₂ : (X ++ D₂ ++ (List.replicate N' (M₀ ++ aτ ++ M'' ++ D₃)).flatten ++ M₀) ++
        (List.replicate τ (b.rotate j)).flatten ++ M'' ++ D₁ ++ FreeGroup.invRev X ∈ T.Can i := by
      have := T.can_mem i hi (List.replicate (N' + 1) (X ++ W ++ FreeGroup.invRev X)).flatten
      rw [ih (by omega)] at this
      rw [← haτ]
      simp only [List.append_assoc] at this ⊢
      exact this
    have key := Tower.cor_3_9_left T h11 hi ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 hcan hA₂
    rw [FreeGroup.invRev_invRev, ← haτ] at key
    have e4 : X ++ D₂ ++ (List.replicate N' (M₀ ++ aτ ++ M'' ++ D₃)).flatten ++
        (M₀ ++ aτ ++ M'') ++ D₁ ++ FreeGroup.invRev X ++ (X ++ W ++ FreeGroup.invRev X) =
        X ++ D₂ ++ (List.replicate N' (M₀ ++ aτ ++ M'' ++ D₃)).flatten ++ M₀ ++ aτ ++ M'' ++
          D₁ ++ FreeGroup.invRev X ++
          (X ++ D₂ ++ (M₀ ++ aτ ++ M'' ++ D₁ ++ FreeGroup.invRev X)) := by
      rw [hWdec]; simp only [List.append_assoc]
    rw [e4, key, Sec72.flatten_replicate_succ]
    simp only [List.append_assoc]

theorem mk_pow_flatten (c : Wd m) (s : ℕ) :
    FreeGroup.mk (List.replicate s c).flatten = FreeGroup.mk c ^ s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, ih, pow_succ']

theorem not_rel_of_conj (T : Tower m n τ δ R) {i : ℕ} {X W A At : Wd m}
    (hAdef : A = X ++ W ++ FreeGroup.invRev X)
    (hconj : ∃ g : FreeGroup (Fin m), g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
      relN T.Rel i)
    (hWn : FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1)) :
    FreeGroup.mk At ^ n ∉ relN T.Rel (i + 1) := by
  intro hAt
  obtain ⟨g, hg⟩ := hconj
  have hg' : g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ T.N (i + 1) :=
    T.N_mono (Nat.le_succ i) hg
  have hAt' : FreeGroup.mk At ^ n ∈ T.N (i + 1) := hAt
  apply hWn
  show FreeGroup.mk W ^ n ∈ T.N (i + 1)
  have hmkA : FreeGroup.mk A = FreeGroup.mk X * FreeGroup.mk W * (FreeGroup.mk X)⁻¹ := by
    rw [hAdef, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]
  set π := QuotientGroup.mk' (T.N (i + 1)) with hπ
  have h1 : π (g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hg'
  have h2 : π (FreeGroup.mk At ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr hAt'
  rw [map_mul, map_inv] at h1
  have h3 : π (FreeGroup.mk At) = π (g * FreeGroup.mk X) * π (FreeGroup.mk W) *
      (π (g * FreeGroup.mk X))⁻¹ := by
    rw [← mul_inv_eq_one.mp h1, hmkA]
    simp only [map_mul, map_inv]
    group
  rw [map_pow, h3, conj_pow, conj_eq_one_iff] at h2
  rw [← map_pow] at h2
  exact (QuotientGroup.eq_one_iff _).mp h2

theorem can_pow_can (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (B : Wd m) :
    ∀ N, T.can i (List.replicate N B).flatten = T.can i (List.replicate N (T.can i B)).flatten := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Sec72.flatten_replicate_succ, Sec72.flatten_replicate_succ, ← T.can_append_can hi, ih,
      ← T.can_can hi B, T.can_append_can hi, T.can_can hi B]

theorem lemma_7_24_free (T : Tower m n τ δ R) (h11 : T.H11) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i + 1)) (hS : T.SideFree i) {X W : Wd m}
    (hA : X ++ W ++ FreeGroup.invRev X ∈ T.Can i)
    (hWf : FreeOf n T.Rel (3 * τ) (i + 1) W) (hWn : FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1))
    {γ : ℕ} {Tw S At : Wd m}
    (hcan : ∀ K, γ ≤ K → T.can i (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
      Tw ++ (List.replicate (K - γ) At).flatten ++ S)
    (hconj : ∃ g : FreeGroup (Fin m), g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ *
      (FreeGroup.mk At)⁻¹ ∈ relN T.Rel i) :
    ∀ N, 1 ≤ N → FreeOf n T.Rel (11 * τ + 1) (i + 1) (List.replicate N At).flatten := by
  classical
  obtain ⟨A, hAdef⟩ : ∃ A, A = X ++ W ++ FreeGroup.invRev X := ⟨_, rfl⟩
  rw [← hAdef] at hA hcan hconj
  have hAtn := not_rel_of_conj T hAdef hconj hWn
  have hroot : ∀ (c : Wd m) (s : ℕ), c ∈ Rt T (i + 1) → At ≠ (List.replicate s c).flatten := by
    intro c s hc e
    apply hAtn
    rw [e, mk_pow_flatten, ← pow_mul, mul_comm, pow_mul, ← mk_pow_flatten]
    apply Subgroup.pow_mem
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨i + 1, le_refl _, hc⟩)
  have hAt_ne : At ≠ [] := by
    intro e
    apply hAtn
    rw [e]
    show (1 : FreeGroup (Fin m)) ^ n ∈ _
    rw [one_pow]
    exact Subgroup.one_mem _
  have hℓ : 0 < At.length := List.length_pos_iff.mpr hAt_ne
  have hprim := rt_prim T h3
  have hrot := rt_rot T h3
  intro N₁ _
  have hred : FreeGroup.IsReduced (List.replicate N₁ At).flatten := by
    have h := T.mem_can_isReduced hi (T.can_mem i hi (List.replicate (γ + N₁) A).flatten)
    rw [hcan _ (by omega), show γ + N₁ - γ = N₁ by omega] at h
    exact h.infix ⟨Tw, S, rfl⟩
  refine ⟨hred, ?_⟩
  obtain ⟨As, hAsdef⟩ : ∃ As : ℕ → Wd m, ∀ s, As s = T.can i (List.replicate (2 ^ s) A).flatten :=
    ⟨_, fun _ => rfl⟩
  have hAs_mem : ∀ s, As s ∈ T.Can i := fun s => by rw [hAsdef]; exact T.can_mem i hi _
  have hAs_succ : ∀ s, T.can i (As s ++ As s) = As (s + 1) := by
    intro s
    rw [hAsdef, hAsdef, T.can_append_can hi, ← flatten_replicate_add, pow_succ, Nat.mul_two]
  have hAs0 : As 0 = A := by rw [hAsdef, pow_zero, S41.pow_one, T.ih6 i hi A hA]
  have hpowt : ∀ t N, T.can i (List.replicate (N * 2 ^ t) A).flatten =
      T.can i (List.replicate N (As t)).flatten := by
    intro t N
    rw [← S41.pow_mul, can_pow_can T hi, hAsdef]
  have hdec : ∀ s, ∃ Xs Ws : Wd m, As s = Xs ++ Ws ++ FreeGroup.invRev Xs ∧ CycRed Ws :=
    fun s => exists_conj_decomp (T.mem_can_isReduced hi (hAs_mem s))
  choose Xs Ws hXW hWs using hdec
  by_cases hall : ∀ s, Sec72.Free (Rt T (i + 1)) (3 * τ) (Ws s)
  ·
    intro b hb hin
    obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = At.length := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L, L = N₁ + 3 + 2 * (Tw.length + S.length) := ⟨_, rfl⟩
    have hK : γ + L < 2 ^ (γ + L) := Nat.lt_two_pow_self
    have e := hcan (2 ^ (γ + L)) (by omega)
    rw [← hAsdef, hXW] at e
    have hr : FreeGroup.IsReduced (Xs (γ + L) ++ Ws (γ + L) ++ FreeGroup.invRev (Xs (γ + L))) := by
      rw [← hXW]; exact T.mem_can_isReduced hi (hAs_mem _)
    have hbd := conj_block_bound hAt_ne hr e
    obtain ⟨z, hz1, hz2, hz3⟩ := common_infix e
    have hl := congrArg List.length e
    simp only [List.length_append, FreeGroup.invRev_length, length_flatten_replicate] at hl
    rw [← hℓdef] at hl hbd
    obtain ⟨K', hK'⟩ : ∃ K', K' = 2 ^ (γ + L) - γ := ⟨_, rfl⟩
    rw [← hK'] at hl hz2
    have m1 : L * ℓ ≤ K' * ℓ := Nat.mul_le_mul_right _ (by omega)
    have m2 : L * ℓ = (N₁ + 1) * ℓ + 2 * ℓ + 2 * (Tw.length + S.length) * ℓ := by rw [hL]; ring
    have m3 : 2 * (Tw.length + S.length) ≤ 2 * (Tw.length + S.length) * ℓ :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hzl : (N₁ + 1) * At.length ≤ z.length := by rw [← hℓdef]; omega
    have h1 := pow_infix_of_long hAt_ne hz2 hzl
    exact hall (γ + L) b hb ((TowerFull.pow_prefix_le (by omega)).isInfix.trans
      ((hin.trans h1).trans hz1))
  ·
    push_neg at hall
    obtain ⟨t, ht⟩ : ∃ t, t = Nat.find hall := ⟨_, rfl⟩
    have htspec : ¬ Sec72.Free (Rt T (i + 1)) (3 * τ) (Ws t) := by rw [ht]; exact Nat.find_spec hall
    have hW0 : Sec72.Free (Rt T (i + 1)) (3 * τ) (Ws 0) := by
      have e : X ++ W ++ FreeGroup.invRev X = Xs 0 ++ Ws 0 ++ FreeGroup.invRev (Xs 0) := by
        rw [← hXW, hAs0, hAdef]
      exact free_infix hWf.2 (mid_infix e (hWs 0))
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := by
      rcases t with _ | t'
      · exact absurd hW0 htspec
      · exact ⟨t', rfl⟩
    have hfree' : Sec72.Free (Rt T (i + 1)) (3 * τ) (Ws t') := by
      by_contra hc
      have := Nat.find_min' hall hc
      omega
    obtain ⟨b, hb, hbin⟩ : ∃ b ∈ Rt T (i + 1), (List.replicate (3 * τ) b).flatten <:+: Ws (t' + 1) := by
      unfold Sec72.Free at htspec
      push_neg at htspec
      exact htspec
    have hAt' : Xs (t' + 1) ++ Ws (t' + 1) ++ FreeGroup.invRev (Xs (t' + 1)) ∈ T.Can i := by
      rw [← hXW]; exact hAs_mem _
    obtain ⟨D₁, D₂, D₃, M, tri, hWdec, hMne, -, hpow⟩ := lemma_7_23 T h11 hi h3 hS hAt'
      (hWs _) hb ⟨3 * τ, List.infix_refl _⟩ (by rw [length_flatten_replicate]) hbin
    have hAt'' : Xs t' ++ Ws t' ++ FreeGroup.invRev (Xs t') ∈ T.Can i := by
      rw [← hXW]; exact hAs_mem _
    have hc : T.can i ((Xs t' ++ Ws t' ++ FreeGroup.invRev (Xs t')) ++
        (Xs t' ++ Ws t' ++ FreeGroup.invRev (Xs t'))) =
        Xs (t' + 1) ++ Ws (t' + 1) ++ FreeGroup.invRev (Xs (t' + 1)) := by
      rw [← hXW, ← hXW, hAs_succ]
    obtain ⟨D₁', D₂', D₃', P₁, P₂, P₃, tri', hWt, hD3, g1, g2, g3⟩ :=
      lemma_7_21_pieces T hi hAt'' (hWs t') hc (hWs _)
    obtain ⟨f1', f2', f3'⟩ := hS D₁' D₂' D₃' tri'
    obtain ⟨-, -, f3⟩ := hS D₁ D₂ D₃ tri
    have hMW : M <:+: P₁ ++ P₂ ++ P₃ := (show M <:+: Ws (t' + 1) from
      ⟨D₂, D₁, by rw [hWdec]⟩).trans hWt
    obtain ⟨M₁, M₂, M₃, hMe, hM₁, hM₂, hM₃⟩ := infix_append3_split hMW
    have fP : ∀ P, Good (Ws t') D₁' D₂' D₃' P → Sec72.Free (Rt T (i + 1)) (3 * τ) P :=
      fun P g => good_free T h3 (by omega) hfree' f1' f2' f3' g
    have fM₁ := free_infix (fP _ g1) hM₁
    have fM₂ := free_infix (fP _ g2) hM₂
    have fM₃ := free_infix (fP _ g3) hM₃
    have fD₃ : Sec72.Free (Rt T (i + 1)) τ D₃ := f3
    have fD₃' : Sec72.Free (Rt T (i + 1)) τ D₃' := f3'
    intro b' hb' hin'
    obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = At.length := ⟨_, rfl⟩
    obtain ⟨N, hN⟩ : ∃ N, N = γ + 2 + (N₁ + 1) * ℓ + Tw.length + S.length := ⟨_, rfl⟩
    have h2t : 1 ≤ 2 ^ (t' + 1) := Nat.one_le_two_pow
    have hNK : N ≤ N * 2 ^ (t' + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have e := hcan (N * 2 ^ (t' + 1)) (by omega)
    rw [hpowt, hXW, hpow N (by omega)] at e
    have e' : (Xs (t' + 1) ++ D₂) ++ (List.replicate (N - 1) (M ++ D₃)).flatten ++
        (M ++ D₁ ++ FreeGroup.invRev (Xs (t' + 1))) =
        Tw ++ (List.replicate (N * 2 ^ (t' + 1) - γ) At).flatten ++ S := by
      rw [← e]; simp only [List.append_assoc]
    obtain ⟨z, hz1, hz2, hz3⟩ := common_infix e'
    have hMl : 1 ≤ (M ++ D₃).length := by
      rw [List.length_append]
      have := List.length_pos_iff.mpr hMne
      omega
    have m1 : (N - 1) * 1 ≤ (N - 1) * (M ++ D₃).length := Nat.mul_le_mul_left _ hMl
    rw [length_flatten_replicate] at hz3
    have hzl : (N₁ + 1) * At.length ≤ z.length := by rw [← hℓdef]; omega
    have h1 := pow_infix_of_long hAt_ne hz2 hzl
    have hu'z : (List.replicate (11 * τ + 1) b').flatten <:+: z := hin'.trans h1
    have hocc : (List.replicate (11 * τ + 1) b').flatten <:+:
        (List.replicate (N - 1) (M₁ ++ M₂ ++ M₃ ++ D₃)).flatten := by
      rw [← hMe]; exact hu'z.trans hz1
    have h722 : ∃ c s, b'.rotate c ∈ Rt T (i + 1) ∧
        M₁ ++ M₂ ++ M₃ ++ D₃ = (List.replicate s (b'.rotate c)).flatten := by
      rcases hD3 with h | h | h
      · rw [h] at hM₁
        exact Sec72.lemma_7_22_gen hprim hrot (free_infix fD₃' hM₁) fM₂ fM₃ fD₃
          (K := 11 * τ) (by omega) (by omega) (by omega) (by omega) hb'
          ⟨_, List.infix_refl _⟩ (by rw [length_flatten_replicate]) hocc
      · rw [h] at hM₂
        exact Sec72.lemma_7_22_gen hprim hrot fM₁ (free_infix fD₃' hM₂) fM₃ fD₃
          (K := 11 * τ) (by omega) (by omega) (by omega) (by omega) hb'
          ⟨_, List.infix_refl _⟩ (by rw [length_flatten_replicate]) hocc
      · rw [h] at hM₃
        exact Sec72.lemma_7_22_gen hprim hrot fM₁ fM₂ (free_infix fD₃' hM₃) fD₃
          (K := 11 * τ) (by omega) (by omega) (by omega) (by omega) hb'
          ⟨_, List.infix_refl _⟩ (by rw [length_flatten_replicate]) hocc
    obtain ⟨c, s, hac, hpw⟩ := h722
    have hza : FracPower (b'.rotate c) z := by
      refine ⟨(N - 1) * s, ?_⟩
      rw [← S41.pow_mul, ← hpw, ← hMe]
      exact hz1
    have hlb : b'.length ≤ (List.replicate N₁ At).flatten.length := by
      have := hin'.length_le
      rw [length_flatten_replicate] at this
      have : 1 * b'.length ≤ (11 * τ + 1) * b'.length := Nat.mul_le_mul_right _ (by omega)
      rw [length_flatten_replicate] at *
      omega
    rw [length_flatten_replicate] at hlb
    have m2 : (N₁ + 1) * At.length = N₁ * At.length + At.length := by ring
    obtain ⟨c', s', hpw'⟩ := fw_power (hprim _ hac) hAt_ne hza hz2
      (by rw [List.length_rotate]; omega)
    exact hroot _ s' (hrot _ hac c') hpw'

theorem infix3_cases {α : Type*} {u A B C : List α} (h : u <:+: A ++ B ++ C) :
    u <:+: A ++ B ∨ u <:+: B ++ C ∨ ∃ u₁ u₃, u = u₁ ++ B ++ u₃ ∧ u₁ <:+ A ∧ u₃ <+: C := by
  obtain ⟨s, t, hst⟩ := h
  have pS : s <+: A ++ B ++ C := by rw [← hst, List.append_assoc]; exact List.prefix_append _ _
  have pA : A <+: A ++ B ++ C := by rw [List.append_assoc]; exact List.prefix_append _ _
  rcases Nat.le_total A.length s.length with h1 | h1
  · obtain ⟨s', hs'⟩ := List.prefix_of_prefix_length_le pA pS h1
    right; left
    refine ⟨s', t, ?_⟩
    rw [← hs'] at hst
    simp only [List.append_assoc] at hst
    have := List.append_cancel_left hst
    rw [← this]; simp only [List.append_assoc]
  · have pSU : s ++ u <+: A ++ B ++ C := by rw [← hst]; exact List.prefix_append _ _
    have pAB : A ++ B <+: A ++ B ++ C := List.prefix_append _ _
    rcases Nat.le_total (s ++ u).length (A ++ B).length with h2 | h2
    · left
      obtain ⟨t', ht'⟩ := List.prefix_of_prefix_length_le pSU pAB h2
      exact ⟨s, t', ht'⟩
    · right; right
      obtain ⟨u₁, hu₁⟩ := List.prefix_of_prefix_length_le pS pA h1
      rw [← hu₁] at hst
      simp only [List.append_assoc] at hst
      have h3 := List.append_cancel_left hst
      have q1 : u₁ ++ B <+: u ++ t := by rw [h3, ← List.append_assoc]; exact List.prefix_append _ _
      have q2 : u <+: u ++ t := List.prefix_append _ _
      have l2 : (u₁ ++ B).length ≤ u.length := by
        have e1 := congrArg List.length hu₁
        simp only [List.length_append] at e1 h2 ⊢
        omega
      obtain ⟨u₃, hu₃⟩ := List.prefix_of_prefix_length_le q1 q2 l2
      refine ⟨u₁, u₃, hu₃.symm, ⟨s, hu₁⟩, ⟨t, ?_⟩⟩
      rw [← hu₃] at h3
      simp only [List.append_assoc] at h3
      have := List.append_cancel_left (List.append_cancel_left h3)
      exact this

theorem prefix_pow_split {α : Type*} {ρ Rr E G : List α} {N t : ℕ} (ht : t ≤ N)
    (e : (List.replicate N ρ).flatten ++ Rr = E ++ G)
    (hfree : ¬ (List.replicate t ρ).flatten <:+: E) :
    ∃ V, E ++ V = (List.replicate t ρ).flatten ∧
      G = V ++ (List.replicate (N - t) ρ).flatten ++ Rr := by
  obtain ⟨q, rfl⟩ : ∃ q, N = t + q := ⟨N - t, by omega⟩
  rw [Nat.add_sub_cancel_left]
  rw [flatten_replicate_add, List.append_assoc] at e
  have p1 : (List.replicate t ρ).flatten <+: E ++ G := by rw [← e]; exact List.prefix_append _ _
  have p2 : E <+: E ++ G := List.prefix_append _ _
  rcases Nat.lt_or_ge E.length (List.replicate t ρ).flatten.length with hlt | hge
  · obtain ⟨V, hV⟩ := List.prefix_of_prefix_length_le p2 p1 (Nat.le_of_lt hlt)
    refine ⟨V, hV, ?_⟩
    rw [← hV, List.append_assoc] at e
    rw [← List.append_cancel_left e, List.append_assoc]
  · exact absurd (List.prefix_of_prefix_length_le p1 p2 hge).isInfix hfree

theorem rp_add {α : Type*} (ρ : List α) (a b : ℕ) :
    (List.replicate (a + b) ρ).flatten =
      (List.replicate a ρ).flatten ++ (List.replicate b ρ).flatten :=
  flatten_replicate_add a b ρ

theorem lemma_7_24_can (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hτ : 2 ≤ τ) (hn : 34 * τ + 6 ≤ n) {X W : Wd m}
    (hWn : FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1))
    {γ : ℕ} {Tw S At : Wd m}
    (hcan : ∀ K, γ ≤ K → T.can i (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
      Tw ++ (List.replicate (K - γ) At).flatten ++ S)
    (hconj : ∃ g : FreeGroup (Fin m), g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ *
      (FreeGroup.mk At)⁻¹ ∈ relN T.Rel i)
    (hfree : ∀ N, 1 ≤ N → FreeOf n T.Rel (11 * τ + 1) (i + 1) (List.replicate N At).flatten) :
    ∃ (γ' : ℕ) (Tw' S' : Wd m), ∀ K, γ' ≤ K →
      T.can (i + 1) (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
        Tw' ++ (List.replicate (K - γ') At).flatten ++ S' := by
  classical
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  obtain ⟨A, hAdef⟩ : ∃ A, A = X ++ W ++ FreeGroup.invRev X := ⟨_, rfl⟩
  rw [← hAdef] at hcan hconj ⊢
  have hAtn := not_rel_of_conj T hAdef hconj hWn
  have hAt_ne : At ≠ [] := by
    intro e
    apply hAtn
    rw [e]
    show (1 : FreeGroup (Fin m)) ^ n ∈ _
    rw [one_pow]
    exact Subgroup.one_mem _
  obtain ⟨ρ, k, hρ, hk, hAtρ⟩ := S41.exists_primitive_root _ At (le_refl _) hAt_ne
  have hpowk : ∀ L, (List.replicate L At).flatten = (List.replicate (L * k) ρ).flatten := by
    intro L; rw [hAtρ, S41.pow_mul]
  have hρl : 0 < ρ.length := hρ.length_pos
  have hρne : ρ ≠ [] := List.length_pos_iff.mp hρl
  have hroot : ∀ (c : Wd m) (s : ℕ), c ∈ Rt T (i + 1) → At ≠ (List.replicate s c).flatten := by
    intro c s hc e
    apply hAtn
    rw [e, mk_pow_flatten, ← pow_mul, mul_comm, pow_mul, ← mk_pow_flatten]
    apply Subgroup.pow_mem
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨i + 1, le_refl _, hc⟩)
  have hρrel : ∀ j, j ≤ i + 1 → (List.replicate n ρ).flatten ∉ T.Rel j := by
    intro j hj hmem
    apply hAtn
    rw [hAtρ, mk_pow_flatten, ← pow_mul, mul_comm, pow_mul, ← mk_pow_flatten]
    apply Subgroup.pow_mem
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨j, hj, hmem⟩)
  have hρρ : FreeGroup.IsReduced (ρ ++ ρ) := by
    have h := T.mem_can_isReduced hi (T.can_mem i hi (List.replicate (γ + 2) A).flatten)
    rw [hcan _ (by omega), show γ + 2 - γ = 2 by omega, hpowk] at h
    apply h.infix
    rw [← S41.pow_two]
    exact ((TowerFull.pow_prefix_le (by omega)).isInfix).trans ⟨Tw, S, rfl⟩
  have hρfree : ∀ (D : Wd m) (κ : ℕ), FreeMod n T.Rel τ κ D → κ ≤ i + 1 →
      ¬ (List.replicate τ ρ).flatten <:+: D :=
    fun D κ hD hκ => hD.2 ρ hρ (fun j _ hj => hρrel j (by omega))
  have hS0 : T.SideFree i := T.sideFree_zero i h3
  have hK0 := hcan (γ + 3 * τ) (by omega)
  rw [show γ + 3 * τ - γ = 3 * τ by omega, hpowk] at hK0
  have hmemK0 : Tw ++ (List.replicate (3 * τ * k) ρ).flatten ++ S ∈ T.Can i := by
    rw [← hK0]; exact T.can_mem i hi _
  have hpre : Tw ++ (List.replicate (3 * τ) ρ).flatten <+:
      Tw ++ (List.replicate (3 * τ * k) ρ).flatten ++ S := by
    rw [List.append_assoc, List.prefix_append_right_inj]
    exact (TowerFull.pow_prefix_le (Nat.le_mul_of_pos_right _ hk)).trans (List.prefix_append _ _)
  obtain ⟨A₁', D₁, D₃, tri, e1, e2⟩ := h12 i hi _ _ hmemK0 hpre
  obtain ⟨P, hP, hA₁'⟩ := suffix_pow_split (N := 3 * τ) (t := τ) (by omega) e1
    (hρfree D₁ (i + 0) tri.1 (by omega))
  rw [show 3 * τ - τ = 2 * τ by omega] at hA₁'
  have hG : T.can i (Tw ++ (List.replicate (3 * τ) ρ).flatten) =
      Tw ++ ((List.replicate (2 * τ) ρ).flatten ++ P ++ D₃) := by
    rw [e2, hA₁']; simp only [List.append_assoc]
  have hGmem : Tw ++ ((List.replicate (2 * τ) ρ).flatten ++ P ++ D₃) ∈ T.Can i := by
    rw [← hG]; exact T.can_mem i hi _
  obtain ⟨E₂, E₃, G', tri2, e3, e4⟩ := T.ih12_suffix h7 h12 (i := i) (by rw [Nat.add_zero]; exact hi)
    hGmem (List.suffix_append _ _)
  obtain ⟨V, hV, hG'⟩ := prefix_pow_split (N := 2 * τ) (t := τ) (Rr := P ++ D₃) (by omega)
    (by rw [← List.append_assoc]; exact e3) (hρfree E₂ (i + 0) tri2.2.1 (by omega))
  rw [show 2 * τ - τ = τ by omega] at hG'
  have hcls : T.cls i ((List.replicate (2 * τ) ρ).flatten ++ P ++ D₃) =
      T.cls i (List.replicate (3 * τ) ρ).flatten := by
    have hc := T.triAt_cls tri
    rw [T.cls_nil, mul_one] at hc
    rw [T.cls_append, T.cls_append, ← hc, mul_assoc, ← T.cls_append i P D₁, hP, ← T.cls_append,
      ← rp_add, show 2 * τ + τ = 3 * τ by omega]
  have hZ : T.can i (List.replicate (3 * τ) ρ).flatten =
      (E₃ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₃) := by
    rw [← (T.cls_eq_iff hi).mp hcls, e4, hG']; simp only [List.append_assoc]
  obtain ⟨-, -, fE₃⟩ := hS0 [] E₂ E₃ tri2
  obtain ⟨-, -, fD₃⟩ := hS0 D₁ [] D₃ tri
  have hPi : V ++ (List.replicate τ ρ).flatten ++ P <:+: (List.replicate (3 * τ) At).flatten := by
    have e5 : (List.replicate (3 * τ) ρ).flatten =
        E₂ ++ (V ++ (List.replicate τ ρ).flatten ++ P) ++ D₁ := by
      rw [show E₂ ++ (V ++ (List.replicate τ ρ).flatten ++ P) ++ D₁ =
          (E₂ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₁) by simp only [List.append_assoc],
        hV, hP, ← rp_add, ← rp_add, show τ + τ + τ = 3 * τ by omega]
    rw [hpowk]
    refine List.IsInfix.trans ⟨E₂, D₁, e5.symm⟩ ?_
    exact (TowerFull.pow_prefix_le (Nat.le_mul_of_pos_right _ hk)).isInfix
  have fPi : Sec72.Free (Rt T (i + 1)) (11 * τ + 1) (V ++ (List.replicate τ ρ).flatten ++ P) :=
    free_infix (hfree (3 * τ) (by omega)).2 hPi
  have hZmem_i : (E₃ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₃) ∈ T.Can i := by
    rw [← hZ]; exact T.can_mem i hi _
  have hZmem : (E₃ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₃) ∈ T.Can (i + 1) := by
    apply T.ih4 i hi1 _ hZmem_i
    intro a u ha hu hin
    have e6 : (E₃ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₃) =
        E₃ ++ (V ++ (List.replicate τ ρ).flatten ++ P) ++ D₃ := by simp only [List.append_assoc]
    rw [e6] at hin
    have bE := Sec72.Free.bnd (rt_rot T h3) ha ((tfree_iff T i E₃).mp fE₃)
    have bPi := Sec72.Free.bnd (rt_rot T h3) ha fPi
    have bD := Sec72.Free.bnd (rt_rot T h3) ha ((tfree_iff T i D₃).mp fD₃)
    have m1 : (34 * τ + 6) * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hn
    have m2 : (34 * τ + 6) * a.length = 2 * (τ * a.length) + 2 * ((11 * τ + 1) * a.length) +
        (10 * τ + 4) * a.length := by ring
    suffices hu12 : u.length < τ * a.length + (11 * τ + 1) * a.length by omega
    rcases infix3_cases hin with h | h | ⟨u₁, u₃, hu', hu₁, hu₃⟩
    · obtain ⟨u₁, u₂, hu', hu₁, hu₂⟩ := infix_append_split h
      have b1 := bE u₁ hu₁ (S44.frac_infix hu ⟨[], u₂, by rw [hu']; simp⟩)
      have b2 := bPi u₂ hu₂ (S44.frac_infix hu ⟨u₁, [], by rw [hu']; simp⟩)
      rw [hu', List.length_append]
      omega
    · obtain ⟨u₂, u₃, hu', hu₂, hu₃⟩ := infix_append_split h
      have b2 := bPi u₂ hu₂ (S44.frac_infix hu ⟨[], u₃, by rw [hu']; simp⟩)
      have b3 := bD u₃ hu₃ (S44.frac_infix hu ⟨u₂, [], by rw [hu']; simp⟩)
      rw [hu', List.length_append]
      omega
    ·
      have b1 := bE u₁ hu₁.isInfix
        (S44.frac_infix hu ⟨[], V ++ (List.replicate τ ρ).flatten ++ P ++ u₃, by
          rw [hu']; simp only [List.append_assoc, List.nil_append]⟩)
      have b3 := bD u₃ hu₃.isInfix
        (S44.frac_infix hu ⟨u₁ ++ (V ++ (List.replicate τ ρ).flatten ++ P), [], by
          rw [hu']; simp only [List.append_nil]⟩)
      have hρτ : FracPower a (List.replicate τ ρ).flatten := S44.frac_infix hu
        ⟨u₁ ++ V, P ++ u₃, by rw [hu']; simp only [List.append_assoc]⟩
      have hal := (rt_prim T h3 a ha).length_pos
      rcases Nat.lt_or_ge (τ * ρ.length) (ρ.length + a.length) with hsm | hbig
      ·
        have m3 : 2 * ρ.length ≤ τ * ρ.length := Nat.mul_le_mul_right _ hτ
        have hVl : V.length ≤ τ * ρ.length := by
          have := congrArg List.length hV
          rw [List.length_append, length_flatten_replicate] at this
          omega
        have hPl : P.length ≤ τ * ρ.length := by
          have := congrArg List.length hP
          rw [List.length_append, length_flatten_replicate] at this
          omega
        have m4 : τ * ρ.length ≤ τ * a.length := Nat.mul_le_mul_left _ (by omega)
        have m5 : (11 * τ + 1) * a.length = 11 * (τ * a.length) + a.length := by ring
        rw [hu']
        simp only [List.length_append, length_flatten_replicate]
        omega
      · exfalso
        obtain ⟨c, s', hcs⟩ := fw_power (L := τ) (rt_prim T h3 a ha) hρne hρτ (List.infix_refl _)
          (by rw [length_flatten_replicate]; exact hbig)
        apply hroot (a.rotate c) (k * s') (rt_rot T h3 a ha c)
        rw [hAtρ, hcs, S41.pow_mul]
  have hfam : ∀ N, τ ≤ N →
      (E₃ ++ V) ++ (List.replicate N ρ).flatten ++ (P ++ D₃) ∈ T.Can (i + 1) :=
    fun N hN => h11 (i + 1) hi1 ρ (E₃ ++ V) (P ++ D₃) (E₃ ++ V) (P ++ D₃) hρ hρρ hρrel
      hZmem hZmem N hN
  obtain ⟨Xr, Yr, -, -, -, -, hmid⟩ := T.cor_3_7 h7 h11 h12 (i + 1)
    (by rw [Nat.add_zero]; exact hi1) hρ hρρ (fun j hj => hρrel j (by omega))
  have hVN : ∀ N, 4 * τ ≤ N → T.can (i + 1) (List.replicate N ρ).flatten =
      Yr ++ (List.replicate (N - 2 * τ) ρ).flatten ++ Xr := by
    intro N hN
    have hm : (E₃ ++ V) ++ (List.replicate (2 * τ) ρ).flatten ++ [] ++
        (List.replicate (N - 2 * τ) ρ).flatten ++ (P ++ D₃) ∈ T.Can (i + 1) := by
      rw [List.append_nil, List.append_assoc (E₃ ++ V), ← rp_add,
        Nat.add_sub_cancel' (by omega : 2 * τ ≤ N)]
      exact hfam N (by omega)
    have h := hmid (E₃ ++ V) [] (P ++ D₃) (2 * τ) (N - 2 * τ) (le_refl _) (by omega) hm
    rw [List.append_nil, ← rp_add, Nat.add_sub_cancel' (by omega : 2 * τ ≤ N)] at h
    rw [h, List.append_nil, List.append_assoc Yr, ← rp_add,
      show 2 * τ - τ + (N - 2 * τ - τ) = N - 2 * τ by omega]
  obtain ⟨U, hU⟩ : ∃ U, U = T.can (i + 1) Tw := ⟨_, rfl⟩
  have hUmem : U ∈ T.Can (i + 1) := by rw [hU]; exact T.can_mem (i + 1) hi1 _
  obtain ⟨p, hp⟩ : ∃ p, p = U.length := ⟨_, rfl⟩
  have hρp : p ≤ (List.replicate p ρ).flatten.length := by
    rw [length_flatten_replicate]; exact Nat.le_mul_of_pos_right _ hρl
  have hV0 : T.can (i + 1) (List.replicate (p + 5 * τ) ρ).flatten =
      Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
    rw [hVN _ (by omega), show p + 5 * τ - 2 * τ = p + 3 * τ by omega]
  have hV0mem : Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr ∈ T.Can (i + 1) := by
    rw [← hV0]; exact T.can_mem (i + 1) hi1 _
  obtain ⟨tri3, eU, eV, -, ecan⟩ := T.ih10 (i + 1) hi1 U _ hUmem hV0mem
  obtain ⟨d, hd⟩ : ∃ d, d = T.dec (i + 1) U (Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr) :=
    ⟨_, rfl⟩
  rw [← hd] at tri3 eU eV ecan
  have hXl : d.X.length ≤ p := by
    have := congrArg List.length eU
    simp only [List.length_append] at this
    omega
  have eV0 : Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr =
      (Yr ++ (List.replicate p ρ).flatten) ++ (List.replicate τ ρ).flatten ++
        ((List.replicate (2 * τ) ρ).flatten ++ Xr) := by
    rw [show p + 3 * τ = p + τ + 2 * τ by omega, rp_add, rp_add]
    simp only [List.append_assoc]
  have q2 : FreeGroup.invRev d.X ++ d.D₂ <+:
      Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
    rw [eV]; exact List.prefix_append _ _
  have q1 : (Yr ++ (List.replicate p ρ).flatten) ++ (List.replicate τ ρ).flatten <+:
      Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
    rw [eV0]; exact List.prefix_append _ _
  have hshort : (FreeGroup.invRev d.X ++ d.D₂).length <
      ((Yr ++ (List.replicate p ρ).flatten) ++ (List.replicate τ ρ).flatten).length := by
    by_contra hc
    obtain ⟨Q, hQ⟩ := List.prefix_of_prefix_length_le q1 q2 (by omega)
    have q3 : FreeGroup.invRev d.X <+: Yr ++ (List.replicate p ρ).flatten := by
      have r1 : FreeGroup.invRev d.X <+: Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
        rw [eV, List.append_assoc]; exact List.prefix_append _ _
      have r2 : Yr ++ (List.replicate p ρ).flatten <+:
          Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
        rw [eV0]
        exact ⟨(List.replicate τ ρ).flatten ++ ((List.replicate (2 * τ) ρ).flatten ++ Xr),
          by simp only [List.append_assoc]⟩
      apply List.prefix_of_prefix_length_le r1 r2
      rw [FreeGroup.invRev_length, List.length_append]
      omega
    obtain ⟨H₂, hH₂⟩ := q3
    rw [← hH₂, List.append_assoc, List.append_assoc] at hQ
    have hQ' := List.append_cancel_left hQ
    apply hρfree d.D₂ (i + 1 + 0) tri3.2.1 (by omega)
    exact ⟨H₂, Q, by rw [← hQ', List.append_assoc]⟩
  obtain ⟨J, hJ⟩ := List.prefix_of_prefix_length_le q2 q1 (Nat.le_of_lt hshort)
  have hB' : d.B' = J ++ ((List.replicate (2 * τ) ρ).flatten ++ Xr) := by
    have h5 : FreeGroup.invRev d.X ++ d.D₂ ++ d.B' =
        FreeGroup.invRev d.X ++ d.D₂ ++ (J ++ ((List.replicate (2 * τ) ρ).flatten ++ Xr)) := by
      rw [← eV, eV0, ← hJ]; simp only [List.append_assoc]
    exact List.append_cancel_left h5
  obtain ⟨W₀, hW₀⟩ : ∃ W₀, W₀ = d.A' ++ d.D₃ ++ J := ⟨_, rfl⟩
  have hout : T.can (i + 1) ((U ++ Yr ++ (List.replicate p ρ).flatten ++
      (List.replicate τ ρ).flatten) ++ (List.replicate τ ρ).flatten ++
      ((List.replicate τ ρ).flatten ++ Xr)) =
      W₀ ++ (List.replicate τ ρ).flatten ++ ((List.replicate τ ρ).flatten ++ Xr) := by
    have e7 : (U ++ Yr ++ (List.replicate p ρ).flatten ++ (List.replicate τ ρ).flatten) ++
        (List.replicate τ ρ).flatten ++ ((List.replicate τ ρ).flatten ++ Xr) =
        U ++ (Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr) := by
      rw [show p + 3 * τ = p + τ + τ + τ by omega, rp_add, rp_add, rp_add]
      simp only [List.append_assoc]
    rw [e7, ecan, hB', hW₀, show 2 * τ = τ + τ by omega, rp_add]
    simp only [List.append_assoc]
  have hR1 : ∀ e, T.can (i + 1) (Tw ++ (List.replicate (p + 5 * τ + e) ρ).flatten) =
      W₀ ++ (List.replicate (2 * τ + e) ρ).flatten ++ Xr := by
    intro e
    have hmem' : (Yr ++ (List.replicate (p + τ) ρ).flatten) ++ (List.replicate τ ρ).flatten ++
        ((List.replicate (τ + e) ρ).flatten ++ Xr) ∈ T.Can (i + 1) := by
      have := T.can_mem (i + 1) hi1 (List.replicate (p + 5 * τ + e) ρ).flatten
      rw [hVN _ (by omega), show p + 5 * τ + e - 2 * τ = p + τ + τ + (τ + e) by omega,
        rp_add ρ (p + τ + τ), rp_add ρ (p + τ)] at this
      simp only [List.append_assoc] at this ⊢
      exact this
    have hb := Tower.can_block_right T h11 hi1 hρ hρρ hρrel hout hmem'
    rw [← T.can_append_can hi1, ← hU, hVN _ (by omega),
      show p + 5 * τ + e - 2 * τ = p + τ + τ + (τ + e) by omega,
      rp_add ρ (p + τ + τ), rp_add ρ (p + τ), rp_add ρ p]
    have e8 : U ++ (Yr ++ ((List.replicate p ρ).flatten ++ (List.replicate τ ρ).flatten ++
        (List.replicate τ ρ).flatten ++ (List.replicate (τ + e) ρ).flatten) ++ Xr) =
        (U ++ Yr ++ (List.replicate p ρ).flatten ++ (List.replicate τ ρ).flatten) ++
          (List.replicate τ ρ).flatten ++ ((List.replicate (τ + e) ρ).flatten ++ Xr) := by
      simp only [List.append_assoc]
    rw [e8, hb, show 2 * τ + e = τ + (τ + e) by omega, rp_add ρ τ (τ + e)]
    simp only [List.append_assoc]
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = T.can (i + 1) S := ⟨_, rfl⟩
  have hS₂mem : S₂ ∈ T.Can (i + 1) := by rw [hS₂]; exact T.can_mem (i + 1) hi1 _
  obtain ⟨p', hp'⟩ : ∃ p', p' = S₂.length := ⟨_, rfl⟩
  have hρp' : p' ≤ (List.replicate p' ρ).flatten.length := by
    rw [length_flatten_replicate]; exact Nat.le_mul_of_pos_right _ hρl
  have hHmem : W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr ∈ T.Can (i + 1) := by
    rw [← hR1]; exact T.can_mem (i + 1) hi1 _
  obtain ⟨tri4, eH, eS, -, ecan2⟩ := T.ih10 (i + 1) hi1 _ S₂ hHmem hS₂mem
  obtain ⟨d2, hd2⟩ : ∃ d2, d2 = T.dec (i + 1)
      (W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr) S₂ := ⟨_, rfl⟩
  rw [← hd2] at tri4 eH eS ecan2
  have hX2l : d2.X.length ≤ p' := by
    have := congrArg List.length eS
    simp only [List.length_append, FreeGroup.invRev_length] at this
    omega
  have eH0 : W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr =
      (W₀ ++ (List.replicate τ ρ).flatten) ++ ((List.replicate τ ρ).flatten ++
        ((List.replicate p' ρ).flatten ++ Xr)) := by
    rw [show 2 * τ + p' = τ + τ + p' by omega, rp_add, rp_add]
    simp only [List.append_assoc]
  have s1 : (List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) <:+
      W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
    rw [eH0]; exact List.suffix_append _ _
  have s2 : d2.D₁ ++ d2.X <:+ W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
    rw [eH, List.append_assoc]; exact List.suffix_append _ _
  have hshort2 : (d2.D₁ ++ d2.X).length <
      ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr)).length := by
    by_contra hc
    obtain ⟨K₁, hK₁⟩ := List.suffix_of_suffix_length_le s1 s2 (by omega)
    have s3 : d2.X <:+ (List.replicate p' ρ).flatten ++ Xr := by
      have r1 : d2.X <:+ W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
        rw [eH]; exact List.suffix_append _ _
      have r2 : (List.replicate p' ρ).flatten ++ Xr <:+
          W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
        rw [eH0]
        exact ⟨W₀ ++ (List.replicate τ ρ).flatten ++ (List.replicate τ ρ).flatten,
          by simp only [List.append_assoc]⟩
      apply List.suffix_of_suffix_length_le r1 r2
      rw [List.length_append]
      omega
    obtain ⟨G₂, hG₂⟩ := s3
    rw [← hG₂] at hK₁
    have hK₁' : K₁ ++ (List.replicate τ ρ).flatten ++ G₂ = d2.D₁ := by
      apply List.append_cancel_right (bs := d2.X)
      rw [← hK₁]; simp only [List.append_assoc]
    apply hρfree d2.D₁ (i + 1 + 0) tri4.1 (by omega)
    exact ⟨K₁, G₂, hK₁'⟩
  obtain ⟨J', hJ'⟩ := List.suffix_of_suffix_length_le s2 s1 (Nat.le_of_lt hshort2)
  have hA'' : d2.A' = W₀ ++ (List.replicate τ ρ).flatten ++ J' := by
    apply List.append_cancel_right (bs := d2.D₁ ++ d2.X)
    rw [← List.append_assoc, ← eH, eH0, ← hJ']
    simp only [List.append_assoc]
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = J' ++ d2.D₃ ++ d2.B' := ⟨_, rfl⟩
  have hout2 : T.can (i + 1) (W₀ ++ (List.replicate τ ρ).flatten ++
      ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) ++ S₂)) =
      W₀ ++ (List.replicate τ ρ).flatten ++ W₁ := by
    have eBase : W₀ ++ (List.replicate τ ρ).flatten ++
        ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) ++ S₂) =
        (W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr) ++ S₂ := by
      rw [eH0]; simp only [List.append_assoc]
    rw [eBase, ecan2, hA'', hW₁]
    simp only [List.append_assoc]
  have hR2 : ∀ e, T.can (i + 1) (Tw ++ (List.replicate (p + 5 * τ + p' + e) ρ).flatten ++ S) =
      W₀ ++ (List.replicate (e + τ) ρ).flatten ++ W₁ := by
    intro e
    have hmem' : (W₀ ++ (List.replicate e ρ).flatten) ++ (List.replicate τ ρ).flatten ++
        ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr)) ∈
          T.Can (i + 1) := by
      have := T.can_mem (i + 1) hi1 (Tw ++ (List.replicate (p + 5 * τ + (p' + e)) ρ).flatten)
      rw [hR1, show 2 * τ + (p' + e) = e + τ + τ + p' by omega, rp_add ρ (e + τ + τ),
        rp_add ρ (e + τ), rp_add ρ e] at this
      simp only [List.append_assoc] at this ⊢
      exact this
    have hb := Tower.can_block_left T h11 hi1 hρ hρρ hρrel hout2 hmem'
    rw [← T.can_append_can hi1, ← hS₂, show p + 5 * τ + p' + e = p + 5 * τ + (p' + e) by omega,
      hR1, show 2 * τ + (p' + e) = e + τ + τ + p' by omega, rp_add ρ (e + τ + τ),
      rp_add ρ (e + τ), rp_add ρ e]
    have eMid : W₀ ++ ((List.replicate e ρ).flatten ++ (List.replicate τ ρ).flatten ++
        (List.replicate τ ρ).flatten ++ (List.replicate p' ρ).flatten) ++ Xr ++ S₂ =
        (W₀ ++ (List.replicate e ρ).flatten) ++ (List.replicate τ ρ).flatten ++
          ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) ++ S₂) := by
      simp only [List.append_assoc]
    rw [eMid, hb]
    simp only [List.append_assoc]
  obtain ⟨N₂, hN₂⟩ : ∃ N₂, N₂ = p + 5 * τ + p' := ⟨_, rfl⟩
  rw [← hN₂] at hR2
  refine ⟨γ + N₂, W₀, (List.replicate (N₂ * k - N₂ + τ) ρ).flatten ++ W₁, ?_⟩
  intro K hK
  have hKk : (K - γ) * k = (K - (γ + N₂)) * k + N₂ * k := by
    rw [← Nat.add_mul]; congr 1; omega
  have hN₂k : N₂ ≤ N₂ * k := Nat.le_mul_of_pos_right _ hk
  have hKk' : (K - (γ + N₂)) ≤ (K - (γ + N₂)) * k := Nat.le_mul_of_pos_right _ hk
  rw [T.can_succ i hi1, hcan K (by omega), hpowk,
    show (K - γ) * k = N₂ + ((K - γ) * k - N₂) by omega, hR2, hpowk,
    show (K - γ) * k - N₂ + τ = (K - (γ + N₂)) * k + (N₂ * k - N₂ + τ) by omega, rp_add]
  simp only [List.append_assoc]

section Further

variable {α : Type*}

theorem bnd_append_sharp {a A B : List α} {c d : ℕ} (hA : Sec72.Bnd a c A)
    (hB : Sec72.Bnd a d B) : Sec72.Bnd a (c + d - 1) (A ++ B) := by
  intro v ⟨s, t, hst⟩ hf
  have hc := hA.pos
  have hd := hB.pos
  rw [List.append_assoc] at hst
  rcases List.append_eq_append_iff.mp hst with ⟨a', hA', hvt⟩ | ⟨c', hs', hB'⟩
  · rcases List.append_eq_append_iff.mp hvt with ⟨a'', ha', -⟩ | ⟨c', hv', hB'⟩
    · have := hA v ⟨s, a'', by rw [hA', ha', List.append_assoc]⟩ hf
      omega
    · have l1 := hA a' ⟨s, [], by rw [hA', List.append_nil]⟩
        (Sec72.fracPower_infix hf ⟨[], c', by rw [hv', List.nil_append]⟩)
      have l2 := hB c' ⟨[], t, by rw [hB', List.nil_append]⟩
        (Sec72.fracPower_infix hf ⟨a', [], by rw [hv', List.append_nil]⟩)
      rw [hv', List.length_append]
      omega
  · have := hB v ⟨c', t, by rw [hB', List.append_assoc]⟩ hf
    omega

end Further

def L724At (T : Tower m n τ δ R) (i : ℕ) : Prop :=
  ∀ (X W : Wd m),
    X ++ W ++ FreeGroup.invRev X ∈ T.Can i → CycRed W →
    FreeOf n T.Rel (3 * τ) (i + 1) W → FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1) →
    ∀ (γ : ℕ) (Tw S At : Wd m),
      (∀ K, γ ≤ K → T.can i (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
        Tw ++ (List.replicate (K - γ) At).flatten ++ S) →
      (∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
          relN T.Rel i) →
      (∀ N, 1 ≤ N → FreeOf n T.Rel (11 * τ + 1) (i + 1) (List.replicate N At).flatten) ∧
        ∃ (γ' : ℕ) (Tw' S' : Wd m), ∀ K, γ' ≤ K →
          T.can (i + 1) (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
            Tw' ++ (List.replicate (K - γ') At).flatten ++ S'

theorem lemma_7_24_at (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hτ : 2 ≤ τ) (hn : 34 * τ + 6 ≤ n) {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) : L724At T i := by
  intro X W hA hW hWf hWn γ Tw S At hcan hconj
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hfree := lemma_7_24_free T h11 hi h3 (T.sideFree_zero i h3) hA hWf hWn hcan hconj
  exact ⟨hfree, lemma_7_24_can T h7 h11 h12 hi1 hτ hn hWn hcan hconj hfree⟩

theorem lemma_7_24_rank (i : ℕ) (T : Tower m n τ 0 ((i + 1 : ℕ) : ℕ∞)) (h7 : T.H7)
    (h11 : T.H11) (h12 : T.H12 0) (hτ : 2 ≤ τ) (hn : 34 * τ + 6 ≤ n) : L724At T i :=
  lemma_7_24_at T h7 h11 h12 hτ hn le_rfl

theorem lemma_7_24 (T : TowerFull m n τ 0 R) (hτ : 2 ≤ τ) (hn : 34 * τ + 6 ≤ n) :
    T.Lemma724 := by
  intro i hi1
  exact lemma_7_24_rank i (T.toTower.restrict hi1)
    (fun j hj => T.ih7 j (hj.trans hi1)) (fun j hj => T.ih11 j (hj.trans hi1))
    (fun j hj => T.ih12 j (hj.trans hi1)) hτ hn

end S72
end BurnsideOdd
end

-- BurnsideOdd/Induction
section
-- Modified for the 253 project. Dec 2026. See CHANGES.md. GPL-3.0-only.




namespace BurnsideOdd

namespace Ind

variable {m n τ : ℕ}

theorem relN_congr {R1 R2 : ℕ → Set (Wd m)} {i : ℕ} (h : ∀ j, j ≤ i → R1 j = R2 j) :
    relN R1 i = relN R2 i := by
  have e : {w | ∃ j, j ≤ i ∧ w ∈ R1 j} = {w | ∃ j, j ≤ i ∧ w ∈ R2 j} := by
    ext w
    constructor
    · rintro ⟨j, hj, hw⟩
      refine ⟨j, hj, ?_⟩
      rw [← h j hj]
      exact hw
    · rintro ⟨j, hj, hw⟩
      refine ⟨j, hj, ?_⟩
      rw [h j hj]
      exact hw
  unfold relN
  rw [e]

theorem freeMod_congr {R1 R2 : ℕ → Set (Wd m)} {α k : ℕ} (h : ∀ j, j ≤ k → R1 j = R2 j)
    (A : Wd m) : FreeMod n R1 α k A ↔ FreeMod n R2 α k A := by
  constructor
  · rintro ⟨hr, hf⟩
    refine ⟨hr, fun a ha hn => hf a ha (fun j h1 h2 => ?_)⟩
    rw [h j h2]
    exact hn j h1 h2
  · rintro ⟨hr, hf⟩
    refine ⟨hr, fun a ha hn => hf a ha (fun j h1 h2 => ?_)⟩
    rw [← h j h2]
    exact hn j h1 h2

theorem canTriAt_congr {R1 R2 : ℕ → Set (Wd m)} {i k : ℕ} (hi : ∀ j, j ≤ i → R1 j = R2 j)
    (hk : ∀ j, j ≤ k → R1 j = R2 j) (D₁ D₂ D₃ : Wd m) :
    CanTriAt n τ R1 i k D₁ D₂ D₃ ↔ CanTriAt n τ R2 i k D₁ D₂ D₃ := by
  unfold CanTriAt
  rw [freeMod_congr hk, freeMod_congr hk, freeMod_congr hk, relN_congr hi]

theorem holds_congr {R1 R2 : ℕ → Set (Wd m)} {δ i : ℕ} (h : ∀ j, j ≤ i + δ → R1 j = R2 j)
    (d : Dec10 m) (c : Wd m → Wd m) (A B : Wd m) :
    d.Holds n τ δ R1 c i A B ↔ d.Holds n τ δ R2 c i A B := by
  unfold Dec10.Holds
  rw [canTriAt_congr (fun j hj => h j (by omega)) h]

theorem cycl_congr {δ δ' : ℕ} {R R' : ℕ∞} (T : Tower m n τ δ R) (T' : Tower m n τ δ' R')
    {i : ℕ} (hRel : ∀ j, j ≤ i → T.Rel j = T'.Rel j) (hCan : T.Can i = T'.Can i) :
    T.Cycl i = T'.Cycl i := by
  cases i with
  | zero => rfl
  | succ i =>
    ext A
    rw [T.mem_cycl_succ i A, T'.mem_cycl_succ i A, hCan]
    constructor
    · rintro ⟨h1, h2, A₁, K, hK, hp, hA, hr⟩
      refine ⟨h1, h2, A₁, K, hK, hp, hA, fun j hj => ?_⟩
      rw [← hRel j hj]
      exact hr j hj
    · rintro ⟨h1, h2, A₁, K, hK, hp, hA, hr⟩
      refine ⟨h1, h2, A₁, K, hK, hp, hA, fun j hj => ?_⟩
      rw [hRel j hj]
      exact hr j hj

theorem relSpecAt_congr_imp {δ δ' : ℕ} {R R' : ℕ∞} (T : Tower m n τ δ R)
    (T' : Tower m n τ δ' R') {r : ℕ} (hRel : ∀ j, j ≤ r → T.Rel j = T'.Rel j)
    (hCan : ∀ j, j ≤ r → T.Can j = T'.Can j) (h : T.RelSpecAt r) : T'.RelSpecAt r := by
  have hCyc : ∀ i, i ≤ r → T.Cycl i = T'.Cycl i := fun i hi =>
    cycl_congr T T' (fun j hj => hRel j (by omega)) (hCan i hi)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · subst e
    rw [← hRel 1 le_rfl, h1 rfl, hCyc 0 (by omega)]
  · subst e
    rw [← hRel 2 le_rfl, h2 rfl, hCyc 1 (by omega)]
  · rw [← hRel r le_rfl, h3 e, hCyc (r - 1) (by omega)]
    ext w
    constructor
    · rintro ⟨x, hw, hc, hp, ha⟩
      refine ⟨x, hw, hc, hp, fun a h1 h2 h3 => ?_⟩
      obtain ⟨j, hj1, hj2, hj⟩ := ha a h1 h2 h3
      refine ⟨j, hj1, hj2, ?_⟩
      rw [← hRel j (by omega)]
      exact hj
    · rintro ⟨x, hw, hc, hp, ha⟩
      refine ⟨x, hw, hc, hp, fun a h1 h2 h3 => ?_⟩
      obtain ⟨j, hj1, hj2, hj⟩ := ha a h1 h2 h3
      refine ⟨j, hj1, hj2, ?_⟩
      rw [hRel j (by omega)]
      exact hj

theorem relSpecAt_congr {δ δ' : ℕ} {R R' : ℕ∞} (T : Tower m n τ δ R)
    (T' : Tower m n τ δ' R') {r : ℕ} (hRel : ∀ j, j ≤ r → T.Rel j = T'.Rel j)
    (hCan : ∀ j, j ≤ r → T.Can j = T'.Can j) : T.RelSpecAt r ↔ T'.RelSpecAt r :=
  ⟨relSpecAt_congr_imp T T' hRel hCan,
    relSpecAt_congr_imp T' T (fun j hj => (hRel j hj).symm) (fun j hj => (hCan j hj).symm)⟩

theorem relSpecAt_zero {δ : ℕ} {R : ℕ∞} (T : Tower m n τ δ R) : T.RelSpecAt 0 :=
  ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

theorem relSpecUpTo_zero {δ : ℕ} {R : ℕ∞} (T : Tower m n τ δ R) : T.RelSpecUpTo 0 := by
  intro j hj
  obtain rfl : j = 0 := by omega
  exact relSpecAt_zero T

end Ind

namespace Tower

variable {m n τ δ : ℕ}

def ExtendsBelow {R R' : ℕ∞} (T' : Tower m n τ δ R') (T : Tower m n τ δ R) (r : ℕ) : Prop :=
  ∀ i, i < r → T'.Rel i = T.Rel i ∧ T'.Can i = T.Can i ∧ T'.can i = T.can i ∧
    T'.dec i = T.dec i

namespace ExtendsBelow

variable {R R' R'' : ℕ∞}

theorem refl (T : Tower m n τ δ R) (r : ℕ) : T.ExtendsBelow T r :=
  fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem trans {T'' : Tower m n τ δ R''} {T' : Tower m n τ δ R'} {T : Tower m n τ δ R}
    {r s : ℕ} (h1 : T''.ExtendsBelow T' r) (h2 : T'.ExtendsBelow T s) :
    T''.ExtendsBelow T (min r s) := fun i hi => by
  obtain ⟨a, b, c, d⟩ := h1 i (lt_of_lt_of_le hi (min_le_left r s))
  obtain ⟨a', b', c', d'⟩ := h2 i (lt_of_lt_of_le hi (min_le_right r s))
  exact ⟨a.trans a', b.trans b', c.trans c', d.trans d'⟩

theorem rel_eq {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i < r) : T'.Rel i = T.Rel i := (h i hi).1

theorem can_set_eq {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i < r) : T'.Can i = T.Can i := (h i hi).2.1

theorem can_eq {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i < r) : T'.can i = T.can i := (h i hi).2.2.1

theorem dec_eq {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i < r) : T'.dec i = T.dec i := (h i hi).2.2.2

theorem tri_eq {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i + δ < r) : T'.Tri i = T.Tri i := by
  funext D₁ D₂ D₃
  apply propext
  exact Ind.canTriAt_congr (fun j hj => h.rel_eq (by omega)) (fun j hj => h.rel_eq (by omega))
    D₁ D₂ D₃

theorem cycl_eq {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i < r) : T'.Cycl i = T.Cycl i :=
  Ind.cycl_congr T' T (fun j hj => h.rel_eq (by omega)) (h.can_set_eq hi)

theorem relSpecAt_iff {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i < r) : T'.RelSpecAt i ↔ T.RelSpecAt i :=
  Ind.relSpecAt_congr T' T (fun j hj => h.rel_eq (by omega))
    (fun j hj => h.can_set_eq (by omega))

end ExtendsBelow

end Tower

namespace TowerFull

variable {m n τ δ : ℕ}

def ExtendsBelow {R R' : ℕ∞} (T' : TowerFull m n τ δ R') (T : TowerFull m n τ δ R)
    (r : ℕ) : Prop :=
  T'.toTower.ExtendsBelow T.toTower r

theorem ExtendsBelow.refl {R : ℕ∞} (T : TowerFull m n τ δ R) (r : ℕ) : T.ExtendsBelow T r :=
  Tower.ExtendsBelow.refl _ r

theorem ExtendsBelow.trans {R R' R'' : ℕ∞} {T'' : TowerFull m n τ δ R''}
    {T' : TowerFull m n τ δ R'} {T : TowerFull m n τ δ R} {r s : ℕ}
    (h1 : T''.ExtendsBelow T' r) (h2 : T'.ExtendsBelow T s) : T''.ExtendsBelow T (min r s) :=
  Tower.ExtendsBelow.trans h1 h2

end TowerFull

namespace Ind

variable {m n τ : ℕ}

theorem zero_le_cast (R : ℕ∞) : ((0 : ℕ) : ℕ∞) ≤ R :=
  (bot_le : (⊥ : ℕ∞) ≤ R)

def build (R : ℕ∞) (Rel : ℕ → Set (Wd m)) (Can : ℕ → Set (Wd m))
    (can : ℕ → Wd m → Wd m) (dec : ℕ → Wd m → Wd m → Dec10 m)
    (S : ∀ k : ℕ, (k : ℕ∞) ≤ R → TowerFull m n τ 0 (k : ℕ∞))
    (hRel : ∀ k hk j, j ≤ k → (S k hk).Rel j = Rel j)
    (hCan : ∀ k hk j, j ≤ k → (S k hk).Can j = Can j)
    (hcan : ∀ k hk j, j ≤ k → (S k hk).can j = can j)
    (hdec : ∀ k hk j, j ≤ k → (S k hk).dec j = dec j) : TowerFull m n τ 0 R where
  Rel := Rel
  Can := Can
  can := can
  can_zero := fun A => by
    rw [← hcan 0 (zero_le_cast R) 0 le_rfl]
    exact (S 0 (zero_le_cast R)).can_zero A
  can_succ := fun i hi A => by
    rw [← hcan (i + 1) hi (i + 1) le_rfl, ← hcan (i + 1) hi i (by omega)]
    exact (S (i + 1) hi).can_succ i le_rfl A
  ih1_zero := by
    rw [← hCan 0 (zero_le_cast R) 0 le_rfl, ← hcan 0 (zero_le_cast R) 0 le_rfl]
    exact (S 0 (zero_le_cast R)).ih1_zero
  ih1 := fun i hi => by
    rw [← hCan (i + 1) hi (i + 1) le_rfl, ← hCan (i + 1) hi i (by omega),
      ← hcan (i + 1) hi (i + 1) le_rfl]
    exact (S (i + 1) hi).ih1 i le_rfl
  ih2 := fun i hi => by
    rw [← hCan (i + 1) hi (i + 1) le_rfl, ← hCan (i + 1) hi i (by omega)]
    exact (S (i + 1) hi).ih2 i le_rfl
  ih3_zero := by
    rw [← hRel 0 (zero_le_cast R) 0 le_rfl]
    exact (S 0 (zero_le_cast R)).ih3_zero
  ih3_pow := fun i hi hi1 => by
    rw [← hRel i hi i le_rfl]
    exact (S i hi).ih3_pow i le_rfl hi1
  ih3_shift := fun i hi => by
    rw [← hRel i hi i le_rfl]
    exact (S i hi).ih3_shift i le_rfl
  ih3_inv := fun i hi => by
    rw [← hRel i hi i le_rfl]
    exact (S i hi).ih3_inv i le_rfl
  ih3_disj := fun i j hi hj hne => by
    rcases le_total i j with h | h
    · rw [← hRel j hj i h, ← hRel j hj j le_rfl]
      exact (S j hj).ih3_disj i j (rk_mono h le_rfl) le_rfl hne
    · rw [← hRel i hi i le_rfl, ← hRel i hi j h]
      exact (S i hi).ih3_disj i j le_rfl (rk_mono h le_rfl) hne
  ih4 := fun i hi A hA hfrac => by
    rw [← hCan (i + 1) hi (i + 1) le_rfl]
    refine (S (i + 1) hi).ih4 i le_rfl A (by rw [hCan (i + 1) hi i (by omega)]; exact hA) ?_
    intro a u hrel hf hu
    refine hfrac a u ?_ hf hu
    rw [← hRel (i + 1) hi (i + 1) le_rfl]
    exact hrel
  ih6 := fun i hi A hA => by
    rw [← hcan i hi i le_rfl]
    exact (S i hi).ih6 i le_rfl A (by rw [hCan i hi i le_rfl]; exact hA)
  ih8 := fun i hi A B => by
    rw [← relN_congr (hRel i hi), ← hcan i hi i le_rfl]
    exact (S i hi).ih8 i le_rfl A B
  dec := dec
  ih10 := fun i hi A B hA hB => by
    have h := (S i hi).ih10 i le_rfl A B (by rw [hCan i hi i le_rfl]; exact hA)
      (by rw [hCan i hi i le_rfl]; exact hB)
    rw [hdec i hi i le_rfl, hcan i hi i le_rfl] at h
    exact (holds_congr (fun j hj => hRel i hi j (by omega)) _ _ _ _).mp h
  ih5 := fun i j hj x y c hi hij hx hy => by
    rw [← hRel j hj i hij] at hx
    rw [← hRel j hj j le_rfl] at hy
    exact (S j hj).ih5 i j le_rfl x y c hi hij hx hy
  ih7 := fun i hi A => by
    rw [← hcan i hi i le_rfl]
    exact (S i hi).ih7 i le_rfl A
  ih9 := fun i hi A u hA hu hne => by
    rw [← relN_congr (hRel i hi)]
    exact (S i hi).ih9 i le_rfl A u (by rw [hCan i hi i le_rfl]; exact hA) hu hne
  ih11 := fun i hi A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN => by
    rw [← hCan i hi i le_rfl] at h1 h2 ⊢
    refine (S i hi).ih11 i le_rfl A L₁ R₁ L₂ R₂ hp hc (fun j hj => ?_) h1 h2 N hN
    rw [hRel i hi j hj]
    exact hrel j hj
  ih12 := fun i hi A A₁ hA hpre => by
    obtain ⟨A₁', D₁, D₃, ht, he, hc⟩ :=
      (S i hi).ih12 i le_rfl A A₁ (by rw [hCan i hi i le_rfl]; exact hA) hpre
    refine ⟨A₁', D₁, D₃, ?_, he, ?_⟩
    · exact (canTriAt_congr (hRel i hi) (fun j hj => hRel i hi j (by omega)) _ _ _).mp ht
    · rw [← hcan i hi i le_rfl]
      exact hc
  ih13 := fun i hi A hA => by
    have e := relN_congr (hRel i hi)
    rw [← e] at hA
    rw [← e, ← hcan i hi i le_rfl]
    exact (S i hi).ih13 i le_rfl A hA

structure RankData (m : ℕ) where
  Rel : Set (Wd m)
  Can : Set (Wd m)
  can : Wd m → Wd m
  dec : Wd m → Wd m → Dec10 m

theorem cast_le_succ_cases {i k : ℕ} (h : (i : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞)) :
    (i : ℕ∞) ≤ (k : ℕ∞) ∨ i = k + 1 := by
  have h' := ENat.natCast_le_natCast.mp h
  rcases Nat.lt_or_ge i (k + 1) with h1 | h1
  · left
    exact ENat.natCast_le_natCast.mpr (by omega)
  · right
    omega

theorem cast_le_cast {i k : ℕ} (h : (i : ℕ∞) ≤ (k : ℕ∞)) : i ≤ k :=
  ENat.natCast_le_natCast.mp h

variable {k : ℕ}

def setData (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) : TowerFull m n τ 0 (k : ℕ∞) :=
  build (k : ℕ∞) (fun j => if j = k + 1 then D.Rel else T.Rel j)
    (fun j => if j = k + 1 then D.Can else T.Can j)
    (fun j => if j = k + 1 then D.can else T.can j)
    (fun j => if j = k + 1 then D.dec else T.dec j)
    (fun j hj => T.restrict hj)
    (fun j hj i hi => by
      have := cast_le_cast hj
      show T.Rel i = _
      exact (ite_eq_right (by omega)).symm)
    (fun j hj i hi => by
      have := cast_le_cast hj
      show T.Can i = _
      exact (ite_eq_right (by omega)).symm)
    (fun j hj i hi => by
      have := cast_le_cast hj
      show T.can i = _
      exact (ite_eq_right (by omega)).symm)
    (fun j hj i hi => by
      have := cast_le_cast hj
      show T.dec i = _
      exact (ite_eq_right (by omega)).symm)

section SetData

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

theorem setData_rel_succ : (setData T D).Rel (k + 1) = D.Rel := ite_eq_left rfl
theorem setData_Can_succ : (setData T D).Can (k + 1) = D.Can := ite_eq_left rfl
theorem setData_can_succ : (setData T D).can (k + 1) = D.can := ite_eq_left rfl
theorem setData_dec_succ : (setData T D).dec (k + 1) = D.dec := ite_eq_left rfl

theorem setData_rel_of_le {j : ℕ} (h : j ≤ k) : (setData T D).Rel j = T.Rel j :=
  ite_eq_right (by omega)
theorem setData_Can_of_le {j : ℕ} (h : j ≤ k) : (setData T D).Can j = T.Can j :=
  ite_eq_right (by omega)
theorem setData_can_of_le {j : ℕ} (h : j ≤ k) : (setData T D).can j = T.can j :=
  ite_eq_right (by omega)
theorem setData_dec_of_le {j : ℕ} (h : j ≤ k) : (setData T D).dec j = T.dec j :=
  ite_eq_right (by omega)

theorem setData_extends : (setData T D).ExtendsBelow T (k + 1) := fun j hj =>
  ⟨setData_rel_of_le T D (by omega), setData_Can_of_le T D (by omega),
    setData_can_of_le T D (by omega), setData_dec_of_le T D (by omega)⟩

end SetData

structure RankStep (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) : Prop where
  relSpec : (setData T D).toTower.RelSpecAt (k + 1)
  can_ext : ∀ A, D.can A = D.can (T.can k A)
  ih1 : D.Can = D.can '' T.Can k
  ih2 : D.Can ⊆ T.Can k
  ih4 : ∀ A, A ∈ T.Can k →
    (∀ a u : Wd m, (List.replicate n a).flatten ∈ D.Rel → FracPower a u → u <:+: A →
      2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) → A ∈ D.Can
  ih6 : ∀ A, A ∈ D.Can → D.can A = A
  ih7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A)
  ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
    D.can A = D.can B
  ih9 : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
    FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1)
  ih10 : ∀ A B, A ∈ D.Can → B ∈ D.Can →
    (D.dec A B).Holds n τ 0 (setData T D).Rel D.can (k + 1) A B
  ih10_succ : ∀ A B, A ∈ D.Can → B ∈ D.Can → (D.dec A B).Refines (T.dec k A B)
  ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T D).Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ D.Can →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ D.Can →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ D.Can
  ih12 : ∀ (A A₁ : Wd m), A ∈ D.Can → A₁ <+: A →
    ∃ A₁' D₁ D₃ : Wd m, CanTriAt n τ (setData T D).Rel (k + 1) (k + 1) D₁ [] D₃ ∧
      A₁ = A₁' ++ D₁ ∧ D.can A₁ = A₁' ++ D₃
  ih13 : ∀ (A : Wd m), FreeGroup.mk A ^ n ∉ relN (setData T D).Rel (k + 1) →
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → D.can (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN (setData T D).Rel (k + 1)

section Assembly

theorem setData_relSpecUpTo (T : TowerFull m n τ 0 (k : ℕ∞)) (hT : T.toTower.RelSpecUpTo k)
    (D : RankData m) (hD : (setData T D).toTower.RelSpecAt (k + 1)) :
    (setData T D).toTower.RelSpecUpTo (k + 1) := by
  intro j hj
  rcases Nat.lt_or_ge j (k + 1) with h | h
  · exact ((setData_extends T D).relSpecAt_iff h).mpr (hT j (by omega))
  · obtain rfl : j = k + 1 := by omega
    exact hD

theorem sub_cast (k : ℕ) : (((k + 1) - 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) :=
  le_of_eq (by rw [Nat.add_sub_cancel])

theorem setData_ih3 (hn : 1 ≤ n) (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)
    (hD : (setData T D).toTower.RelSpecAt (k + 1)) :
    (setData T D).toTower.IH3At (k + 1) :=
  (setData T D).ih3At_of_relSpec hD (sub_cast k) hn (by omega)

def assemble (hn : 1 ≤ n) (hτ : 2 ≤ τ) (T : TowerFull m n τ 0 (k : ℕ∞))
    (hT : T.toTower.RelSpecUpTo k) (D : RankData m) (C : RankStep T D) :
    TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞) where
  Rel := (setData T D).Rel
  Can := (setData T D).Can
  can := (setData T D).can
  can_zero := (setData T D).can_zero
  can_succ := fun i hi A => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).can_succ i h A
    · obtain rfl : i = k := by omega
      rw [setData_can_succ, setData_can_of_le T D le_rfl]
      exact C.can_ext A
  ih1_zero := (setData T D).ih1_zero
  ih1 := fun i hi => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih1 i h
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ, setData_can_succ, setData_Can_of_le T D le_rfl]
      exact C.ih1
  ih2 := fun i hi => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih2 i h
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ, setData_Can_of_le T D le_rfl]
      exact C.ih2
  ih3_zero := (setData T D).ih3_zero
  ih3_pow := fun i hi hi1 => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_pow i h hi1
    · exact (setData_ih3 hn T D C.relSpec).1
  ih3_shift := fun i hi => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_shift i h
    · exact (setData_ih3 hn T D C.relSpec).2.1
  ih3_inv := fun i hi => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_inv i h
    · exact (setData_ih3 hn T D C.relSpec).2.2.1
  ih3_disj := fun i j hi hj hne => by
    rcases cast_le_succ_cases hi with h | rfl <;> rcases cast_le_succ_cases hj with h' | rfl
    · exact (setData T D).ih3_disj i j h h' hne
    · exact (setData_ih3 hn T D C.relSpec).2.2.2 i (by have := cast_le_cast h; omega)
    · exact ((setData_ih3 hn T D C.relSpec).2.2.2 j
        (by have := cast_le_cast h'; omega)).symm
    · exact absurd rfl hne
  ih4 := fun i hi A hA hfrac => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih4 i h A hA hfrac
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ]
      rw [setData_Can_of_le T D le_rfl] at hA
      refine C.ih4 A hA (fun a u hrel hf hu => hfrac a u ?_ hf hu)
      rw [setData_rel_succ]
      exact hrel
  ih6 := fun i hi A hA => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih6 i h A hA
    · rw [setData_can_succ]
      rw [setData_Can_succ] at hA
      exact C.ih6 A hA
  ih8 := fun i hi A B => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih8 i h A B
    · rw [setData_can_succ]
      exact C.ih8 A B
  dec := (setData T D).dec
  ih10 := fun i hi A B hA hB => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih10 i h A B hA hB
    · rw [setData_can_succ, setData_dec_succ]
      rw [setData_Can_succ] at hA hB
      exact C.ih10 A B hA hB
  ih5 := fun i j hj x y c hi hij hx hy hcx hcy => by
    rcases cast_le_succ_cases hj with h | rfl
    · exact (setData T D).ih5 i j h x y c hi hij hx hy hcx hcy
    · exact (setData T D).cor_4_12 (setData_relSpecUpTo T hT D C.relSpec) (sub_cast k) hn hτ
        hi hij hx hy hcx hcy
  ih7 := fun i hi A => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih7 i h A
    · rw [setData_can_succ]
      exact C.ih7 A
  ih9 := fun i hi A u hA hu hne => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih9 i h A u hA hu hne
    · rw [setData_Can_succ] at hA
      exact C.ih9 A u hA hu hne
  ih11 := fun i hi A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih11 i h A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
    · rw [setData_Can_succ] at h1 h2 ⊢
      exact C.ih11 A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  ih12 := fun i hi A A₁ hA hpre => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih12 i h A A₁ hA hpre
    · rw [setData_Can_succ] at hA
      obtain ⟨A₁', D₁, D₃, ht, he, hc⟩ := C.ih12 A A₁ hA hpre
      refine ⟨A₁', D₁, D₃, ht, he, ?_⟩
      rw [setData_can_succ]
      exact hc
  ih13 := fun i hi A hA => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih13 i h A hA
    · rw [setData_can_succ]
      exact C.ih13 A hA

theorem assemble_extends (hn : 1 ≤ n) (hτ : 2 ≤ τ) (T : TowerFull m n τ 0 (k : ℕ∞))
    (hT : T.toTower.RelSpecUpTo k) (D : RankData m) (C : RankStep T D) :
    (assemble hn hτ T hT D C).ExtendsBelow T (k + 1) :=
  setData_extends T D

theorem assemble_relSpecUpTo (hn : 1 ≤ n) (hτ : 2 ≤ τ) (T : TowerFull m n τ 0 (k : ℕ∞))
    (hT : T.toTower.RelSpecUpTo k) (D : RankData m) (C : RankStep T D) :
    (assemble hn hτ T hT D C).toTower.RelSpecUpTo (k + 1) := fun j hj =>
  (relSpecAt_congr (setData T D).toTower (assemble hn hτ T hT D C).toTower
    (fun _ _ => rfl) (fun _ _ => rfl)).mp (setData_relSpecUpTo T hT D C.relSpec j hj)

end Assembly

end Ind

end BurnsideOdd
end

-- BurnsideOdd/Section72c
section
namespace BurnsideOdd

namespace S72c

open S72

variable {m n τ δ : ℕ} {R : ℕ∞}

def Conj (N : Subgroup (FreeGroup (Fin m))) (A B : Wd m) : Prop :=
  ∃ g : FreeGroup (Fin m), g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk B)⁻¹ ∈ N

def IH13At (T : Tower m n τ δ R) (i : ℕ) : Prop :=
  ∀ (A : Wd m), FreeGroup.mk A ^ n ∉ relN T.Rel i →
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → T.can i (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN T.Rel i

def mu (n τ : ℕ) : ℕ := n - (8 * τ + 3)

def Bounded (T : Tower m n τ δ R) (r κ : ℕ) (w : Wd m) : Prop :=
  ∀ a u : Wd m, a ∈ Rt T r → FracPower a u → u <:+: w → u.length ≤ κ * a.length

def SCanAt (T : Tower m n τ δ R) (κ i : ℕ) : Set (Wd m) :=
  {A | A ∈ T.Can i ∧ Bounded T (i + 1) κ A}

instance relN_normal (Rel : ℕ → Set (Wd m)) (i : ℕ) : (relN Rel i).Normal := by
  unfold relN; infer_instance

section Conjugacy

variable {N : Subgroup (FreeGroup (Fin m))} [hN : N.Normal]

theorem conj_trans {A B C : Wd m} (h₁ : Conj N A B) (h₂ : Conj N B C) : Conj N A C := by
  obtain ⟨g, hg⟩ := h₁
  obtain ⟨h, hh⟩ := h₂
  refine ⟨h * g, ?_⟩
  have e : h * g * FreeGroup.mk A * (h * g)⁻¹ * (FreeGroup.mk C)⁻¹ =
      (h * (g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk B)⁻¹) * h⁻¹) *
        (h * FreeGroup.mk B * h⁻¹ * (FreeGroup.mk C)⁻¹) := by group
  rw [e]
  exact mul_mem (hN.conj_mem _ hg _) hh

omit hN in
theorem conj_mono {N' : Subgroup (FreeGroup (Fin m))} (hle : N ≤ N') {A B : Wd m}
    (h : Conj N A B) : Conj N' A B := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, hle hg⟩

theorem conj_quot {A B : Wd m} (h : Conj N A B) :
    ∃ g : FreeGroup (Fin m), QuotientGroup.mk' N (FreeGroup.mk B) =
      QuotientGroup.mk' N g * QuotientGroup.mk' N (FreeGroup.mk A) *
        (QuotientGroup.mk' N g)⁻¹ := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  have h1 : QuotientGroup.mk' N (g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk B)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hg
  rw [map_mul, map_inv, map_mul, map_mul, map_inv] at h1
  exact (mul_inv_eq_one.mp h1).symm

theorem conj_of_quot {A B : Wd m} (g : FreeGroup (Fin m))
    (h : QuotientGroup.mk' N (FreeGroup.mk B) =
      QuotientGroup.mk' N g * QuotientGroup.mk' N (FreeGroup.mk A) *
        (QuotientGroup.mk' N g)⁻¹) : Conj N A B := by
  refine ⟨g, (QuotientGroup.eq_one_iff _).mp ?_⟩
  show QuotientGroup.mk' N (g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk B)⁻¹) = 1
  rw [map_mul, map_inv, map_mul, map_mul, map_inv, ← h, mul_inv_cancel]

theorem conj_pow_mem {A B : Wd m} (h : Conj N A B) {k : ℕ}
    (hB : FreeGroup.mk B ^ k ∈ N) : FreeGroup.mk A ^ k ∈ N := by
  obtain ⟨g, hg⟩ := conj_quot h
  have h2 : QuotientGroup.mk' N (FreeGroup.mk B ^ k) = 1 := (QuotientGroup.eq_one_iff _).mpr hB
  rw [map_pow, hg, conj_pow, conj_eq_one_iff, ← map_pow] at h2
  exact (QuotientGroup.eq_one_iff _).mp h2

theorem conj_pow' {C Y : Wd m} (h : Conj N C Y) (k : ℕ) :
    Conj N (List.replicate k C).flatten (List.replicate k Y).flatten := by
  obtain ⟨g, hg⟩ := conj_quot h
  refine conj_of_quot g ?_
  rw [mk_pow_flatten, mk_pow_flatten, map_pow, map_pow, hg, conj_pow]

omit hN in
theorem conj_conj_decomp (X W : Wd m) : Conj N (X ++ W ++ FreeGroup.invRev X) W := by
  refine ⟨(FreeGroup.mk X)⁻¹, ?_⟩
  have e : (FreeGroup.mk X)⁻¹ * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) *
      (FreeGroup.mk X)⁻¹⁻¹ * (FreeGroup.mk W)⁻¹ = 1 := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  rw [e]
  exact one_mem _

end Conjugacy

theorem ne_nil_of_pow_not_mem {Rel : ℕ → Set (Wd m)} {j : ℕ} {A : Wd m}
    (h : FreeGroup.mk A ^ n ∉ relN Rel j) : A ≠ [] := by
  rintro rfl
  apply h
  show (1 : FreeGroup (Fin m)) ^ n ∈ _
  rw [one_pow]
  exact one_mem _

theorem pow_mem_of_root {Rel : ℕ → Set (Wd m)} {j l k : ℕ} {ρ : Wd m} (hl : l ≤ j)
    (hρ : (List.replicate n ρ).flatten ∈ Rel l) :
    FreeGroup.mk (List.replicate k ρ).flatten ^ n ∈ relN Rel j := by
  rw [mk_pow_flatten, ← pow_mul, mul_comm, pow_mul, ← mk_pow_flatten]
  apply Subgroup.pow_mem
  exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨l, hl, hρ⟩)

theorem stab (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    {j : ℕ} (hj : (j : ℕ∞) ≤ R) {ρ Lw Rw : Wd m} (hρ : Primitive ρ)
    (hρρ : FreeGroup.IsReduced (ρ ++ ρ))
    (hρrel : ∀ l, l ≤ j → (List.replicate n ρ).flatten ∉ T.Rel l)
    (hw : Lw ++ (List.replicate τ ρ).flatten ++ Rw ∈ T.Can j) (P Q : Wd m) :
    ∃ (N₂ : ℕ) (W₀ W₁ : Wd m), ∀ e,
      T.can j (P ++ (List.replicate (N₂ + e) ρ).flatten ++ Q) =
        W₀ ++ (List.replicate e ρ).flatten ++ W₁ := by
  classical
  have hρl : 0 < ρ.length := hρ.length_pos
  have hρfree : ∀ (D : Wd m) (κ : ℕ), FreeMod n T.Rel τ κ D → κ ≤ j →
      ¬ (List.replicate τ ρ).flatten <:+: D :=
    fun D κ hD hκ => hD.2 ρ hρ (fun l _ hl => hρrel l (by omega))
  have hfam : ∀ N, τ ≤ N → Lw ++ (List.replicate N ρ).flatten ++ Rw ∈ T.Can j :=
    fun N hN => h11 j hj ρ Lw Rw Lw Rw hρ hρρ hρrel hw hw N hN
  obtain ⟨Xr, Yr, -, -, -, -, hmid⟩ := T.cor_3_7 h7 h11 h12 j
    (by rw [Nat.add_zero]; exact hj) hρ hρρ (fun l hl => hρrel l (by omega))
  have hVN : ∀ N, 4 * τ ≤ N → T.can j (List.replicate N ρ).flatten =
      Yr ++ (List.replicate (N - 2 * τ) ρ).flatten ++ Xr := by
    intro N hN
    have hm : Lw ++ (List.replicate (2 * τ) ρ).flatten ++ [] ++
        (List.replicate (N - 2 * τ) ρ).flatten ++ Rw ∈ T.Can j := by
      rw [List.append_nil, List.append_assoc Lw, ← rp_add,
        Nat.add_sub_cancel' (by omega : 2 * τ ≤ N)]
      exact hfam N (by omega)
    have h := hmid Lw [] Rw (2 * τ) (N - 2 * τ) (le_refl _) (by omega) hm
    rw [List.append_nil, ← rp_add, Nat.add_sub_cancel' (by omega : 2 * τ ≤ N)] at h
    rw [h, List.append_nil, List.append_assoc Yr, ← rp_add,
      show 2 * τ - τ + (N - 2 * τ - τ) = N - 2 * τ by omega]
  obtain ⟨U, hU⟩ : ∃ U, U = T.can j P := ⟨_, rfl⟩
  have hUmem : U ∈ T.Can j := by rw [hU]; exact T.can_mem j hj _
  obtain ⟨p, hp⟩ : ∃ p, p = U.length := ⟨_, rfl⟩
  have hρp : p ≤ (List.replicate p ρ).flatten.length := by
    rw [length_flatten_replicate]; exact Nat.le_mul_of_pos_right _ hρl
  have hV0 : T.can j (List.replicate (p + 5 * τ) ρ).flatten =
      Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
    rw [hVN _ (by omega), show p + 5 * τ - 2 * τ = p + 3 * τ by omega]
  have hV0mem : Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr ∈ T.Can j := by
    rw [← hV0]; exact T.can_mem j hj _
  obtain ⟨tri3, eU, eV, -, ecan⟩ := T.ih10 j hj U _ hUmem hV0mem
  obtain ⟨d, hd⟩ : ∃ d, d = T.dec j U (Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr) :=
    ⟨_, rfl⟩
  rw [← hd] at tri3 eU eV ecan
  have hXl : d.X.length ≤ p := by
    have := congrArg List.length eU
    simp only [List.length_append] at this
    omega
  have eV0 : Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr =
      (Yr ++ (List.replicate p ρ).flatten) ++ (List.replicate τ ρ).flatten ++
        ((List.replicate (2 * τ) ρ).flatten ++ Xr) := by
    rw [show p + 3 * τ = p + τ + 2 * τ by omega, rp_add, rp_add]
    simp only [List.append_assoc]
  have q2 : FreeGroup.invRev d.X ++ d.D₂ <+:
      Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
    rw [eV]; exact List.prefix_append _ _
  have q1 : (Yr ++ (List.replicate p ρ).flatten) ++ (List.replicate τ ρ).flatten <+:
      Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
    rw [eV0]; exact List.prefix_append _ _
  have hshort : (FreeGroup.invRev d.X ++ d.D₂).length <
      ((Yr ++ (List.replicate p ρ).flatten) ++ (List.replicate τ ρ).flatten).length := by
    by_contra hc
    obtain ⟨Q', hQ⟩ := List.prefix_of_prefix_length_le q1 q2 (by omega)
    have q3 : FreeGroup.invRev d.X <+: Yr ++ (List.replicate p ρ).flatten := by
      have r1 : FreeGroup.invRev d.X <+: Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
        rw [eV, List.append_assoc]; exact List.prefix_append _ _
      have r2 : Yr ++ (List.replicate p ρ).flatten <+:
          Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr := by
        rw [eV0]
        exact ⟨(List.replicate τ ρ).flatten ++ ((List.replicate (2 * τ) ρ).flatten ++ Xr),
          by simp only [List.append_assoc]⟩
      apply List.prefix_of_prefix_length_le r1 r2
      rw [FreeGroup.invRev_length, List.length_append]
      omega
    obtain ⟨H₂, hH₂⟩ := q3
    rw [← hH₂, List.append_assoc, List.append_assoc] at hQ
    have hQ' := List.append_cancel_left hQ
    apply hρfree d.D₂ (j + 0) tri3.2.1 (by omega)
    exact ⟨H₂, Q', by rw [← hQ', List.append_assoc]⟩
  obtain ⟨J, hJ⟩ := List.prefix_of_prefix_length_le q2 q1 (Nat.le_of_lt hshort)
  have hB' : d.B' = J ++ ((List.replicate (2 * τ) ρ).flatten ++ Xr) := by
    have h5 : FreeGroup.invRev d.X ++ d.D₂ ++ d.B' =
        FreeGroup.invRev d.X ++ d.D₂ ++ (J ++ ((List.replicate (2 * τ) ρ).flatten ++ Xr)) := by
      rw [← eV, eV0, ← hJ]; simp only [List.append_assoc]
    exact List.append_cancel_left h5
  obtain ⟨W₀, hW₀⟩ : ∃ W₀, W₀ = d.A' ++ d.D₃ ++ J := ⟨_, rfl⟩
  have hout : T.can j ((U ++ Yr ++ (List.replicate p ρ).flatten ++
      (List.replicate τ ρ).flatten) ++ (List.replicate τ ρ).flatten ++
      ((List.replicate τ ρ).flatten ++ Xr)) =
      W₀ ++ (List.replicate τ ρ).flatten ++ ((List.replicate τ ρ).flatten ++ Xr) := by
    have e7 : (U ++ Yr ++ (List.replicate p ρ).flatten ++ (List.replicate τ ρ).flatten) ++
        (List.replicate τ ρ).flatten ++ ((List.replicate τ ρ).flatten ++ Xr) =
        U ++ (Yr ++ (List.replicate (p + 3 * τ) ρ).flatten ++ Xr) := by
      rw [show p + 3 * τ = p + τ + τ + τ by omega, rp_add, rp_add, rp_add]
      simp only [List.append_assoc]
    rw [e7, ecan, hB', hW₀, show 2 * τ = τ + τ by omega, rp_add]
    simp only [List.append_assoc]
  have hR1 : ∀ e, T.can j (P ++ (List.replicate (p + 5 * τ + e) ρ).flatten) =
      W₀ ++ (List.replicate (2 * τ + e) ρ).flatten ++ Xr := by
    intro e
    have hmem' : (Yr ++ (List.replicate (p + τ) ρ).flatten) ++ (List.replicate τ ρ).flatten ++
        ((List.replicate (τ + e) ρ).flatten ++ Xr) ∈ T.Can j := by
      have := T.can_mem j hj (List.replicate (p + 5 * τ + e) ρ).flatten
      rw [hVN _ (by omega), show p + 5 * τ + e - 2 * τ = p + τ + τ + (τ + e) by omega,
        rp_add ρ (p + τ + τ), rp_add ρ (p + τ)] at this
      simp only [List.append_assoc] at this ⊢
      exact this
    have hb := Tower.can_block_right T h11 hj hρ hρρ hρrel hout hmem'
    rw [← T.can_append_can hj, ← hU, hVN _ (by omega),
      show p + 5 * τ + e - 2 * τ = p + τ + τ + (τ + e) by omega,
      rp_add ρ (p + τ + τ), rp_add ρ (p + τ), rp_add ρ p]
    have e8 : U ++ (Yr ++ ((List.replicate p ρ).flatten ++ (List.replicate τ ρ).flatten ++
        (List.replicate τ ρ).flatten ++ (List.replicate (τ + e) ρ).flatten) ++ Xr) =
        (U ++ Yr ++ (List.replicate p ρ).flatten ++ (List.replicate τ ρ).flatten) ++
          (List.replicate τ ρ).flatten ++ ((List.replicate (τ + e) ρ).flatten ++ Xr) := by
      simp only [List.append_assoc]
    rw [e8, hb, show 2 * τ + e = τ + (τ + e) by omega, rp_add ρ τ (τ + e)]
    simp only [List.append_assoc]
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = T.can j Q := ⟨_, rfl⟩
  have hS₂mem : S₂ ∈ T.Can j := by rw [hS₂]; exact T.can_mem j hj _
  obtain ⟨p', hp'⟩ : ∃ p', p' = S₂.length := ⟨_, rfl⟩
  have hρp' : p' ≤ (List.replicate p' ρ).flatten.length := by
    rw [length_flatten_replicate]; exact Nat.le_mul_of_pos_right _ hρl
  have hHmem : W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr ∈ T.Can j := by
    rw [← hR1]; exact T.can_mem j hj _
  obtain ⟨tri4, eH, eS, -, ecan2⟩ := T.ih10 j hj _ S₂ hHmem hS₂mem
  obtain ⟨d2, hd2⟩ : ∃ d2, d2 = T.dec j
      (W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr) S₂ := ⟨_, rfl⟩
  rw [← hd2] at tri4 eH eS ecan2
  have hX2l : d2.X.length ≤ p' := by
    have := congrArg List.length eS
    simp only [List.length_append, FreeGroup.invRev_length] at this
    omega
  have eH0 : W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr =
      (W₀ ++ (List.replicate τ ρ).flatten) ++ ((List.replicate τ ρ).flatten ++
        ((List.replicate p' ρ).flatten ++ Xr)) := by
    rw [show 2 * τ + p' = τ + τ + p' by omega, rp_add, rp_add]
    simp only [List.append_assoc]
  have s1 : (List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) <:+
      W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
    rw [eH0]; exact List.suffix_append _ _
  have s2 : d2.D₁ ++ d2.X <:+ W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
    rw [eH, List.append_assoc]; exact List.suffix_append _ _
  have hshort2 : (d2.D₁ ++ d2.X).length <
      ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr)).length := by
    by_contra hc
    obtain ⟨K₁, hK₁⟩ := List.suffix_of_suffix_length_le s1 s2 (by omega)
    have s3 : d2.X <:+ (List.replicate p' ρ).flatten ++ Xr := by
      have r1 : d2.X <:+ W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
        rw [eH]; exact List.suffix_append _ _
      have r2 : (List.replicate p' ρ).flatten ++ Xr <:+
          W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr := by
        rw [eH0]
        exact ⟨W₀ ++ (List.replicate τ ρ).flatten ++ (List.replicate τ ρ).flatten,
          by simp only [List.append_assoc]⟩
      apply List.suffix_of_suffix_length_le r1 r2
      rw [List.length_append]
      omega
    obtain ⟨G₂, hG₂⟩ := s3
    rw [← hG₂] at hK₁
    have hK₁' : K₁ ++ (List.replicate τ ρ).flatten ++ G₂ = d2.D₁ := by
      apply List.append_cancel_right (bs := d2.X)
      rw [← hK₁]; simp only [List.append_assoc]
    apply hρfree d2.D₁ (j + 0) tri4.1 (by omega)
    exact ⟨K₁, G₂, hK₁'⟩
  obtain ⟨J', hJ'⟩ := List.suffix_of_suffix_length_le s2 s1 (Nat.le_of_lt hshort2)
  have hA'' : d2.A' = W₀ ++ (List.replicate τ ρ).flatten ++ J' := by
    apply List.append_cancel_right (bs := d2.D₁ ++ d2.X)
    rw [← List.append_assoc, ← eH, eH0, ← hJ']
    simp only [List.append_assoc]
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = J' ++ d2.D₃ ++ d2.B' := ⟨_, rfl⟩
  have hout2 : T.can j (W₀ ++ (List.replicate τ ρ).flatten ++
      ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) ++ S₂)) =
      W₀ ++ (List.replicate τ ρ).flatten ++ W₁ := by
    have eBase : W₀ ++ (List.replicate τ ρ).flatten ++
        ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) ++ S₂) =
        (W₀ ++ (List.replicate (2 * τ + p') ρ).flatten ++ Xr) ++ S₂ := by
      rw [eH0]; simp only [List.append_assoc]
    rw [eBase, ecan2, hA'', hW₁]
    simp only [List.append_assoc]
  have hR2 : ∀ e, T.can j (P ++ (List.replicate (p + 5 * τ + p' + e) ρ).flatten ++ Q) =
      W₀ ++ (List.replicate (e + τ) ρ).flatten ++ W₁ := by
    intro e
    have hmem' : (W₀ ++ (List.replicate e ρ).flatten) ++ (List.replicate τ ρ).flatten ++
        ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr)) ∈
          T.Can j := by
      have := T.can_mem j hj (P ++ (List.replicate (p + 5 * τ + (p' + e)) ρ).flatten)
      rw [hR1, show 2 * τ + (p' + e) = e + τ + τ + p' by omega, rp_add ρ (e + τ + τ),
        rp_add ρ (e + τ), rp_add ρ e] at this
      simp only [List.append_assoc] at this ⊢
      exact this
    have hb := Tower.can_block_left T h11 hj hρ hρρ hρrel hout2 hmem'
    rw [← T.can_append_can hj, ← hS₂, show p + 5 * τ + p' + e = p + 5 * τ + (p' + e) by omega,
      hR1, show 2 * τ + (p' + e) = e + τ + τ + p' by omega, rp_add ρ (e + τ + τ),
      rp_add ρ (e + τ), rp_add ρ e]
    have eMid : W₀ ++ ((List.replicate e ρ).flatten ++ (List.replicate τ ρ).flatten ++
        (List.replicate τ ρ).flatten ++ (List.replicate p' ρ).flatten) ++ Xr ++ S₂ =
        (W₀ ++ (List.replicate e ρ).flatten) ++ (List.replicate τ ρ).flatten ++
          ((List.replicate τ ρ).flatten ++ ((List.replicate p' ρ).flatten ++ Xr) ++ S₂) := by
      simp only [List.append_assoc]
    rw [eMid, hb]
    simp only [List.append_assoc]
  refine ⟨p + 5 * τ + p', W₀, (List.replicate τ ρ).flatten ++ W₁, fun e => ?_⟩
  rw [hR2, rp_add]
  simp only [List.append_assoc]

theorem shape_of_conj (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    {j : ℕ} (hj : (j : ℕ∞) ≤ R) {A B Xt Lw Rw : Wd m} {γ : ℕ}
    (hB : ∀ K, γ ≤ K → T.can j (List.replicate K B).flatten =
      Lw ++ (List.replicate (K - γ) Xt).flatten ++ Rw)
    (hXn : FreeGroup.mk Xt ^ n ∉ relN T.Rel j)
    (hconj : Conj (relN T.Rel j) A B) :
    ∃ (K₀ : ℕ) (W Z : Wd m), ∀ M, K₀ ≤ M →
      T.can j (List.replicate M A).flatten = W ++ (List.replicate (M - K₀) Xt).flatten ++ Z := by
  classical
  have hXne : Xt ≠ [] := ne_nil_of_pow_not_mem hXn
  obtain ⟨ρ, k, hρ, hk, hXρ⟩ := S41.exists_primitive_root _ Xt (le_refl _) hXne
  have hpowk : ∀ L, (List.replicate L Xt).flatten = (List.replicate (L * k) ρ).flatten := by
    intro L; rw [hXρ, S41.pow_mul]
  have hρrel : ∀ l, l ≤ j → (List.replicate n ρ).flatten ∉ T.Rel l := by
    intro l hl hmem
    apply hXn
    rw [hXρ]
    exact pow_mem_of_root hl hmem
  have hρρ : FreeGroup.IsReduced (ρ ++ ρ) := by
    have h := T.mem_can_isReduced hj (T.can_mem j hj (List.replicate (γ + 2) B).flatten)
    rw [hB _ (by omega), show γ + 2 - γ = 2 by omega, hpowk] at h
    apply h.infix
    rw [← S41.pow_two]
    exact ((TowerFull.pow_prefix_le (by omega)).isInfix).trans ⟨Lw, Rw, rfl⟩
  have hτk : τ ≤ τ * k := Nat.le_mul_of_pos_right τ hk
  have hw : Lw ++ (List.replicate τ ρ).flatten ++
      ((List.replicate (τ * k - τ) ρ).flatten ++ Rw) ∈ T.Can j := by
    have h := T.can_mem j hj (List.replicate (γ + τ) B).flatten
    rw [hB _ (by omega), show γ + τ - γ = τ by omega, hpowk,
      show τ * k = τ + (τ * k - τ) by omega, rp_add] at h
    simpa only [List.append_assoc] using h
  have hconj' : Conj (T.N j) A B := hconj
  obtain ⟨g, hg⟩ := conj_quot hconj'
  obtain ⟨Yw, hYw⟩ : ∃ Yw : Wd m, FreeGroup.mk Yw = g⁻¹ := ⟨(g⁻¹).toWord, FreeGroup.mk_toWord⟩
  have hcls : ∀ M, T.cls j (List.replicate M A).flatten =
      T.cls j (Yw ++ (List.replicate M B).flatten ++ FreeGroup.invRev Yw) := by
    intro M
    simp only [T.cls_append, T.cls_pow, T.cls_invRev]
    have e1 : T.cls j Yw = (QuotientGroup.mk' (T.N j) g)⁻¹ := by
      unfold Tower.cls; rw [hYw, map_inv]
    have e2 : T.cls j B = QuotientGroup.mk' (T.N j) g * T.cls j A *
        (QuotientGroup.mk' (T.N j) g)⁻¹ := hg
    rw [e1, e2, conj_pow]
    group
  have hAM : ∀ M, γ ≤ M → T.can j (List.replicate M A).flatten =
      T.can j ((Yw ++ Lw) ++ (List.replicate ((M - γ) * k) ρ).flatten ++
        (Rw ++ FreeGroup.invRev Yw)) := by
    intro M hM
    apply (T.cls_eq_iff hj).mp
    rw [hcls M]
    have e3 : (Yw ++ Lw) ++ (List.replicate ((M - γ) * k) ρ).flatten ++
        (Rw ++ FreeGroup.invRev Yw) = Yw ++ T.can j (List.replicate M B).flatten ++
          FreeGroup.invRev Yw := by
      rw [hB M hM, hpowk]; simp only [List.append_assoc]
    rw [e3]
    simp only [T.cls_append, T.cls_can hj]
  obtain ⟨N₂, W₀, W₁, hst⟩ := stab T h7 h11 h12 hj hρ hρρ hρrel hw (Yw ++ Lw)
    (Rw ++ FreeGroup.invRev Yw)
  refine ⟨γ + N₂, W₀, (List.replicate (N₂ * k - N₂) ρ).flatten ++ W₁, ?_⟩
  intro M hM
  have hMk : (M - γ) * k = (M - (γ + N₂)) * k + N₂ * k := by
    rw [← Nat.add_mul]; congr 1; omega
  have hN₂k : N₂ ≤ N₂ * k := Nat.le_mul_of_pos_right _ hk
  rw [hAM M (by omega), show (M - γ) * k = N₂ + ((M - (γ + N₂)) * k + (N₂ * k - N₂)) by omega,
    hst, rp_add, hpowk]
  simp only [List.append_assoc]

theorem bounded_infix {T : Tower m n τ δ R} {r κ : ℕ} {w w' : Wd m}
    (h : Bounded T r κ w) (hw : w' <:+: w) : Bounded T r κ w' :=
  fun a u ha hu hin => h a u ha hu (hin.trans hw)

theorem pow_form (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) {ρ Lw Rw : Wd m} (hρ : Primitive ρ)
    (hρρ : FreeGroup.IsReduced (ρ ++ ρ))
    (hρrel : ∀ l, l ≤ i + 1 → (List.replicate n ρ).flatten ∉ T.Rel l)
    (hw : Lw ++ (List.replicate τ ρ).flatten ++ Rw ∈ T.Can i) :
    ∃ E₃ V P D₃ : Wd m, T.Free i E₃ ∧ T.Free i D₃ ∧
      V.length ≤ τ * ρ.length ∧ P.length ≤ τ * ρ.length ∧
      (∀ N, V ++ (List.replicate N ρ).flatten ++ P <:+: (List.replicate (N + 2 * τ) ρ).flatten) ∧
      ∀ N, τ ≤ N → T.can i (List.replicate (N + 2 * τ) ρ).flatten =
        (E₃ ++ V) ++ (List.replicate N ρ).flatten ++ (P ++ D₃) ∧
        (E₃ ++ V) ++ (List.replicate N ρ).flatten ++ (P ++ D₃) ∈ T.Can i := by
  classical
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hS0 : T.SideFree i := T.sideFree_zero i h3
  have hρrel' : ∀ l, l ≤ i → (List.replicate n ρ).flatten ∉ T.Rel l :=
    fun l hl => hρrel l (by omega)
  have hρfree : ∀ (D : Wd m) (κ : ℕ), FreeMod n T.Rel τ κ D → κ ≤ i + 1 →
      ¬ (List.replicate τ ρ).flatten <:+: D :=
    fun D κ hD hκ => hD.2 ρ hρ (fun l _ hl => hρrel l (by omega))
  have hfam0 : ∀ N, τ ≤ N → Lw ++ (List.replicate N ρ).flatten ++ Rw ∈ T.Can i :=
    fun N hN => h11 i hi ρ Lw Rw Lw Rw hρ hρρ hρrel' hw hw N hN
  have hmemK0 := hfam0 (3 * τ) (by omega)
  have hpre : Lw ++ (List.replicate (3 * τ) ρ).flatten <+:
      Lw ++ (List.replicate (3 * τ) ρ).flatten ++ Rw := List.prefix_append _ _
  obtain ⟨A₁', D₁, D₃, tri, e1, e2⟩ := h12 i hi _ _ hmemK0 hpre
  obtain ⟨P, hP, hA₁'⟩ := suffix_pow_split (N := 3 * τ) (t := τ) (by omega) e1
    (hρfree D₁ (i + 0) tri.1 (by omega))
  rw [show 3 * τ - τ = 2 * τ by omega] at hA₁'
  have hG : T.can i (Lw ++ (List.replicate (3 * τ) ρ).flatten) =
      Lw ++ ((List.replicate (2 * τ) ρ).flatten ++ P ++ D₃) := by
    rw [e2, hA₁']; simp only [List.append_assoc]
  have hGmem : Lw ++ ((List.replicate (2 * τ) ρ).flatten ++ P ++ D₃) ∈ T.Can i := by
    rw [← hG]; exact T.can_mem i hi _
  obtain ⟨E₂, E₃, G', tri2, e3, e4⟩ := T.ih12_suffix h7 h12 (i := i)
    (by rw [Nat.add_zero]; exact hi) hGmem (List.suffix_append _ _)
  obtain ⟨V, hV, hG'⟩ := prefix_pow_split (N := 2 * τ) (t := τ) (Rr := P ++ D₃) (by omega)
    (by rw [← List.append_assoc]; exact e3) (hρfree E₂ (i + 0) tri2.2.1 (by omega))
  rw [show 2 * τ - τ = τ by omega] at hG'
  have hD₃D₁ : T.cls i D₃ = T.cls i D₁ := by
    have hc := T.triAt_cls tri
    rw [T.cls_nil, mul_one] at hc
    exact hc.symm
  have hPD : T.cls i (P ++ D₃) = T.cls i ρ ^ τ := by
    rw [T.cls_append, hD₃D₁, ← T.cls_append, hP, T.cls_pow]
  have hcls : T.cls i ((List.replicate (2 * τ) ρ).flatten ++ P ++ D₃) =
      T.cls i (List.replicate (3 * τ) ρ).flatten := by
    rw [List.append_assoc, T.cls_append, hPD, T.cls_pow, T.cls_pow, ← pow_add,
      show 2 * τ + τ = 3 * τ by omega]
  have hZ : T.can i (List.replicate (3 * τ) ρ).flatten =
      (E₃ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₃) := by
    rw [← (T.cls_eq_iff hi).mp hcls, e4, hG']; simp only [List.append_assoc]
  obtain ⟨-, -, fE₃⟩ := hS0 [] E₂ E₃ tri2
  obtain ⟨-, -, fD₃⟩ := hS0 D₁ [] D₃ tri
  have hZmem : (E₃ ++ V) ++ (List.replicate τ ρ).flatten ++ (P ++ D₃) ∈ T.Can i := by
    rw [← hZ]; exact T.can_mem i hi _
  have hfam : ∀ N, τ ≤ N →
      (E₃ ++ V) ++ (List.replicate N ρ).flatten ++ (P ++ D₃) ∈ T.Can i :=
    fun N hN => h11 i hi ρ (E₃ ++ V) (P ++ D₃) (E₃ ++ V) (P ++ D₃) hρ hρρ hρrel'
      hZmem hZmem N hN
  have hEV : T.cls i (E₃ ++ V) = T.cls i ρ ^ τ := by
    have h1 := congrArg (T.cls i) hZ
    rw [T.cls_can hi, T.cls_append, T.cls_append, hPD, T.cls_pow, T.cls_pow,
      show 3 * τ = τ + τ + τ by omega, pow_add, pow_add] at h1
    exact (mul_right_cancel (mul_right_cancel h1)).symm
  refine ⟨E₃, V, P, D₃, fE₃, fD₃, ?_, ?_, ?_, ?_⟩
  · have := congrArg List.length hV
    rw [List.length_append, length_flatten_replicate] at this
    omega
  · have := congrArg List.length hP
    rw [List.length_append, length_flatten_replicate] at this
    omega
  · intro N
    refine ⟨E₂, D₁, ?_⟩
    calc E₂ ++ (V ++ (List.replicate N ρ).flatten ++ P) ++ D₁
        = (E₂ ++ V) ++ (List.replicate N ρ).flatten ++ (P ++ D₁) := by
          simp only [List.append_assoc]
      _ = (List.replicate τ ρ).flatten ++ (List.replicate N ρ).flatten ++
          (List.replicate τ ρ).flatten := by rw [hV, hP]
      _ = (List.replicate (N + 2 * τ) ρ).flatten := by
          rw [← rp_add, ← rp_add, show τ + N + τ = N + 2 * τ by omega]
  · intro N hN
    refine ⟨T.can_eq_of_cls_mem hi (hfam N hN) ?_, hfam N hN⟩
    rw [T.cls_append, T.cls_append, hEV, hPD, T.cls_pow, T.cls_pow, ← pow_add, ← pow_add]
    congr 1
    omega

theorem bounded_mid (T : Tower m n τ δ R) {i : ℕ} (h3 : T.IH3At (i + 1)) {ρ E₃ V P D₃ : Wd m}
    {κ N : ℕ} (hρ : ρ ≠ []) (hρN : FreeGroup.mk ρ ^ n ∉ relN T.Rel (i + 1))
    (fE : T.Free i E₃) (fD : T.Free i D₃) (hVl : V.length ≤ τ * ρ.length)
    (hPl : P.length ≤ τ * ρ.length)
    (hmid : V ++ (List.replicate N ρ).flatten ++ P <:+: (List.replicate (N + 2 * τ) ρ).flatten)
    (hbd : Bounded T (i + 1) κ (List.replicate (N + 2 * τ) ρ).flatten)
    (hκ : 3 * τ + 2 ≤ κ) (hN : 2 ≤ N) :
    Bounded T (i + 1) (κ + τ) (E₃ ++ (V ++ (List.replicate N ρ).flatten ++ P) ++ D₃) := by
  intro a u ha hu hin
  have bE := Sec72.Free.bnd (rt_rot T h3) ha ((tfree_iff T i E₃).mp fE)
  have bD := Sec72.Free.bnd (rt_rot T h3) ha ((tfree_iff T i D₃).mp fD)
  have bM : ∀ v, v <:+: V ++ (List.replicate N ρ).flatten ++ P → FracPower a v →
      v.length ≤ κ * a.length := fun v hv hf => hbd a v ha hf (hv.trans hmid)
  have e1 : (κ + τ) * a.length = κ * a.length + τ * a.length := by ring
  rw [e1]
  rcases infix3_cases hin with h | h | ⟨u₁, u₃, hu', hu₁, hu₃⟩
  · obtain ⟨u₁, u₂, hu', hu₁, hu₂⟩ := infix_append_split h
    have b1 := bE u₁ hu₁ (S44.frac_infix hu ⟨[], u₂, by rw [hu']; simp⟩)
    have b2 := bM u₂ hu₂ (S44.frac_infix hu ⟨u₁, [], by rw [hu']; simp⟩)
    rw [hu', List.length_append]
    omega
  · obtain ⟨u₂, u₃, hu', hu₂, hu₃⟩ := infix_append_split h
    have b2 := bM u₂ hu₂ (S44.frac_infix hu ⟨[], u₃, by rw [hu']; simp⟩)
    have b3 := bD u₃ hu₃ (S44.frac_infix hu ⟨u₂, [], by rw [hu']; simp⟩)
    rw [hu', List.length_append]
    omega
  ·
    have b1 := bE u₁ hu₁.isInfix
      (S44.frac_infix hu ⟨[], V ++ (List.replicate N ρ).flatten ++ P ++ u₃, by
        rw [hu']; simp only [List.append_assoc, List.nil_append]⟩)
    have b3 := bD u₃ hu₃.isInfix
      (S44.frac_infix hu ⟨u₁ ++ (V ++ (List.replicate N ρ).flatten ++ P), [], by
        rw [hu']; simp only [List.append_nil]⟩)
    have hρN' : FracPower a (List.replicate N ρ).flatten := S44.frac_infix hu
      ⟨u₁ ++ V, P ++ u₃, by rw [hu']; simp only [List.append_assoc]⟩
    rcases Nat.lt_or_ge (N * ρ.length) (ρ.length + a.length) with hsm | hbig
    · have m3 : 2 * ρ.length ≤ N * ρ.length := Nat.mul_le_mul_right _ hN
      have m4 : τ * ρ.length ≤ τ * a.length := Nat.mul_le_mul_left _ (by omega)
      have m5 : (3 * τ + 2) * a.length ≤ κ * a.length := Nat.mul_le_mul_right _ hκ
      have m6 : (3 * τ + 2) * a.length = 3 * (τ * a.length) + 2 * a.length := by ring
      rw [hu']
      simp only [List.length_append, length_flatten_replicate]
      omega
    · exfalso
      obtain ⟨c, s', hcs⟩ := fw_power (L := N) (rt_prim T h3 a ha) hρ hρN' (List.infix_refl _)
        (by rw [length_flatten_replicate]; exact hbig)
      apply hρN
      rw [hcs]
      exact pow_mem_of_root (le_refl _) (rt_rot T h3 a ha c)

theorem cycRed_of_cycl (T : Tower m n τ δ R) {i : ℕ} {A : Wd m} (h : A ∈ T.Cycl i) :
    CycRed A := by
  cases i with
  | zero => exact h
  | succ i => exact h.1

theorem cycl_witness (T : Tower m n τ δ R) {i : ℕ} {A : Wd m} (h : A ∈ T.Cycl i) :
    ∃ Lw Rw : Wd m, Lw ++ (List.replicate τ A).flatten ++ Rw ∈ T.Can i := by
  cases i with
  | zero =>
    have hc : FreeGroup.IsCyclicallyReduced A := isCyclicallyReduced_of_cycRed h
    refine ⟨[], [], ?_⟩
    rw [List.nil_append, List.append_nil]
    exact T.mem_can_zero_of_isReduced (hc.flatten_replicate τ).isReduced
  | succ i =>
    obtain ⟨-, ⟨B, hB, s, t, hst⟩, -⟩ := h
    exact ⟨s, t, by rw [hst]; exact hB⟩

theorem cycl_of_ihUpper (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A W Z At : Wd m}
    {K M₀ : ℕ} (hKM : K ≤ M₀)
    (hcan : ∀ M, M₀ ≤ M → T.can i (List.replicate M A).flatten =
      W ++ (List.replicate (M - K) At).flatten ++ Z)
    (hAt : FreeGroup.mk At ^ n ∉ relN T.Rel i) : At ∈ T.Cycl i := by
  have hpow : ∀ t, (List.replicate t At).flatten <:+: T.can i (List.replicate (M₀ + t) A).flatten := by
    intro t
    rw [hcan _ (by omega)]
    refine List.IsInfix.trans ?_ ⟨W, Z, rfl⟩
    exact (TowerFull.pow_prefix_le (by omega)).isInfix
  have hcyc : CycRed At := by
    have h := T.mem_can_isReduced hi (T.can_mem i hi (List.replicate (M₀ + 2) A).flatten)
    apply h.infix
    rw [← S41.pow_two]
    exact hpow 2
  cases i with
  | zero => exact hcyc
  | succ i =>
    have hne : At ≠ [] := ne_nil_of_pow_not_mem hAt
    obtain ⟨A₁, K', hA₁, hK', hdef⟩ := S41.exists_primitive_root _ At (le_refl _) hne
    refine ⟨hcyc, ⟨_, T.can_mem (i + 1) hi (List.replicate (M₀ + τ) A).flatten, hpow τ⟩,
      A₁, K', hK', hA₁, hdef, fun j hj hmem => hAt ?_⟩
    rw [hdef]
    exact pow_mem_of_root hj hmem

theorem case_one (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hτ : 2 ≤ τ) (hn : 34 * τ + 6 ≤ n) {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hUpper : IH13At T i) {X W : Wd m} (hBc : X ++ W ++ FreeGroup.invRev X ∈ T.Can i)
    (hW : CycRed W) (hWf : FreeOf n T.Rel (3 * τ) (i + 1) W)
    (hBn : FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) ^ n ∉ relN T.Rel (i + 1)) :
    ∃ (γ : ℕ) (Lw Rw Xt : Wd m),
      (∀ K, γ ≤ K → T.can (i + 1) (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
        Lw ++ (List.replicate (K - γ) Xt).flatten ++ Rw) ∧
      Conj (relN T.Rel (i + 1)) (X ++ W ++ FreeGroup.invRev X) Xt := by
  have hBn_i : FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) ^ n ∉ relN T.Rel i :=
    fun h => hBn (T.N_mono (Nat.le_succ i) h)
  obtain ⟨K₁, M₁, W', Z', At, hK, hcan, hconjAt⟩ := hUpper _ hBn_i
  have hcan' : ∀ K, M₁ ≤ K →
      T.can i (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
        (W' ++ (List.replicate (M₁ - K₁) At).flatten) ++
          (List.replicate (K - M₁) At).flatten ++ Z' := by
    intro K hKM
    rw [hcan K hKM, show K - K₁ = (M₁ - K₁) + (K - M₁) by omega, rp_add]
    simp only [List.append_assoc]
  have hWn : FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1) := fun h =>
    hBn (conj_pow_mem (conj_conj_decomp X W) h)
  obtain ⟨-, γ', Tw', S', hcan2⟩ := lemma_7_24_at T h7 h11 h12 hτ hn hi1 X W hBc hW hWf hWn
    M₁ _ Z' At hcan' hconjAt
  exact ⟨γ', Tw', S', At, hcan2, conj_mono (T.N_mono (Nat.le_succ i)) hconjAt⟩

theorem conj_refl' {N : Subgroup (FreeGroup (Fin m))} (A : Wd m) : Conj N A A :=
  ⟨1, by rw [one_mul, inv_one, mul_one, mul_inv_cancel]; exact one_mem _⟩

end S72c

end BurnsideOdd
end

-- BurnsideOdd/IH12
section
namespace BurnsideOdd

namespace Ind12

open Ind

variable {m n τ k : ℕ}

theorem freeMod_nil_of {Rel : ℕ → Set (Wd m)} {α j : ℕ} {D : Wd m}
    (h : FreeMod n Rel α j D) : FreeMod n Rel α j [] :=
  h.infix List.nil_infix

section Components

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

theorem can_mem_r (hext : ∀ A, D.can A = D.can (T.can k A))
    (h1 : D.Can = D.can '' T.Can k) (A : Wd m) : D.can A ∈ D.Can := by
  rw [h1, hext A]
  exact ⟨T.can k A, T.toTower.can_mem k le_rfl A, rfl⟩

theorem equiv_r (hext : ∀ A, D.can A = D.can (T.can k A))
    (h1 : D.Can = D.can '' T.Can k) (h6 : ∀ A, A ∈ D.Can → D.can A = A)
    (h8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B) (A : Wd m) :
    (FreeGroup.mk A)⁻¹ * FreeGroup.mk (D.can A) ∈ relN (setData T D).Rel (k + 1) :=
  (h8 A (D.can A)).mpr (h6 _ (can_mem_r T D hext h1 A)).symm

theorem tri_of_common_prefix (hext : ∀ A, D.can A = D.can (T.can k A))
    (h1 : D.Can = D.can '' T.Can k) (h6 : ∀ A, A ∈ D.Can → D.can A = A)
    (h8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B) {A₁ Q D₁ D₃ : Wd m}
    (hD₁ : FreeMod n (setData T D).Rel τ (k + 1) D₁)
    (hD₃ : FreeMod n (setData T D).Rel τ (k + 1) D₃)
    (hA : A₁ = Q ++ D₁) (hC : D.can A₁ = Q ++ D₃) :
    CanTriAt n τ (setData T D).Rel (k + 1) (k + 1) D₁ [] D₃ := by
  refine ⟨hD₁, freeMod_nil_of hD₁, hD₃, ?_⟩
  have e := equiv_r T D hext h1 h6 h8 A₁
  rw [hC, hA] at e
  have hN : (relN (setData T D).Rel (k + 1)).Normal := by
    unfold relN
    infer_instance
  have e2 : FreeGroup.mk D₁ * FreeGroup.mk ([] : Wd m) * (FreeGroup.mk D₃)⁻¹ =
      FreeGroup.mk D₁ * ((FreeGroup.mk (Q ++ D₁))⁻¹ * FreeGroup.mk (Q ++ D₃))⁻¹ *
        (FreeGroup.mk D₁)⁻¹ := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.one_eq_mk]
    group
  rw [e2]
  exact hN.conj_mem _ (inv_mem e) _

theorem prefix_side (hext : ∀ A, D.can A = D.can (T.can k A))
    (h1 : D.Can = D.can '' T.Can k) (h6 : ∀ A, A ∈ D.Can → D.can A = A)
    (h8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (hBase : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
      FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1))
    (hMid : ∀ A B, A ∈ D.Can → B ∈ D.Can →
      (D.dec A B).Holds n τ 0 (setData T D).Rel D.can (k + 1) A B)
    (A A₁ : Wd m) (hA : A ∈ D.Can) (hpre : A₁ <+: A) :
    ∃ P D₁ : Wd m, A₁ = P ++ D₁ ∧ P <+: D.can A₁ ∧
      FreeMod n (setData T D).Rel τ (k + 1) D₁ := by
  obtain ⟨A₂, rfl⟩ := hpre
  have hB : D.can (FreeGroup.invRev A₂) ∈ D.Can := can_mem_r T D hext h1 _
  have hH := hMid _ _ hA hB
  unfold Dec10.Holds at hH
  obtain ⟨htri, hAd, hBd, -, hcd⟩ := hH
  generalize D.dec (A₁ ++ A₂) (D.can (FreeGroup.invRev A₂)) = d at htri hAd hBd hcd
  generalize hBdef : D.can (FreeGroup.invRev A₂) = B at hB hBd hcd
  have e1 : (FreeGroup.mk (FreeGroup.invRev A₂))⁻¹ * FreeGroup.mk B ∈
      relN (setData T D).Rel (k + 1) := by
    rw [h8, h6 B hB, hBdef]
  have hcan : D.can (A₁ ++ A₂ ++ B) = D.can A₁ := by
    rw [← h8]
    have e2 : (FreeGroup.mk (A₁ ++ A₂ ++ B))⁻¹ * FreeGroup.mk A₁ =
        ((FreeGroup.mk (FreeGroup.invRev A₂))⁻¹ * FreeGroup.mk B)⁻¹ := by
      rw [← FreeGroup.inv_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
      group
    rw [e2]
    exact inv_mem e1
  rw [hcan] at hcd
  have s1 : A₂ <:+ A₁ ++ A₂ := List.suffix_append A₁ A₂
  have s2 : d.X <:+ A₁ ++ A₂ := by
    rw [hAd]
    exact List.suffix_append _ _
  have hX : d.X.length ≤ A₂.length := by
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    obtain ⟨Y, hY⟩ := List.suffix_of_suffix_length_le s1 s2 hlt.le
    have hYne : Y ≠ [] := by
      intro h
      rw [h, List.nil_append] at hY
      rw [← hY] at hlt
      exact lt_irrefl _ hlt
    have hBW : B = FreeGroup.invRev A₂ ++ (FreeGroup.invRev Y ++ d.D₂ ++ d.B') := by
      rw [hBd, ← hY, FreeGroup.invRev_append]
      simp only [List.append_assoc]
    have hWin : FreeGroup.invRev Y ++ d.D₂ ++ d.B' <:+: B :=
      ⟨FreeGroup.invRev A₂, [], by rw [hBW, List.append_nil]⟩
    have hWne : FreeGroup.invRev Y ++ d.D₂ ++ d.B' ≠ [] := by
      intro h
      simp only [List.append_eq_nil_iff] at h
      have hl := congrArg List.length h.1.1
      rw [FreeGroup.invRev_length, List.length_nil] at hl
      exact hYne (List.eq_nil_of_length_eq_zero hl)
    apply hBase B _ hB hWin hWne
    have e3 : FreeGroup.mk (FreeGroup.invRev Y ++ d.D₂ ++ d.B') =
        (FreeGroup.mk (FreeGroup.invRev A₂))⁻¹ * FreeGroup.mk B := by
      rw [hBW, ← FreeGroup.mul_mk (L₁ := FreeGroup.invRev A₂), inv_mul_cancel_left]
    rw [e3]
    exact e1
  obtain ⟨A₂₀, hA₂₀⟩ := List.suffix_of_suffix_length_le s2 s1 hX
  have hcut : A₁ ++ A₂₀ = d.A' ++ d.D₁ := by
    have h := hAd
    rw [← hA₂₀, ← List.append_assoc] at h
    exact List.append_cancel_right h
  have p1 : d.A' <+: A₁ ++ A₂₀ := by
    rw [hcut]
    exact List.prefix_append _ _
  have pC : d.A' <+: D.can A₁ := ⟨d.D₃ ++ d.B', by rw [hcd, List.append_assoc]⟩
  by_cases hlen : d.A'.length ≤ A₁.length
  · obtain ⟨T₁, hT₁⟩ := List.prefix_of_prefix_length_le p1 (List.prefix_append A₁ A₂₀) hlen
    refine ⟨d.A', T₁, hT₁.symm, pC, ?_⟩
    have hp : T₁ <+: d.D₁ := by
      refine ⟨A₂₀, ?_⟩
      apply List.append_cancel_left (as := d.A')
      rw [← List.append_assoc, hT₁, hcut]
    exact htri.1.infix hp.isInfix
  · replace hlen := Nat.lt_of_not_le hlen
    have hpA : A₁ <+: d.A' :=
      List.prefix_of_prefix_length_le (List.prefix_append A₁ A₂₀) p1 hlen.le
    exact ⟨A₁, [], (List.append_nil A₁).symm, hpA.trans pC, freeMod_nil_of htri.1⟩

end Components

def TailFree (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) : Prop :=
  ∀ A A₁ : Wd m, A ∈ D.Can → A₁ <+: A →
    ∃ P D₃ : Wd m, P <+: A₁ ∧ D.can A₁ = P ++ D₃ ∧ FreeMod n (setData T D).Rel τ (k + 1) D₃

theorem ih12_of_others (T : TowerFull m n τ 0 (k : ℕ∞)) (_hspec : T.toTower.RelSpecUpTo k)
    (D : RankData m) (hext : ∀ A, D.can A = D.can (T.can k A))
    (h1 : D.Can = D.can '' T.Can k) (h6 : ∀ A, A ∈ D.Can → D.can A = A)
    (h8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (hBase : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
      FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1))
    (hMid : ∀ A B, A ∈ D.Can → B ∈ D.Can →
      (D.dec A B).Holds n τ 0 (setData T D).Rel D.can (k + 1) A B)
    (htail : TailFree T D) :
    ∀ (A A₁ : Wd m), A ∈ D.Can → A₁ <+: A →
      ∃ A₁' D₁ D₃ : Wd m, CanTriAt n τ (setData T D).Rel (k + 1) (k + 1) D₁ [] D₃ ∧
        A₁ = A₁' ++ D₁ ∧ D.can A₁ = A₁' ++ D₃ := by
  intro A A₁ hA hpre
  obtain ⟨P₁, T₁, hA₁, hP₁, hT₁⟩ := prefix_side T D hext h1 h6 h8 hBase hMid A A₁ hA hpre
  obtain ⟨P₂, T₃, hP₂, hC, hT₃⟩ := htail A A₁ hA hpre
  have q1 : P₁ <+: A₁ := ⟨T₁, hA₁.symm⟩
  by_cases hl : P₁.length ≤ P₂.length
  · obtain ⟨S, hS⟩ := List.prefix_of_prefix_length_le q1 hP₂ hl
    obtain ⟨U, hU⟩ := hP₂
    have hTU : T₁ = S ++ U := by
      apply List.append_cancel_left (as := P₁)
      rw [← hA₁, ← List.append_assoc, hS, hU]
    have fU : FreeMod n (setData T D).Rel τ (k + 1) U := by
      rw [hTU] at hT₁
      exact hT₁.infix (List.suffix_append S U).isInfix
    exact ⟨P₂, U, T₃, tri_of_common_prefix T D hext h1 h6 h8 fU hT₃ hU.symm hC, hU.symm, hC⟩
  · replace hl := Nat.lt_of_not_le hl
    obtain ⟨S, hS⟩ := List.prefix_of_prefix_length_le hP₂ q1 hl.le
    obtain ⟨V, hV⟩ := hP₁
    have hTV : T₃ = S ++ V := by
      apply List.append_cancel_left (as := P₂)
      rw [← hC, ← hV, ← hS, List.append_assoc]
    have fV : FreeMod n (setData T D).Rel τ (k + 1) V := by
      rw [hTV] at hT₃
      exact hT₃.infix (List.suffix_append S V).isInfix
    exact ⟨P₁, T₁, V, tri_of_common_prefix T D hext h1 h6 h8 hT₁ fV hA₁ hV.symm, hA₁, hV.symm⟩

end Ind12

end BurnsideOdd
end

-- BurnsideOdd/Section71d
section
namespace BurnsideOdd

namespace S71d

open Ind

variable {m : ℕ}

def seg {α : Type*} (L : List α) (i j : ℕ) : List α := (L.take j).drop i

theorem seg_infix {α : Type*} (L : List α) (i j : ℕ) : seg L i j <:+: L :=
  (List.drop_suffix _ _).isInfix.trans (List.take_prefix _ _).isInfix

theorem seg_sub {α : Type*} (L : List α) {i i' j j' : ℕ} (hi : i ≤ i') (hj : j' ≤ j) :
    seg L i' j' <:+: seg L i j := by
  unfold seg
  have e1 : L.take j' = (L.take j).take j' := by rw [List.take_take, Nat.min_eq_left hj]
  rw [e1]
  have e2 : ((L.take j).take j').drop i' = (((L.take j).take j').drop i).drop (i' - i) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [e2]
  refine (List.drop_suffix _ _).isInfix.trans ?_
  rw [List.drop_take]
  exact (List.take_prefix _ _).isInfix

theorem seg_congr {α : Type*} {L₁ L₂ : List α} {c : ℕ} (h : L₁.take c = L₂.take c) {i j : ℕ}
    (hj : j ≤ c) : seg L₁ i j = seg L₂ i j := by
  unfold seg
  have e1 : L₁.take j = (L₁.take c).take j := by rw [List.take_take, Nat.min_eq_left hj]
  have e2 : L₂.take j = (L₂.take c).take j := by rw [List.take_take, Nat.min_eq_left hj]
  rw [e1, e2, h]

theorem take_congr_le {α : Type*} {L₁ L₂ : List α} {c : ℕ} (h : L₁.take c = L₂.take c) {j : ℕ}
    (hj : j ≤ c) : L₁.take j = L₂.take j := by
  have e1 : L₁.take j = (L₁.take c).take j := by rw [List.take_take, Nat.min_eq_left hj]
  have e2 : L₂.take j = (L₂.take c).take j := by rw [List.take_take, Nat.min_eq_left hj]
  rw [e1, e2, h]

theorem seg_mid {α : Type*} (P M Q : List α) :
    seg (P ++ M ++ Q) P.length ((P ++ M ++ Q).length - Q.length) = M := by
  unfold seg
  have e : (P ++ M ++ Q).length - Q.length = (P ++ M).length := by simp; omega
  rw [e, List.take_left, List.drop_left]

theorem split3 {α : Type*} (L : List α) {t a : ℕ} (h : t ≤ a) :
    L = L.take t ++ seg L t a ++ L.drop a := by
  unfold seg
  have e : L.take t = (L.take a).take t := by rw [List.take_take, Nat.min_eq_left h]
  rw [e, List.take_append_drop, List.take_append_drop]

theorem left_fold {α : Type*} (Fr : List α → Prop) (hFr : ∀ u v, Fr u → v <:+: u → Fr v)
    (A C : List α) (h a p p' q : ℕ) (hha : h ≤ a)
    (hp : p ≤ h) (hpq : p + q ≤ C.length) (hPC : A.take p = C.take p)
    (hM : Fr (seg C p (C.length - q)))
    (hp'q : p' + q ≤ C.length) (hP'A : A.take p' = C.take p')
    (hF : p' < a → Fr (seg A p' a)) (hE : Fr (seg A h a))
    (hx : 1 ≤ h → Fr (seg A (h - 1) a)) :
    ∃ t, p ≤ t ∧ t ≤ h ∧ t + q ≤ C.length ∧ A.take t = C.take t ∧ Fr (seg A t a) ∧
      Fr (seg C t (C.length - q)) ∧ (t = h → p = h) := by
  by_cases h1 : p' ≤ p
  ·
    by_cases h0 : p' < a
    · exact ⟨p, le_rfl, hp, hpq, hPC, hFr _ _ (hF h0) (seg_sub A h1 le_rfl), hM, fun e => e⟩
    · have e : p = h := by omega
      exact ⟨p, le_rfl, hp, hpq, hPC, by rw [e]; exact hE, hM, fun e => e⟩
  by_cases h2 : a ≤ p'
  ·
    refine ⟨p, le_rfl, hp, hpq, hPC, ?_, hM, fun e => e⟩
    rw [seg_congr hP'A h2]
    exact hFr _ _ hM (seg_sub C le_rfl (by omega))
  by_cases h3 : p' < h
  ·
    refine ⟨p', by omega, by omega, hp'q, hP'A, hF (by omega), hFr _ _ hM (seg_sub C (by omega) le_rfl),
      fun e => by omega⟩
  by_cases h4 : p = h
  · exact ⟨p, le_rfl, hp, hpq, hPC, by rw [h4]; exact hE, hM, fun e => e⟩
  ·
    refine ⟨h - 1, by omega, by omega, by omega, take_congr_le hP'A (by omega), hx (by omega),
      hFr _ _ hM (seg_sub C (by omega) le_rfl), fun e => by omega⟩

theorem seg_reverse {α : Type*} (L : List α) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L.length) :
    seg L.reverse i j = (seg L (L.length - j) (L.length - i)).reverse := by
  unfold seg
  rw [List.take_reverse, List.drop_reverse, List.drop_take]
  have e1 : (L.drop (L.length - j)).length - i = j - i := by
    rw [List.length_drop]; omega
  have e2 : L.length - i - (L.length - j) = j - i := by omega
  rw [e1, e2]

theorem take_reverse' {α : Type*} (L : List α) (s : ℕ) :
    L.reverse.take s = (L.drop (L.length - s)).reverse := List.take_reverse

theorem right_fold {α : Type*} (Fr : List α → Prop) (hFr : ∀ u v, Fr u → v <:+: u → Fr v)
    (B C : List α) (h b q q' t : ℕ) (hhb : h ≤ b) (hbB : b ≤ B.length)
    (hp : q ≤ h) (hpq : t + q ≤ C.length)
    (hQC : B.drop (B.length - q) = C.drop (C.length - q))
    (hM : Fr (seg C t (C.length - q)))
    (hq't : t + q' ≤ C.length) (hQ'B : B.drop (B.length - q') = C.drop (C.length - q'))
    (hF : q' < b → Fr (seg B (B.length - b) (B.length - q')))
    (hE : Fr (seg B (B.length - b) (B.length - h)))
    (hx : 1 ≤ h → Fr (seg B (B.length - b) (B.length - (h - 1)))) :
    ∃ s, q ≤ s ∧ s ≤ h ∧ t + s ≤ C.length ∧ B.drop (B.length - s) = C.drop (C.length - s) ∧
      Fr (seg B (B.length - b) (B.length - s)) ∧ Fr (seg C t (C.length - s)) ∧
      (s = h → q = h) := by
  have hFr' : ∀ u v : List α, Fr u.reverse → v <:+: u → Fr v.reverse :=
    fun u v hu hv => hFr _ _ hu (List.reverse_infix.mpr hv)
  have tr : ∀ (L : List α) (i j : ℕ), i ≤ j → j ≤ L.length →
      (Fr (seg L (L.length - j) (L.length - i)) ↔ Fr (seg L.reverse i j).reverse) := by
    intro L i j hij hj
    rw [seg_reverse L hij hj, List.reverse_reverse]
  have tk : ∀ (L₁ L₂ : List α) (s : ℕ), L₁.drop (L₁.length - s) = L₂.drop (L₂.length - s) →
      L₁.reverse.take s = L₂.reverse.take s := by
    intro L₁ L₂ s hs
    rw [take_reverse', take_reverse', hs]
  have tk' : ∀ (L₁ L₂ : List α) (s : ℕ), L₁.reverse.take s = L₂.reverse.take s →
      L₁.drop (L₁.length - s) = L₂.drop (L₂.length - s) := by
    intro L₁ L₂ s hs
    rw [take_reverse', take_reverse'] at hs
    exact List.reverse_injective hs
  have hCq : C.length - (C.length - t) = t := by omega
  obtain ⟨s, h1, h2, h3, h4, h5, h6, h7⟩ := left_fold (fun u => Fr u.reverse) hFr'
    B.reverse C.reverse h b q q' t hhb hp (by rw [List.length_reverse]; omega)
    (tk B C q hQC)
    (by rw [List.length_reverse]
        have := (tr C q (C.length - t) (by omega) (by omega)).mp
        rw [hCq] at this
        exact this hM)
    (by rw [List.length_reverse]; omega) (tk B C q' hQ'B)
    (fun hq => (tr B q' b hq.le hbB).mp (hF hq)) ((tr B h b hhb hbB).mp hE)
    (fun e => (tr B (h - 1) b (by omega) hbB).mp (hx e))
  rw [List.length_reverse] at h3
  refine ⟨s, h1, h2, by omega, tk' B C s h4, (tr B s b (by omega) hbB).mpr h5, ?_, h7⟩
  rw [List.length_reverse] at h6
  have := (tr C s (C.length - t) (by omega) (by omega)).mpr h6
  rw [hCq] at this
  exact this

theorem invRev_singleton (g : Fin m × Bool) : FreeGroup.invRev [g] = [(g.1, !g.2)] := by
  simp [FreeGroup.invRev]

theorem invRev_suffix_of_prefix {L₁ L₂ : Wd m} (h : L₁ <+: L₂) :
    FreeGroup.invRev L₁ <:+ FreeGroup.invRev L₂ := by
  obtain ⟨t, ht⟩ := h
  exact ⟨FreeGroup.invRev t, by rw [← ht, FreeGroup.invRev_append]⟩

theorem cancel_bound {A B U V X G : Wd m} (hA : A = U ++ X)
    (hB : B = FreeGroup.invRev X ++ V) (hr : FreeGroup.IsReduced (U ++ V))
    (hGA : G <:+ A) (hGB : G <:+ FreeGroup.invRev B) : G.length ≤ X.length := by
  by_contra hlt0
  have hlt : X.length < G.length := by omega
  have hBi : FreeGroup.invRev B = FreeGroup.invRev V ++ X := by
    rw [hB, FreeGroup.invRev_append, FreeGroup.invRev_invRev]
  rw [hA] at hGA
  rw [hBi] at hGB
  have hXG : X <:+ G := List.suffix_of_suffix_length_le (List.suffix_append _ _) hGA hlt.le
  obtain ⟨W, hW⟩ := hXG
  obtain ⟨s, hs⟩ := hGA
  obtain ⟨s', hs'⟩ := hGB
  rw [← hW, ← List.append_assoc] at hs hs'
  have hU : s ++ W = U := List.append_cancel_right hs
  have hV : s' ++ W = FreeGroup.invRev V := List.append_cancel_right hs'
  have hWl : W.length = G.length - X.length := by
    have := congrArg List.length hW
    simp only [List.length_append] at this
    omega
  rcases List.eq_nil_or_concat W with hW0 | ⟨W', g, hWg⟩
  · rw [hW0] at hWl
    simp only [List.length_nil] at hWl
    omega
  · rw [List.concat_eq_append] at hWg
    have hV' : V = (g.1, !g.2) :: FreeGroup.invRev (s' ++ W') := by
      have e := congrArg FreeGroup.invRev hV
      rw [FreeGroup.invRev_invRev, hWg, ← List.append_assoc, FreeGroup.invRev_append,
        invRev_singleton] at e
      rw [← e]
      rfl
    rw [← hU, hWg, hV'] at hr
    have hinf : [g, (g.1, !g.2)] <:+: s ++ (W' ++ [g]) ++
        (g.1, !g.2) :: FreeGroup.invRev (s' ++ W') :=
      ⟨s ++ W', FreeGroup.invRev (s' ++ W'), by simp⟩
    have h2 := FreeGroup.IsReduced.infix hr hinf
    rw [FreeGroup.isReduced_cons_cons] at h2
    have h3 := h2.1 rfl
    cases hg : g.2 <;> simp [hg] at h3

theorem tri_rel {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (a d1 x d2 b d3 : G)
    (h : (a * d1 * x * (x⁻¹ * d2 * b))⁻¹ * (a * d3 * b) ∈ N) : d1 * d2 * d3⁻¹ ∈ N := by
  have e : d1 * d2 * d3⁻¹ =
      (d3 * b) * ((a * d1 * x * (x⁻¹ * d2 * b))⁻¹ * (a * d3 * b))⁻¹ * (d3 * b)⁻¹ := by
    group
  rw [e]
  exact Subgroup.Normal.conj_mem inferInstance _ (inv_mem h) _

theorem grp_right {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (a b c : G)
    (h : (a * b)⁻¹ * c ∈ N) : (c * b⁻¹)⁻¹ * a ∈ N := by
  have e : (c * b⁻¹)⁻¹ * a = b * ((a * b)⁻¹ * c)⁻¹ * b⁻¹ := by group
  rw [e]
  exact Subgroup.Normal.conj_mem inferInstance _ (inv_mem h) _

theorem grp_left {G : Type*} [Group G] (N : Subgroup G) (a b c : G)
    (h : (a * b)⁻¹ * c ∈ N) : (a⁻¹ * c)⁻¹ * b ∈ N := by
  have e : (a⁻¹ * c)⁻¹ * b = ((a * b)⁻¹ * c)⁻¹ := by group
  rw [e]
  exact inv_mem h

instance relN_normal (R : ℕ → Set (Wd m)) (i : ℕ) : (relN R i).Normal := by
  unfold relN
  infer_instance

theorem seg_eq {α : Type*} {L P M Q : List α} (h : L = P ++ M ++ Q) {i j : ℕ}
    (hi : i = P.length) (hj : j = P.length + M.length) : seg L i j = M := by
  have e : j = (P ++ M ++ Q).length - Q.length := by simp; omega
  rw [h, hi, e, seg_mid]

theorem length_seg {α : Type*} (L : List α) {i j : ℕ} (hj : j ≤ L.length) :
    (seg L i j).length = j - i := by
  simp [seg]
  omega

theorem take_seg {α : Type*} (L : List α) {t a : ℕ} (h : t ≤ a) :
    L.take t ++ seg L t a = L.take a := by
  unfold seg
  have e : L.take t = (L.take a).take t := by rw [List.take_take, Nat.min_eq_left h]
  rw [e, List.take_append_drop]

theorem seg_drop {α : Type*} (L : List α) {i j : ℕ} (h : i ≤ j) :
    seg L i j ++ L.drop j = L.drop i := by
  unfold seg
  rw [List.drop_take]
  have e : L.drop j = (L.drop i).drop (j - i) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [e, List.take_append_drop]

theorem pre_take {α : Type*} {L₁ L₂ : List α} (h : L₁ <+: L₂) : L₂.take L₁.length = L₁ :=
  (List.prefix_iff_eq_take.mp h).symm

theorem suf_drop {α : Type*} {L₁ L₂ : List α} (h : L₁ <:+ L₂) :
    L₂.drop (L₂.length - L₁.length) = L₁ :=
  (List.suffix_iff_eq_drop.mp h).symm

theorem pow_succ_eq {α : Type*} (V : List α) (k : ℕ) :
    (List.replicate (k + 1) V).flatten = V ++ (List.replicate k V).flatten := by
  simp [List.replicate_succ]

theorem pow_succ_eq' {α : Type*} (V : List α) (k : ℕ) :
    (List.replicate (k + 1) V).flatten = (List.replicate k V).flatten ++ V := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ_eq, ih, ← List.append_assoc, ← pow_succ_eq, ih]

theorem infix_cons_pow {α : Type*} {x : α} {E V : List α} {k : ℕ} (hV : V ≠ [])
    (h : (List.replicate (k + 1) V).flatten <:+: x :: E) :
    (List.replicate k V).flatten <:+: E := by
  rcases List.infix_cons_iff.mp h with h1 | h1
  · obtain ⟨t, ht⟩ := h1
    obtain ⟨c, v, rfl⟩ := List.exists_cons_of_ne_nil hV
    rw [pow_succ_eq] at ht
    simp only [List.cons_append, List.cons.injEq] at ht
    exact ⟨v, t, by rw [← ht.2, List.append_assoc]⟩
  · exact (List.suffix_append _ _).isInfix.trans (by rw [← pow_succ_eq]; exact h1)

theorem reverse_pow {α : Type*} (V : List α) (k : ℕ) :
    ((List.replicate k V).flatten).reverse = (List.replicate k V.reverse).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ_eq, List.reverse_append, ih, pow_succ_eq']

theorem infix_snoc_pow {α : Type*} {x : α} {E V : List α} {k : ℕ} (hV : V ≠ [])
    (h : (List.replicate (k + 1) V).flatten <:+: E ++ [x]) :
    (List.replicate k V).flatten <:+: E := by
  have h1 : (List.replicate (k + 1) V.reverse).flatten <:+: x :: E.reverse := by
    rw [← reverse_pow]
    have := List.reverse_infix.mpr h
    simpa using this
  have h2 := infix_cons_pow (by simpa using hV) h1
  rw [← reverse_pow] at h2
  exact List.reverse_infix.mp h2

theorem pow_inj {α : Type*} {a b : List α} {n : ℕ} (hn : 1 ≤ n)
    (h : (List.replicate n a).flatten = (List.replicate n b).flatten) : a = b := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have la := congrArg List.length h
  simp only [length_flatten_replicate] at la
  have hl : a.length = b.length := Nat.eq_of_mul_eq_mul_left (by omega) la
  rw [pow_succ_eq, pow_succ_eq] at h
  exact List.append_inj_left h hl

section Tower

variable {n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

abbrev Fr : Wd m → Prop := FreeMod n (setData T D).Rel τ (k + 1)

theorem fr_infix {u v : Wd m} (hu : Fr T D u) (h : v <:+: u) : Fr T D v :=
  ⟨FreeGroup.IsReduced.infix hu.1 h, fun a ha hn hs => hu.2 a ha hn (hs.trans h)⟩

theorem fr_of_lower {E : Wd m} (h : FreeMod n T.Rel τ k E) : Fr T D E :=
  ⟨h.1, fun a ha hn => h.2 a ha (fun j h1 h2 => by
    have := hn j h1 (by omega)
    rwa [setData_rel_of_le T D h2] at this)⟩

def Prop719With (Qm : Wd m → Prop) : Prop :=
  ∀ (A B A'' E B'' : Wd m), A ∈ D.Can → B ∈ D.Can → A'' <+: A → B'' <:+ B →
    FreeMod n T.Rel τ k E → A'' ++ E ++ B'' ∈ T.Can k →
    ∃ P M Q : Wd m, P <+: A'' ∧ Q <:+ B'' ∧ D.can (A'' ++ E ++ B'') = P ++ M ++ Q ∧
      Qm M ∧ (P = A'' → Q = B'' → D.can (A'' ++ E ++ B'') = A'' ++ E ++ B'')

def Prop719 : Prop := Prop719With T D (Fr T D)

def ExtraLetter : Prop :=
  ∀ A B : Wd m, A ∈ D.Can → B ∈ D.Can →
    (∀ (y : Wd m) (x : Fin m × Bool), (T.dec k A B).A' = y ++ [x] →
      Fr T D (x :: (T.dec k A B).D₁)) ∧
    (∀ (x : Fin m × Bool) (y : Wd m), (T.dec k A B).B' = x :: y →
      Fr T D ((T.dec k A B).D₂ ++ [x]))

theorem can_mem_D (hext : ∀ A, D.can A = D.can (T.can k A)) (h1 : D.Can = D.can '' T.Can k)
    (W : Wd m) : D.can W ∈ D.Can := by
  rw [hext, h1]
  exact ⟨_, T.toTower.can_mem k le_rfl W, rfl⟩

def CyclFree (M : Wd m) : Prop :=
  ∀ V : Wd m, Primitive V → V ∈ T.toTower.Cycl k →
    (∀ j, 1 ≤ j → j ≤ k + 1 → (List.replicate n V).flatten ∉ (setData T D).Rel j) →
    ¬ (List.replicate τ V).flatten <:+: M

theorem sq_infix_pow {α : Type*} (V : List α) {τ : ℕ} (hτ : 2 ≤ τ) :
    V ++ V <:+: (List.replicate τ V).flatten := by
  obtain ⟨j, rfl⟩ : ∃ j, τ = j + 2 := ⟨τ - 2, by omega⟩
  rw [pow_succ_eq', pow_succ_eq', List.append_assoc]
  exact (List.suffix_append _ _).isInfix

theorem mem_cycl_of_pow (hτ : 2 ≤ τ) (hn : 1 ≤ n) {W V : Wd m} (hW : W ∈ T.Can k)
    (hVp : Primitive V)
    (hVrel : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n V).flatten ∉ T.Rel j)
    (hVW : (List.replicate τ V).flatten <:+: W) : V ∈ T.toTower.Cycl k := by
  have hWr := T.toTower.mem_can_isReduced le_rfl hW
  have hcyc : CycRed V := FreeGroup.IsReduced.infix hWr ((sq_infix_pow V hτ).trans hVW)
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    exact hcyc
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    refine ⟨hcyc, ⟨W, hW, hVW⟩, V, 1, le_rfl, hVp, by simp, fun j hj => ?_⟩
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hj0, T.ih3_zero]
      intro hmem
      have hl := congrArg List.length (Set.mem_singleton_iff.mp hmem)
      simp only [length_flatten_replicate, List.length_nil] at hl
      have := hVp.length_pos
      have : 1 * V.length ≤ n * V.length := Nat.mul_le_mul_right _ hn
      omega
    · exact hVrel j hj0 hj

theorem fr_of_cyclFree (hτ : 2 ≤ τ) (hn : 1 ≤ n) {W M : Wd m} (hW : W ∈ T.Can k)
    (hMW : M <:+: W) (hM : CyclFree T D M) : Fr T D M :=
  ⟨(T.toTower.mem_can_isReduced le_rfl hW).infix hMW, fun V hVp hVrel hV =>
    hM V hVp (mem_cycl_of_pow T hτ hn hW hVp (fun j h1 h2 => by
      have := hVrel j h1 (by omega)
      rwa [setData_rel_of_le T D h2] at this) (hV.trans hMW)) hVrel hV⟩

def Good (A B : Wd m) (d : Dec10 m) : Prop :=
  d.Holds n τ 0 (setData T D).Rel D.can (k + 1) A B ∧ d.Refines (T.dec k A B)

end Tower

section Extra

variable {n τ i : ℕ} (T : TowerFull m n τ 0 ((i + 2 : ℕ) : ℕ∞)) (D : RankData m)

theorem extra_core (hn : 1 ≤ n) (hτ : 3 ≤ τ) (hspec : (setData T D).toTower.RelSpecAt (i + 3))
    {E W V : Wd m} (hW : W ∈ T.Can (i + 2)) (hE : FreeMod n T.Rel τ (i + 2) E)
    (hVp : Primitive V)
    (hVrel : ∀ j, 1 ≤ j → j ≤ i + 3 → (List.replicate n V).flatten ∉ (setData T D).Rel j)
    (hVW : (List.replicate τ V).flatten <:+: W)
    (hVE : (List.replicate (τ - 1) V).flatten <:+: E) : False := by
  have hV0 := hVp.length_pos
  have hVV : V ++ V <:+: (List.replicate (τ - 1) V).flatten := by
    obtain ⟨j, hj⟩ : ∃ j, τ - 1 = j + 2 := ⟨τ - 3, by omega⟩
    rw [hj, pow_succ_eq', pow_succ_eq', List.append_assoc]
    exact (List.suffix_append _ _).isInfix
  have hcyc : CycRed V := FreeGroup.IsReduced.infix hE.1 (hVV.trans hVE)
  have hmem : V ∈ (setData T D).toTower.Cycl (i + 2) := by
    refine ⟨hcyc, ⟨W, ?_, hVW⟩, V, 1, le_rfl, hVp, by simp, fun j hj => ?_⟩
    · show W ∈ (setData T D).Can (i + 2)
      rw [setData_Can_of_le T D le_rfl]
      exact hW
    · rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0, setData_rel_of_le T D (Nat.zero_le _), T.ih3_zero]
        intro hmem
        have hl := congrArg List.length (Set.mem_singleton_iff.mp hmem)
        simp only [length_flatten_replicate, List.length_nil] at hl
        have : 1 * V.length ≤ n * V.length := Nat.mul_le_mul_right _ hn
        omega
      · exact hVrel j h0 (by omega)
  rcases (setData T D).lemma_4_7 i hspec le_rfl hn (by omega) hmem hVp with
    ⟨j, hj1, hj2, hj⟩ | ⟨a, ha, ⟨j', hj'⟩⟩
  · exact hVrel j hj1 hj2 hj
  · have h3 := (setData T D).ih3At_of_relSpec hspec
      (by rw [show i + 3 - 1 = i + 2 by omega]) hn (by omega)
    obtain ⟨a₀, ha₀p, -, ha₀⟩ := h3.1 _ ha
    have hae : a = a₀ := pow_inj hn ha₀
    refine hE.2 a (hae ▸ ha₀p) (fun j h1 h2 hj => ?_)
      (hj'.trans ((S41.rotate_infix_double V j').trans (hVV.trans hVE)))
    have hd := h3.2.2.2 j (by omega)
    rw [setData_rel_of_le T D h2] at hd
    exact Set.disjoint_left.mp hd hj ha

theorem extraLetter_of_relSpec (hn : 1 ≤ n) (hτ : 3 ≤ τ)
    (hspec : (setData T D).toTower.RelSpecAt (i + 3)) (h2 : D.Can ⊆ T.Can (i + 2)) :
    ExtraLetter T D := by
  intro A B hA hB
  obtain ⟨⟨f1, f2, -, -⟩, eA, eB, -, -⟩ := T.ih10 (i + 2) le_rfl A B (h2 hA) (h2 hB)
  have hAr := T.toTower.mem_can_isReduced le_rfl (h2 hA)
  have hBr := T.toTower.mem_can_isReduced le_rfl (h2 hB)
  generalize T.dec (i + 2) A B = e at *
  constructor
  · intro y x hyx
    have hsub : x :: e.D₁ <:+: A := ⟨y, e.X, by rw [eA, hyx]; simp⟩
    refine ⟨FreeGroup.IsReduced.infix hAr hsub, fun V hVp hVrel hV => ?_⟩
    have hV0 : V ≠ [] := fun h => by have := hVp.length_pos; simp [h] at this
    obtain ⟨j, hj⟩ : ∃ j, τ = j + 1 := ⟨τ - 1, by omega⟩
    have hVE : (List.replicate (τ - 1) V).flatten <:+: e.D₁ := by
      rw [hj] at hV
      rw [show τ - 1 = j by omega]
      exact infix_cons_pow hV0 hV
    exact extra_core T D hn hτ hspec (h2 hA) f1 hVp hVrel (hV.trans hsub) hVE
  · intro x y hxy
    have hsub : e.D₂ ++ [x] <:+: B :=
      ⟨FreeGroup.invRev e.X, y, by rw [eB, hxy]; simp⟩
    refine ⟨FreeGroup.IsReduced.infix hBr hsub, fun V hVp hVrel hV => ?_⟩
    have hV0 : V ≠ [] := fun h => by have := hVp.length_pos; simp [h] at this
    obtain ⟨j, hj⟩ : ∃ j, τ = j + 1 := ⟨τ - 1, by omega⟩
    have hVE : (List.replicate (τ - 1) V).flatten <:+: e.D₂ := by
      rw [hj] at hV
      rw [show τ - 1 = j by omega]
      exact infix_snoc_pow hV0 hV
    exact extra_core T D hn hτ hspec (h2 hB) f2 hVp hVrel (hV.trans hsub) hVE

end Extra

end S71d

end BurnsideOdd
end

-- BurnsideOdd/ExtraLetter12
section
-- Modified for the 253 project. Dec 2026. See CHANGES.md. GPL-3.0-only.




namespace BurnsideOdd

namespace S71d

open Ind

variable {m : ℕ}

theorem freeMod_nil' {n α k : ℕ} (Rel : ℕ → Set (Wd m)) (hα : 1 ≤ α) : FreeMod n Rel α k [] := by
  refine ⟨FreeGroup.IsReduced.nil, fun a ha _ hin => ?_⟩
  have h1 := hin.length_le
  rw [length_flatten_replicate, List.length_nil] at h1
  have h2 := ha.length_pos
  have : 1 * a.length ≤ α * a.length := Nat.mul_le_mul_right _ hα
  omega

section Sides

variable {n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

def SidesFree : Prop :=
  ∀ A B, A ∈ T.Can k → B ∈ T.Can k →
    FreeMod n T.Rel (τ - 1) k (T.dec k A B).D₁ ∧ FreeMod n T.Rel (τ - 1) k (T.dec k A B).D₂

theorem extraLetter_of_sidesFree (hτ : 1 ≤ τ) (h2 : D.Can ⊆ T.Can k) (hS : SidesFree T) :
    ExtraLetter T D := by
  intro A B hA hB
  obtain ⟨-, eA, eB, -, -⟩ := T.ih10 k le_rfl A B (h2 hA) (h2 hB)
  obtain ⟨s1, s2⟩ := hS A B (h2 hA) (h2 hB)
  have hAr := T.toTower.mem_can_isReduced le_rfl (h2 hA)
  have hBr := T.toTower.mem_can_isReduced le_rfl (h2 hB)
  generalize T.dec k A B = e at *
  obtain ⟨j, hj⟩ : ∃ j, τ = j + 1 := ⟨τ - 1, by omega⟩
  have hj' : τ - 1 = j := by omega
  rw [hj'] at s1 s2
  constructor
  · intro y x hyx
    have hsub : x :: e.D₁ <:+: A := ⟨y, e.X, by rw [eA, hyx]; simp⟩
    refine ⟨FreeGroup.IsReduced.infix hAr hsub, fun V hVp hVrel hV => ?_⟩
    have hV0 : V ≠ [] := fun h => by have := hVp.length_pos; simp [h] at this
    rw [hj] at hV
    refine s1.2 V hVp (fun i h1 h3 => ?_) (infix_cons_pow hV0 hV)
    have := hVrel i h1 (by omega)
    rwa [setData_rel_of_le T D h3] at this
  · intro x y hxy
    have hsub : e.D₂ ++ [x] <:+: B :=
      ⟨FreeGroup.invRev e.X, y, by rw [eB, hxy]; simp⟩
    refine ⟨FreeGroup.IsReduced.infix hBr hsub, fun V hVp hVrel hV => ?_⟩
    have hV0 : V ≠ [] := fun h => by have := hVp.length_pos; simp [h] at this
    rw [hj] at hV
    refine s2.2 V hVp (fun i h1 h3 => ?_) (infix_snoc_pow hV0 hV)
    have := hVrel i h1 (by omega)
    rwa [setData_rel_of_le T D h3] at this

def DecTriv : Prop :=
  ∀ A B, (T.dec k A B).D₁ = [] ∧ (T.dec k A B).D₂ = [] ∧ (T.dec k A B).D₃ = []

theorem sidesFree_of_decTriv (hτ : 2 ≤ τ) (h : DecTriv T) : SidesFree T := by
  intro A B _ _
  rw [(h A B).1, (h A B).2.1]
  exact ⟨freeMod_nil' _ (by omega), freeMod_nil' _ (by omega)⟩

end Sides

noncomputable def towerZeroWith (n τ : ℕ) (hτ : 1 ≤ τ) (sel : Wd m → Wd m → Dec10 m)
    (hsel : ∀ A B, FreeGroup.IsReduced A → FreeGroup.IsReduced B →
      (sel A B).Holds n τ 0 (Prop41.rel0 m) (fun w => FreeGroup.reduce w) 0 A B) :
    TowerFull m n τ 0 ((0 : ℕ) : ℕ∞) :=
  ({ Prop41.towerZero m n τ 0 hτ with
      dec := fun _ => sel
      ih10 := fun i hi A B hA hB => by
        obtain rfl := Prop41.rk_zero hi
        exact hsel A B (Prop41.isReduced_of_mem_range hA) (Prop41.isReduced_of_mem_range hB)
      } :
    TowerFull m n τ 0 0).restrict (zero_le_cast 0)

noncomputable def trivSel (n τ : ℕ) (A B : Wd m) : Dec10 m := by
  classical
  exact if h : ∃ d : Dec10 m, d.D₁ = [] ∧ d.D₂ = [] ∧ d.D₃ = [] ∧
      d.Holds n τ 0 (Prop41.rel0 m) (fun w => FreeGroup.reduce w) 0 A B then
    h.choose else ⟨[], [], [], [], [], []⟩

theorem trivSel_spec (n τ : ℕ) (hτ : 1 ≤ τ) {A B : Wd m} (hA : FreeGroup.IsReduced A)
    (hB : FreeGroup.IsReduced B) :
    (trivSel n τ A B).Holds n τ 0 (Prop41.rel0 m) (fun w => FreeGroup.reduce w) 0 A B := by
  classical
  have hex : ∃ d : Dec10 m, d.D₁ = [] ∧ d.D₂ = [] ∧ d.D₃ = [] ∧
      d.Holds n τ 0 (Prop41.rel0 m) (fun w => FreeGroup.reduce w) 0 A B := by
    obtain ⟨A', X, B', h1, h2, h3⟩ := Prop41.exists_cancel A B hA hB
    refine ⟨⟨A', [], [], [], B', X⟩, rfl, rfl, rfl, Prop41.tri_nil n τ 0 (0 + 0) hτ, ?_, ?_, ?_, ?_⟩
    · simp only [List.append_nil]
      exact h1
    · simp only [List.append_nil]
      exact h2
    · simp only [List.append_nil, List.nil_append]
      exact h3
    · simp only [List.append_nil]
      exact h3
  unfold trivSel
  split
  · next h => exact h.choose_spec.2.2.2
  · next h => exact absurd hex h

theorem trivSel_triv (n τ : ℕ) (A B : Wd m) :
    (trivSel n τ A B).D₁ = [] ∧ (trivSel n τ A B).D₂ = [] ∧ (trivSel n τ A B).D₃ = [] := by
  classical
  unfold trivSel
  split
  · next h => exact ⟨h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1⟩
  · exact ⟨rfl, rfl, rfl⟩

noncomputable def towerZeroTriv (n τ : ℕ) (hτ : 1 ≤ τ) : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞) :=
  towerZeroWith n τ hτ (trivSel n τ) (fun _ _ hA hB => trivSel_spec n τ hτ hA hB)

theorem towerZeroTriv_decTriv (n τ : ℕ) (hτ : 1 ≤ τ) :
    DecTriv (towerZeroTriv (m := m) n τ hτ) := fun A B => trivSel_triv n τ A B

section Gen

variable {n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

def Dec719 (Qm : Wd m → Prop) : Prop :=
  ∀ A B, A ∈ D.Can → B ∈ D.Can →
    ∃ P M Q : Wd m, P <+: (T.dec k A B).A' ∧ Q <:+ (T.dec k A B).B' ∧
      D.can (A ++ B) = P ++ M ++ Q ∧ Qm M ∧
      (P = (T.dec k A B).A' → Q = (T.dec k A B).B' → D.can (A ++ B) = T.can k (A ++ B))

def SidesQ (Qm : Wd m → Prop) : Prop :=
  ∀ A B, A ∈ D.Can → B ∈ D.Can → Qm (T.dec k A B).D₁ ∧ Qm (T.dec k A B).D₂

def ExtraLetterWith (Qm : Wd m → Prop) : Prop :=
  ∀ A B : Wd m, A ∈ D.Can → B ∈ D.Can →
    (∀ (y : Wd m) (x : Fin m × Bool), (T.dec k A B).A' = y ++ [x] →
      Qm (x :: (T.dec k A B).D₁)) ∧
    (∀ (x : Fin m × Bool) (y : Wd m), (T.dec k A B).B' = x :: y →
      Qm ((T.dec k A B).D₂ ++ [x]))

def Prop719Nil (Qm : Wd m → Prop) : Prop :=
  ∀ (A B A'' B'' : Wd m), A ∈ D.Can → B ∈ D.Can → A'' <+: A → B'' <:+ B →
    A'' ++ B'' ∈ T.Can k →
    ∃ P M Q : Wd m, P <+: A'' ∧ Q <:+ B'' ∧ D.can (A'' ++ B'') = P ++ M ++ Q ∧
      Qm M ∧ (P = A'' → Q = B'' → D.can (A'' ++ B'') = A'' ++ B'')

theorem dec719_of_nil {Qm : Wd m → Prop} (hD : DecTriv T) (hext : ∀ A, D.can A = D.can (T.can k A))
    (h2 : D.Can ⊆ T.Can k) (H : Prop719Nil T D Qm) : Dec719 T D Qm := by
  intro A B hA hB
  obtain ⟨-, eA, eB, -, ec⟩ := T.ih10 k le_rfl A B (h2 hA) (h2 hB)
  obtain ⟨d1, d2, d3⟩ := hD A B
  rw [d1] at eA
  rw [d2] at eB
  rw [d3] at ec
  simp only [List.append_nil] at eA eB ec
  obtain ⟨P, M, Q, hP, hQ, hW, hM, hc⟩ := H A B (T.dec k A B).A' (T.dec k A B).B' hA hB
    ⟨_, eA.symm⟩ ⟨_, eB.symm⟩ (by rw [← ec]; exact T.toTower.can_mem k le_rfl _)
  refine ⟨P, M, Q, hP, hQ, by rw [hext, ec, hW], hM, fun e1 e2 => ?_⟩
  rw [hext, ec]
  exact hc e1 e2

theorem cor_7_20Q (Qm : Wd m → Prop) (hQc : ∀ u v, Qm u → v <:+: u → Qm v)
    (hQF : ∀ u, Qm u → Fr T D u)
    (hext : ∀ A, D.can A = D.can (T.can k A)) (h1 : D.Can = D.can '' T.Can k)
    (h2 : D.Can ⊆ T.Can k) (h6 : ∀ A, A ∈ D.Can → D.can A = A)
    (h7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A))
    (h8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (H : Dec719 T D Qm) (hE : SidesQ T D Qm) (HX : ExtraLetterWith T D Qm) {A B : Wd m}
    (hA : A ∈ D.Can) (hB : B ∈ D.Can) :
    ∃ d : Dec10 m, (d.Holds n τ 0 (setData T D).Rel D.can (k + 1) A B ∧
      d.Refines (T.dec k A B)) ∧ Qm d.D₁ ∧ Qm d.D₂ ∧ Qm d.D₃ := by
  have hCmem := can_mem_D T D hext h1 (A ++ B)
  have hBb : FreeGroup.invRev B ∈ D.Can := by
    have := can_mem_D T D hext h1 (FreeGroup.invRev B)
    rwa [h7, h6 B hB] at this
  have hAb : FreeGroup.invRev A ∈ D.Can := by
    have := can_mem_D T D hext h1 (FreeGroup.invRev A)
    rwa [h7, h6 A hA] at this
  have hAB : (FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk (D.can (A ++ B)) ∈
      relN (setData T D).Rel (k + 1) := (h8 _ _).mpr (h6 _ hCmem).symm
  have hAB' := hAB
  rw [← FreeGroup.mul_mk] at hAB'
  have hCB : D.can (D.can (A ++ B) ++ FreeGroup.invRev B) = A := by
    rw [(h8 _ _).mp ?_, h6 A hA]
    rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    exact grp_right _ _ _ _ hAB'
  have hAC : D.can (FreeGroup.invRev A ++ D.can (A ++ B)) = B := by
    rw [(h8 _ _).mp ?_, h6 B hB]
    rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    exact grp_left _ _ _ _ hAB'
  obtain ⟨P, M, Q, hP, hQ, hC, hMf, hcons⟩ := H A B hA hB
  obtain ⟨P', M', Q', hP', hQ', hA', hM'f, -⟩ := H _ _ hCmem hBb
  obtain ⟨P'', M'', Q'', hP'', hQ'', hB'', hM''f, -⟩ := H _ _ hAb hCmem
  rw [hCB] at hA'
  rw [hAC] at hB''
  obtain ⟨-, eA, eB, ered, ec⟩ := T.ih10 k le_rfl A B (h2 hA) (h2 hB)
  obtain ⟨-, eC, eBb, eredC, -⟩ := T.ih10 k le_rfl _ _ (h2 hCmem) (h2 hBb)
  obtain ⟨-, eAb, eC2, eredAC, -⟩ := T.ih10 k le_rfl _ _ (h2 hAb) (h2 hCmem)
  have HXAB := HX A B hA hB
  obtain ⟨f1, f2⟩ := hE A B hA hB
  generalize T.dec k (D.can (A ++ B)) (FreeGroup.invRev B) = e1 at *
  generalize T.dec k (FreeGroup.invRev A) (D.can (A ++ B)) = e2 at *
  generalize T.dec k A B = e at *
  generalize hCdef : D.can (A ++ B) = C at *
  have lA := congrArg List.length eA
  have lB := congrArg List.length eB
  have lC := congrArg List.length eC
  have lC2 := congrArg List.length eC2
  have lCP := congrArg List.length hC
  have lA' := congrArg List.length hA'
  have lB'' := congrArg List.length hB''
  simp only [List.length_append, FreeGroup.invRev_length] at lA lB lC lC2 lCP lA' lB''
  have lP := hP.length_le
  have lQ := hQ.length_le
  have lP' := hP'.length_le
  have lQ'' := hQ''.length_le
  have redAB : FreeGroup.IsReduced ((e.A' ++ e.D₁) ++ (e.D₂ ++ e.B')) := by
    rw [← ered]
    exact FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
  have redCB : FreeGroup.IsReduced ((e1.A' ++ e1.D₁) ++ (e1.D₂ ++ e1.B')) := by
    rw [← eredC]
    exact FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
  have redAC : FreeGroup.IsReduced ((e2.A' ++ e2.D₁) ++ (e2.D₂ ++ e2.B')) := by
    rw [← eredAC]
    exact FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
  have eB' : B = FreeGroup.invRev e.X ++ (e.D₂ ++ e.B') := by rw [eB, List.append_assoc]
  have eBb' : FreeGroup.invRev B = FreeGroup.invRev e1.X ++ (e1.D₂ ++ e1.B') := by
    rw [eBb, List.append_assoc]
  have eC2' : C = FreeGroup.invRev e2.X ++ (e2.D₂ ++ e2.B') := by rw [eC2, List.append_assoc]
  have sufB : e.B' <:+ B := ⟨_, eB.symm⟩
  have sufBb : e1.B' <:+ FreeGroup.invRev B := ⟨_, eBb.symm⟩
  have bQ'X : Q'.length ≤ e.X.length :=
    cancel_bound eA eB' redAB ⟨P' ++ M', hA'.symm⟩ (hQ'.trans sufBb)
  have bQY : Q.length ≤ e1.X.length := by
    refine cancel_bound eC eBb' redCB ⟨P ++ M, hC.symm⟩ ?_
    rw [FreeGroup.invRev_invRev]
    exact hQ.trans sufB
  have bP''X : P''.length ≤ e.X.length := by
    have h := cancel_bound eA eB' redAB (G := FreeGroup.invRev P'') ?_ ?_
    · rwa [FreeGroup.invRev_length] at h
    · have h3 : P'' <+: FreeGroup.invRev A := hP''.trans ⟨_, (by rw [List.append_assoc] at eAb; exact eAb.symm)⟩
      have h4 := invRev_suffix_of_prefix h3
      rwa [FreeGroup.invRev_invRev] at h4
    · exact invRev_suffix_of_prefix ⟨M'' ++ Q'', by rw [← List.append_assoc]; exact hB''.symm⟩
  have hPA : P <+: A := hP.trans ⟨e.D₁ ++ e.X, by rw [← List.append_assoc]; exact eA.symm⟩
  have hPC : P <+: C := ⟨M ++ Q, by rw [← List.append_assoc]; exact hC.symm⟩
  have hP'A : P' <+: A := ⟨M' ++ Q', by rw [← List.append_assoc]; exact hA'.symm⟩
  have hP'C : P' <+: C :=
    hP'.trans ⟨e1.D₁ ++ e1.X, by rw [← List.append_assoc]; exact eC.symm⟩
  have hsM : seg C P.length (C.length - Q.length) = M :=
    seg_eq hC rfl (by omega)
  have hsM' : seg A P'.length (A.length - Q'.length) = M' :=
    seg_eq hA' rfl (by omega)
  have hsE1 : seg A e.A'.length (A.length - e.X.length) = e.D₁ :=
    seg_eq eA rfl (by omega)
  obtain ⟨t, ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩ := left_fold Qm
    (fun u v hu hv => hQc u v hu hv) A C e.A'.length (A.length - e.X.length)
    P.length P'.length Q.length (by omega) lP (by omega) (by rw [pre_take hPA, pre_take hPC])
    (by rw [hsM]; exact hMf) (by omega) (by rw [pre_take hP'A, pre_take hP'C])
    (fun _ => hQc _ _ (hsM' ▸ hM'f) (seg_sub A le_rfl (by omega)))
    (by rw [hsE1]; exact f1)
    (fun hh => by
      rcases List.eq_nil_or_concat e.A' with h0 | ⟨y, x, hyx⟩
      · rw [h0] at hh
        simp at hh
      · rw [List.concat_eq_append] at hyx
        have ly : e.A'.length = y.length + 1 := by rw [hyx]; simp
        have eA2 : A = y ++ (x :: e.D₁) ++ e.X := by rw [eA, hyx]; simp
        rw [seg_eq eA2 (by omega) (by simp; omega)]
        exact HXAB.1 y x hyx)
  have bt : t ≤ e2.X.length := by
    have h := cancel_bound eAb eC2' redAC (G := FreeGroup.invRev (A.take t))
      (invRev_suffix_of_prefix (List.take_prefix _ _))
      (by rw [ht4]; exact invRev_suffix_of_prefix (List.take_prefix _ _))
    rw [FreeGroup.invRev_length, List.length_take] at h
    omega
  have sQ''C : Q'' <:+ C := hQ''.trans ⟨_, eC2.symm⟩
  have hQB : Q <:+ B := hQ.trans sufB
  have hQC : Q <:+ C := ⟨P ++ M, hC.symm⟩
  have hQ''B : Q'' <:+ B := ⟨P'' ++ M'', hB''.symm⟩
  have hBX : B.length - (B.length - e.X.length) = e.X.length := by omega
  have hsM'' : seg B P''.length (B.length - Q''.length) = M'' := seg_eq hB'' rfl (by omega)
  have hsE2 : seg B e.X.length (B.length - e.B'.length) = e.D₂ :=
    seg_eq eB FreeGroup.invRev_length.symm (by rw [FreeGroup.invRev_length]; omega)
  obtain ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := right_fold Qm
    (fun u v hu hv => hQc u v hu hv) B C e.B'.length (B.length - e.X.length)
    Q.length Q''.length t (by omega) (by omega) lQ ht3
    (by rw [suf_drop hQB, suf_drop hQC]) ht6 (by omega)
    (by rw [suf_drop hQ''B, suf_drop sQ''C])
    (fun _ => by rw [hBX]; exact hQc _ _ (hsM'' ▸ hM''f) (seg_sub B bP''X le_rfl))
    (by rw [hBX, hsE2]; exact f2)
    (fun hh => by
      obtain ⟨x, y, hxy⟩ : ∃ x y, e.B' = x :: y := by
        cases h : e.B' with
        | nil => rw [h] at hh; simp at hh
        | cons x y => exact ⟨x, y, rfl⟩
      have eB2 : B = FreeGroup.invRev e.X ++ (e.D₂ ++ [x]) ++ y := by rw [eB, hxy]; simp
      have ly : e.B'.length = y.length + 1 := by rw [hxy]; simp
      rw [hBX, seg_eq eB2 FreeGroup.invRev_length.symm (by simp; omega)]
      exact HXAB.2 x y hxy)
  rw [hBX] at hs5
  have eqA : A = A.take t ++ seg A t (A.length - e.X.length) ++ e.X := by
    have h := split3 A (t := t) (a := A.length - e.X.length) (by omega)
    have hd : A.drop (A.length - e.X.length) = e.X := by
      rw [suf_drop ⟨_, eA.symm⟩]
    rw [hd] at h
    exact h
  have eqB : B = FreeGroup.invRev e.X ++ seg B e.X.length (B.length - s) ++
      B.drop (B.length - s) := by
    have h := split3 B (t := e.X.length) (a := B.length - s) (by omega)
    have hd : B.take e.X.length = FreeGroup.invRev e.X := by
      have h3 := pre_take (L₁ := FreeGroup.invRev e.X) (L₂ := B)
        ⟨e.D₂ ++ e.B', by rw [← List.append_assoc]; exact eB.symm⟩
      rwa [FreeGroup.invRev_length] at h3
    rw [hd] at h
    exact h
  have eqC : C = A.take t ++ seg C t (C.length - s) ++ B.drop (B.length - s) := by
    have h := split3 C (t := t) (a := C.length - s) (by omega)
    rw [ht4, hs4]
    exact h
  have eqAB : A ++ B = A.take t ++ seg A t (A.length - e.X.length) ++ e.X ++
      (FreeGroup.invRev e.X ++ seg B e.X.length (B.length - s) ++ B.drop (B.length - s)) := by
    rw [← eqA, ← eqB]
  refine ⟨⟨A.take t, seg A t (A.length - e.X.length), seg B e.X.length (B.length - s),
    seg C t (C.length - s), B.drop (B.length - s), e.X⟩, ⟨⟨⟨hQF _ ht5, hQF _ hs5, hQF _ hs6, ?_⟩, eqA, eqB, ?_, ?_⟩,
    ?_, ?_, ?_⟩, ht5, hs5, hs6⟩
  ·
    have hN := hAB
    rw [eqAB, eqC] at hN
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk] at hN
    exact tri_rel _ _ _ _ _ _ _ hN
  ·
    show FreeGroup.reduce (A ++ B) = _
    rw [ered, take_seg A (by omega), seg_drop B (by omega)]
    have hta : A.take (A.length - e.X.length) = e.A' ++ e.D₁ := by
      have h := pre_take (⟨e.X, eA.symm⟩ : e.A' ++ e.D₁ <+: A)
      have e3 : (e.A' ++ e.D₁).length = A.length - e.X.length := by simp; omega
      rw [e3] at h
      exact h
    have hdb : B.drop e.X.length = e.D₂ ++ e.B' := by
      have h := suf_drop (⟨FreeGroup.invRev e.X, eB'.symm⟩ : e.D₂ ++ e.B' <:+ B)
      have e3 : B.length - (e.D₂ ++ e.B').length = e.X.length := by simp; omega
      rw [e3] at h
      exact h
    rw [hta, hdb]
  · show D.can (A ++ B) = _
    rw [hCdef]
    exact eqC
  · exact List.prefix_of_prefix_length_le (List.take_prefix t A)
      ⟨e.D₁ ++ e.X, by rw [← List.append_assoc]; exact eA.symm⟩ (by simp; omega)
  · exact List.suffix_of_suffix_length_le (List.drop_suffix _ B) sufB (by simp; omega)
  · intro hd1 hd2
    have l1 := congrArg List.length hd1
    have l2 := congrArg List.length hd2
    simp only at l1 l2
    rw [length_seg A (by omega)] at l1
    rw [length_seg B (by omega)] at l2
    have lt : t = e.A'.length := by omega
    have ls : s = e.B'.length := by omega
    have hPe : P = e.A' := hP.eq_of_length (by have := ht7 lt; omega)
    have hQe : Q = e.B' := hQ.eq_of_length (by have := hs7 ls; omega)
    have hcan := hcons hPe hQe
    rw [ec] at hcan
    have hAA : A.take t = e.A' := by
      rw [lt]
      exact pre_take ⟨e.D₁ ++ e.X, by rw [← List.append_assoc]; exact eA.symm⟩
    have hBB : B.drop (B.length - s) = e.B' := by
      rw [ls]
      exact suf_drop sufB
    rw [hAA, hBB] at eqC
    have h := eqC.symm.trans hcan
    show seg C t (C.length - s) = e.D₃
    exact List.append_cancel_left (List.append_cancel_right h)

noncomputable def selDecQ (Qm : Wd m → Prop) : Wd m → Wd m → Dec10 m := fun A B => by
  classical
  exact if h : ∃ d, Good T D A B d ∧ Qm d.D₁ ∧ Qm d.D₂ then Classical.choose h
    else ⟨[], [], [], [], [], []⟩

noncomputable def withDecQ (Qm : Wd m → Prop) : RankData m := { D with dec := selDecQ T D Qm }

theorem selDecQ_good (Qm : Wd m → Prop) (hQ : ∀ u v, Qm u → v <:+: u → Qm v)
    (hQF : ∀ u, Qm u → Fr T D u)
    (hext : ∀ A, D.can A = D.can (T.can k A)) (h1 : D.Can = D.can '' T.Can k)
    (h2 : D.Can ⊆ T.Can k) (h6 : ∀ A, A ∈ D.Can → D.can A = A)
    (h7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A))
    (h8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
      D.can A = D.can B)
    (H : Dec719 T D Qm) (hE : SidesQ T D Qm) (HX : ExtraLetterWith T D Qm) {A B : Wd m}
    (hA : A ∈ D.Can) (hB : B ∈ D.Can) :
    Good T D A B (selDecQ T D Qm A B) ∧ Qm (selDecQ T D Qm A B).D₁ ∧
      Qm (selDecQ T D Qm A B).D₂ := by
  have h : ∃ d, Good T D A B d ∧ Qm d.D₁ ∧ Qm d.D₂ := by
    obtain ⟨d, hd, q1, q2, -⟩ := cor_7_20Q T D Qm hQ hQF hext h1 h2 h6 h7 h8 H hE HX hA hB
    exact ⟨d, hd, q1, q2⟩
  unfold selDecQ
  split_ifs
  exact Classical.choose_spec h

end Gen

section Steps

variable {n τ k : ℕ}

abbrev Fr1 (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) : Wd m → Prop :=
  FreeMod n (setData T D).Rel (τ - 1) (k + 1)

theorem sidesFree_assemble (hn : 1 ≤ n) (hτ : 2 ≤ τ) (T : TowerFull m n τ 0 (k : ℕ∞))
    (hT : T.toTower.RelSpecUpTo k) (D : RankData m) (C : RankStep T D)
    (hS : ∀ A B, A ∈ D.Can → B ∈ D.Can →
      FreeMod n (setData T D).Rel (τ - 1) (k + 1) (D.dec A B).D₁ ∧
        FreeMod n (setData T D).Rel (τ - 1) (k + 1) (D.dec A B).D₂) :
    SidesFree (assemble hn hτ T hT D C) := by
  intro A B hA hB
  have hA' : A ∈ D.Can := by
    have e : (assemble hn hτ T hT D C).Can (k + 1) = D.Can := setData_Can_succ T D
    rw [e] at hA
    exact hA
  have hB' : B ∈ D.Can := by
    have e : (assemble hn hτ T hT D C).Can (k + 1) = D.Can := setData_Can_succ T D
    rw [e] at hB
    exact hB
  have e : (assemble hn hτ T hT D C).dec (k + 1) = D.dec := setData_dec_succ T D
  rw [e]
  exact hS A B hA' hB'

end Steps

section Induction12

variable {n τ : ℕ}

def Inv {k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) : Prop :=
  (k = 0 → DecTriv T) ∧ (k = 1 → SidesFree T)

end Induction12

end S71d

end BurnsideOdd
end
