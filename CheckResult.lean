-- SPDX-License-Identifier: GPL-3.0-only
module
import Burnside253

/-- Check the quantified theorem without the project's group abbreviation. -/
example (m n : ℕ) (hm : 2 ≤ m) (hn : 191 ≤ n) (ho : Odd n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin m) | ∃ x, g = x ^ n}) :=
  Burnside253.infinite_odd m n hm hn ho

/-- An equivalent formulation using the image of the power map. -/
example (m n : ℕ) (hm : 2 ≤ m) (hn : 191 ≤ n) (ho : n % 2 = 1) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure
      (Set.range fun x : FreeGroup (Fin m) => x ^ n)) := by
  have powers : (Set.range fun x : FreeGroup (Fin m) => x ^ n) =
      {g : FreeGroup (Fin m) | ∃ x, g = x ^ n} := by
    ext g
    exact exists_congr fun x => eq_comm
  rw [powers]
  exact Burnside253.infinite_odd m n hm hn ⟨n/2, by omega⟩

/-- The two exponents between 195 and 201, in every rank at least two. -/
example (m : ℕ) (hm : 2 ≤ m) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin m) | ∃ x, g = x ^ 197}) :=
  Burnside253.infinite_rank197 m hm

example (m : ℕ) (hm : 2 ≤ m) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin m) | ∃ x, g = x ^ 199}) :=
  Burnside253.infinite_rank199 m hm

#check Burnside253.infinite_odd
#check Burnside253.infinite_all_ranks
#check Burnside253.infinite_rank197
#check Burnside253.infinite_rank199
#print axioms Burnside253.infinite_odd
#print axioms Burnside253.infinite_all_ranks
#print axioms Burnside253.infinite_rank191
#print axioms Burnside253.infinite_rank193
#print axioms Burnside253.infinite_rank195
#print axioms Burnside253.infinite_rank197
#print axioms Burnside253.infinite_rank199
#print axioms Burnside253.Binary.direct_odd
#print axioms Burnside253.Binary.ball_odd
