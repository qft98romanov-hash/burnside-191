-- SPDX-License-Identifier: GPL-3.0-only
module
import Burnside253

/-- State the result directly in terms of the free group and the normal
closure of the set of all 191st powers. -/
example (m : ℕ) (hm : 2 ≤ m) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin m) | ∃ x, g = x ^ 191}) :=
  Burnside253.infinite_rank191 m hm

#check Burnside253.infinite_rank191
#print axioms Burnside253.infinite_rank191

/-- Every positive multiple of 191 also gives an infinite quotient. -/
example (m n : ℕ) (hm : 2 ≤ m) (hd : 191 ∣ n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin m) | ∃ x, g = x ^ n}) := by
  let _ : Nontrivial (Fin m) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
  exact Burnside253.infinite_multiples191 (Fin m) n hd

#check Burnside253.infinite_multiples191
#print axioms Burnside253.infinite_multiples191
#print axioms Burnside253.Binary.ball191
#print axioms Burnside253.Direct.power73
#print axioms Burnside253.Direct.normal191
#print axioms Burnside253.Direct.reduced191
