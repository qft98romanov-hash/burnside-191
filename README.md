# Infinite Free Burnside Groups of Exponent 191

**Authors**  
Alexey Yakovlevich Kanel-Belov, Anton Beletskiy, Valeria Kirova, and Ivan Dorofeev

*Dedicated to the cherished memory of Eliyahu Rips.*

## Theorem

For every integer $m \geq 2$, the free Burnside group $B(m,191)$ is infinite. More generally, $B(m,n)$ is infinite for every positive integer $n$ divisible by 191.

Let $F_m$ be the free group on $m$ generators. Then

$$
B(m,191) = F_m \big/ \langle\!\langle x^{191} \mid x \in F_m \rangle\!\rangle,
$$

where the denominator is the normal closure in $F_m$ of the set of all 191st powers.

## Formal proof in Lean 4

The main theorem is [`Burnside253.infinite_rank191`](Burnside253.lean#L459). The namespace `Burnside253` is inherited from an earlier version of the project.

[CheckResult.lean](CheckResult.lean) checks both the exponent 191 case and the result for its multiples using Mathlib’s definitions of the free group and normal closure.

```lean
example (m : ℕ) (hm : 2 ≤ m) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin m) | ∃ x, g = x ^ 191}) :=
  Burnside253.infinite_rank191 m hm
```

## What the proof establishes

The proof starts with two generators. For any $m \geq 2$, map the first generator to the first generator of $B(2,191)$ and each remaining generator to the second. This induces a surjection

$$
B(m,191) \twoheadrightarrow B(2,191).
$$

The same map works for $B(m,n)$ whenever $191 \mid n$, since every element of the target has trivial $n$th power. The formalization also allows an arbitrary free basis with at least two elements.

The two-generator proof gives a quantitative result. For every integer $r \geq 0$, the construction assigns a reduced word of length $2r$ to each binary string of length $r$. Distinct strings represent distinct elements of $B(2,191)$. In particular, the ball of radius $2r$ in the standard word metric contains at least $2^r$ elements.

## Guide to the Lean sources

The 63 proof modules form the import closure of [Burnside253.lean](Burnside253.lean). The links below point to the relevant declarations.

| Declaration | Statement |
| --- | --- |
| [`infinite191`](Burnside253.lean#L415) | The two-generator quotient is infinite. |
| [`infinite_rank191`](Burnside253.lean#L459) | The group $B(m,191)$ is infinite for every integer $m \geq 2$. |
| [`infinite_all_bases191`](Burnside253.lean#L454) | The result holds for any free basis with at least two elements. |
| [`infinite_multiples191`](Burnside253.lean#L442) | The result extends to every positive multiple of 191. |
| [`Binary.ball191`](Burnside253.lean#L423) | Binary strings of length $r$ give $2^r$ distinct elements of $B(2,191)$. |

### Reading the proof

1. [Foundations.lean](Foundations.lean#L40) defines the set of powers and the free Burnside group. [Cyclic.lean](Cyclic.lean#L904) develops the descent argument for periodic words.
2. [Stage43.lean](Stage43.lean#L259) defines the induction step `ReducedStep`. [Stage48.lean](Stage48.lean#L1684) uses this step to deduce infinitude at exponent 191.
3. [Burnside253.lean](Burnside253.lean#L406) proves `narrow_191` and then `reduced_191`, supplying the hypothesis of that deduction.
4. [`Binary.direct191`](Burnside253.lean#L420) gives a second deduction of infinitude from the same induction step. It uses [injectivity of the binary encoding](Burnside253.lean#L154).

### Distinguishing reduced words

The following results concern words on two generators. In each case, distinct words in the indicated class have distinct images in $B(2,191)$.

| Declaration | Class of reduced words |
| --- | --- |
| [`Direct.reduced191`](Burnside253.lean#L436) | Words of length at most 95. |
| [`Direct.normal191`](Burnside253.lean#L432) | Words of length at most 147 with no run of 96 identical signed letters. See [`First.NF`](CyclicBase.lean#L5801). |
| [`Direct.power73`](Burnside253.lean#L428) | Words containing no contiguous block $v^{73}$ for any nonempty word $v$. See [`Direct.Avoids`](Stage49.lean#L567). |

## Verification

The project pins [Lean 4.35.0](lean-toolchain) and [Mathlib v4.35.0](lake-manifest.json). With Git and [elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean CheckResult.lean
```

The first command downloads the Mathlib cache. Lake then builds the proof modules. The final command checks both quotient formulations and prints the dependencies on axioms. The two main results have the following output.

```text
'Burnside253.infinite_rank191' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside253.infinite_multiples191' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Acknowledgments and license

The proof builds on the work of Agatha Atkarskaya, Eliyahu Rips, and Katrin Tent. Version 0.31.0 (30 December 2026) adapts Mariia Matveeva’s `BurnsideOdd` formalization and earlier versions of this project.

The Lean sources are distributed under the [GNU General Public License v3.0](LICENSE) (GPL-3.0-only).
