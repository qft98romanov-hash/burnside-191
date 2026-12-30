# Infinite Free Burnside Groups of Odd Exponent at Least 191

**Authors**  
Alexey Yakovlevich Kanel-Belov, Anton Beletskiy, Valeria Kirova, and Ivan Dorofeev

*Dedicated to the cherished memory of Eliyahu Rips.*

## Theorem

**For every integer $m \geq 2$ and every odd integer $n \geq 191$, the free Burnside group $B(m,n)$ is infinite.**

Let $F_m$ be the free group on $m$ generators. The group in the theorem is

$$
B(m,n) = F_m \big/ \langle\!\langle x^n \mid x \in F_m \rangle\!\rangle,
$$

where the denominator is the normal closure in $F_m$ of the set of all $n$th powers.

[**Main theorem**](Burnside253.lean#L445) · [**Statement checks**](CheckResult.lean) · [**Build instructions**](#verification)

## Formal statement

The declaration [`Burnside253.infinite_odd`](Burnside253.lean#L445) uses Mathlib’s free group and normal closure directly. The namespace `Burnside253` is retained from an earlier version of the project.

```lean
example (m n : ℕ) (hm : 2 ≤ m) (hn : 191 ≤ n) (ho : Odd n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin m) | ∃ x, g = x ^ n}) :=
  Burnside253.infinite_odd m n hm hn ho
```

[CheckResult.lean](CheckResult.lean) also tests the statement with `n % 2 = 1` and the range of the power map $x \mapsto x^n$. It checks exponents [197](Burnside253.lean#L510) and [199](Burnside253.lean#L514) separately for every rank $m \geq 2$.

## How the proof handles the exponent

The proof keeps $n$ as a variable throughout the rank-two construction. Write $n=191+2\delta$. For a word of period length $p$, the width comparison in [`LeftExcess`](PriceArms.lean#L22) uses a reference length of $191p$. Translating the origin by $\delta$ periods accounts for the extra $2\delta p$ in the comparison. The [case analysis](PriceArms.lean#L224) uses shifts of $\delta+6$ and $\delta$ periods in the first two cases. In the third case two periods suffice for $n\geq193$, and the endpoint $n=191$ is handled separately.

The [initial step](Stage31.lean#L403) and the [inductive step](Stage31.lean#L938) use the same comparison. The [two final estimates](EndRank.lean#L236) complete the [reduction](Burnside253.lean#L57). The proof then combines [`via_residue`](Stage43.lean#L267) with [`product_fast`](Stage48.lean#L1534) to obtain infinitude in rank two.

For any basis with at least two elements, a surjection onto a two-element basis induces a surjection onto $B(2,n)$. The exponent stays fixed. The same argument gives an additional corollary for any positive exponent divisible by an odd integer $d\geq191$.

## Guide to the declarations

The 63 proof modules form the import closure of [Burnside253.lean](Burnside253.lean). The group is defined in [Foundations.lean](Foundations.lean#L45).

| Declaration in `Burnside253` | Result |
| --- | --- |
| [`infinite_odd_two`](Burnside253.lean#L66) | Infinitude in rank two for every odd $n\geq191$. |
| [`infinite_odd_bases`](Burnside253.lean#L431) | The result for any basis containing at least two elements. |
| [`infinite_all_ranks`](Burnside253.lean#L438) | Infinitude of $B(m,n)$ for $m\geq2$ and odd $n\geq191$. |
| [`infinite_odd`](Burnside253.lean#L445) | The same theorem stated as a quotient of a free group. |
| [`infinite_rank197`](Burnside253.lean#L510) and [`infinite_rank199`](Burnside253.lean#L514) | Specializations to 197 and 199. |
| [`infinite_of_odd_divisor`](Burnside253.lean#L417) | Extension to multiples of any odd $d\geq191$. |
| [`Binary.direct_odd`](Burnside253.lean#L451) | A second deduction of infinitude from the same induction step. |
| [`Binary.ball_odd`](Burnside253.lean#L455) | For each $r\geq0$, binary strings of length $r$ give $2^r$ distinct elements of $B(2,n)$ represented by reduced words of length $2r$. |

## Verification

The project pins [Lean 4.35.0](lean-toolchain) and [Mathlib v4.35.0](lake-manifest.json). With Git and [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean CheckResult.lean
```

The first command downloads the Mathlib cache. The second builds the proof modules. The last checks the quotient formulations and prints the axioms of the main results. The output includes the following lines.

```text
'Burnside253.infinite_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside253.infinite_rank197' depends on axioms: [propext, Classical.choice, Quot.sound]
'Burnside253.infinite_rank199' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Acknowledgments and license

The proof builds on work by Agatha Atkarskaya, Eliyahu Rips, and Katrin Tent. The Lean development adapts Mariia Matveeva’s `BurnsideOdd` formalization and earlier versions of this project.

The Lean sources are distributed under the [GNU General Public License v3.0](LICENSE) (GPL-3.0-only).
