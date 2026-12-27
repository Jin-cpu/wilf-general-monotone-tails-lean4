# Lean verification boundary

The project in [lean/](../lean/) is independent of the build directory of the previous paper. Its toolchain is Lean 4.36.0, with no Mathlib dependency. The files Basic, Reflect, Tail, Shape and Fill retain the earlier MIT-licensed definitions and refilling proofs. Flag, Kernel, Weighted and Moments contain the extensions for this manuscript. [Wilf.lean](../lean/Wilf.lean) is the audit root.

## What the checker establishes

| Module and declarations | Statement checked |
|---|---|
| [Flag](../lean/Wilf/Flag.lean), pair, catalogue_spec, swap, swap_monotone | For every predicate on nonempty high subsequences, a clean avoider with one of the two strict low tails of length two has a unique mate on the same template for either orientation. A board must admit later every strict predecessor of an earlier allowed letter. For integer bounds the resulting avoidance counts are equal when $b_i\le b_j+1$ for all $i<j$. |
| [Kernel](../lean/Wilf/Kernel.lean), vandermonde, step_G, step_H, step_alpha, step_W | Pascal identities, the diagonal convolution and strict increase on the stated integer ranges. |
| [Weighted](../lean/Wilf/Weighted.lean), weight_g, weight_h, weight_cubic | The signed local formulae sum with any weight equal to the first block length plus a constant. In code the two indices are actual lengths minus one. The resulting coefficients are $G(k),H(k),2k-2$. |
| [Moments](../lean/Wilf/Moments.lean), pow_convex, early_positive, strictly, unique_zero, power_unique_zero, power_unbounded | For the abstract signed sum, strict increase holds for strictly increasing, strictly convex integer-valued tests. For every integer power $r\ge 2$ the sum tends to positive infinity and can vanish at most once on $k\ge2$. A nonempty nested list alone gives a positive answer. |
| Moments, first_formula, square_formula, constant_square_iff, parity, constant_failure | The linear and square functionals on the abstract tables. For the single tight row prescribed by a constant prefix, the square gap is $W(k)-2h$. The existence of an integer $h\ge4$ with zero gap is equivalent to $k\bmod 8$ being neither 3 nor 5. |

In Flag the Boolean false corresponds to avoiding a strictly increasing pair after the chosen high part. True corresponds to avoiding a strictly decreasing pair. The formal definitions of a high predicate and its tail are in [Tail.lean](../lean/Wilf/Tail.lean).

`Fits B 1 u` and `boxWords b 1 n` index the letters from 1. The hypotheses in [Flag.lean](../lean/Wilf/Flag.lean) quantify over all `i j : Nat`, including `i = 0`: `Closed B` requires `∀ i j x y, i < j → B i x → y < x → B j y`, `swap` assumes `∀ i j, i < j → b i ≤ b j + 1`, and `swap_monotone` assumes `∀ i j, i ≤ j → b i ≤ b j`. A one-based board extends by taking `B 0 x` to be false for every `x`, or `b 0 = 0` for numerical bounds. This satisfies the extra conditions without changing any word or count.

In Moments, the function value evaluates $q^j$ by an integer test $f(j)$. A Nested row assumes $b,c>0$ and $i<2a$. A Tight row assumes positive $b$ and carries a list of separator counts. A PartialRow assumes positive $B$. Tables requires at least one nested or tight row. Repeated rows encode multiplicity. The effect of the offset-four indicator is implemented by including the tight and partial lists only in that case. The example constantTables is an explicit one-row input. No theorem here calculates these lists from an inversion sequence.

## What remains on paper

The formal files do not derive the seed and overlap formulas from host occurrences. In particular the first separating lengths, the classification beyond the two-letter positive direction, the fixed-alphabet cases, the exchange of two tail lengths, and the real-valued moment arguments use the proofs in the manuscript. The original archived classification has a separate verification record.

## Recheck

From the package root with the toolchain installed, run

~~~text
python -B lean/check.py --plan
python -B lean/check.py --replay
~~~

The script checks the import graph and the source digest. It builds the modules in dependency order, replays each of the nine proof modules against its imports via leanchecker, and builds the root of imports and axiom reports. A fresh extraction contains no .lake directory. The checker writes new logs under lean/check-logs. The recorded snapshot is kept separately under [verification/lean](lean/).

- [Build and replay transcript](lean_full.txt)
- [Source digest and status](lean/status.txt)
- [Run times and peak memory](lean/run.tsv)
- [Axiom reports](lean/axioms.tsv)

There were 10 successful build targets and 9 successful kernel replays. The 28 distinct reports include 23 declarations requested by the new root and 5 declarations printed by older imports. The only reported dependencies were propext, Classical.choice and Quot.sound. The checker rejects disallowed tokens and unexpected axiom reports. These checks complement the kernel replay. They do not enlarge the statements being proved.
