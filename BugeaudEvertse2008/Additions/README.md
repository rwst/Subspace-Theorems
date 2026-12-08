# `BugeaudEvertse2008/Additions/`: Theorem 2.1 with `η < 1/2`

Bugeaud–Evertse's Theorem 2.1 with a better exponent, machine-checked with the standard axioms
only. Let `ξ = ofDigits a` be real algebraic irrational, with base-`b` digits `a`. Then for every
`C` the complexity of `a` exceeds `C n (log n)^η` for infinitely many `n`:

| statement | `η` | file |
|---|---|---|
| `Real.frequently_lt_complexity_of_lt_half` | `η < 1/2` | `Additions/Theorem21Half.lean` |
| `Real.frequently_lt_complexity_of_lt_third` | `η < 1/3` | `Additions/Theorem21Third.lean` |
| `Real.frequently_lt_complexity_of_lt_quarter` | `η < 1/4` | `Additions/Theorem21Quarter.lean` |
| `Real.frequently_lt_complexity` | `η < 1/7` | `Theorem21.lean` (BE08's route with EF13) |
| BE08, Theorem 2.1 | `η < 1/11` | the paper (ES02's count) |

A sharper form than every `η < 1/2`: there is `c > 0` such that the complexity of `a` exceeds
`c n (log n)^{1/2} / log log n` for infinitely many `n`
(`Real.exists_frequently_lt_complexity_sqrt_log`, `Additions/Theorem21SqrtLog.lean`).

The exponent `4 = 1 + 3` matches the `δ < 1/4` of `Bugeaud2013/Additions` (continued fractions)
and the `η < 1/4` of the `(3/2)^n` steering word (`Stephan2026a/QuantitativeTheorem.lean`). BE08's
`7 = 1 + 3 + 3` and `11 = 1 + 7 + 3` have an extra `ε⁻³` for the points on one plane.

## Files, in import order

| file | content |
|---|---|
| `PlaneLiouville.lean` | Liouville bound on a plane with `z₃ ≠ 0` (`Real.exists_mul_log_le_of_plane`); the plane step for large gaps, `K (1 + log ε⁻¹)` points (`Real.card_mem_plane_le_log`) |
| `SmallGap.lean` | one point per line (`Int.dvd_of_pow_sub_pow_mul_eq`); the two-variable step for small gaps, `K ε⁻³ (1 + log ε⁻¹)²` lines (`Real.exists_lines_of_small_gap`) |
| `Theorem21Quarter.lean` | the counting contradiction; **Thm 2.1 with `1/4`** |
| `Theorem21Third.lean` | the interval forms of the three- and two-variable steps; the count `A ε⁻³ (1 + log ε⁻¹)²` (`Real.card_le_of_approx_third`); **Thm 2.1 with `1/3`** |
| `Theorem21Half.lean` | the three-variable step with one interval result for all classes; the count `A ε⁻² (1 + log ε⁻¹)²` (`Real.card_le_of_approx_half`); **Thm 2.1 with `1/2`** |
| `Theorem21SqrtLog.lean` | the count `A ε⁻² (1 + log ε⁻¹)` for points whose exponents grow by `A ε⁻¹` (`Real.card_le_of_approx_spaced`); a window on which `p m ≤ Φ m` is short (`Real.natCast_lt_of_complexity_le_mul`); **Thm 2.1 with `c n (log n)^{1/2} / log log n`** |

The library files used: `Repetitions.lean` (Lemma 6.1), `ThreeVariable.lean` (the planes),
`PlaneStep.lean` (`Real.exists_plane_eq`, Liouville `Real.exists_inv_le_abs_add_mul`), and DA's
`Real.eventually_doubling_thresholds` at `(p, q) = (4, 3)`. `Theorem21SqrtLog.lean` uses neither
Lemma 6.1 nor the thresholds, but DA's pigeonhole `Function.exists_rep_of_complexity_le_nat`.

## The proof

Lemma 6.1 gives the points `x_n = (b^{t_n}, b^{r_n}, p_n)` with `2 t_n < t_{n+1}`,
`|b^{t_n} ξ − b^{r_n} ξ − p_n| ≤ (b^{t_n})^{−ε}` and `b ∤ p_n` when `r_n ≥ 1`. The `N` points
`N ≤ n < 2N` are split by their gap `s_n = t_n − r_n`.

1. **Large gap, `ε t < 4 s`.** BE08's three-variable step puts them into `K ε⁻⁴ (1 + log ε⁻¹)²`
   planes. On a plane `z₁ X₁ + z₂ X₂ + z₃ X₃ = 0`, with `|zᵢ| ≤ Z = 2 b^{2 t_{i₂}}` the cross
   product of its first two points, there are two cases.
   * **`z₃ ≠ 0`.** Eliminating `p` gives `b^r Γ = z₃ (b^t ξ − b^r ξ − p)` with
     `Γ = (z₃ ξ + z₁) b^s + (z₂ − z₃ ξ)`, so `|Γ| ≤ Z`. Liouville at `z₁ + z₃ ξ` gives
     `b^s ≤ Z^{O(d)}`. Liouville at `Γ = z₃ (b^s − 1) ξ + (z₁ b^s + z₂) ≠ 0` then gives
     `b^r ≤ Z^{O(d²)}`. So `t ≤ C_ξ t_{i₂}`: a window of the doubling sequence, `O(1)` points. No
     Subspace Theorem and no `ε` are involved. BE08 spend a two-variable Subspace count here.
   * **`z₃ = 0`.** Then `z₁ b^t = −z₂ b^r`, so the gap `s₀` is the same at every point of the
     plane. These planes are Ridout problems. A large gap gives `t < 4 s₀ / ε ≤ 4 t_{i₁} / ε`: a
     window of ratio `4/ε`, `O(log ε⁻¹)` points.
2. **Small gap, `4 s ≤ ε t`.** One more application of EF13 for all of them, in two variables:
   `y = (b^t − b^r, p)`, with the forms `ξ X₀ − X₁` and `X₀` at `∞` and the coordinates at
   `l ∣ b`. Since `|y₀|_l = |b^r|_l` and `r ≥ (1 − ε/4) t`, the exponents sum to `−3ε/4`. That
   gives `K ε⁻³ (1 + log ε⁻¹)²` lines. Two points on a line have
   `(b^{t₁} − b^{r₁}) p₂ = (b^{t₂} − b^{r₂}) p₁` with `r₁ < r₂`, hence `b ∣ p₂`, because
   `b^{s₁} − 1` is prime to `b`. So each line holds at most one point.

Total: `N ≤ K' ε⁻⁴ (1 + log ε⁻¹)³`, with `ε⁻¹ = (log t_{2N})^v = N^{v + o(1)}`, so `4v < 1` is a
contradiction. The split by the size of the gap is the one of the steering word's proof.

## `1/3`: the interval form

EF13's `δ⁻³` subspaces are one exceptional subspace, `δ⁻² log δ⁻¹` intervals `[s, ω₀ s)` of
`log |x|` (`ω₀ ≍ δ⁻¹ log`), and `δ⁻¹ log δ⁻¹` windows of the gap principle in each interval. The
points `x_n` have `log |x_n| = t_n log b` with `2 t_n < t_{n+1}`, so an interval holds
`O(log ε⁻¹)` of them and the gap principle is not needed (`Real.SubspaceIntervalWith`,
`QuantitativeSubspace/RealFormInterval.lean`; `Real.card_le_of_forall_mem_window`).

1. **Large gap.** In each of the `k ≤ 3/ε` classes: one plane, holding `O(1 + log ε⁻¹)` points
   (`Real.card_mem_plane_le_log`), and `O(ε⁻² log ε⁻¹)` intervals
   (`Real.exists_plane_intervals_of_approx`).
2. **Small gap.** One line, holding at most one point, and `O(ε⁻² log ε⁻¹)` intervals
   (`Real.exists_line_intervals_of_small_gap`).

Total `N ≤ A ε⁻³ (1 + log ε⁻¹)²` (`Real.card_le_of_approx_third`), a contradiction for `3v < 1`.
The systems of the classes are shared with the count form (`Real.approx_class_hyps`,
`Real.approx_class_mem`, `Real.gap_hyps`, `Real.gap_mem`).

## `1/2`: one interval result for all classes

The `k ≤ 3/ε` classes of `r/t` have the same forms `approxForms` and differ only in their
exponents. The interval form for a set of exponents (`Real.SubspaceIntervalFamilyWith`,
`QuantitativeSubspace/RealFormFamily.lean`, from EF13's Theorem 2.3 for a set of exponents) puts
the points of all classes into `K` planes, `K` independent of `ε`, or into `O(ε⁻² log ε⁻¹)`
intervals (`Real.exists_plane_intervals_family_of_approx`). Each plane holds `O(1 + log ε⁻¹)`
points as before, the small gaps are as before, and `N ≤ A ε⁻² (1 + log ε⁻¹)²`
(`Real.card_le_of_approx_half`), a contradiction for `2v < 1`.

## `(log n)^{1/2} / log log n`: spaced points

The count `A ε⁻² (1 + log ε⁻¹)²` has two logarithms. One is in the number of intervals. The other
is the number of points of a doubling sequence in one interval `[s, K ε⁻¹ s)`.
`Real.card_le_of_forall_mem_window` holds for every growth factor `q > 1`. If the exponents grow
by `q = A ε⁻¹`, an interval holds at most two points, and `N ≤ A ε⁻² (1 + log ε⁻¹)`
(`Real.card_le_of_approx_spaced`). The planes and the line are counted as before.

Lemma 6.1 does not supply such points. It is stated for `p n ≤ c n (log n)^u`, its lengths are
fixed, and it passes from `u` to `v > u`, which loses the constant. The pigeonhole under it
(`Function.exists_rep_of_complexity_le_nat`) holds for every length `m`: it gives `r < t` with
`m/2 < t ≤ 2 p(m) + m` and a repetition of length at least `m/2`. Suppose `p m ≤ Φ m` for
`m₀ ≤ m ≤ T`, with `Φ ≥ 1`.

1. The point of a length `m` in the window has `t ≤ 3 Φ m`, so its exponent is at least
   `ε = 1 / (6 Φ)`.
2. The lengths `μ₀ = m₀`, `μ_{k+1} = 2 Q t_k` with `Q = ⌈A₁ ε⁻¹⌉` give `Q t_k < t_{k+1}` and
   `μ_{k+1} ≤ 42 A₁ Φ² μ_k`.
3. `m₀ ≥ 216 A₁ Φ` gives the threshold `A₁ ε⁻¹ ≤ t_k log b`.

So with `A = 216 A₁`: if `m₀ ≥ A Φ` and `m₀ (A Φ²)^N ≤ T`, then `N < A Φ² (1 + log Φ)`
(`Real.natCast_lt_of_complexity_le_mul`). This statement has no asymptotics in it.

For the theorem take `c = 1 / (2A)`, a large `T`, `Φ = c (log T)^{1/2} / log log T` and
`N = ⌊A Φ² (1 + log Φ)⌋ + 1`. If `p n ≤ c n (log n)^{1/2} / log log n` for all large `n`, then
`p m ≤ Φ m` on the window, because `x ↦ x^{1/2} / log x` increases for `x ≥ e²` (Mathlib's
`Real.log_div_sqrt_antitoneOn`). And `log m₀ + N log (A Φ²) ≤ log T`, because
`A (Φ log log T)² = (c/2) log T`. This contradicts the bound on `N`.

With doubling steps and the count `A ε⁻² (1 + log ε⁻¹)²` the same argument gives
`(log log n)^{3/2}` in the denominator.

## Literature

The results of this directory first appear in R. Stephan, *The exponent `1/4` in three complexity
bounds: integer bases, continued fractions, and the `(3/2)^n` steering word*, arXiv:2610.30937
(2026), §3: Theorem 1.1 is `Real.frequently_lt_complexity_of_lt_quarter`, Lemmas 3.4–3.7 are the
lemmas of `PlaneLiouville.lean` and `SmallGap.lean`, and Remark 6.1 is the `1/7` of
`Theorem21.lean`. Its Appendix A maps every numbered statement to its Lean declaration.

The `1/2` of `Theorem21Half.lean` is Theorem A of R. Stephan, *The Evertse–Ferretti interval
result for a set of weights, and the exponent `1/2` in three complexity bounds* (2026), §5:
Propositions 5.1–5.2 are `Real.exists_plane_intervals_family_of_approx` and
`Real.card_le_of_approx_half`. Its Remark 8.1 is the `1/3` of `Theorem21Third.lean`, and its
Appendix A maps every numbered statement to its Lean declaration.

The form `c n (log n)^{1/2} / log log n` of `Theorem21SqrtLog.lean` is Theorem D of the same
paper, §5.5: Propositions 5.3 and 5.5 are `Real.card_le_of_approx_spaced` and
`Real.natCast_lt_of_complexity_le_mul`, and the combinatorial part of Lemma 5.4 is
`Function.exists_rep_of_complexity_le_nat`.

## Checks (2026-10-21)

* `lake build BugeaudEvertse2008`: no errors, no warnings, no `set_option`.
* `#print axioms Real.frequently_lt_complexity_of_lt_quarter`: `propext, Classical.choice,
  Quot.sound`. The same for `Real.frequently_lt_complexity_of_lt_third` and
  `Real.frequently_lt_complexity_of_lt_half` (2026-10-24).
* `#print axioms Real.exists_frequently_lt_complexity_sqrt_log`: `propext, Classical.choice,
  Quot.sound`. The same for `Real.card_le_of_approx_spaced` and
  `Real.natCast_lt_of_complexity_le_mul` (2026-12-08).
* `scripts/check.sh`: see the BE08 README. On 2026-12-08, with `Theorem21SqrtLog.lean`: all gates
  pass (4847 build jobs, 14701 declarations within the axiom allowlist, 500 modules, 8009
  declarations judged by 15 environment linters).
