/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import BugeaudEvertse2008.Additions.PlaneLiouville
public import BugeaudEvertse2008.Additions.SmallGap
public import BugeaudEvertse2008.Repetitions
public import Mathlib.Analysis.Real.Sqrt

-- Used only inside proofs.
import BugeaudEvertse2008.Additions.Theorem21Half
import BugeaudEvertse2008.Additions.Theorem21Third
import DiophantineApproximation.DoublingSequences
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bugeaud–Evertse 2008, Theorem 2.1, with `(log n)^{1/2} / log log n`

The count of `BugeaudEvertse2008/Additions/Theorem21Half.lean` has two logarithms,
`N ≤ A ε⁻² (1 + log ε⁻¹)²`. One comes from the number `K ε⁻² (1 + log ε⁻¹)` of intervals
`[s, K ε⁻¹ s)`, the other from the `log (K ε⁻¹) / log 2 + 1` points of a doubling sequence in one
interval. If the exponents `t_n` grow by the factor `A ε⁻¹` instead of `2`, an interval holds at
most two points, and `N ≤ A ε⁻² (1 + log ε⁻¹)` (`Real.card_le_of_approx_spaced`).

The pigeonhole (`Function.exists_rep_of_complexity_le_nat`) gives a point for every length `m`.
If `p m ≤ Φ m` for all `m` in a window `m₀ ≤ m ≤ T`, the lengths can be chosen so that the points
are spaced as above, their exponent is `ε = 1 / (6 Φ)`, and one length falls into each factor
`A Φ²` of the window. So the window holds fewer than `A Φ² (1 + log Φ)` such factors
(`Real.natCast_lt_of_complexity_le_mul`). With `Φ = c (log T)^{1/2} / log log T` and `c` small this
is false for large `T`. Hence `p n > c n (log n)^{1/2} / log log n` for infinitely many `n`
(`Real.exists_frequently_lt_complexity_sqrt_log`), which implies the bound `C n (log n)^η` for
every `η < 1/2`.

## Main results

* `Real.card_le_of_approx_spaced`: the count of points whose exponents grow by `A ε⁻¹`.
* `Real.natCast_lt_of_complexity_le_mul`: a window on which `p m ≤ Φ m` is short.
* `Real.exists_frequently_lt_complexity_sqrt_log`: **Theorem 2.1** with
  `c n (log n)^{1/2} / log log n`.

## References

Y. Bugeaud, J.-H. Evertse, *On two notions of complexity of algebraic numbers*, Acta Arith.
**133** (2008), 221–250, Theorem 2.1 and §7; J.-H. Evertse, R. G. Ferretti, *A further
improvement of the quantitative Subspace Theorem*, Ann. of Math. **177** (2013), 513–590,
Theorems 2.3 and 3.3.

R. Stephan, *The Evertse–Ferretti interval result for a set of weights, and the exponent `1/2` in
three complexity bounds*, arXiv:2611.16536 (2026), Theorem D and §5: Propositions 5.3 and 5.5 are
`Real.card_le_of_approx_spaced` and `Real.natCast_lt_of_complexity_le_mul`.
-/

@[expose] public section

open Filter Finset

namespace Real

variable {b : ℕ}

/-- **The count of spaced points.** For `ξ` real algebraic irrational and `b ≥ 2` there is
`A ≥ 3` such that for `0 < ε ≤ 1`, every sequence `r_n < t_n` with `A ε⁻¹ t_n ≤ t_{n+1}` and
every finite set `I` of indices whose points `(b^{t_n}, b^{r_n}, p_n)` have `b ∤ p_n` when
`r_n ≥ 1`, `|p_n| ≤ b^{t_n}`, `|b^{t_n} ξ - b^{r_n} ξ - p_n| ≤ (b^{t_n})^{-ε}` and
`A ε⁻¹ ≤ t_n log b`, `#I ≤ A ε⁻² (1 + log ε⁻¹)`. This is `Real.card_le_of_approx_half` without
the second logarithm: an interval `[s, K ε⁻¹ s)` holds at most two of the heights `t_n log b`. -/
theorem card_le_of_approx_spaced (hb : 2 ≤ b) {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ)
    (hirr : Irrational ξ) :
    ∃ A : ℝ, 3 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (r t : ℕ → ℕ) (p : ℕ → ℤ),
      (∀ n, r n < t n) → (∀ n, A * ε⁻¹ * t n ≤ t (n + 1)) → ∀ I : Finset ℕ,
      (∀ n ∈ I, (1 ≤ r n → ¬ (b : ℤ) ∣ p n) ∧ |(p n : ℝ)| ≤ (b : ℝ) ^ t n ∧
        |(b : ℝ) ^ t n * ξ - b ^ r n * ξ - p n| ≤ ((b : ℝ) ^ t n) ^ (-ε) ∧
        A * ε⁻¹ ≤ t n * log b) →
      (#I : ℝ) ≤ A * ε⁻¹ ^ 2 * (1 + log ε⁻¹) := by
  classical
  obtain ⟨K₂, hK₂, hT⟩ := exists_plane_intervals_family_of_approx hb hξ
  obtain ⟨K₃, hK₃, hPl⟩ := card_mem_plane_le_log hb hξ hirr
  obtain ⟨K₄, hK₄, hL⟩ := exists_line_intervals_of_small_gap hb hξ
  set A : ℝ := K₂ * K₃ + 3 + 2 * K₂ + 2 * K₄ with hAdef
  have hK₂₃ : 0 ≤ K₂ * K₃ := by positivity
  have hAK : K₂ ≤ A ∧ K₄ ≤ A := by constructor <;> linarith
  have hA3 : 3 ≤ A := by linarith
  refine ⟨A, hA3, fun ε hε hε1 r t p hrt hsp I hI ↦ ?_⟩
  have hbR : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlogb : 0 < log b := log_pos hbR
  have hεi1 : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr hε1
  have hq3 : 3 ≤ A * ε⁻¹ := by
    have := mul_le_mul hA3 hεi1 zero_le_one (by linarith : (0 : ℝ) ≤ A)
    linarith
  have hq1 : 1 < A * ε⁻¹ := by linarith
  have ht0 : ∀ n, 0 < t n := fun n ↦ by have := hrt n; omega
  have hgap : ∀ n, 2 * t n < t (n + 1) := fun n ↦ by
    have h0 : (0 : ℝ) < t n := by exact_mod_cast ht0 n
    have h3 : 3 * (t n : ℝ) ≤ A * ε⁻¹ * t n := mul_le_mul_of_nonneg_right hq3 h0.le
    have : (2 * t n : ℝ) < t (n + 1) := by linarith [hsp n]
    exact_mod_cast this
  have htm : StrictMono t := strictMono_nat_of_lt_succ fun n ↦ by have := hgap n; omega
  obtain ⟨T, hTcard, hTtop, 𝒯, h𝒯card, hTmem⟩ := hT ε hε hε1
  obtain ⟨U', hU', 𝒯', h𝒯'card, hLmem⟩ := hL ε hε hε1
  have hthr : ∀ n ∈ I, ∀ K : ℝ, K ≤ A → K * ε⁻¹ ≤ t n * log b :=
    fun n hn K hK ↦ (mul_le_mul_of_nonneg_right hK (by positivity)).trans (hI n hn).2.2.2
  have happ1 : ∀ n ∈ I, |(b : ℝ) ^ t n * ξ - b ^ r n * ξ - p n| ≤ 1 := fun n hn ↦
    (hI n hn).2.2.1.trans
      (rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hbR.le) (by linarith))
  -- the heights `t_n log b` grow by the factor `A ε⁻¹`
  set g : ℕ → ℝ := fun n ↦ (t n : ℝ) * log b with hg
  have hg0 : ∀ n, 0 < g n := fun n ↦ by
    have : (0 : ℝ) < t n := by exact_mod_cast ht0 n
    positivity
  have hgq : ∀ n, A * ε⁻¹ * g n ≤ g (n + 1) := fun n ↦ by
    calc A * ε⁻¹ * g n = (A * ε⁻¹ * t n) * log b := by rw [hg]; ring
      _ ≤ (t (n + 1) : ℝ) * log b := mul_le_mul_of_nonneg_right (hsp n) hlogb.le
  have hKX : ∀ K : ℝ, 1 ≤ K → 1 ≤ K * ε⁻¹ := fun K hK ↦ one_le_mul_of_one_le_of_one_le hK hεi1
  -- an interval holds at most two heights
  have hW : ∀ K : ℝ, 1 ≤ K → K ≤ A → log (K * ε⁻¹) / log (A * ε⁻¹) + 1 ≤ 2 := by
    intro K hK hKA
    have hl : 0 < log (A * ε⁻¹) := log_pos hq1
    have hle : log (K * ε⁻¹) ≤ log (A * ε⁻¹) :=
      log_le_log (lt_of_lt_of_le one_pos (hKX K hK))
        (mul_le_mul_of_nonneg_right hKA (inv_nonneg.mpr hε.le))
    have : log (K * ε⁻¹) / log (A * ε⁻¹) ≤ 1 := (div_le_one hl).mpr hle
    linarith
  -- split by the size of the gap
  set big := I.filter fun n ↦ ε * t n < 4 * ((t n : ℝ) - r n) with hbig
  set small := I.filter fun n ↦ ¬ ε * t n < 4 * ((t n : ℝ) - r n) with hsmall
  have hsplit : (#I : ℝ) = #big + #small := by
    have h := card_filter_add_card_filter_not (s := I) fun n ↦ ε * t n < 4 * ((t n : ℝ) - r n)
    rw [hbig, hsmall]
    exact_mod_cast h.symm
  -- the large gaps: few planes with few points each, and few windows
  have hcases : ∀ n ∈ big,
      (∃ U ∈ T, ![(b : ℚ) ^ t n, (b : ℚ) ^ r n, (p n : ℚ)] ∈ U) ∨
        ∃ s ∈ 𝒯, s ≤ g n ∧ g n < K₂ * ε⁻¹ * s := by
    intro n hn
    have hnI := (mem_filter.mp hn).1
    obtain ⟨-, h3, h4, -⟩ := hI n hnI
    exact hTmem _ _ _ (hrt n) h3 h4 (hthr n hnI K₂ hAK.1)
  set big₁ := big.filter fun n ↦ ∃ U ∈ T, ![(b : ℚ) ^ t n, (b : ℚ) ^ r n, (p n : ℚ)] ∈ U
    with hbig₁
  set big₂ := big.filter fun n ↦ ¬ ∃ U ∈ T, ![(b : ℚ) ^ t n, (b : ℚ) ^ r n, (p n : ℚ)] ∈ U
    with hbig₂
  have hbigs : (#big : ℝ) = #big₁ + #big₂ := by
    have h := card_filter_add_card_filter_not (s := big)
      fun n ↦ ∃ U ∈ T, ![(b : ℚ) ^ t n, (b : ℚ) ^ r n, (p n : ℚ)] ∈ U
    rw [← Nat.cast_add]
    exact congrArg Nat.cast h.symm
  have hφ : ∀ n ∈ big₁, ∃ U ∈ T, ![(b : ℚ) ^ t n, (b : ℚ) ^ r n, (p n : ℚ)] ∈ U :=
    fun n hn ↦ (mem_filter.mp hn).2
  choose! φ hφT hφU using hφ
  have hbig₁c : (#big₁ : ℝ) ≤ #T * (K₃ * (1 + log ε⁻¹)) := by
    have hsum := card_eq_sum_card_fiberwise (s := big₁) (t := T) (f := φ) hφT
    have hfib : ∀ U ∈ T, (#(big₁.filter fun n ↦ φ n = U) : ℝ) ≤ K₃ * (1 + log ε⁻¹) := by
      intro U hU
      have hmemI : ∀ n ∈ big₁.filter fun n ↦ φ n = U, n ∈ I := fun n hn ↦
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
      refine hPl ε hε hε1 r t p hgap U (hTtop U hU) _
        (fun n _ ↦ hrt n) (fun n hn ↦ (hI n (hmemI n hn)).1)
        (fun n hn ↦ (hI n (hmemI n hn)).2.1) (fun n hn ↦ happ1 n (hmemI n hn))
        (fun n hn ↦ (mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).2) fun n hn ↦ ?_
      obtain ⟨hn, hφn⟩ := mem_filter.mp hn
      rw [← hφn]; exact hφU n hn
    calc (#big₁ : ℝ) = ∑ U ∈ T, (#(big₁.filter fun n ↦ φ n = U) : ℝ) := by exact_mod_cast hsum
      _ ≤ ∑ _U ∈ T, K₃ * (1 + log ε⁻¹) := sum_le_sum hfib
      _ = #T * (K₃ * (1 + log ε⁻¹)) := by rw [sum_const, nsmul_eq_mul]
  have hbig₂c : (#big₂ : ℝ) ≤ #𝒯 * (log (K₂ * ε⁻¹) / log (A * ε⁻¹) + 1) :=
    card_le_of_forall_mem_window hq1 hg0 hgq (hKX K₂ hK₂) 𝒯 fun n hn ↦ by
      obtain ⟨hnb, hn⟩ := mem_filter.mp hn
      exact (hcases n hnb).resolve_left hn
  -- the small gaps: one line with at most one point, and few windows
  have hcases' : ∀ n ∈ small,
      ![(b : ℚ) ^ t n - (b : ℚ) ^ r n, (p n : ℚ)] ∈ U' ∨
        ∃ s ∈ 𝒯', s ≤ g n ∧ g n < K₄ * ε⁻¹ * s := by
    intro n hn
    obtain ⟨hnI, hns⟩ := mem_filter.mp hn
    obtain ⟨-, h3, h4, -⟩ := hI n hnI
    exact hLmem _ _ _ (hrt n) h3 h4 (not_lt.mp hns) (hthr n hnI K₄ hAK.2)
  set small₁ := small.filter fun n ↦ ![(b : ℚ) ^ t n - (b : ℚ) ^ r n, (p n : ℚ)] ∈ U'
    with hsmall₁
  set small₂ := small.filter fun n ↦ ![(b : ℚ) ^ t n - (b : ℚ) ^ r n, (p n : ℚ)] ∉ U'
    with hsmall₂
  have hsmalls : (#small : ℝ) = #small₁ + #small₂ := by
    have h := card_filter_add_card_filter_not (s := small)
      fun n ↦ ![(b : ℚ) ^ t n - (b : ℚ) ^ r n, (p n : ℚ)] ∈ U'
    rw [← Nat.cast_add]
    exact congrArg Nat.cast h.symm
  have hsm : ∀ n ∈ small, 3 * t n ≤ 4 * r n := by
    intro n hn
    have h := not_lt.mp (mem_filter.mp hn).2
    have ht0 : (0 : ℝ) ≤ t n := Nat.cast_nonneg _
    have : (3 : ℝ) * t n ≤ 4 * r n := by nlinarith
    exact_mod_cast this
  have hsmall₁c : (#small₁ : ℝ) ≤ 1 := by
    have : #small₁ ≤ 1 := by
      refine card_le_one.2 fun n hn m hm ↦ ?_
      by_contra hne
      wlog hnm : n < m generalizing n m
      · exact this m hm n hn (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hnm) (Ne.symm hne))
      obtain ⟨hns, hnU⟩ := mem_filter.mp hn
      obtain ⟨hms, hmU⟩ := mem_filter.mp hm
      have hmI := (mem_filter.mp hms).1
      have h := Submodule.det_eq_zero_of_forall_mem hU'
        ![![(b : ℚ) ^ t n - (b : ℚ) ^ r n, (p n : ℚ)], ![(b : ℚ) ^ t m - (b : ℚ) ^ r m, (p m : ℚ)]]
        (fun i ↦ by fin_cases i; exacts [hnU, hmU])
      rw [Matrix.det_fin_two] at h
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h
      have h' : ((b : ℤ) ^ t n - (b : ℤ) ^ r n) * p m = ((b : ℤ) ^ t m - (b : ℤ) ^ r m) * p n := by
        have : ((b : ℚ) ^ t n - (b : ℚ) ^ r n) * p m = ((b : ℚ) ^ t m - (b : ℚ) ^ r m) * p n := by
          linear_combination h
        exact_mod_cast this
      have h1 : 2 * t n < t m := (hgap n).trans_le (htm.monotone hnm)
      have := hsm m hms
      have hrn := hrt n
      have hrm := hrt m
      have hr : r n < r m := by omega
      exact (hI m hmI).1 (by omega) (Int.dvd_of_pow_sub_pow_mul_eq
        (by exact_mod_cast (by omega : b ≠ 0)) hrn hr hrm.le h')
    exact_mod_cast this
  have hsmall₂c : (#small₂ : ℝ) ≤ #𝒯' * (log (K₄ * ε⁻¹) / log (A * ε⁻¹) + 1) :=
    card_le_of_forall_mem_window hq1 hg0 hgq (hKX K₄ hK₄) 𝒯' fun n hn ↦ by
      obtain ⟨hns, hn⟩ := mem_filter.mp hn
      exact (hcases' n hns).resolve_left hn
  -- the sum
  have hb₁ := hbig₁c
  have hb₂ : (#big₂ : ℝ) ≤ #𝒯 * 2 :=
    hbig₂c.trans (mul_le_mul_of_nonneg_left (hW K₂ hK₂ hAK.1) (Nat.cast_nonneg _))
  have hs₂ : (#small₂ : ℝ) ≤ #𝒯' * 2 :=
    hsmall₂c.trans (mul_le_mul_of_nonneg_left (hW K₄ hK₄ hAK.2) (Nat.cast_nonneg _))
  clear_value big₁ big₂ small₁ small₂ big small g
  clear hcases hcases' hφT hφU hbig₁c hbig₂c hsmall₂c hTmem hLmem hW
  set X := ε⁻¹ with hX
  set Λ := 1 + log ε⁻¹ with hΛ
  have hΛ1 : 1 ≤ Λ := by have := log_nonneg hεi1; rw [hΛ]; linarith
  clear_value X Λ
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hεi1
  have h1 : 1 ≤ X ^ 2 * Λ := one_le_mul_of_one_le_of_one_le hX2 hΛ1
  have hc₁ : (#big₁ : ℝ) ≤ K₂ * K₃ * (X ^ 2 * Λ) := by
    calc (#big₁ : ℝ) ≤ #T * (K₃ * Λ) := hb₁
      _ ≤ K₂ * (K₃ * Λ) := by gcongr
      _ = K₂ * K₃ * (1 * Λ) := by ring
      _ ≤ K₂ * K₃ * (X ^ 2 * Λ) := by gcongr
  have hc₂ : (#big₂ : ℝ) ≤ 2 * K₂ * (X ^ 2 * Λ) := by
    calc (#big₂ : ℝ) ≤ #𝒯 * 2 := hb₂
      _ ≤ K₂ * X ^ 2 * Λ * 2 := by gcongr
      _ = 2 * K₂ * (X ^ 2 * Λ) := by ring
  have hc₄ : (#small₂ : ℝ) ≤ 2 * K₄ * (X ^ 2 * Λ) := by
    calc (#small₂ : ℝ) ≤ #𝒯' * 2 := hs₂
      _ ≤ K₄ * X ^ 2 * Λ * 2 := by gcongr
      _ = 2 * K₄ * (X ^ 2 * Λ) := by ring
  have e : A * X ^ 2 * Λ = (K₂ * K₃ + 3 + 2 * K₂ + 2 * K₄) * (X ^ 2 * Λ) := by rw [hAdef]; ring
  rw [hsplit, hbigs, hsmalls, e]
  nlinarith

/-- **A window of low complexity is short.** For the base-`b` digits `a` of a real algebraic
irrational number there is `A ≥ 1` such that, if the complexity satisfies `p m ≤ Φ m` for all
`m₀ ≤ m ≤ T`, where `Φ ≥ 1` and `m₀ ≥ A Φ`, and `m₀ (A Φ²)^N ≤ T`, then
`N < A Φ² (1 + log Φ)`. The pigeonhole gives a point of exponent `1 / (6 Φ)` for each length; the
lengths are chosen so that the points are spaced by the factor that
`Real.card_le_of_approx_spaced` asks for, one length in each factor `A Φ²` of the window. -/
theorem natCast_lt_of_complexity_le_mul (hb : 2 ≤ b) {a : ℕ → Fin b}
    (hirr : Irrational (ofDigits a)) (halg : IsAlgebraic ℚ (ofDigits a)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Φ : ℝ) (m₀ T N : ℕ), 1 ≤ Φ → A * Φ ≤ m₀ →
      (∀ m, m₀ ≤ m → m ≤ T → (Function.complexity a m : ℝ) ≤ Φ * m) →
      (m₀ : ℝ) * (A * Φ ^ 2) ^ N ≤ T → (N : ℝ) < A * Φ ^ 2 * (1 + log Φ) := by
  classical
  obtain ⟨A₁, hA₁, hcnt⟩ := card_le_of_approx_spaced hb halg hirr
  refine ⟨216 * A₁, by linarith, fun Φ m₀ T N hΦ hm₀ hp hN ↦ ?_⟩
  have hbR : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hΦ0 : 0 < Φ := by linarith
  have hA₁0 : 0 < A₁ := by linarith
  have hAΦ : 1 ≤ A₁ * Φ := one_le_mul_of_one_le_of_one_le (by linarith) hΦ
  have hlog2 : 1 / 2 ≤ log (b : ℝ) := by
    have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have := log_le_log (by norm_num) h2
    have := log_two_gt_d9
    linarith
  -- the exponent `ε = 1 / (6 Φ)`
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (6 * Φ)⁻¹ := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact inv_le_one_of_one_le₀ (by linarith)
  have hεinv : ε⁻¹ = 6 * Φ := by rw [hεdef, inv_inv]
  -- the spacing `Q ≥ A₁ ε⁻¹`
  obtain ⟨Q, hQle, hQlt⟩ : ∃ Q : ℕ, A₁ * (6 * Φ) ≤ Q ∧ (Q : ℝ) ≤ 7 * (A₁ * Φ) :=
    ⟨⌈A₁ * (6 * Φ)⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (show 0 ≤ A₁ * (6 * Φ) by positivity)
      linarith⟩
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ Q := by linarith
    exact_mod_cast this
  -- one repetition for every length
  have hpig : ∀ m : ℕ, 1 ≤ m → ∃ R P L : ℕ, m ≤ 2 * L ∧ m < 2 * P ∧
      R + P ≤ 2 * Function.complexity a m + m ∧
      (∀ k, R ≤ k → k < R + L → a (k + P) = a k) ∧ (R = 0 ∨ a (R - 1) ≠ a (R - 1 + P)) :=
    fun m hm ↦ Function.exists_rep_of_complexity_le_nat (Function.finite_factors a m) hm le_rfl
  choose! R P L hL hP hRP hper hmin using hpig
  -- the lengths `μ_{k+1} = 2 Q t_k`
  obtain ⟨μ, hμ0, hμs⟩ : ∃ μ : ℕ → ℕ, μ 0 = m₀ ∧
      ∀ k, μ (k + 1) = 2 * Q * (R (μ k) + P (μ k)) :=
    ⟨fun k ↦ (fun m ↦ 2 * Q * (R m + P m))^[k] m₀, rfl,
      fun k ↦ Function.iterate_succ_apply' (fun m ↦ 2 * Q * (R m + P m)) k m₀⟩
  have hm₀1 : 1 ≤ m₀ := by
    have : (1 : ℝ) ≤ m₀ := by linarith
    exact_mod_cast this
  have hstep : ∀ k, 1 ≤ μ k → 1 ≤ P (μ k) ∧ μ k < μ (k + 1) := by
    intro k hk
    have h1 := hP (μ k) hk
    refine ⟨by omega, ?_⟩
    rw [hμs k]
    calc μ k < 2 * P (μ k) := h1
      _ ≤ 2 * (R (μ k) + P (μ k)) := by omega
      _ ≤ 2 * Q * (R (μ k) + P (μ k)) := Nat.mul_le_mul_right _ (by omega)
  have hμ1 : ∀ k, 1 ≤ μ k := by
    intro k
    induction k with
    | zero => rw [hμ0]; exact hm₀1
    | succ k ih => have := (hstep k ih).2; omega
  have hμm : ∀ k, m₀ ≤ μ k := by
    intro k
    induction k with
    | zero => exact hμ0.ge
    | succ k ih => have := (hstep k (hμ1 k)).2; omega
  -- the positions
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, ∀ k, t k = R (μ k) + P (μ k) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ k, r k = R (μ k) := ⟨_, fun _ ↦ rfl⟩
  have hrt : ∀ k, r k < t k := fun k ↦ by
    rw [hr, ht]; have := (hstep k (hμ1 k)).1; omega
  have hμt : ∀ k, μ (k + 1) = 2 * Q * t k := fun k ↦ by rw [hμs, ht]
  have hmt : ∀ k, μ k < 2 * t k := fun k ↦ by
    rw [ht]; have := hP (μ k) (hμ1 k); omega
  have hsp : ∀ k, A₁ * ε⁻¹ * t k ≤ t (k + 1) := fun k ↦ by
    have h1 : ((μ (k + 1) : ℕ) : ℝ) < 2 * t (k + 1) := by exact_mod_cast hmt (k + 1)
    rw [hμt k] at h1
    push_cast at h1
    have h2 : A₁ * (6 * Φ) * t k ≤ Q * t k := mul_le_mul_of_nonneg_right hQle (Nat.cast_nonneg _)
    rw [hεinv]
    linarith
  -- the lengths stay in the window
  have hAΦ2 : 1 ≤ 216 * A₁ * Φ ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hΦ)
  have hbound : ∀ k, μ k ≤ T →
      (t k : ℝ) ≤ 3 * Φ * μ k ∧ (μ (k + 1) : ℝ) ≤ 216 * A₁ * Φ ^ 2 * μ k := by
    intro k hk
    have hc := hp (μ k) (hμm k) hk
    have hRP' : (t k : ℝ) ≤ 2 * (Function.complexity a (μ k) : ℝ) + μ k := by
      rw [ht]; exact_mod_cast hRP (μ k) (hμ1 k)
    have hμ0' : (0 : ℝ) ≤ μ k := Nat.cast_nonneg _
    have hμΦ : (μ k : ℝ) ≤ Φ * μ k := le_mul_of_one_le_left hμ0' hΦ
    have h3 : (t k : ℝ) ≤ 3 * Φ * μ k := by linarith
    refine ⟨h3, ?_⟩
    rw [hμt k]
    push_cast
    calc 2 * (Q : ℝ) * t k ≤ 2 * (7 * (A₁ * Φ)) * (3 * Φ * μ k) := by gcongr
      _ = 42 * (A₁ * Φ ^ 2 * μ k) := by ring
      _ ≤ 216 * (A₁ * Φ ^ 2 * μ k) := by
          have : 0 ≤ A₁ * Φ ^ 2 * μ k := by positivity
          linarith
      _ = 216 * A₁ * Φ ^ 2 * μ k := by ring
  have hμle : ∀ k, k ≤ N → (μ k : ℝ) ≤ m₀ * (216 * A₁ * Φ ^ 2) ^ k := by
    intro k
    induction k with
    | zero => intro _; rw [hμ0]; simp
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hkT : μ k ≤ T := by
        have : (μ k : ℝ) ≤ T := ihk.trans ((mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hAΦ2 (by omega : k ≤ N)) (Nat.cast_nonneg _)).trans hN)
        exact_mod_cast this
      calc (μ (k + 1) : ℝ) ≤ 216 * A₁ * Φ ^ 2 * μ k := (hbound k hkT).2
        _ ≤ 216 * A₁ * Φ ^ 2 * (m₀ * (216 * A₁ * Φ ^ 2) ^ k) := by gcongr
        _ = m₀ * (216 * A₁ * Φ ^ 2) ^ (k + 1) := by ring
  have hμT : ∀ k, k ≤ N → μ k ≤ T := fun k hk ↦ by
    have : (μ k : ℝ) ≤ T := (hμle k hk).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hAΦ2 hk) (Nat.cast_nonneg _)).trans hN)
    exact_mod_cast this
  -- the points
  obtain ⟨p, hpdef⟩ : ∃ p : ℕ → ℤ,
      ∀ k, p k = (digitsPrefix a (t k) : ℤ) - digitsPrefix a (r k) := ⟨_, fun _ ↦ rfl⟩
  have hI : ∀ k ∈ range (N + 1), (1 ≤ r k → ¬ (b : ℤ) ∣ p k) ∧
      |(p k : ℝ)| ≤ (b : ℝ) ^ t k ∧
      |(b : ℝ) ^ t k * ofDigits a - b ^ r k * ofDigits a - p k| ≤ ((b : ℝ) ^ t k) ^ (-ε) ∧
      A₁ * ε⁻¹ ≤ t k * log b := by
    intro k hk
    have hkN : k ≤ N := by have := mem_range.mp hk; omega
    have hk1 := hμ1 k
    obtain ⟨h3, -⟩ := hbound k (hμT k hkN)
    have hrs : r k + P (μ k) = t k := by rw [hr, ht]
    refine ⟨fun hr1 ↦ ?_, ?_, ?_, ?_⟩
    · -- `b ∤ p_k`: the repetition cannot be slid to the left
      have hR1 : 1 ≤ R (μ k) := by rw [← hr k]; exact hr1
      have hne := (hmin (μ k) hk1).resolve_left (by omega)
      rw [hpdef]
      refine not_dvd_digitsPrefix_sub hr1 (by have := hrt k; omega) ?_
      rw [hr k, ht k, show R (μ k) + P (μ k) - 1 = R (μ k) - 1 + P (μ k) by omega]
      exact hne
    · -- `0 ≤ p_k ≤ b^{r_k} (b^{t_k - r_k} - 1) ≤ b^{t_k}`
      obtain ⟨h0, h1⟩ := digitsPrefix_sub_mem a (r k) (P (μ k))
      have h2 : (b : ℤ) ^ r k * ((b : ℤ) ^ P (μ k) - 1) ≤ (b : ℤ) ^ (r k + P (μ k)) := by
        rw [pow_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [hrs] at h0 h1 h2
      rw [hpdef, ← Int.cast_abs, abs_of_nonneg h0]
      exact_mod_cast h1.trans h2
    · -- the approximation, with `ε t_k ≤ L`
      have happ := abs_mul_ofDigits_sub_le a (r := r k) (s := P (μ k)) (t := L (μ k))
        (fun i hi ↦ by
          have := hper (μ k) hk1 (i + r k) (by rw [hr]; omega) (by rw [hr]; omega)
          rwa [add_assoc] at this)
      rw [hrs] at happ
      rw [hpdef]
      push_cast at happ ⊢
      refine (le_of_eq (by ring_nf)).trans (happ.trans ?_)
      rw [← rpow_natCast, ← rpow_natCast, ← rpow_neg (by positivity),
        ← rpow_mul (by positivity)]
      refine rpow_le_rpow_of_exponent_le hbR.le ?_
      have hLR : (μ k : ℝ) ≤ 2 * L (μ k) := by exact_mod_cast hL (μ k) hk1
      have hεt : ε * t k ≤ L (μ k) := by
        rw [hεdef, inv_mul_le_iff₀ (by positivity)]
        calc (t k : ℝ) ≤ 3 * Φ * μ k := h3
          _ ≤ 3 * Φ * (2 * L (μ k)) := by gcongr
          _ = 6 * Φ * L (μ k) := by ring
      linarith
    · -- the threshold: `t_k > μ_k / 2 ≥ m₀ / 2 ≥ 108 A₁ Φ`
      rw [hεinv]
      have hmt' : (μ k : ℝ) < 2 * t k := by exact_mod_cast hmt k
      have hm₀' : (m₀ : ℝ) ≤ μ k := by exact_mod_cast hμm k
      calc A₁ * (6 * Φ) ≤ t k * (1 / 2) := by linarith
        _ ≤ t k * log b := by gcongr
  have hfin := hcnt ε hε hε1 r t p hrt hsp (range (N + 1)) hI
  rw [card_range, hεinv] at hfin
  push_cast at hfin
  have hlog6 : log (6 * Φ) ≤ 5 + log Φ := by
    rw [log_mul (by norm_num) hΦ0.ne']
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  have hlogΦ : 0 ≤ log Φ := log_nonneg hΦ
  calc (N : ℝ) < N + 1 := by linarith
    _ ≤ A₁ * (6 * Φ) ^ 2 * (1 + log (6 * Φ)) := hfin
    _ ≤ A₁ * (6 * Φ) ^ 2 * (6 * (1 + log Φ)) := by gcongr; linarith
    _ = 216 * A₁ * Φ ^ 2 * (1 + log Φ) := by ring

/-- **Bugeaud–Evertse 2008, Theorem 2.1, with `(log n)^{1/2} / log log n`.** If the base-`b`
digits `a` of a real algebraic irrational number are given, there is `c > 0` such that the
complexity exceeds `c n (log n)^{1/2} / log log n` for infinitely many `n`. This implies the bound
`C n (log n)^η` of `Real.frequently_lt_complexity_of_lt_half` for every `η < 1/2` and every `C`. -/
theorem exists_frequently_lt_complexity_sqrt_log (hb : 2 ≤ b) {a : ℕ → Fin b}
    (hirr : Irrational (ofDigits a)) (halg : IsAlgebraic ℚ (ofDigits a)) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      c * n * √(log n) / log (log n) < Function.complexity a n := by
  obtain ⟨A, hA, hwin⟩ := natCast_lt_of_complexity_le_mul hb hirr halg
  have hA0 : 0 < A := by linarith
  -- the constant `c = 1 / (2 A)`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * A)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcA : 2 * A * c = 1 := by rw [hc]; exact mul_inv_cancel₀ (by positivity)
  have hc2 : c ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hA hc0.le
    linarith
  have hAc : A * c ^ 2 = c / 2 := by linear_combination (c / 2) * hcA
  refine ⟨c, hc0, ?_⟩
  by_contra h
  rw [not_frequently] at h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp h
  have hlogT : Tendsto (fun T : ℕ ↦ log (T : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (hlogT.eventually_ge_atTop (exp 2))
  -- what a large `x = log T` satisfies
  have ev3 : ∀ᶠ x : ℝ in atTop, log x ≤ x / 4 := by
    filter_upwards [isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 4 by norm_num),
      eventually_ge_atTop 0] with x hx h0
    have hx' : |log x| ≤ 1 / 4 * |x| := hx
    rw [abs_of_nonneg h0] at hx'
    linarith [le_abs_self (log x)]
  have ev4 : ∀ᶠ x : ℝ in atTop, log x ≤ c * √x := by
    filter_upwards [(isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound hc0]
      with x hx
    have hx' : |log x| ≤ c * |x ^ (1 / (2 : ℝ))| := hx
    rw [← sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg x)] at hx'
    exact (le_abs_self _).trans hx'
  obtain ⟨T, hT1, hx4, hℓ2, hℓx, hℓs, hn₂x⟩ := ((eventually_ge_atTop 1).and
    ((hlogT.eventually (eventually_ge_atTop 4)).and
      ((hlogT.eventually (tendsto_log_atTop.eventually_ge_atTop 2)).and
        ((hlogT.eventually ev3).and ((hlogT.eventually ev4).and
          (hlogT.eventually_ge_atTop ((max n₀ n₁ : ℕ) : ℝ))))))).exists
  set x := log (T : ℝ) with hx
  set ℓ := log x with hℓ
  set s := √x with hs
  have hx0 : 0 < x := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hs0 : 0 < s := sqrt_pos.mpr hx0
  have hss : s ^ 2 = x := sq_sqrt hx0.le
  have hsx : s ≤ x := by nlinarith [sq_nonneg (s - 1)]
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
  -- the slope `Φ = c (log T)^{1/2} / log log T`
  set Φ := c * s / ℓ with hΦ
  have hcs0 : 0 ≤ c * s := by positivity
  have hΦ1 : 1 ≤ Φ := by rw [hΦ, le_div_iff₀ hℓ0]; linarith
  have hΦ0 : 0 < Φ := by linarith
  have hΦle : Φ ≤ c * s := by rw [hΦ]; exact div_le_self hcs0 (by linarith)
  have hΦℓ : Φ * ℓ = c * s := by rw [hΦ, div_mul_cancel₀ _ hℓ0.ne']
  have hlogΦ0 : 0 ≤ log Φ := log_nonneg hΦ1
  have hAΦ2 : 1 ≤ A * Φ ^ 2 := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hΦ1)
  -- the window `m₀ ≤ m ≤ T`
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = max (max n₀ n₁) ⌈A * Φ⌉₊ := ⟨_, rfl⟩
  have hm₀n : max n₀ n₁ ≤ m₀ := by rw [hm₀]; exact le_max_left _ _
  have hm₀A : A * Φ ≤ m₀ := by
    have h1 : A * Φ ≤ ⌈A * Φ⌉₊ := Nat.le_ceil _
    have h2 : ((⌈A * Φ⌉₊ : ℕ) : ℝ) ≤ m₀ := by rw [hm₀]; exact_mod_cast le_max_right _ _
    exact h1.trans h2
  have hm₀0 : (0 : ℝ) < m₀ := by
    have := one_le_mul_of_one_le_of_one_le hA hΦ1
    linarith
  have hm₀x : (m₀ : ℝ) ≤ x := by
    rw [hm₀, Nat.cast_max]
    refine max_le hn₂x ?_
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ A * Φ by positivity)
    have h2 : A * Φ ≤ s / 2 := by
      calc A * Φ ≤ A * (c * s) := by gcongr
        _ = 2 * A * c * s / 2 := by ring
        _ = s / 2 := by rw [hcA, one_mul]
    linarith
  have hpw : ∀ m, m₀ ≤ m → m ≤ T → (Function.complexity a m : ℝ) ≤ Φ * m := by
    intro m hm hmT
    have hmn₀ : n₀ ≤ m := (le_max_left n₀ n₁).trans (hm₀n.trans hm)
    have hmn₁ : n₁ ≤ m := (le_max_right n₀ n₁).trans (hm₀n.trans hm)
    have h1 := not_lt.mp (hn₀ m hmn₀)
    have he : exp 2 ≤ log (m : ℝ) := hn₁ m hmn₁
    have hm0 : (0 : ℝ) < m := by
      by_contra hm0
      have h0 : (m : ℝ) = 0 := le_antisymm (not_lt.mp hm0) (Nat.cast_nonneg _)
      rw [h0, log_zero] at he
      linarith [exp_pos 2]
    have hlm : log (m : ℝ) ≤ x := log_le_log hm0 (by exact_mod_cast hmT)
    have hanti : ℓ / s ≤ log (log (m : ℝ)) / √(log (m : ℝ)) :=
      log_div_sqrt_antitoneOn he (he.trans hlm) hlm
    have hlm0 : 0 < log (log (m : ℝ)) :=
      log_pos (lt_of_lt_of_le (one_lt_exp_iff.mpr (by norm_num)) he)
    have hsm0 : 0 < √(log (m : ℝ)) := sqrt_pos.mpr (lt_of_lt_of_le (exp_pos 2) he)
    have hkey : √(log (m : ℝ)) / log (log (m : ℝ)) ≤ s / ℓ := by
      rw [div_le_div_iff₀ hs0 hsm0] at hanti
      rw [div_le_div_iff₀ hlm0 hℓ0]
      linarith
    calc (Function.complexity a m : ℝ) ≤ c * m * √(log m) / log (log m) := h1
      _ = c * m * (√(log (m : ℝ)) / log (log (m : ℝ))) := by ring
      _ ≤ c * m * (s / ℓ) := by gcongr
      _ = Φ * m := by rw [hΦ]; ring
  -- the number of factors `A Φ²` that the window should not hold
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊A * Φ ^ 2 * (1 + log Φ)⌋₊ + 1 := ⟨_, rfl⟩
  have hE0 : 0 ≤ A * Φ ^ 2 * (1 + log Φ) := mul_nonneg (by positivity) (by linarith)
  have hNgt : A * Φ ^ 2 * (1 + log Φ) < N := by
    rw [hNdef]; push_cast; exact Nat.lt_floor_add_one _
  have hNle : (N : ℝ) ≤ A * Φ ^ 2 * (1 + log Φ) + 1 := by
    rw [hNdef]; push_cast; linarith [Nat.floor_le hE0]
  refine absurd (hwin Φ m₀ T N hΦ1 hm₀A hpw ?_) (not_lt.mpr hNgt.le)
  -- `log m₀ + N log (A Φ²) ≤ log T`
  have hlm₀ : log (m₀ : ℝ) ≤ ℓ := log_le_log hm₀0 hm₀x
  have hcx : c / 2 * x ≤ x / 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc2) hx0.le]
  have hB4 : A * Φ ^ 2 ≤ x := by
    calc A * Φ ^ 2 ≤ A * (c * s) ^ 2 := by gcongr
      _ = A * c ^ 2 * s ^ 2 := by ring
      _ = c / 2 * x := by rw [hAc, hss]
      _ ≤ x := by linarith
  have hlA : log (A * Φ ^ 2) ≤ ℓ := log_le_log (by positivity) hB4
  have hlA0 : 0 ≤ log (A * Φ ^ 2) := log_nonneg hAΦ2
  have hlogΦ : 1 + log Φ ≤ ℓ := by
    have h1 : log Φ ≤ log s :=
      log_le_log hΦ0 (hΦle.trans (mul_le_of_le_one_left hs0.le (by linarith)))
    have h2 : log s = ℓ / 2 := log_sqrt hx0.le
    linarith
  have hmain : (N : ℝ) * log (A * Φ ^ 2) ≤ x / 4 + ℓ := by
    calc (N : ℝ) * log (A * Φ ^ 2) ≤ (A * Φ ^ 2 * (1 + log Φ) + 1) * ℓ :=
          mul_le_mul hNle hlA hlA0 (by linarith)
      _ ≤ (A * Φ ^ 2 * ℓ + 1) * ℓ := by gcongr
      _ = A * (Φ * ℓ) ^ 2 + ℓ := by ring
      _ = c / 2 * x + ℓ := by rw [hΦℓ]; linear_combination s ^ 2 * hAc + c / 2 * hss
      _ ≤ x / 4 + ℓ := by linarith
  rw [← log_le_log_iff (by positivity) hT0, log_mul hm₀0.ne' (by positivity), log_pow]
  calc log (m₀ : ℝ) + N * log (A * Φ ^ 2) ≤ ℓ + (x / 4 + ℓ) := add_le_add hlm₀ hmain
    _ ≤ x := by linarith

end Real
