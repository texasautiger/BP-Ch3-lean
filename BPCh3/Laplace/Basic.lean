/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh3.TaylorMonomials

/-!
# The Laplace transform (Bohner & Peterson, §3.10, first part)

`T₀` is a time scale with `min T₀ = 0` and `sup T₀ = ∞`. For a regressive constant `z`,
`ℒ{x}(z) = ∫₀^∞ x(t) e_{⊖z}(σ(t), 0) Δt` (Definition 3.82), the improper integral being the
limit of `∫₀^b` as `b → ∞`.

## Main definitions

* `BPCh3.IsT0 T`, `BPCh3.HasLaplace T x z X` (`ℒ{x}(z) = X`), `BPCh3.laplace T x z`.

## Main statements

* `BPCh3.HasLaplace.linear` (Theorem 3.84), `BPCh3.deltaExp_circleMinus_sigma` (Lemma 3.85),
  `BPCh3.hasLaplace_one` (Example 3.86), `BPCh3.HasLaplace.deltaDeriv` (Theorem 3.87),
  `BPCh3.HasLaplace.deltaDeriv_two` (Exercise 3.88), `BPCh3.HasLaplace.deltaIntegral`
  (Theorem 3.89), `BPCh3.hasLaplace_taylorMono` (Theorem 3.90), `BPCh3.hasLaplace_deltaExp`
  (Example 3.91), `BPCh3.shifting` (Theorem 3.99, Exercise 3.100).

## Implementation notes

The book takes `x` regulated; we assume `x` rd-continuous, which is what TimeScales'
integration theory currently supports. The "suitable assumptions" of the book (limits such as
(3.52), (3.54), (3.55)) are explicit hypotheses.
-/

open Set Filter Topology

namespace BPCh3

open TimeScale

variable (T : TimeScale)

/-- `T` is a `T₀`: `0 ∈ T`, `T ⊆ [0, ∞)` and `T` is unbounded above. -/
structure IsT0 : Prop where
  zero_mem : (0 : ℝ) ∈ T
  nonneg : ∀ t ∈ T, 0 ≤ t
  not_bddAbove : ¬BddAbove (T : Set ℝ)

/-- The Laplace kernel `e_{⊖z}(σ(t), 0)`. -/
noncomputable def laplaceKernel (z : ℂ) (t : ℝ) : ℂ :=
  T.deltaExp (T.circleMinus (fun _ ↦ z)) (T.σ t) 0

/-- `ℒ{x}(z) = X`: `z` is regressive and `∫₀^b x(t) e_{⊖z}(σ(t), 0) Δt → X` as `b → ∞`
(Definition 3.82). -/
def HasLaplace (x : ℝ → ℂ) (z X : ℂ) : Prop :=
  T.IsRegressive (fun _ ↦ z) ∧
    Tendsto (fun b ↦ T.deltaIntegral (fun t ↦ x t * laplaceKernel T z t) 0 b) atTop (𝓝 X)

/-- **Definition 3.82.** The Laplace transform `ℒ{x}(z)` (a junk value outside `𝒟{x}`). -/
noncomputable def laplace (x : ℝ → ℂ) (z : ℂ) : ℂ :=
  limUnder atTop (fun b ↦ T.deltaIntegral (fun t ↦ x t * laplaceKernel T z t) 0 b)

variable {T}

/-- **Theorem 3.84 (Linearity).** -/
theorem HasLaplace.linear {x y : ℝ → ℂ} {z X Y : ℂ} (hx : T.IsRdContinuous x)
    (hy : T.IsRdContinuous y) (hX : HasLaplace T x z X) (hY : HasLaplace T y z Y) (a b : ℂ) :
    HasLaplace T (fun t ↦ a * x t + b * y t) z (a * X + b * Y) := by
  sorry

/-- **Lemma 3.85.** For regressive `z`, `e_{⊖z}(σ(t), 0) = e_{⊖z}(t, 0) / (1 + μ(t) z)`, which
equals `-((⊖z)(t) / z) e_{⊖z}(t, 0)` when `z ≠ 0`. -/
theorem deltaExp_circleMinus_sigma {z : ℂ} (hz : T.IsRegressive (fun _ ↦ z)) (h0 : (0 : ℝ) ∈ T)
    {t : ℝ} (ht : t ∈ T) :
    laplaceKernel T z t = T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0 / (1 + (T.μ t : ℂ) * z) ∧
      (z ≠ 0 → laplaceKernel T z t =
        -(T.circleMinus (fun _ ↦ z) t / z) * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) := by
  sorry

/-- **Example 3.86.** `ℒ{1}(z) = 1/z` for regressive `z ≠ 0` with
`e_{⊖z}(t, 0) → 0` as `t → ∞`. -/
theorem hasLaplace_one (hT : IsT0 T) {z : ℂ} (hz : T.IsRegressive (fun _ ↦ z)) (h0 : z ≠ 0)
    (hlim : Tendsto (fun t ↦ T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) atTop (𝓝 0)) :
    HasLaplace T (fun _ ↦ 1) z (1 / z) := by
  sorry

/-- **Theorem 3.87.** If `x^Δ` is rd-continuous and (3.52) `x(t) e_{⊖z}(t, 0) → 0` holds, then
`ℒ{x^Δ}(z) = z ℒ{x}(z) - x(0)`. -/
theorem HasLaplace.deltaDeriv (hT : IsT0 T) {x x' : ℝ → ℂ} {z X : ℂ}
    (hx : ∀ t ∈ T, T.HasDeltaDerivAt x (x' t) t) (hx' : T.IsRdContinuous x')
    (hX : HasLaplace T x z X)
    (hlim : Tendsto (fun t ↦ x t * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) atTop (𝓝 0)) :
    HasLaplace T x' z (z * X - x 0) := by
  sorry

/-- **Exercise 3.88.** Under suitable assumptions,
`ℒ{x^ΔΔ}(z) = z² ℒ{x}(z) - z x(0) - x^Δ(0)`. -/
theorem HasLaplace.deltaDeriv_two (hT : IsT0 T) {x x' x'' : ℝ → ℂ} {z X : ℂ}
    (hx : ∀ t ∈ T, T.HasDeltaDerivAt x (x' t) t) (hx' : ∀ t ∈ T, T.HasDeltaDerivAt x' (x'' t) t)
    (hx'' : T.IsRdContinuous x'') (hX : HasLaplace T x z X)
    (hlim : Tendsto (fun t ↦ x t * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) atTop (𝓝 0))
    (hlim' : Tendsto (fun t ↦ x' t * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) atTop (𝓝 0)) :
    HasLaplace T x'' z (z ^ 2 * X - z * x 0 - x' 0) := by
  sorry

/-- **Theorem 3.89.** If `X(t) = ∫₀^t x(τ) Δτ` and (3.54) holds, then
`ℒ{X}(z) = ℒ{x}(z) / z` for regressive `z ≠ 0`. -/
theorem HasLaplace.deltaIntegral (hT : IsT0 T) {x : ℝ → ℂ} {z Lx : ℂ}
    (hx : T.IsRdContinuous x) (h0 : z ≠ 0) (hX : HasLaplace T x z Lx)
    (hlim : Tendsto (fun t ↦ T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0 *
      T.deltaIntegral x 0 t) atTop (𝓝 0)) :
    HasLaplace T (fun t ↦ T.deltaIntegral x 0 t) z (Lx / z) := by
  sorry

/-- **Theorem 3.90.** `ℒ{h_k(·, 0)}(z) = 1 / z^{k+1}`, for regressive `z ≠ 0` with
`h_i(t, 0) e_{⊖z}(t, 0) → 0` for `i ≤ k` (this is what the proof uses from (3.55)). -/
theorem hasLaplace_taylorMono (hT : IsT0 T) (k : ℕ) {z : ℂ} (hz : T.IsRegressive (fun _ ↦ z))
    (h0 : z ≠ 0) (hlim : ∀ i ≤ k, Tendsto (fun t ↦
      taylorMono T i t 0 * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) atTop (𝓝 0)) :
    HasLaplace T (fun t ↦ taylorMono T k t 0) z (1 / z ^ (k + 1)) := by
  sorry

/-- **Example 3.91.** `ℒ{e_α(·, 0)}(z) = 1 / (z - α)` provided `e_{α⊖z}(t, 0) → 0`. -/
theorem hasLaplace_deltaExp (hT : IsT0 T) {α z : ℂ} (hα : T.IsRegressive (fun _ ↦ α))
    (hz : T.IsRegressive (fun _ ↦ z)) (hne : z ≠ α)
    (hlim : Tendsto (fun t ↦ T.deltaExp (T.circleSub (fun _ ↦ α) (fun _ ↦ z)) t 0) atTop (𝓝 0)) :
    HasLaplace T (fun t ↦ T.deltaExp (fun _ ↦ α) t 0) z (1 / (z - α)) := by
  sorry

/-- The boundary hypotheses used for the shifting theorem: `ℒ{x}(z)` exists and
`x e_{⊖z}(·, 0)`, `x^Δ e_{⊖z}(·, 0)` tend to `0`. -/
def ShiftHyp (T : TimeScale) (x : ℝ → ℂ) (z : ℂ) : Prop :=
  (∃ X, HasLaplace T x z X) ∧
    Tendsto (fun t ↦ x t * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ T.deltaDeriv x t * T.deltaExp (T.circleMinus (fun _ ↦ z)) t 0) atTop (𝓝 0)

/-- **Theorem 3.99 (Shifting Theorem)** (Exercise 3.100 for (ii)–(iv)). For constants
`α, β` with `α, β ∈ ℛ` and `r = β/(1 + μα)`:
(i) `ℒ{e_α sin_r}(z) = β / ((z - α)² + β²)`, (ii) `ℒ{e_α cos_r}(z) = (z - α) / ((z - α)² + β²)`,
(iii) `ℒ{e_α sinh_r}(z) = β / ((z - α)² - β²)`, (iv) `ℒ{e_α cosh_r}(z) = (z - α) / ((z - α)² - β²)`,
under the boundary hypotheses `ShiftHyp`. -/
theorem shifting (hT : IsT0 T) {α β z : ℝ} (hα : T.IsRegressive (fun _ ↦ (α : ℂ)))
    (hβ : T.IsRegressive (fun _ ↦ (β : ℂ))) (hz : T.IsRegressive (fun _ ↦ (z : ℂ))) :
    let r : ℝ → ℂ := fun t ↦ β / (1 + (T.μ t : ℂ) * α)
    let E : ℝ → ℂ := fun t ↦ T.deltaExp (fun _ ↦ (α : ℂ)) t 0
    (ShiftHyp T (fun t ↦ E t * sinΔ T r t 0) z → (z - α) ^ 2 + β ^ 2 ≠ 0 →
      HasLaplace T (fun t ↦ E t * sinΔ T r t 0) z (β / ((z - α) ^ 2 + β ^ 2))) ∧
    (ShiftHyp T (fun t ↦ E t * cosΔ T r t 0) z → (z - α) ^ 2 + β ^ 2 ≠ 0 →
      HasLaplace T (fun t ↦ E t * cosΔ T r t 0) z ((z - α) / ((z - α) ^ 2 + β ^ 2))) ∧
    (ShiftHyp T (fun t ↦ E t * sinhΔ T r t 0) z → (z - α) ^ 2 - β ^ 2 ≠ 0 →
      HasLaplace T (fun t ↦ E t * sinhΔ T r t 0) z (β / ((z - α) ^ 2 - β ^ 2))) ∧
    (ShiftHyp T (fun t ↦ E t * coshΔ T r t 0) z → (z - α) ^ 2 - β ^ 2 ≠ 0 →
      HasLaplace T (fun t ↦ E t * coshΔ T r t 0) z ((z - α) / ((z - α) ^ 2 - β ^ 2))) := by
  sorry

end BPCh3
