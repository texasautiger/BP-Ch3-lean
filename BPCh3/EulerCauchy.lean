/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh3.HyperTrigII

/-!
# Euler–Cauchy equations (Bohner & Peterson, §3.7)

On a time scale `T ⊆ (0, ∞)` we consider (3.35) `t σ(t) y^ΔΔ + a t y^Δ + b y = 0`.
Dividing by `t σ(t) > 0`, this is `L₂ y = 0` with `p(t) = a / σ(t)` and
`q(t) = b / (t σ(t))`; we state the results in that form.

## Main statements

* `BPCh3.eulerCauchy_fundamental` (Theorem 3.63).
* `BPCh3.eulerCauchy_double_root` (Theorem 3.66).
-/

open Set Filter Topology

namespace BPCh3

open TimeScale

variable {T : TimeScale}

/-- **Theorem 3.63.** Let `T ⊆ (0, ∞)` and assume the regressivity condition (3.36)
`t σ(t) - a t μ(t) + b μ²(t) ≠ 0` on `T^κ`. If the characteristic equation (3.37)
`λ² + (a - 1)λ + b = 0` has distinct roots `λ₁ ≠ λ₂` with `λᵢ/t ∈ ℛ`, then
`e_{λ₁/t}(·, t₀)` and `e_{λ₂/t}(·, t₀)` form a fundamental system of (3.35). -/
theorem eulerCauchy_fundamental {a b l₁ l₂ : ℂ} (hT : ∀ t ∈ T, 0 < t)
    (hreg : ∀ t ∈ T.kappa,
      (t : ℂ) * T.σ t - a * t * T.μ t + b * (T.μ t : ℂ) ^ 2 ≠ 0)
    (hsum : l₁ + l₂ = 1 - a) (hprod : l₁ * l₂ = b) (hne : l₁ ≠ l₂)
    (hl₁ : T.IsRegressive (fun t ↦ l₁ / t)) (hl₂ : T.IsRegressive (fun t ↦ l₂ / t)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) :
    IsFundamentalSystem T (fun t ↦ a / T.σ t) (fun t ↦ b / (t * T.σ t))
      (fun t ↦ T.deltaExp (fun s ↦ l₁ / s) t t₀) (fun t ↦ T.deltaExp (fun s ↦ l₂ / s) t t₀) := by
  sorry

/-- **Theorem 3.66.** Let `T ⊆ (0, ∞)`, `α ∈ ℝ`, `t₀ ∈ T`, and assume (3.39)
`t σ(t) + (2α - 1) t μ(t) + α² μ²(t) ≠ 0` on `T^κ`. Then a general solution of (3.40)
`t σ(t) y^ΔΔ + (1 - 2α) t y^Δ + α² y = 0` is
`y(t) = c₁ e_{α/t}(t, t₀) + c₂ e_{α/t}(t, t₀) ∫_{t₀}^t 1/(τ + αμ(τ)) Δτ`. -/
theorem eulerCauchy_double_root {α : ℝ} (hT : ∀ t ∈ T, 0 < t)
    (hreg : ∀ t ∈ T.kappa,
      t * T.σ t + (2 * α - 1) * t * T.μ t + α ^ 2 * T.μ t ^ 2 ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsFundamentalSystem T (fun t ↦ ((1 - 2 * α) / T.σ t : ℝ)) (fun t ↦ (α ^ 2 / (t * T.σ t) : ℝ))
      (fun t ↦ T.deltaExp (fun s ↦ ((α / s : ℝ) : ℂ)) t t₀)
      (fun t ↦ T.deltaExp (fun s ↦ ((α / s : ℝ) : ℂ)) t t₀ *
        T.deltaIntegral (fun τ ↦ ((1 / (τ + α * T.μ τ) : ℝ) : ℂ)) t₀ t) := by
  sorry

end BPCh3
