/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh3.EulerCauchy

/-!
# Variation of parameters (Bohner & Peterson, §3.8)

## Main statements

* `BPCh3.variationOfParameters` (Theorem 3.73).
-/

open Set Filter Topology

namespace BPCh3

open TimeScale

variable {T : TimeScale}

/-- **Theorem 3.73 (Variation of Parameters).** Let `t₀ ∈ T^κ` and let `y₁, y₂` be a
fundamental system of `L₂ y = 0`. Then the solution of `L₂ y = g`, `y(t₀) = y₀`,
`y^Δ(t₀) = y₀'` is
`y(t) = α₀ y₁(t) + β₀ y₂(t) + ∫_{t₀}^t (y₁(σ(τ)) y₂(t) - y₂(σ(τ)) y₁(t)) / W(σ(τ)) g(τ) Δτ`,
with `α₀ = (y₂^Δ(t₀) y₀ - y₂(t₀) y₀') / W(t₀)` and `β₀ = (y₁(t₀) y₀' - y₁^Δ(t₀) y₀) / W(t₀)`. -/
theorem variationOfParameters {p q g y₁ y₂ : ℝ → ℂ} (hreg : IsRegressiveEq T p q g)
    (hfs : IsFundamentalSystem T p q y₁ y₂) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (y₀ y₀' : ℂ) :
    let W := wronskian T y₁ y₂
    let α₀ := (T.deltaDeriv y₂ t₀ * y₀ - y₂ t₀ * y₀') / W t₀
    let β₀ := (y₁ t₀ * y₀' - T.deltaDeriv y₁ t₀ * y₀) / W t₀
    let y : ℝ → ℂ := fun t ↦ α₀ * y₁ t + β₀ * y₂ t +
      T.deltaIntegral (fun τ ↦
        (y₁ (T.σ τ) * y₂ t - y₂ (T.σ τ) * y₁ t) / W (T.σ τ) * g τ) t₀ t
    IsSolution T p q g y ∧ y t₀ = y₀ ∧ T.deltaDeriv y t₀ = y₀' := by
  sorry

end BPCh3
