/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh3.Factoring

/-!
# Nonconstant coefficients (Bohner & Peterson, §3.5)

For equation (3.6) `x^ΔΔ + p(t) x^{Δσ} + q(t) x^σ = 0` with `p ∈ ℛ`, a regressive solution `z`
of the Riccati-type equation (3.29) `z^Δ + z^⟨2⟩ + p(t) z^σ + q(t) = 0` produces the solution
`e_z(·, t₀)`, and reduction of order gives a second one.

## Main statements

* `BPCh3.isSolutionSigma_deltaExp_of_riccati` (Theorem 3.49).
* `BPCh3.ivp_solution_of_riccati` (Theorem 3.50).
-/

open Set Filter Topology

namespace BPCh3

open TimeScale

variable {T : TimeScale}

/-- **Theorem 3.49.** If `z ∈ ℛ` is `Δ`-differentiable and solves (3.29)
`z^Δ + z^⟨2⟩ + p z^σ + q = 0` on `T^κ`, then `e_z(·, t₀)` solves (3.6). -/
theorem isSolutionSigma_deltaExp_of_riccati {p q z z' : ℝ → ℂ} (hz : T.IsRegressive z)
    (hz' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt z (z' t) t)
    (hric : ∀ t ∈ T.kappa, z' t + angleSq T z t + p t * z (T.σ t) + q t = 0) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) :
    IsSolutionSigma T p q (fun t ↦ T.deltaExp z t t₀) := by
  sorry

/-- **Theorem 3.50.** Under the hypotheses of Theorem 3.49, with (3.6) regressive, the solution
of the IVP `x^ΔΔ + p x^{Δσ} + q x^σ = 0`, `x(t₀) = x₀`, `x^Δ(t₀) = x₀'` is
`e_z(t, t₀) [x₀ + (x₀' - x₀ z(t₀)) ∫_{t₀}^t e_{z⊕z⊕p}(t₀, τ) / (1 + μ(τ) z(τ)) Δτ]`. -/
theorem ivp_solution_of_riccati {p q z z' : ℝ → ℂ} (hreg : IsRegressiveSigmaEq T p q)
    (hz : T.IsRegressive z) (hz' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt z (z' t) t)
    (hric : ∀ t ∈ T.kappa, z' t + angleSq T z t + p t * z (T.σ t) + q t = 0) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T.kappa) (x₀ x₀' : ℂ) :
    let x : ℝ → ℂ := fun t ↦ T.deltaExp z t t₀ *
      (x₀ + (x₀' - x₀ * z t₀) * T.deltaIntegral (fun τ ↦
        T.deltaExp (T.circlePlus (T.circlePlus z z) p) t₀ τ / (1 + (T.μ τ : ℂ) * z τ)) t₀ t)
    IsSolutionSigma T p q x ∧ x t₀ = x₀ ∧ T.deltaDeriv x t₀ = x₀' := by
  sorry

end BPCh3
