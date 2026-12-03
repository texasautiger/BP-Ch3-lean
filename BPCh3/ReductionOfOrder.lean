/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh3.HyperTrig

/-!
# Reduction of order (Bohner & Peterson, §3.3)

The case of a double characteristic root, `α² - 4β = 0`, of (3.8). Then `λ₁ = λ₂ = p = -α/2` and
(3.8) is (3.15) `y^ΔΔ - 2p y^Δ + p² y = 0`.

## Main statements

* `BPCh3.fundamental_reductionOfOrder` (Theorem 3.34, Exercise 3.35).
* `BPCh3.reals_reductionOfOrder` (Example 3.37), `BPCh3.integers_reductionOfOrder`
  (Example 3.38).

## Formalization note

The printed Wronskian in Theorem 3.34 reads `e_{μα²/4}(·, t₀)`. By Abel's theorem
(Theorem 3.10) the Wronskian is `e_{μβ-α}(·, t₀) = e_{μα²/4-α}(·, t₀)`; on `T = ℝ` the two
functions are `1` and `e^{-α(t-t₀)}`. We state the Abel form.
-/

open Set Filter Topology

namespace BPCh3

open TimeScale

variable {T : TimeScale}

/-- **Theorem 3.34** (Exercise 3.35). Suppose `α² - 4β = 0` and `p = -α/2` is regressive. Then
`e_p(·, t₀)` and `e_p(·, t₀) ∫_{t₀}^· 1/(1 + pμ(τ)) Δτ` form a fundamental system of (3.8)
with Wronskian `e_{μβ-α}(·, t₀)`, and the IVP (3.11) is solved by
`e_p(t, t₀) [y₀ + (y₀' - p y₀) ∫_{t₀}^t 1/(1 + pμ(τ)) Δτ]`. -/
theorem fundamental_reductionOfOrder {α β : ℂ} (hd : α ^ 2 - 4 * β = 0)
    (hp : T.IsRegressive (fun _ ↦ -α / 2)) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (y₀ y₀' : ℂ) :
    let p : ℂ := -α / 2
    let I : ℝ → ℂ := fun t ↦ T.deltaIntegral (fun τ ↦ 1 / (1 + p * (T.μ τ : ℂ))) t₀ t
    let y₁ : ℝ → ℂ := fun t ↦ T.deltaExp (fun _ ↦ p) t t₀
    let y₂ : ℝ → ℂ := fun t ↦ T.deltaExp (fun _ ↦ p) t t₀ * I t
    let y : ℝ → ℂ := fun t ↦ T.deltaExp (fun _ ↦ p) t t₀ * (y₀ + (y₀' - p * y₀) * I t)
    IsFundamentalSystem T (fun _ ↦ α) (fun _ ↦ β) y₁ y₂ ∧
      (∀ t ∈ T.kappa,
        wronskian T y₁ y₂ t = T.deltaExp (fun s ↦ (T.μ s : ℂ) * β - α) t t₀) ∧
      IsSolution T (fun _ ↦ α) (fun _ ↦ β) 0 y ∧ y t₀ = y₀ ∧ T.deltaDeriv y t₀ = y₀' := by
  sorry

/-- **Example 3.37.** On `T = ℝ`, `y(t) = t e^{pt}` solves `y'' - 2p y' + p² y = 0`. -/
theorem reals_reductionOfOrder (p : ℂ) :
    IsSolution reals (fun _ ↦ -2 * p) (fun _ ↦ p ^ 2) 0
      (fun t ↦ (t : ℂ) * Complex.exp (p * t)) := by
  sorry

/-- **Example 3.38.** On `T = ℤ`, `y(t) = t (1 + p)^t` solves (3.20)
`Δ²y - 2p Δy + p² y = 0`. -/
theorem integers_reductionOfOrder {p : ℂ} (hp : 1 + p ≠ 0) :
    IsSolution integers (fun _ ↦ -2 * p) (fun _ ↦ p ^ 2) 0
      (fun t ↦ (t : ℂ) * (1 + p) ^ ⌊t⌋) := by
  sorry

end BPCh3
