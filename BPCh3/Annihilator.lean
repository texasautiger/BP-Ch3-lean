/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh3.VariationOfParameters

/-!
# Annihilator method (Bohner & Peterson, §3.9)

`D` is the delta derivative operator and `Dⁿ f = f^{Δⁿ}`.

## Main definitions

* `BPCh3.iterDeltaDeriv T n f`: `Dⁿ f`.
* `BPCh3.CanBeAnnihilated T f` (Definition 3.77).

## Main statements

* `BPCh3.annihilator_comm` (Exercise 3.79).
* `BPCh3.annihilate_deltaExp` (Example 3.78 and Table 3.1, first rows).
-/

open Set Filter Topology

namespace BPCh3

open TimeScale

variable (T : TimeScale)

/-- `Dⁿ f = f^{Δⁿ}`, the `n`-th iterated delta derivative. -/
noncomputable def iterDeltaDeriv (n : ℕ) (f : ℝ → ℂ) : ℝ → ℂ :=
  (T.deltaDeriv)^[n] f

/-- **Definition 3.77.** `f` *can be annihilated* if some operator
`aₙ Dⁿ + ⋯ + a₀ I`, with constants not all zero, sends `f` to `0` on `T^{κⁿ}`. Here
`T^{κⁿ}` is replaced by the set of `t ∈ T` with `σ^[n] t ∈ T^κ` whenever `n ≥ 1`. -/
def CanBeAnnihilated (f : ℝ → ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin (n + 1) → ℂ), a ≠ 0 ∧
    ∀ t ∈ T, (∀ k < n, (T.σ)^[k] t ∈ T.kappa) →
      ∑ i, a i * iterDeltaDeriv T i f t = 0

variable {T}

/-- **Exercise 3.79.** `(D - αI)(D - βI) = (D - βI)(D - αI)` on twice differentiable
functions. -/
theorem annihilator_comm {f : ℝ → ℂ} (hf : IsTwiceDeltaDiff T f) (α β : ℂ) {t : ℝ}
    (ht : t ∈ kappa2 T) :
    T.deltaDeriv (fun s ↦ T.deltaDeriv f s - β * f s) t - α * (T.deltaDeriv f t - β * f t) =
      T.deltaDeriv (fun s ↦ T.deltaDeriv f s - α * f s) t - β * (T.deltaDeriv f t - α * f t) := by
  sorry

/-- **Example 3.78 / Table 3.1.** `D - aI` annihilates `e_a(·, t₀)`. -/
theorem annihilate_deltaExp {a : ℂ} (ha : T.IsRegressive (fun _ ↦ a)) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    {t : ℝ} (ht : t ∈ T.kappa) :
    T.deltaDeriv (fun s ↦ T.deltaExp (fun _ ↦ a) s t₀) t -
      a * T.deltaExp (fun _ ↦ a) t t₀ = 0 := by
  sorry

/-- **Table 3.1.** `D² + a²I` annihilates `sin_a(·, t₀)` and `cos_a(·, t₀)` for `a > 0`. -/
theorem annihilate_sinΔ_cosΔ {a : ℝ} (ha : 0 < a) {t₀ : ℝ} (ht₀ : t₀ ∈ T) {t : ℝ}
    (ht : t ∈ kappa2 T) :
    iterDeltaDeriv T 2 (fun s ↦ sinΔ T (fun _ ↦ (a : ℂ)) s t₀) t +
        (a : ℂ) ^ 2 * sinΔ T (fun _ ↦ (a : ℂ)) t t₀ = 0 ∧
      iterDeltaDeriv T 2 (fun s ↦ cosΔ T (fun _ ↦ (a : ℂ)) s t₀) t +
        (a : ℂ) ^ 2 * cosΔ T (fun _ ↦ (a : ℂ)) t t₀ = 0 := by
  sorry

end BPCh3
