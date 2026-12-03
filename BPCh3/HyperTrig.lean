/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh3.Wronskian

/-!
# Hyperbolic and trigonometric functions (Bohner & Peterson, §3.2)

We study the constant coefficient equation (3.8) `y^ΔΔ + α y^Δ + β y = 0` and introduce the
time scale hyperbolic and trigonometric functions.

## Main definitions

* `BPCh3.coshΔ T p t s`, `BPCh3.sinhΔ T p t s` (Definition 3.17).
* `BPCh3.cosΔ T p t s`, `BPCh3.sinΔ T p t s` (Definition 3.25).

## Main statements

* `BPCh3.isRegressiveEq_const_iff` (Exercise 3.15), `BPCh3.fundamental_deltaExp`
  (Theorem 3.16), `BPCh3.hasDeltaDerivAt_coshΔ`, `BPCh3.coshΔ_sq_sub_sinhΔ_sq` (Lemma 3.18),
  `BPCh3.isSolution_coshΔ` (Exercise 3.20), `BPCh3.fundamental_coshΔ_sinhΔ` (Theorem 3.21),
  `BPCh3.fundamental_coshΔ_mul_deltaExp` (Theorem 3.24), `BPCh3.hasDeltaDerivAt_cosΔ`,
  `BPCh3.cosΔ_sq_add_sinΔ_sq` (Lemma 3.26), `BPCh3.fundamental_cosΔ_sinΔ` (Theorem 3.31),
  `BPCh3.fundamental_cosΔ_mul_deltaExp` (Theorem 3.32, Exercise 3.33).

## Implementation notes

Functions of two variables are written `f t s` and `Δ` acts on the first variable `t`.
The coefficients `α, β` and the roots `λ₁, λ₂` are complex; the book's real hypotheses
appear where the book needs them (Theorems 3.24, 3.31, 3.32).
-/

open Set Filter Topology

namespace BPCh3

open TimeScale

variable (T : TimeScale)

/-- **Definition 3.17.** `cosh_p(t, s) = (e_p(t, s) + e_{-p}(t, s)) / 2`. -/
noncomputable def coshΔ (p : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp p t s + T.deltaExp (-p) t s) / 2

/-- **Definition 3.17.** `sinh_p(t, s) = (e_p(t, s) - e_{-p}(t, s)) / 2`. -/
noncomputable def sinhΔ (p : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp p t s - T.deltaExp (-p) t s) / 2

/-- **Definition 3.25.** `cos_p(t, s) = (e_{ip}(t, s) + e_{-ip}(t, s)) / 2`. -/
noncomputable def cosΔ (p : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp (fun u ↦ Complex.I * p u) t s + T.deltaExp (fun u ↦ -Complex.I * p u) t s) / 2

/-- **Definition 3.25.** `sin_p(t, s) = (e_{ip}(t, s) - e_{-ip}(t, s)) / (2i)`. -/
noncomputable def sinΔ (p : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp (fun u ↦ Complex.I * p u) t s - T.deltaExp (fun u ↦ -Complex.I * p u) t s) /
    (2 * Complex.I)

variable {T}

/-- **Exercise 3.15.** If `λ₁ + λ₂ = -α` and `λ₁ λ₂ = β`, then (3.8) is regressive iff
`λ₁, λ₂` are regressive. -/
theorem isRegressiveEq_const_iff {α β l₁ l₂ : ℂ} (hsum : l₁ + l₂ = -α) (hprod : l₁ * l₂ = β) :
    IsRegressiveEq T (fun _ ↦ α) (fun _ ↦ β) 0 ↔
      T.IsRegressive (fun _ ↦ l₁) ∧ T.IsRegressive (fun _ ↦ l₂) := by
  sorry

/-- **Theorem 3.16.** If `α² - 4β ≠ 0`, i.e. the characteristic equation (3.9)
`λ² + αλ + β = 0` has distinct roots `λ₁ ≠ λ₂`, and `μβ - α ∈ ℛ`, then `e_{λ₁}(·, t₀)`,
`e_{λ₂}(·, t₀)` form a fundamental system of (3.8), and the IVP (3.11) is solved by
`y = (y₀ λ₂ - y₀')/(λ₂ - λ₁) e_{λ₁} + (y₀' - λ₁ y₀)/(λ₂ - λ₁) e_{λ₂}`. -/
theorem fundamental_deltaExp {α β l₁ l₂ : ℂ} (hsum : l₁ + l₂ = -α) (hprod : l₁ * l₂ = β)
    (hne : l₁ ≠ l₂) (hreg : T.IsRegressive (fun t ↦ (T.μ t : ℂ) * β - α)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) (y₀ y₀' : ℂ) :
    IsFundamentalSystem T (fun _ ↦ α) (fun _ ↦ β)
        (fun t ↦ T.deltaExp (fun _ ↦ l₁) t t₀) (fun t ↦ T.deltaExp (fun _ ↦ l₂) t t₀) ∧
      (∀ t ∈ T, wronskian T (fun t ↦ T.deltaExp (fun _ ↦ l₁) t t₀)
          (fun t ↦ T.deltaExp (fun _ ↦ l₂) t t₀) t =
        (l₂ - l₁) * T.deltaExp (T.circlePlus (fun _ ↦ l₁) (fun _ ↦ l₂)) t t₀) ∧
      let y : ℝ → ℂ := fun t ↦
        (y₀ * l₂ - y₀') / (l₂ - l₁) * T.deltaExp (fun _ ↦ l₁) t t₀ +
          (y₀' - l₁ * y₀) / (l₂ - l₁) * T.deltaExp (fun _ ↦ l₂) t t₀
      IsSolution T (fun _ ↦ α) (fun _ ↦ β) 0 y ∧ y t₀ = y₀ ∧ T.deltaDeriv y t₀ = y₀' := by
  sorry

/-- **Lemma 3.18.** If `-μp² ∈ ℛ`, then `cosh_p^Δ = p sinh_p` and `sinh_p^Δ = p cosh_p`. -/
theorem hasDeltaDerivAt_coshΔ {p : ℝ → ℂ}
    (hp : T.IsRegressive (fun t ↦ -(T.μ t : ℂ) * p t ^ 2)) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun u ↦ coshΔ T p u s) (p t * sinhΔ T p t s) t ∧
      T.HasDeltaDerivAt (fun u ↦ sinhΔ T p u s) (p t * coshΔ T p t s) t := by
  sorry

/-- **Lemma 3.18.** If `-μp² ∈ ℛ`, then `cosh_p² - sinh_p² = e_{-μp²}`. -/
theorem coshΔ_sq_sub_sinhΔ_sq {p : ℝ → ℂ}
    (hp : T.IsRegressive (fun t ↦ -(T.μ t : ℂ) * p t ^ 2)) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    coshΔ T p t s ^ 2 - sinhΔ T p t s ^ 2 =
      T.deltaExp (fun u ↦ -(T.μ u : ℂ) * p u ^ 2) t s := by
  sorry

/-- **Exercise 3.20.** If `-γ²μ ∈ ℛ`, then `cosh_γ(·, t₀)` and `sinh_γ(·, t₀)` solve (3.12)
`y^ΔΔ - γ² y = 0`. -/
theorem isSolution_coshΔ {γ : ℂ} (hγ : T.IsRegressive (fun t ↦ -γ ^ 2 * (T.μ t : ℂ)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsSolution T 0 (fun _ ↦ -γ ^ 2) 0 (fun t ↦ coshΔ T (fun _ ↦ γ) t t₀) ∧
      IsSolution T 0 (fun _ ↦ -γ ^ 2) 0 (fun t ↦ sinhΔ T (fun _ ↦ γ) t t₀) := by
  sorry

/-- **Theorem 3.21.** If `γ ≠ 0` and `-γ²μ ∈ ℛ`, then `cosh_γ(·, t₀)`, `sinh_γ(·, t₀)` form a
fundamental system of (3.12) `y^ΔΔ - γ² y = 0`. -/
theorem fundamental_coshΔ_sinhΔ {γ : ℂ} (hγ0 : γ ≠ 0)
    (hγ : T.IsRegressive (fun t ↦ -γ ^ 2 * (T.μ t : ℂ))) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsFundamentalSystem T 0 (fun _ ↦ -γ ^ 2)
      (fun t ↦ coshΔ T (fun _ ↦ γ) t t₀) (fun t ↦ sinhΔ T (fun _ ↦ γ) t t₀) := by
  sorry

/-- **Theorem 3.24.** Suppose `α² - 4β > 0`, `p = -α/2`, `q = √(α² - 4β)/2`, and `p`, `μβ - α`
are regressive. Then `cosh_{q/(1+μp)}(·, t₀) e_p(·, t₀)` and `sinh_{q/(1+μp)}(·, t₀) e_p(·, t₀)`
form a fundamental system of (3.8) with Wronskian `q e_{μβ-α}(·, t₀)`, and the IVP (3.11) is
solved by `[y₀ cosh_{q/(1+μp)} + (y₀' - p y₀)/q sinh_{q/(1+μp)}] e_p`. -/
theorem fundamental_coshΔ_mul_deltaExp {α β : ℝ} (hd : 0 < α ^ 2 - 4 * β)
    (hp : T.IsRegressive (fun _ ↦ ((-α / 2 : ℝ) : ℂ)))
    (hreg : T.IsRegressive (fun t ↦ ((T.μ t * β - α : ℝ) : ℂ))) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (y₀ y₀' : ℂ) :
    let p : ℂ := ((-α / 2 : ℝ) : ℂ)
    let q : ℂ := ((Real.sqrt (α ^ 2 - 4 * β) / 2 : ℝ) : ℂ)
    let r : ℝ → ℂ := fun t ↦ q / (1 + (T.μ t : ℂ) * p)
    let y₁ : ℝ → ℂ := fun t ↦ coshΔ T r t t₀ * T.deltaExp (fun _ ↦ p) t t₀
    let y₂ : ℝ → ℂ := fun t ↦ sinhΔ T r t t₀ * T.deltaExp (fun _ ↦ p) t t₀
    let y : ℝ → ℂ := fun t ↦
      (y₀ * coshΔ T r t t₀ + (y₀' - p * y₀) / q * sinhΔ T r t t₀) * T.deltaExp (fun _ ↦ p) t t₀
    IsFundamentalSystem T (fun _ ↦ (α : ℂ)) (fun _ ↦ (β : ℂ)) y₁ y₂ ∧
      (∀ t ∈ T.kappa, wronskian T y₁ y₂ t =
        q * T.deltaExp (fun s ↦ ((T.μ s * β - α : ℝ) : ℂ)) t t₀) ∧
      IsSolution T (fun _ ↦ (α : ℂ)) (fun _ ↦ (β : ℂ)) 0 y ∧ y t₀ = y₀ ∧
        T.deltaDeriv y t₀ = y₀' := by
  sorry

/-- **Lemma 3.26.** If `μp² ∈ ℛ`, then `cos_p^Δ = -p sin_p` and `sin_p^Δ = p cos_p`. -/
theorem hasDeltaDerivAt_cosΔ {p : ℝ → ℂ}
    (hp : T.IsRegressive (fun t ↦ (T.μ t : ℂ) * p t ^ 2)) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun u ↦ cosΔ T p u s) (-p t * sinΔ T p t s) t ∧
      T.HasDeltaDerivAt (fun u ↦ sinΔ T p u s) (p t * cosΔ T p t s) t := by
  sorry

/-- **Lemma 3.26.** If `μp² ∈ ℛ`, then `cos_p² + sin_p² = e_{μp²}`. -/
theorem cosΔ_sq_add_sinΔ_sq {p : ℝ → ℂ}
    (hp : T.IsRegressive (fun t ↦ (T.μ t : ℂ) * p t ^ 2)) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    cosΔ T p t s ^ 2 + sinΔ T p t s ^ 2 = T.deltaExp (fun u ↦ (T.μ u : ℂ) * p u ^ 2) t s := by
  sorry

/-- **Theorem 3.31.** If `γ > 0`, then `cos_γ(·, t₀)`, `sin_γ(·, t₀)` form a fundamental system
of (3.14) `y^ΔΔ + γ² y = 0`. -/
theorem fundamental_cosΔ_sinΔ {γ : ℝ} (hγ : 0 < γ) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) :
    IsFundamentalSystem T 0 (fun _ ↦ ((γ ^ 2 : ℝ) : ℂ))
      (fun t ↦ cosΔ T (fun _ ↦ (γ : ℂ)) t t₀) (fun t ↦ sinΔ T (fun _ ↦ (γ : ℂ)) t t₀) := by
  sorry

/-- **Theorem 3.32** (Exercise 3.33). Suppose `α² - 4β < 0`, `p = -α/2`, `q = √(4β - α²)/2`,
and `p`, `μβ - α` are regressive. Then `cos_{q/(1+μp)}(·, t₀) e_p(·, t₀)` and
`sin_{q/(1+μp)}(·, t₀) e_p(·, t₀)` form a fundamental system of (3.8) with Wronskian
`q e_{μβ-α}(·, t₀)`, and the IVP (3.11) is solved by
`[y₀ cos_{q/(1+μp)} + (y₀' - p y₀)/q sin_{q/(1+μp)}] e_p`. -/
theorem fundamental_cosΔ_mul_deltaExp {α β : ℝ} (hd : α ^ 2 - 4 * β < 0)
    (hp : T.IsRegressive (fun _ ↦ ((-α / 2 : ℝ) : ℂ)))
    (hreg : T.IsRegressive (fun t ↦ ((T.μ t * β - α : ℝ) : ℂ))) {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (y₀ y₀' : ℂ) :
    let p : ℂ := ((-α / 2 : ℝ) : ℂ)
    let q : ℂ := ((Real.sqrt (4 * β - α ^ 2) / 2 : ℝ) : ℂ)
    let r : ℝ → ℂ := fun t ↦ q / (1 + (T.μ t : ℂ) * p)
    let y₁ : ℝ → ℂ := fun t ↦ cosΔ T r t t₀ * T.deltaExp (fun _ ↦ p) t t₀
    let y₂ : ℝ → ℂ := fun t ↦ sinΔ T r t t₀ * T.deltaExp (fun _ ↦ p) t t₀
    let y : ℝ → ℂ := fun t ↦
      (y₀ * cosΔ T r t t₀ + (y₀' - p * y₀) / q * sinΔ T r t t₀) * T.deltaExp (fun _ ↦ p) t t₀
    IsFundamentalSystem T (fun _ ↦ (α : ℂ)) (fun _ ↦ (β : ℂ)) y₁ y₂ ∧
      (∀ t ∈ T.kappa, wronskian T y₁ y₂ t =
        q * T.deltaExp (fun s ↦ ((T.μ s * β - α : ℝ) : ℂ)) t t₀) ∧
      IsSolution T (fun _ ↦ (α : ℂ)) (fun _ ↦ (β : ℂ)) 0 y ∧ y t₀ = y₀ ∧
        T.deltaDeriv y t₀ = y₀' := by
  sorry

end BPCh3
