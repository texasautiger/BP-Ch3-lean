/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh3.SecondOrder

/-!
# Wronskians and Abel's theorem (Bohner & Peterson, §3.1)

## Main definitions

* `BPCh3.wronskian T y₁ y₂`: `W(y₁, y₂) = y₁ y₂^Δ - y₁^Δ y₂` (Definition 3.5).
* `BPCh3.IsFundamentalSystem T p q y₁ y₂` (Definition 3.5).
* `BPCh3.IsSolutionSigma T p q y`: `y` solves `x^ΔΔ + p x^{Δσ} + q x^σ = 0`, equation (3.6).
* `BPCh3.IsRegressiveSigmaEq T p q` (Definition 3.11).

## Main statements

* `BPCh3.wronskian_eq_div_mu` (Example 3.6), `BPCh3.IsFundamentalSystem.general_solution`
  and `BPCh3.IsFundamentalSystem.ivp_solution` (Theorem 3.7, Exercise 3.8),
  `BPCh3.wronskian_eq_sigma`, `BPCh3.hasDeltaDerivAt_wronskian`,
  `BPCh3.hasDeltaDerivAt_wronskian_of_isSolution` (Lemma 3.9),
  `BPCh3.abel` (Theorem 3.10), `BPCh3.isSolutionSigma_iff` (Theorem 3.12),
  `BPCh3.abel_sigma` (Theorem 3.13), `BPCh3.wronskian_const` (Corollary 3.14).
-/

open Set Filter Topology

namespace BPCh3

open TimeScale

variable (T : TimeScale)

/-- **Definition 3.5.** The Wronskian `W(y₁, y₂)(t) = y₁(t) y₂^Δ(t) - y₁^Δ(t) y₂(t)`. -/
noncomputable def wronskian (y₁ y₂ : ℝ → ℂ) (t : ℝ) : ℂ :=
  y₁ t * T.deltaDeriv y₂ t - T.deltaDeriv y₁ t * y₂ t

/-- **Definition 3.5.** Two solutions of `L₂ y = 0` form a *fundamental system* if their
Wronskian does not vanish on `T^κ`. -/
def IsFundamentalSystem (p q y₁ y₂ : ℝ → ℂ) : Prop :=
  IsSolution T p q 0 y₁ ∧ IsSolution T p q 0 y₂ ∧ ∀ t ∈ T.kappa, wronskian T y₁ y₂ t ≠ 0

/-- The adjoint-form equation (3.6): `x^ΔΔ + p(t) x^{Δσ} + q(t) x^σ = 0` on `T^{κ²}`. -/
def IsSolutionSigma (p q x : ℝ → ℂ) : Prop :=
  IsTwiceDeltaDiff T x ∧ ∀ t ∈ kappa2 T,
    T.deltaDeriv (T.deltaDeriv x) t + p t * T.deltaDeriv x (T.σ t) + q t * x (T.σ t) = 0

/-- **Definition 3.11.** Equation (3.6) is regressive if `p ∈ ℛ` and `q ∈ C_rd`. -/
structure IsRegressiveSigmaEq (p q : ℝ → ℂ) : Prop where
  regressive_p : T.IsRegressive p
  rdContinuous_q : T.IsRdContinuous q

variable {T}

/-- **Example 3.6.** Where `μ(t) ≠ 0`,
`W(y₁, y₂)(t) = (y₁(t) y₂(σ(t)) - y₁(σ(t)) y₂(t)) / μ(t)`. -/
theorem wronskian_eq_div_mu {y₁ y₂ : ℝ → ℂ} {t : ℝ} (ht : t ∈ T)
    (h₁ : T.DeltaDifferentiableAt y₁ t) (h₂ : T.DeltaDifferentiableAt y₂ t) (hμ : T.μ t ≠ 0) :
    wronskian T y₁ y₂ t = (y₁ t * y₂ (T.σ t) - y₁ (T.σ t) * y₂ t) / (T.μ t : ℂ) := by
  have e1 := h₁.hasDeltaDerivAt.apply_sigma ht
  have e2 := h₂.hasDeltaDerivAt.apply_sigma ht
  have hμ' : (T.μ t : ℂ) ≠ 0 := by exact_mod_cast hμ
  rw [e1, e2, wronskian]
  simp only [Complex.real_smul]
  field_simp
  ring

/-- **Theorem 3.7.** If `y₁, y₂` form a fundamental system, every solution of `L₂ y = 0` is a
linear combination of them on `T^κ`. -/
theorem IsFundamentalSystem.general_solution {p q y₁ y₂ y : ℝ → ℂ}
    (hreg : IsRegressiveEq T p q 0) (hfs : IsFundamentalSystem T p q y₁ y₂)
    (hy : IsSolution T p q 0 y) : ∃ α β : ℂ, ∀ t ∈ T.kappa, y t = α * y₁ t + β * y₂ t := by
  sorry

/-- **Theorem 3.7** (last statement, Exercise 3.8): the solution of the IVP (3.3)
`L₂ y = 0`, `y(t₀) = y₀`, `y^Δ(t₀) = y₀'` in terms of a fundamental system. -/
theorem IsFundamentalSystem.ivp_solution {p q y₁ y₂ : ℝ → ℂ}
    (hfs : IsFundamentalSystem T p q y₁ y₂) {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (y₀ y₀' : ℂ) :
    let y : ℝ → ℂ := fun t ↦
      (T.deltaDeriv y₂ t₀ * y₀ - y₂ t₀ * y₀') / wronskian T y₁ y₂ t₀ * y₁ t +
        (y₁ t₀ * y₀' - T.deltaDeriv y₁ t₀ * y₀) / wronskian T y₁ y₂ t₀ * y₂ t
    IsSolution T p q 0 y ∧ y t₀ = y₀ ∧ T.deltaDeriv y t₀ = y₀' := by
  sorry

/-- **Lemma 3.9 (i).** `W(y₁, y₂) = y₁^σ y₂^Δ - y₁^Δ y₂^σ`. -/
theorem wronskian_eq_sigma {y₁ y₂ : ℝ → ℂ} {t : ℝ} (ht : t ∈ T)
    (h₁ : T.DeltaDifferentiableAt y₁ t) (h₂ : T.DeltaDifferentiableAt y₂ t) :
    wronskian T y₁ y₂ t =
      y₁ (T.σ t) * T.deltaDeriv y₂ t - T.deltaDeriv y₁ t * y₂ (T.σ t) := by
  rw [h₁.hasDeltaDerivAt.apply_sigma ht, h₂.hasDeltaDerivAt.apply_sigma ht, wronskian]
  simp only [Complex.real_smul]
  ring

/-- **Lemma 3.9 (ii).** `W^Δ = y₁^σ y₂^ΔΔ - y₁^ΔΔ y₂^σ` on `T^{κ²}`. -/
theorem hasDeltaDerivAt_wronskian {y₁ y₂ : ℝ → ℂ} (h₁ : IsTwiceDeltaDiff T y₁)
    (h₂ : IsTwiceDeltaDiff T y₂) {t : ℝ} (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt (wronskian T y₁ y₂)
      (y₁ (T.σ t) * T.deltaDeriv (T.deltaDeriv y₂) t -
        T.deltaDeriv (T.deltaDeriv y₁) t * y₂ (T.σ t)) t := by
  have htT : t ∈ T := ht.1.1
  have d1 := (h₁.1 t ht.1).hasDeltaDerivAt
  have d2 := (h₂.1 t ht.1).hasDeltaDerivAt
  have dd1 := (h₁.2 t ht).hasDeltaDerivAt
  have dd2 := (h₂.2 t ht).hasDeltaDerivAt
  have hW := (d1.mul dd2 htT).sub (dd1.mul d2 htT)
  have hdef : wronskian T y₁ y₂ =
      fun s ↦ y₁ s * T.deltaDeriv y₂ s - T.deltaDeriv y₁ s * y₂ s := rfl
  rw [hdef]
  convert hW using 1
  rw [dd1.apply_sigma htT, d2.apply_sigma htT]
  simp only [Complex.real_smul]
  ring

/-- **Lemma 3.9 (iii).** If `y₁, y₂` solve `L₂ y = 0`, then `W^Δ = (-p + μ q) W` on `T^{κ²}`. -/
theorem hasDeltaDerivAt_wronskian_of_isSolution {p q y₁ y₂ : ℝ → ℂ}
    (h₁ : IsSolution T p q 0 y₁) (h₂ : IsSolution T p q 0 y₂) {t : ℝ} (ht : t ∈ kappa2 T) :
    T.HasDeltaDerivAt (wronskian T y₁ y₂)
      ((-p t + (T.μ t : ℂ) * q t) * wronskian T y₁ y₂ t) t := by
  have htT : t ∈ T := ht.1.1
  have hL1 := h₁.2 t ht
  have hL2 := h₂.2 t ht
  simp only [L2, Pi.zero_apply] at hL1 hL2
  convert hasDeltaDerivAt_wronskian h₁.1 h₂.1 ht using 1
  rw [(h₁.1.1 t ht.1).hasDeltaDerivAt.apply_sigma htT,
    (h₂.1.1 t ht.1).hasDeltaDerivAt.apply_sigma htT, wronskian]
  simp only [Complex.real_smul]
  linear_combination (y₂ t + (T.μ t : ℂ) * T.deltaDeriv y₂ t) * hL1 -
    (y₁ t + (T.μ t : ℂ) * T.deltaDeriv y₁ t) * hL2

/-- **Theorem 3.10 (Abel's Theorem).** For two solutions of a regressive equation
`L₂ y = 0`, `W(t) = e_{-p+μq}(t, t₀) W(t₀)` (for `t, t₀ ∈ T^{κ²}`). -/
theorem abel {p q y₁ y₂ : ℝ → ℂ} (hreg : IsRegressiveEq T p q 0)
    (h₁ : IsSolution T p q 0 y₁) (h₂ : IsSolution T p q 0 y₂) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ kappa2 T) (ht : t ∈ kappa2 T) :
    wronskian T y₁ y₂ t =
      T.deltaExp (fun s ↦ -p s + (T.μ s : ℂ) * q s) t t₀ * wronskian T y₁ y₂ t₀ := by
  sorry

/-- **Theorem 3.12** (first half). If (3.6) is regressive, it is equivalent to the regressive
equation `L₂ y = 0` with `p₁ = (p + μ q)/(1 + μ p)` and `q₁ = q/(1 + μ p)`. -/
theorem isSolutionSigma_iff {p q x : ℝ → ℂ} (hreg : IsRegressiveSigmaEq T p q) :
    let p₁ : ℝ → ℂ := fun t ↦ (p t + (T.μ t : ℂ) * q t) / (1 + (T.μ t : ℂ) * p t)
    let q₁ : ℝ → ℂ := fun t ↦ q t / (1 + (T.μ t : ℂ) * p t)
    IsRegressiveEq T p₁ q₁ 0 ∧ (IsSolutionSigma T p q x ↔ IsSolution T p₁ q₁ 0 x) := by
  sorry

/-- **Theorem 3.12** (second half). If `L₂ y = 0` is regressive, it is equivalent to the
regressive equation (3.7) of the form (3.6) with `p₂ = (p - μ q)/(1 - μ p + μ² q)` and
`q₂ = q/(1 - μ p + μ² q)`. -/
theorem isSolution_iff_isSolutionSigma {p q x : ℝ → ℂ} (hreg : IsRegressiveEq T p q 0) :
    let d : ℝ → ℂ := fun t ↦ 1 - (T.μ t : ℂ) * p t + (T.μ t : ℂ) ^ 2 * q t
    let p₂ : ℝ → ℂ := fun t ↦ (p t - (T.μ t : ℂ) * q t) / d t
    let q₂ : ℝ → ℂ := fun t ↦ q t / d t
    IsRegressiveSigmaEq T p₂ q₂ ∧ (IsSolution T p q 0 x ↔ IsSolutionSigma T p₂ q₂ x) := by
  sorry

/-- **Theorem 3.13 (Abel's Theorem for (3.6)).** `W(t) = W(t₀) e_{⊖p}(t, t₀)` on `T^{κ²}`. -/
theorem abel_sigma {p q x₁ x₂ : ℝ → ℂ} (hreg : IsRegressiveSigmaEq T p q)
    (h₁ : IsSolutionSigma T p q x₁) (h₂ : IsSolutionSigma T p q x₂) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ kappa2 T) (ht : t ∈ kappa2 T) :
    wronskian T x₁ x₂ t = wronskian T x₁ x₂ t₀ * T.deltaExp (T.circleMinus p) t t₀ := by
  sorry

/-- **Corollary 3.14.** If `q ∈ C_rd`, the Wronskian of two solutions of
`x^ΔΔ + q(t) x^σ = 0` is constant on `T^{κ²}`. -/
theorem wronskian_const {q x₁ x₂ : ℝ → ℂ} (hq : T.IsRdContinuous q)
    (h₁ : IsSolutionSigma T 0 q x₁) (h₂ : IsSolutionSigma T 0 q x₂) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ kappa2 T) (ht : t ∈ kappa2 T) :
    wronskian T x₁ x₂ t = wronskian T x₁ x₂ t₀ := by
  sorry

end BPCh3
