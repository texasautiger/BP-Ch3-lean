/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import TimeScales

/-!
# Second order linear dynamic equations (Bohner & Peterson, §3.1, first part)

We consider the second order linear dynamic equation (3.1)
`y^ΔΔ + p(t) y^Δ + q(t) y = f(t)` on a time scale `T`, with complex-valued coefficients.

## Main definitions

* `BPCh3.kappa2 T`: the set `T^{κ²}` on which `y^ΔΔ` is evaluated.
* `BPCh3.IsTwiceDeltaDiff T y`: `y^Δ` exists on `T^κ` and `(y^Δ)^Δ` exists on `T^{κ²}`.
* `BPCh3.L2 T p q y t`: the operator `L₂ y = y^ΔΔ + p y^Δ + q y`.
* `BPCh3.IsSolution T p q f y`: `y` solves `L₂ y = f` on `T`.
* `BPCh3.IsRegressiveEq T p q f`: the regressivity condition (3.2), Definition 3.3.

## Main statements

* `BPCh3.L2_linear_comb` / `BPCh3.IsSolution.linear_comb` (Theorem 3.1).
* `BPCh3.IsSolution.eq_of_initial` (Theorem 3.4, uniqueness).

## Implementation notes

`T^{κ²}` is taken to be `{t ∈ T^κ | σ(t) ∈ T^κ}`: the points where `y^ΔΔ(t)` only involves
values of `y^Δ` on `T^κ`. For time scales that are unbounded above, `T^{κ²} = T^κ = T`.
At a point of `T^κ ∖ T^{κ²}` (e.g. `t = 1` in `[0, 1] ∪ {2}`) the equation says nothing about
`y^Δ`, so initial conditions there do not determine the solution; Theorem 3.4 and Abel's
theorem are therefore stated for `t₀ ∈ T^{κ²}`.
The book derives Theorem 3.4 from Corollary 5.90 (Chapter 5); here only the uniqueness part
is proved, which is all that Chapter 3 uses.
-/

open Set Filter Topology

namespace BPCh3

open TimeScale

variable (T : TimeScale)

/-- The set `T^{κ²}`: points of `T^κ` whose forward jump also lies in `T^κ`. -/
def kappa2 : Set ℝ := {t ∈ T.kappa | T.σ t ∈ T.kappa}

/-- `y` is twice `Δ`-differentiable: `y^Δ` exists on `T^κ` and `(y^Δ)^Δ` exists on `T^{κ²}`. -/
def IsTwiceDeltaDiff (y : ℝ → ℂ) : Prop :=
  (∀ t ∈ T.kappa, T.DeltaDifferentiableAt y t) ∧
    ∀ t ∈ kappa2 T, T.DeltaDifferentiableAt (T.deltaDeriv y) t

/-- The second order linear operator `L₂ y = y^ΔΔ + p y^Δ + q y` (§3.1). -/
noncomputable def L2 (p q y : ℝ → ℂ) (t : ℝ) : ℂ :=
  T.deltaDeriv (T.deltaDeriv y) t + p t * T.deltaDeriv y t + q t * y t

/-- `y` is a solution of `L₂ y = f` on `T` (§3.1). -/
def IsSolution (p q f y : ℝ → ℂ) : Prop :=
  IsTwiceDeltaDiff T y ∧ ∀ t ∈ kappa2 T, L2 T p q y t = f t

/-- **Definition 3.3.** The equation `L₂ y = f` is *regressive* if `p, q, f ∈ C_rd` and
`1 - μ(t) p(t) + μ²(t) q(t) ≠ 0` on `T^κ` (condition (3.2)). -/
structure IsRegressiveEq (p q f : ℝ → ℂ) : Prop where
  rdContinuous_p : T.IsRdContinuous p
  rdContinuous_q : T.IsRdContinuous q
  rdContinuous_f : T.IsRdContinuous f
  regressive : ∀ t ∈ T.kappa, 1 - (T.μ t : ℂ) * p t + (T.μ t : ℂ) ^ 2 * q t ≠ 0

variable {T}

/-- **Theorem 3.1** (linearity of `L₂`). -/
theorem L2_linear_comb {p q y₁ y₂ : ℝ → ℂ} (hy₁ : IsTwiceDeltaDiff T y₁)
    (hy₂ : IsTwiceDeltaDiff T y₂) (a b : ℂ) {t : ℝ} (ht : t ∈ kappa2 T) :
    L2 T p q (fun s ↦ a * y₁ s + b * y₂ s) t = a * L2 T p q y₁ t + b * L2 T p q y₂ t := by
  sorry

/-- **Theorem 3.1** (superposition): linear combinations of solutions of `L₂ y = 0` are
solutions. -/
theorem IsSolution.linear_comb {p q y₁ y₂ : ℝ → ℂ} (hy₁ : IsSolution T p q 0 y₁)
    (hy₂ : IsSolution T p q 0 y₂) (a b : ℂ) :
    IsSolution T p q 0 (fun s ↦ a * y₁ s + b * y₂ s) := by
  sorry

/-- **Exercise 3.2**: a solution of `L₂ y = 0` plus a solution of `L₂ y = f` solves
`L₂ y = f`. -/
theorem IsSolution.add_homogeneous {p q f u v : ℝ → ℂ} (hu : IsSolution T p q 0 u)
    (hv : IsSolution T p q f v) : IsSolution T p q f (fun s ↦ u s + v s) := by
  sorry

/-- **Theorem 3.4** (uniqueness part). Two solutions of a regressive equation `L₂ y = f` with
the same initial data at `t₀ ∈ T^{κ²}` agree on `T^κ`. (The book takes `t₀ ∈ T^κ`; see the
module docstring for why `t₀ ∈ T^{κ²}` is needed with this definition of `T^{κ²}`.) -/
theorem IsSolution.eq_of_initial {p q f y z : ℝ → ℂ} (hreg : IsRegressiveEq T p q f)
    (hy : IsSolution T p q f y) (hz : IsSolution T p q f z) {t₀ : ℝ} (ht₀ : t₀ ∈ kappa2 T)
    (h₀ : y t₀ = z t₀) (h₁ : T.deltaDeriv y t₀ = T.deltaDeriv z t₀) :
    ∀ t ∈ T.kappa, y t = z t := by
  sorry

end BPCh3
