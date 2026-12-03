/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh3.Laplace.Basic

/-!
# Convolution (Bohner & Peterson, §3.10, second part)

## Main definitions

* `BPCh3.Kernel`: the functions `e_α, cosh_α, sinh_α, cos_α, sin_α, h_k` of Definition 3.104.
* `BPCh3.conv T f g`: `(f * g)(t) = ∫₀^t f(t, σ(s)) g(s) Δs` (Definition 3.104).

## Main statements

* `BPCh3.hasLaplace_conv` (Theorem 3.106, Exercise 3.107).
* `BPCh3.conv_comm` (Corollary 3.110).
* `BPCh3.conv_deltaExp_deltaExp`, …, `BPCh3.conv_cosΔ_self` (Theorem 3.112 (i)–(x),
  Exercise 3.113).

## Implementation notes

Parts (xi) and (xii) of Theorem 3.112 (convolutions of `sin_α`, `cos_α` with `h_k`) are not
yet stated: their printed formulas did not survive in the text extract of the book and must be
transcribed from the printed page.
-/

open Set Filter Topology

namespace BPCh3

open TimeScale

/-- The kernels allowed in Definition 3.104. -/
inductive Kernel
  | exp (α : ℂ)
  | cosh (α : ℂ)
  | sinh (α : ℂ)
  | cos (α : ℂ)
  | sin (α : ℂ)
  | taylor (k : ℕ)

namespace Kernel

variable (T : TimeScale)

/-- The two-variable function `f(t, s)` named by a kernel. -/
noncomputable def eval : Kernel → ℝ → ℝ → ℂ
  | exp α, t, s => T.deltaExp (fun _ ↦ α) t s
  | cosh α, t, s => coshΔ T (fun _ ↦ α) t s
  | sinh α, t, s => sinhΔ T (fun _ ↦ α) t s
  | cos α, t, s => cosΔ T (fun _ ↦ α) t s
  | sin α, t, s => sinΔ T (fun _ ↦ α) t s
  | taylor k, t, s => taylorMono T k t s

/-- The regressivity needed for a kernel to be defined (as in §3.2). -/
def Admissible : Kernel → Prop
  | exp α => T.IsRegressive (fun _ ↦ α)
  | cosh α => T.IsRegressive (fun t ↦ -(T.μ t : ℂ) * α ^ 2)
  | sinh α => T.IsRegressive (fun t ↦ -(T.μ t : ℂ) * α ^ 2)
  | cos α => T.IsRegressive (fun t ↦ (T.μ t : ℂ) * α ^ 2)
  | sin α => T.IsRegressive (fun t ↦ (T.μ t : ℂ) * α ^ 2)
  | taylor _ => True

end Kernel

variable (T : TimeScale)

/-- **Definition 3.104.** `(f * g)(t) = ∫₀^t f(t, σ(s)) g(s) Δs`. -/
noncomputable def conv (f : ℝ → ℝ → ℂ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  T.deltaIntegral (fun s ↦ f t (T.σ s) * g s) 0 t

variable {T}

/-- **Theorem 3.106 (Convolution Theorem)** (Exercise 3.107). For a kernel `f` and an
rd-continuous `g`, `ℒ{f * g}(z) = ℒ{f}(z) ℒ{g}(z)`, under the boundary hypotheses `ShiftHyp`
for `f * g`. -/
theorem hasLaplace_conv (hT : IsT0 T) (K : Kernel) (hK : K.Admissible T) {g : ℝ → ℂ}
    (hg : T.IsRdContinuous g) {z F G : ℂ}
    (hF : HasLaplace T (fun t ↦ K.eval T t 0) z F) (hG : HasLaplace T g z G)
    (hfg : ShiftHyp T (conv T (K.eval T) g) z) :
    HasLaplace T (conv T (K.eval T) g) z (F * G) := by
  sorry

/-- **Corollary 3.110.** For kernels `f, g`, `f * g = g * f` on `T₀`. -/
theorem conv_comm (hT : IsT0 T) (K L : Kernel) (hK : K.Admissible T) (hL : L.Admissible T)
    {t : ℝ} (ht : t ∈ T) :
    conv T (K.eval T) (fun s ↦ L.eval T s 0) t = conv T (L.eval T) (fun s ↦ K.eval T s 0) t := by
  sorry

/-- **Theorem 3.112 (i).** For `α ≠ β`, `(e_α * e_β)(t) = (e_β(t, 0) - e_α(t, 0)) / (β - α)`. -/
theorem conv_deltaExp_deltaExp (hT : IsT0 T) {α β : ℂ} (hα : T.IsRegressive (fun _ ↦ α))
    (hβ : T.IsRegressive (fun _ ↦ β)) (hne : α ≠ β) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.exp α)) (fun s ↦ T.deltaExp (fun _ ↦ β) s 0) t =
      (T.deltaExp (fun _ ↦ β) t 0 - T.deltaExp (fun _ ↦ α) t 0) / (β - α) := by
  sorry

/-- **Theorem 3.112 (ii)** (Exercise 3.113).
`(e_α * e_α)(t) = e_α(t, 0) ∫₀^t 1/(1 + αμ(s)) Δs`. -/
theorem conv_deltaExp_self (hT : IsT0 T) {α : ℂ} (hα : T.IsRegressive (fun _ ↦ α)) {t : ℝ}
    (ht : t ∈ T) :
    conv T (Kernel.eval T (.exp α)) (fun s ↦ T.deltaExp (fun _ ↦ α) s 0) t =
      T.deltaExp (fun _ ↦ α) t 0 * T.deltaIntegral (fun s ↦ 1 / (1 + α * (T.μ s : ℂ))) 0 t := by
  sorry

/-- **Theorem 3.112 (iii).** For `α ≠ 0`,
`(e_α * h_k)(t) = e_α(t, 0)/α^{k+1} - ∑_{j=0}^k h_j(t, 0)/α^{k+1-j}`. -/
theorem conv_deltaExp_taylorMono (hT : IsT0 T) {α : ℂ} (hα : T.IsRegressive (fun _ ↦ α))
    (h0 : α ≠ 0) (k : ℕ) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.exp α)) (fun s ↦ taylorMono T k s 0) t =
      T.deltaExp (fun _ ↦ α) t 0 / α ^ (k + 1) -
        ∑ j ∈ Finset.range (k + 1), taylorMono T j t 0 / α ^ (k + 1 - j) := by
  sorry

/-- **Theorem 3.112 (iv)** (Exercise 3.113). For real `α, β` with `α² + β² > 0`,
`(e_α * sin_β)(t) = (β e_α(t, 0) - α sin_β(t, 0) - β cos_β(t, 0)) / (α² + β²)`. -/
theorem conv_deltaExp_sinΔ (hT : IsT0 T) {α β : ℝ} (hα : T.IsRegressive (fun _ ↦ (α : ℂ)))
    (hpos : 0 < α ^ 2 + β ^ 2) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.exp α)) (fun s ↦ sinΔ T (fun _ ↦ (β : ℂ)) s 0) t =
      (β * T.deltaExp (fun _ ↦ (α : ℂ)) t 0 - α * sinΔ T (fun _ ↦ (β : ℂ)) t 0 -
        β * cosΔ T (fun _ ↦ (β : ℂ)) t 0) / (α ^ 2 + β ^ 2) := by
  sorry

/-- **Theorem 3.112 (v).** For real `α, β` with `α² + β² > 0`,
`(e_α * cos_β)(t) = (α e_α(t, 0) + β sin_β(t, 0) - α cos_β(t, 0)) / (α² + β²)`. -/
theorem conv_deltaExp_cosΔ (hT : IsT0 T) {α β : ℝ} (hα : T.IsRegressive (fun _ ↦ (α : ℂ)))
    (hpos : 0 < α ^ 2 + β ^ 2) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.exp α)) (fun s ↦ cosΔ T (fun _ ↦ (β : ℂ)) s 0) t =
      (α * T.deltaExp (fun _ ↦ (α : ℂ)) t 0 + β * sinΔ T (fun _ ↦ (β : ℂ)) t 0 -
        α * cosΔ T (fun _ ↦ (β : ℂ)) t 0) / (α ^ 2 + β ^ 2) := by
  sorry

/-- **Theorem 3.112 (vi).** For real `α ≠ 0` with `α² ≠ β²`,
`(sin_α * sin_β)(t) = (α sin_β(t, 0) - β sin_α(t, 0)) / (α² - β²)`.
(The book's hypothesis `α ≠ β` must be read as `α² ≠ β²`.) -/
theorem conv_sinΔ_sinΔ (hT : IsT0 T) {α β : ℝ} (h0 : α ≠ 0) (hne : α ^ 2 ≠ β ^ 2) {t : ℝ}
    (ht : t ∈ T) :
    conv T (Kernel.eval T (.sin α)) (fun s ↦ sinΔ T (fun _ ↦ (β : ℂ)) s 0) t =
      (α * sinΔ T (fun _ ↦ (β : ℂ)) t 0 - β * sinΔ T (fun _ ↦ (α : ℂ)) t 0) / (α ^ 2 - β ^ 2) := by
  sorry

/-- **Theorem 3.112 (vii).** For real `α ≠ 0` with `α² ≠ β²`,
`(cos_α * cos_β)(t) = (α sin_α(t, 0) - β sin_β(t, 0)) / (α² - β²)`. -/
theorem conv_cosΔ_cosΔ (hT : IsT0 T) {α β : ℝ} (h0 : α ≠ 0) (hne : α ^ 2 ≠ β ^ 2) {t : ℝ}
    (ht : t ∈ T) :
    conv T (Kernel.eval T (.cos α)) (fun s ↦ cosΔ T (fun _ ↦ (β : ℂ)) s 0) t =
      (α * sinΔ T (fun _ ↦ (α : ℂ)) t 0 - β * sinΔ T (fun _ ↦ (β : ℂ)) t 0) / (α ^ 2 - β ^ 2) := by
  sorry

/-- **Theorem 3.112 (viii).** For real `α ≠ 0` with `α² ≠ β²`,
`(sin_α * cos_β)(t) = α (cos_β(t, 0) - cos_α(t, 0)) / (α² - β²)`. -/
theorem conv_sinΔ_cosΔ (hT : IsT0 T) {α β : ℝ} (h0 : α ≠ 0) (hne : α ^ 2 ≠ β ^ 2) {t : ℝ}
    (ht : t ∈ T) :
    conv T (Kernel.eval T (.sin α)) (fun s ↦ cosΔ T (fun _ ↦ (β : ℂ)) s 0) t =
      α * (cosΔ T (fun _ ↦ (β : ℂ)) t 0 - cosΔ T (fun _ ↦ (α : ℂ)) t 0) / (α ^ 2 - β ^ 2) := by
  sorry

/-- **Theorem 3.112 (ix).** For real `α ≠ 0`,
`(sin_α * sin_α)(t) = sin_α(t, 0)/(2α) - (t/2) cos_α(t, 0)`. -/
theorem conv_sinΔ_self (hT : IsT0 T) {α : ℝ} (h0 : α ≠ 0) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.sin α)) (fun s ↦ sinΔ T (fun _ ↦ (α : ℂ)) s 0) t =
      sinΔ T (fun _ ↦ (α : ℂ)) t 0 / (2 * α) - t / 2 * cosΔ T (fun _ ↦ (α : ℂ)) t 0 := by
  sorry

/-- **Theorem 3.112 (x).** For real `α ≠ 0`,
`(cos_α * cos_α)(t) = sin_α(t, 0)/(2α) + (t/2) cos_α(t, 0)`. -/
theorem conv_cosΔ_self (hT : IsT0 T) {α : ℝ} (h0 : α ≠ 0) {t : ℝ} (ht : t ∈ T) :
    conv T (Kernel.eval T (.cos α)) (fun s ↦ cosΔ T (fun _ ↦ (α : ℂ)) s 0) t =
      sinΔ T (fun _ ↦ (α : ℂ)) t 0 / (2 * α) + t / 2 * cosΔ T (fun _ ↦ (α : ℂ)) t 0 := by
  sorry

end BPCh3
