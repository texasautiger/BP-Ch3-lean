/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh3.Annihilator

/-!
# Taylor monomials `h_k(t, s)` (Bohner & Peterson, §1.6, used in §3.10)

TimeScales covers Chapter 1 only through §1.4, so we define the monomials of §1.6 here:
`h₀(t, s) = 1` and `h_{k+1}(t, s) = ∫_s^t h_k(τ, s) Δτ` (equation (1.9)).

## Main statements

* `BPCh3.hasDeltaDerivAt_taylorMono`: `h_{k+1}^Δ(t, s) = h_k(t, s)`.
-/

open Set Filter Topology

namespace BPCh3

open TimeScale

variable (T : TimeScale)

/-- The time scale Taylor monomials `h_k(t, s)` (Bohner & Peterson, (1.9)). -/
noncomputable def taylorMono : ℕ → ℝ → ℝ → ℂ
  | 0, _, _ => 1
  | k + 1, t, s => T.deltaIntegral (fun τ ↦ taylorMono k τ s) s t

variable {T}

/-- `h_k(·, s)` is rd-continuous (indeed continuous on `T`). -/
theorem isRdContinuous_taylorMono (k : ℕ) {s : ℝ} (hs : s ∈ T) :
    T.IsRdContinuous (fun τ ↦ taylorMono T k τ s) := by
  induction k with
  | zero => exact isRdContinuous_const T 1
  | succ k ih =>
    exact IsRdContinuous.of_continuousOn fun t ht ↦
      (T.hasDeltaDerivAt_deltaIntegral ih hs ht).continuousWithinAt ht

/-- `h_{k+1}^Δ(t, s) = h_k(t, s)` on `T^κ` (Bohner & Peterson, (1.9) and Theorem 1.74). -/
theorem hasDeltaDerivAt_taylorMono (k : ℕ) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun u ↦ taylorMono T (k + 1) u s) (taylorMono T k t s) t :=
  T.hasDeltaDerivAt_deltaIntegral (isRdContinuous_taylorMono k hs) hs ht.1

end BPCh3
