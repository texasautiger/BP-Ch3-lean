/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
import BPCh3.NonconstantCoeff

/-!
# Hyperbolic and trigonometric functions II (Bohner & Peterson, §3.6)

Following Pospíšil, we consider (3.30) `x^ΔΔ = (p^Δ - p² + q²) x^σ` under condition (3.31)
`2p + μ(p² - q²) = 0`, and (3.33) `x^ΔΔ = (p^Δ - p² - q²) x^σ` under (3.34)
`2p + μ(p² + q²) = 0`.

## Main definitions

* `BPCh3.chΔ T p q`, `BPCh3.shΔ T p q` (Definition 3.54).
* `BPCh3.cΔ T p q`, `BPCh3.sΔ T p q` (Definition 3.60).

## Main statements

* `BPCh3.pospisil_lemma` (Lemma 3.52), `BPCh3.pospisil_solutions` (Theorem 3.53),
  `BPCh3.hasDeltaDerivAt_chΔ`, `BPCh3.chΔ_sq_sub_shΔ_sq` (Lemma 3.55),
  `BPCh3.pospisil_ivp` (Theorem 3.56), `BPCh3.fundamental_deltaExp_circleMinus`
  (Theorem 3.58), `BPCh3.hasDeltaDerivAt_cΔ`, `BPCh3.cΔ_sq_add_sΔ_sq` (Lemma 3.61).
-/

open Set Filter Topology

namespace BPCh3

open TimeScale

variable (T : TimeScale)

/-- Condition (3.31): `2p + μ(p² - q²) = 0` on `T`. -/
def Cond331 (p q : ℝ → ℂ) : Prop :=
  ∀ t ∈ T, 2 * p t + (T.μ t : ℂ) * (p t ^ 2 - q t ^ 2) = 0

/-- Condition (3.34): `2p + μ(p² + q²) = 0` on `T`. -/
def Cond334 (p q : ℝ → ℂ) : Prop :=
  ∀ t ∈ T, 2 * p t + (T.μ t : ℂ) * (p t ^ 2 + q t ^ 2) = 0

/-- **Definition 3.54.** `ch_pq = (e_{p+q} + e_{p-q}) / 2`. -/
noncomputable def chΔ (p q : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp (p + q) t s + T.deltaExp (p - q) t s) / 2

/-- **Definition 3.54.** `sh_pq = (e_{p+q} - e_{p-q}) / 2`. -/
noncomputable def shΔ (p q : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp (p + q) t s - T.deltaExp (p - q) t s) / 2

/-- **Definition 3.60.** `c_pq = (e_{p+iq} + e_{p-iq}) / 2`. -/
noncomputable def cΔ (p q : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp (fun u ↦ p u + Complex.I * q u) t s +
    T.deltaExp (fun u ↦ p u - Complex.I * q u) t s) / 2

/-- **Definition 3.60.** `s_pq = (e_{p+iq} - e_{p-iq}) / (2i)`. -/
noncomputable def sΔ (p q : ℝ → ℂ) (t s : ℝ) : ℂ :=
  (T.deltaExp (fun u ↦ p u + Complex.I * q u) t s -
    T.deltaExp (fun u ↦ p u - Complex.I * q u) t s) / (2 * Complex.I)

variable {T}

/-- **Lemma 3.52.** Under (3.31): (i) `[1 + μ(p + q)][1 + μ(p - q)] = 1`;
(ii) `p + q`, `p - q` are regressive (given rd-continuity); (iii) `(p - q)^⟨2⟩ = (p + q)^⟨2⟩ =
q² - p²`; (iv) `(p - q) ⊕ (p + q) = 0`; (v) `⊖(p - q) = p + q`. -/
theorem pospisil_lemma {p q : ℝ → ℂ} (hc : Cond331 T p q) (hp : T.IsRdContinuous p)
    (hq : T.IsRdContinuous q) :
    (∀ t ∈ T, (1 + (T.μ t : ℂ) * (p t + q t)) * (1 + (T.μ t : ℂ) * (p t - q t)) = 1) ∧
      T.IsRegressive (p + q) ∧ T.IsRegressive (p - q) ∧
      (∀ t ∈ T, angleSq T (p - q) t = q t ^ 2 - p t ^ 2 ∧
        angleSq T (p + q) t = q t ^ 2 - p t ^ 2) ∧
      (∀ t ∈ T, T.circlePlus (p - q) (p + q) t = 0) ∧
      (∀ t ∈ T, T.circleMinus (p - q) t = (p + q) t) := by
  sorry

/-- **Theorem 3.53.** If `p` is differentiable, `q` is constant and (3.31) holds, then
`e_{p-q}(·, t₀)` and `e_{p+q}(·, t₀)` solve (3.30), and their Wronskian is `2q`. -/
theorem pospisil_solutions {p p' : ℝ → ℂ} {q : ℂ} (hp : T.IsRdContinuous p)
    (hp' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt p (p' t) t) (hc : Cond331 T p (fun _ ↦ q))
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsSolutionSigma T 0 (fun t ↦ -(p' t - p t ^ 2 + q ^ 2))
        (fun t ↦ T.deltaExp (fun u ↦ p u - q) t t₀) ∧
      IsSolutionSigma T 0 (fun t ↦ -(p' t - p t ^ 2 + q ^ 2))
        (fun t ↦ T.deltaExp (fun u ↦ p u + q) t t₀) ∧
      ∀ t ∈ T.kappa, wronskian T (fun t ↦ T.deltaExp (fun u ↦ p u - q) t t₀)
        (fun t ↦ T.deltaExp (fun u ↦ p u + q) t t₀) t = 2 * q := by
  sorry

/-- **Lemma 3.55.** Under (3.31), `ch_pq^Δ = p ch_pq + q sh_pq` and
`sh_pq^Δ = q ch_pq + p sh_pq`. -/
theorem hasDeltaDerivAt_chΔ {p q : ℝ → ℂ} (hc : Cond331 T p q) (hp : T.IsRdContinuous p)
    (hq : T.IsRdContinuous q) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun u ↦ chΔ T p q u s) (p t * chΔ T p q t s + q t * shΔ T p q t s) t ∧
      T.HasDeltaDerivAt (fun u ↦ shΔ T p q u s)
        (q t * chΔ T p q t s + p t * shΔ T p q t s) t := by
  sorry

/-- **Lemma 3.55.** Under (3.31), `ch_pq² - sh_pq² = 1`. -/
theorem chΔ_sq_sub_shΔ_sq {p q : ℝ → ℂ} (hc : Cond331 T p q) (hp : T.IsRdContinuous p)
    (hq : T.IsRdContinuous q) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    chΔ T p q t s ^ 2 - shΔ T p q t s ^ 2 = 1 := by
  sorry

/-- **Theorem 3.56.** If `p` is differentiable, `q ≠ 0` is constant and (3.31) holds, the
solution of `x^ΔΔ = (p^Δ - p² + q²) x^σ`, `x(t₀) = x₀`, `x^Δ(t₀) = x₀'` is
`x(t) = x₀ ch_pq(t, t₀) + (x₀' - p(t₀) x₀)/q sh_pq(t, t₀)`. -/
theorem pospisil_ivp {p p' : ℝ → ℂ} {q : ℂ} (hq0 : q ≠ 0) (hp : T.IsRdContinuous p)
    (hp' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt p (p' t) t) (hc : Cond331 T p (fun _ ↦ q))
    {t₀ : ℝ} (ht₀ : t₀ ∈ T.kappa) (x₀ x₀' : ℂ) :
    let x : ℝ → ℂ := fun t ↦
      x₀ * chΔ T p (fun _ ↦ q) t t₀ + (x₀' - p t₀ * x₀) / q * shΔ T p (fun _ ↦ q) t t₀
    IsSolutionSigma T 0 (fun t ↦ -(p' t - p t ^ 2 + q ^ 2)) x ∧ x t₀ = x₀ ∧
      T.deltaDeriv x t₀ = x₀' := by
  sorry

/-- **Theorem 3.58.** Let `a ∈ ℛ` be such that `a` and `⊖a` are different and differentiable
with the same derivative `a'`. Then `e_a(·, t₀)`, `e_{⊖a}(·, t₀)` solve (3.32)
`x^ΔΔ = (a^Δ + a^⟨2⟩) x^σ`, and with `ch_a = (e_a + e_{⊖a})/2`, `sh_a = (e_a - e_{⊖a})/2`
the IVP with `x(t₀) = x₀`, `x^Δ(t₀) = x₀'` is solved by
`x₀ ch_a(t, t₀) + (2x₀' - x₀[a + ⊖a](t₀)) / (a - ⊖a)(t₀) sh_a(t, t₀)`. -/
theorem fundamental_deltaExp_circleMinus {a a' : ℝ → ℂ} (ha : T.IsRegressive a)
    (hne : ∀ t ∈ T, a t ≠ T.circleMinus a t)
    (ha' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt a (a' t) t)
    (hma' : ∀ t ∈ T.kappa, T.HasDeltaDerivAt (T.circleMinus a) (a' t) t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T.kappa) (x₀ x₀' : ℂ) :
    let Q : ℝ → ℂ := fun t ↦ -(a' t + angleSq T a t)
    let ch : ℝ → ℂ := fun t ↦ (T.deltaExp a t t₀ + T.deltaExp (T.circleMinus a) t t₀) / 2
    let sh : ℝ → ℂ := fun t ↦ (T.deltaExp a t t₀ - T.deltaExp (T.circleMinus a) t t₀) / 2
    let x : ℝ → ℂ := fun t ↦ x₀ * ch t +
      (2 * x₀' - x₀ * (a t₀ + T.circleMinus a t₀)) / (a t₀ - T.circleMinus a t₀) * sh t
    IsSolutionSigma T 0 Q (fun t ↦ T.deltaExp a t t₀) ∧
      IsSolutionSigma T 0 Q (fun t ↦ T.deltaExp (T.circleMinus a) t t₀) ∧
      IsSolutionSigma T 0 Q x ∧ x t₀ = x₀ ∧ T.deltaDeriv x t₀ = x₀' := by
  sorry

/-- **Lemma 3.61.** Under (3.34), `c_pq^Δ = p c_pq - q s_pq` and `s_pq^Δ = q c_pq + p s_pq`. -/
theorem hasDeltaDerivAt_cΔ {p q : ℝ → ℂ} (hc : Cond334 T p q) (hp : T.IsRdContinuous p)
    (hq : T.IsRdContinuous q) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun u ↦ cΔ T p q u s) (p t * cΔ T p q t s - q t * sΔ T p q t s) t ∧
      T.HasDeltaDerivAt (fun u ↦ sΔ T p q u s) (q t * cΔ T p q t s + p t * sΔ T p q t s) t := by
  sorry

/-- **Lemma 3.61.** Under (3.34), `c_pq² + s_pq² = 1`. -/
theorem cΔ_sq_add_sΔ_sq {p q : ℝ → ℂ} (hc : Cond334 T p q) (hp : T.IsRdContinuous p)
    (hq : T.IsRdContinuous q) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    cΔ T p q t s ^ 2 + sΔ T p q t s ^ 2 = 1 := by
  sorry

end BPCh3
