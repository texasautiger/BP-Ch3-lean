# Formalization notes

Places where the Lean statements deliberately differ from, or had to be reconstructed for,
the text of Bohner & Peterson, *Dynamic Equations on Time Scales* (2001), Chapter 3.
Each entry names the Lean declaration that carries the decision. These notes will feed the
`notes` field of the AFTS entry (`submission/papers-entry.yml`).

## Corrections and reconstructions (agreed with John M. Davis, 2026-12-03)

1. **Rebuilt formulas.** The text extract of the book used for the scaffold lost several
   displayed formulas. They were rebuilt from the surrounding proofs and should be compared
   with the printed page when convenient:
   - Lemma 3.9 (i)–(iii): `W = y₁^σ y₂^Δ - y₁^Δ y₂^σ`, `W^Δ = y₁^σ y₂^ΔΔ - y₁^ΔΔ y₂^σ`,
     `W^Δ = (-p + μq) W` (`BPCh3.wronskian_eq_sigma`, `BPCh3.hasDeltaDerivAt_wronskian`,
     `BPCh3.hasDeltaDerivAt_wronskian_of_isSolution`).
   - Equation (3.6): `x^ΔΔ + p x^{Δσ} + q x^σ = 0` (`BPCh3.IsSolutionSigma`).
   - Equation (3.29) and `z^⟨2⟩ = z²/(1 + μz)` (`BPCh3.angleSq`,
     `BPCh3.isSolutionSigma_deltaExp_of_riccati`).
   - Equations (3.30)/(3.31) and Lemma 3.52 (iii): `(p ± q)^⟨2⟩ = q² - p²`
     (`BPCh3.Cond331`, `BPCh3.pospisil_lemma`).
   - The solution formulas of Theorems 3.16, 3.24 and the four parts of Theorem 3.99
     (`BPCh3.fundamental_deltaExp`, `BPCh3.fundamental_coshΔ_mul_deltaExp`, `BPCh3.shifting`).

2. **Theorem 3.34, Wronskian.** The text gives the Wronskian of `e_p` and
   `e_p ∫ 1/(1 + pμ)` as `e_{μα²/4}(·, t₀)`. By Abel's theorem (Theorem 3.10) it is
   `e_{μβ-α}(·, t₀) = e_{μα²/4-α}(·, t₀)`; on `T = ℝ` the printed form gives `1` instead of
   `e^{-α(t-t₀)}`. Lean states the Abel form (`BPCh3.fundamental_reductionOfOrder`).

3. **Theorem 3.112 hypotheses.** Parts (vi)–(viii) divide by `α² - β²`, so the hypothesis
   `α ≠ β` is strengthened to `α² ≠ β²` (`BPCh3.conv_sinΔ_sinΔ`, `BPCh3.conv_cosΔ_cosΔ`,
   `BPCh3.conv_sinΔ_cosΔ`). Parts (ix)–(x) contain a `t/2` term, transcribed as printed; check
   them while proving. Parts (xi)–(xii) (convolutions of `sin_α`, `cos_α` with `h_k`) are not yet
   stated: they need the printed page.

## Other formalization choices

- **`T^{κ²}`** is `{t ∈ T^κ | σ(t) ∈ T^κ}` (`BPCh3.kappa2`). For `T` unbounded above,
  `T^{κ²} = T^κ = T`. At a point of `T^κ ∖ T^{κ²}` (e.g. `t = 1` in `[0, 1] ∪ {2}`) the equation
  places no constraint on `y^Δ`, so Theorem 3.4 and Abel's theorems (3.10, 3.13, 3.14) take
  `t₀ ∈ T^{κ²}` rather than the book's `t₀ ∈ T^κ`.
- **Theorem 3.4** is proved in its uniqueness form only (`BPCh3.IsSolution.eq_of_initial`).
  The book derives it from Corollary 5.90 (Chapter 5); existence is deferred.
- **Scalars.** All functions are `ℂ`-valued, as in TimeScales' `deltaExp`; the book's real
  hypotheses appear where needed (Theorems 3.24, 3.31, 3.32, 3.66, 3.99, 3.112).
- **Euler–Cauchy (§3.7)** equations are divided by `tσ(t) > 0` and stated as `L₂ y = 0` with
  `p = a/σ`, `q = b/(tσ)`.
- **Laplace transform (§3.10).** Inputs are assumed rd-continuous (the book: regulated). The
  book's "suitable assumptions" (3.52), (3.54), (3.55) are explicit limit hypotheses; for
  Theorem 3.90 the hypothesis is the limit for every `h_i`, `i ≤ k`, which is what the proof
  uses. Theorem 3.99 and 3.106 assume `ShiftHyp` (the transform exists and `x e_{⊖z}`,
  `x^Δ e_{⊖z}` tend to `0`).
- **Definition 3.77** evaluates `Dⁿ f` at `t` with `σ^[k] t ∈ T^κ` for `k < n`, in place of
  `T^{κⁿ}`.
- **Taylor monomials** `h_k` (§1.6) are defined here (`BPCh3.taylorMono`) since TimeScales
  stops at §1.4.
