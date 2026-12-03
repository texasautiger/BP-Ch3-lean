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
   `BPCh3.conv_sinΔ_cosΔ`). Parts (ix)–(x) are wrong as printed off `T = ℝ`: see item 9.
   Parts (xi)–(xii) were transcribed from the printed page (p. 132, supplied by John
   2026-12-03); they hold as printed (`BPCh3.conv_sinΔ_taylorMono`,
   `BPCh3.conv_cosΔ_taylorMono`). The two parity cases share one sum, since the book's upper
   limits are `k/2` and `(k+1)/2 - 1` in natural-number division (`BPCh3.sinTaylorRHS`,
   `BPCh3.cosTaylorRHS`).

4. **Initial point in `T^κ` for the IVP formulas (agreed 2026-12-03).** Theorems 3.24, 3.32
   and 3.34 state `t₀ ∈ T`, but the initial condition `y^Δ(t₀) = y₀'` only makes sense where
   `y^Δ(t₀)` is determined, i.e. `t₀ ∈ T^κ` (at a left-scattered maximum every value is a
   `Δ`-derivative). Lean takes `t₀ ∈ T^κ` in these theorems, as the book already does in
   Theorem 3.16 (`BPCh3.fundamental_coshΔ_mul_deltaExp`, `BPCh3.fundamental_cosΔ_mul_deltaExp`,
   `BPCh3.fundamental_reductionOfOrder`). For the same reason the Wronskian formula in
   Theorem 3.16 is stated on `T^κ` (`BPCh3.fundamental_deltaExp`).

5. **`p ∈ C_rd` in Lemmas 3.18 and 3.26.** The book's standing hypothesis `p ∈ C_rd`
   (Definition 3.17) is an explicit argument of `BPCh3.hasDeltaDerivAt_coshΔ`,
   `BPCh3.coshΔ_sq_sub_sinhΔ_sq`, `BPCh3.hasDeltaDerivAt_cosΔ`, `BPCh3.cosΔ_sq_add_sinΔ_sq`;
   it does not follow from `∓μp² ∈ ℛ`.

6. **Theorem 3.63.** The regressivity condition (3.36) is kept as a hypothesis (`_hreg`) to
   match the book, but the proof does not use it: the hypotheses `λᵢ/t ∈ ℛ` are what is needed
   (`BPCh3.eulerCauchy_fundamental`).

7. **Theorem 3.73, rd-continuity of the integrand.** The book differentiates
   `∫_{t₀}^t (y₁^σ y₂(t) - y₂^σ y₁(t)) g / W^σ Δτ` without comment. In Lean the integrand must
   be rd-continuous before the integral can be differentiated, and `1/W^σ` is not obviously so.
   The proof replaces `W(σ(τ))` on `T^{κ²}` by its Abel form `e_{-p+μq}(σ(τ), b) W(b)`
   (Theorem 3.10) and notes that values outside `T^{κ²}` do not affect rd-continuity
   (`BPCh3.isRdContinuous_div_wronskian_sigma`). The theorem takes `t₀ ∈ T^κ`, as in the book
   (`BPCh3.variationOfParameters`).

8. **§3.10, limits along `T`.** The improper integral and all limits "as `t → ∞`" are taken
   along `t ∈ T` (`BPCh3.atTopT`), since values off `T` are meaningless. Theorem 3.84 takes
   `T` to be a `T₀` (`BPCh3.HasLaplace.linear`). Parts (iii)–(iv) of the Shifting Theorem 3.99
   assume `α ± β ∈ ℛ`, which is equivalent to `-μr² ∈ ℛ` for `r = β/(1 + μα)`, i.e. to
   `sinh_r`, `cosh_r` being defined (`BPCh3.shifting`).

9. **Theorem 3.112 (ix)–(x) corrected (found 2026-12-03).** The printed
   `(sin_α * sin_α)(t) = sin_α(t, 0)/(2α) - (t/2) cos_α(t, 0)` and
   `(cos_α * cos_α)(t) = sin_α(t, 0)/(2α) + (t/2) cos_α(t, 0)` hold on `T = ℝ` only (on `ℤ`
   they already fail at `t = 2`). The correct general forms replace `t cos_α(t, 0)/2` by
   `(e_{iα}(t, 0) ∫₀^t 1/(1 + iαμ) Δs + e_{-iα}(t, 0) ∫₀^t 1/(1 - iαμ) Δs)/4`, which follows
   from Theorem 3.112 (ii) (`BPCh3.conv_sinΔ_self`, `BPCh3.conv_cosΔ_self`).

10. **Theorem 3.106 and Corollary 3.110: hypotheses and the `h_k` cases.** Both are proved for
   every kernel `e_α, cosh_α, sinh_α, cos_α, sin_α, h_k` (`BPCh3.hasLaplace_conv`,
   `BPCh3.conv_comm`). For each exponent `λ` of an exponential-type kernel the convolution
   theorem assumes `e_λ e_{⊖z} → 0` and `(e_λ * g) e_{⊖z} → 0`, which is what the book's proof
   uses through Theorem 3.87 and Example 3.91; for `h_k` it assumes `h_j e_{⊖z} → 0` and
   `(h_j * g) e_{⊖z} → 0` for `j ≤ k` (Theorems 3.89, 3.90). The `h_k` cases were first deferred
   (2026-12-03) and then completed after Theorem 1.117 was formalized (item 11). The book's
   proofs of these cases use Chapter 5 (the variation of constants formula, Theorem 5.119, and
   uniqueness for higher-order IVPs). We use instead:
   - `(h_{k+1} * g)^Δ = h_k * g` and `(h_0 * g)(t) = ∫₀^t g`, from Theorem 1.117
     (`BPCh3.hasDeltaDerivAt_conv_taylorMono_succ`, `BPCh3.conv_taylorMono_succ_eq`), so
     `ℒ{h_k * g} = ℒ{g}/z^{k+1}` follows from Theorem 3.89 (`BPCh3.hasLaplace_conv_taylorMono`);
   - `h_m * h_n = h_{m+n+1}` (`BPCh3.conv_taylorMono_taylorMono`), which is symmetric in `m, n`;
   - `h_k * e_α = e_α * h_k`, both being the right-hand side of Theorem 3.112 (iii) for `α ≠ 0`
     and `h_{k+1}` for `α = 0` (`BPCh3.conv_taylorMono_deltaExp`).

11. **Theorem 1.117: hypotheses.** `BPCh3/Leibniz.lean` proves Theorem 1.117 (i) and (ii)
   (`TimeScale.hasDeltaDerivAt_deltaIntegral_param`,
   `TimeScale.hasDeltaDerivAt_deltaIntegral_param_left`) under weaker hypotheses than printed,
   and the printed form as a corollary (`..._of_continuousWithinAt`). Continuity of `f` at
   `(t, t)` is only assumed when `σ(t) = t`; at a right-scattered `t`, boundedness of `f` near
   `(t, t)` suffices. This matters for the book's own application: for
   `f(t, s) = h_k(t, σ(s)) g(s)` with `g` rd-continuous, `f` is not continuous at `(t, t)` when
   `t` is right-scattered and left-dense (`σ(s) → t ≠ σ(t)` as `s → t⁻`), so the printed
   hypothesis fails there although the conclusion holds. The uniform estimate is assumed for
   `r ∈ [a, t)` (the book: `[a, σ(t)]`), and the integrability of `f(s, ·)`, implicit in the
   book, is assumed as rd-continuity. The proof splits `∫_a^s f(s, ·) = ∫_a^t f(s, ·) +
   ∫_t^s f(s, ·)` instead of following the printed estimate. The supporting facts about `h_k`
   (`|h_k(t, s)| ≤ |t - s|^k` and local Lipschitz bounds in each variable, hence continuity
   of `h_k(t, ·)`) are in `BPCh3/TaylorMonomials.lean`. The module only depends on TimeScales
   and is written in its style so that it can be moved there.

## Other formalization choices

- **Theorem 3.45** is stated in `BPCh3/NonconstantCoeff.lean` (not with §3.4) because it is
  proved from Theorems 3.49 and 3.50 (`z = q` solves the Riccati equation (3.29)). The second
  half (every solution is a combination) is proved on `T^κ` via Theorems 3.12 and 3.7.
- **Proof notes.** Theorem 3.7 also covers the degenerate case `T^{κ²} = ∅` (then
  `T^κ` has at most one point). Theorems 3.24 and 3.32 are proved by writing
  `cosh_{q/(1+μp)} e_p`, `sinh_{q/(1+μp)} e_p` (and the trigonometric analogues) as combinations
  of `e_{p±q}` (`e_{p±iq}`), using `p ⊕ ±q/(1+μp) = p ± q`, and then reusing Theorem 3.16.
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
  uses. Theorem 3.99 assumes `ShiftHyp` (the transform exists and `x e_{⊖z}`,
  `x^Δ e_{⊖z}` tend to `0`); it is proved, as in the book, by transforming the second order
  equation that `e_α sin_r` etc. satisfy.
- **Definition 3.77** evaluates `Dⁿ f` at `t` with `σ^[k] t ∈ T^κ` for `k < n`, in place of
  `T^{κⁿ}`.
- **Taylor monomials** `h_k` (§1.6) are defined here (`BPCh3.taylorMono`) since TimeScales
  stops at §1.4.
