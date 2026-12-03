# Bohner–Peterson, Chapter 3: Second Order Linear Equations — Lean 4 formalization

Lean 4 / Mathlib formalization of Chapter 3 of

> M. Bohner, A. Peterson, *Dynamic Equations on Time Scales: An Introduction with Applications*,
> Birkhäuser, Boston, 2001.

It builds on [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales),
which formalizes Chapters 1–2 of the same book (the AFTS core library).

| File | Book | Contents |
| --- | --- | --- |
| `BPCh3/SecondOrder.lean` | §3.1 | `T^{κ²}`, `L₂`, solutions, Thm 3.1, Def 3.3, Thm 3.4 (uniqueness) |
| `BPCh3/Wronskian.lean` | §3.1 | Wronskian, Thm 3.7, Lemma 3.9, Abel (3.10, 3.13), Thm 3.12, Cor 3.14 |
| `BPCh3/HyperTrig.lean` | §3.2 | `cosh_p, sinh_p, cos_p, sin_p`, Thms 3.16–3.32 |
| `BPCh3/ReductionOfOrder.lean` | §3.3 | Thm 3.34, Examples 3.37–3.38 |
| `BPCh3/Factoring.lean` | §3.4 | Thms 3.43, 3.45 |
| `BPCh3/NonconstantCoeff.lean` | §3.5 | Thms 3.49, 3.50 |
| `BPCh3/HyperTrigII.lean` | §3.6 | Pospíšil's `ch_pq, sh_pq, c_pq, s_pq`, Lemmas 3.52–3.61 |
| `BPCh3/EulerCauchy.lean` | §3.7 | Thms 3.63, 3.66 |
| `BPCh3/VariationOfParameters.lean` | §3.8 | Thm 3.73 |
| `BPCh3/Annihilator.lean` | §3.9 | Def 3.77, Exercise 3.79, Table 3.1 |
| `BPCh3/Leibniz.lean` | §1.7 | Thm 1.117, Exercise 1.118 (self-contained, TimeScales style) |
| `BPCh3/TaylorMonomials.lean` | §1.6 | `h_k(t, s)`, bounds and continuity (not yet in TimeScales) |
| `BPCh3/Laplace/Basic.lean` | §3.10 | Def 3.82, Thms 3.84–3.99 |
| `BPCh3/Laplace/Convolution.lean` | §3.10 | Def 3.104, Thm 3.106, Cor 3.110, Thm 3.112 |

**Status:** every stated result of §3.1–3.10 is proved, with no `sorry`, including all kernel
cases of Theorem 3.106 and Corollary 3.110 (the `h_k` cases via Theorem 1.117). Theorem 3.4 is
proved in its uniqueness form; existence (the book's Corollary 5.90, from Chapter 5) is
deferred. Departures from the printed text are listed in
[`FORMALIZATION_NOTES.md`](FORMALIZATION_NOTES.md).

## Build

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

The blueprint and API docs are published to GitHub Pages once the repository is public:

- Blueprint: https://texasautiger.github.io/BP-Ch3-lean/blueprint/
- API docs: https://texasautiger.github.io/BP-Ch3-lean/docs/

Deviations from the printed text and reconstructed formulas are recorded in
[`FORMALIZATION_NOTES.md`](FORMALIZATION_NOTES.md).

Lean code: Apache-2.0. Blueprint prose: CC-BY-4.0.
