# Erdős Problem #856 — Kernel-Checked Lean 4 Formalization of Uniform Order Estimates for Harmonic Sums Avoiding Equal Pairwise LCMs

This repository contains a kernel-checked (standard axioms only) **Lean 4.33.1** and **Mathlib v4.33.1** formalization (`v1.0.0`, 7 declaration-bearing modules, zero external packages beyond Mathlib) of **Theorem 1 (Eqs. 1–3)** for **Erdős Problem #856** ([`FormalConjectures/ErdosProblems/856.lean` @ `b6773f77`](https://github.com/google-deepmind/formal-conjectures/blob/b6773f77069e401e54945f65ec5daab2d0854af1/FormalConjectures/ErdosProblems/856.lean), `JSP-000709`), formalizing the unconditional two-sided constant-factor estimate `f_k(N) ≍ A_k(s(N))` (uniform in `k ≥ 3`) and the inclusion–exclusion polynomial bridge Eq. (1)–(2) from Adam Henriksson's December 8, 2026 revised preprint v1.1 *"Finite formulas for harmonic sums avoiding equal least common multiples"* (submitted for mathematical-solver review in [`TheJustinSunPrize/awards#5727`](https://github.com/TheJustinSunPrize/awards/pull/5727)).

> **Scope and role transparency:**
> - **Formalization credit only:** Mathematical solution credit belongs to Adam Henriksson (`#5727`, independent mathematical review pending), with earlier logarithmic-exponent work by Q. Tang & S. Zhang, P. Chojecki, and Y. Luo, R. Yang & K. Zhu.
> - **What is formally proved:** `Erdos856.erdos_856` uses the upstream definitions verbatim (`HasEqualLcmTuple`, `f`, `sum_le_f`, `hasEqualLcmTuple_six_ten_fifteen`, with `FormalConjecturesUtil` metadata attributes and one docstring paragraph omitted) and the upstream theorem statement (`∀ k ≥ 3, f k =Θ[atTop] erdos_856.answer k`) from `FormalConjectures/ErdosProblems/856.lean` (`b6773f77069e401e54945f65ec5daab2d0854af1`), with the upstream answer placeholder instantiated by the explicit, prime-free finite formula `erdos_856.answer k N := A k (scaleN N)` from Eq. (2). It also proves the uniform-in-`k` two-sided bound (`erdos_856_uniform`), the generic Eq. (1) inclusion–exclusion polynomial normalized-degree equality (`phiMax_eq_normalized_deg_poly`) and its direct Eq. (2) specialization to `A_k(s)` (`A_eq_normalized_deg_poly`), and a self-contained Mathlib-only proof of Mertens' first and second theorems (`Erdos856/Mertens.lean`).
> - **What is NOT formalized here:** Theorem 2 of Henriksson's preprint (the binned `1 + O(s^{-3})` relative-error estimate and its GRH-conditional prime-class variants in Sections 5–8) is outside this repository. As noted in the preprint, Theorem 1 gives a two-sided constant-factor comparison with the prime-free finite formula `A_k(s(N))` and does not evaluate an elementary power exponent of `log N`.
> - **Kernel hygiene:** Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. All 10 declarations listed below depend strictly on `[propext, Classical.choice, Quot.sound]` and all 7 modules pass module-by-module `lake env leanchecker` replay.

---

## Verified Theorems

Every declaration below compiles in Lean 4.33.1 with strictly `[propext, Classical.choice, Quot.sound]` (see [`AxiomAudit.lean`](AxiomAudit.lean) and [`VERIFICATION.txt`](VERIFICATION.txt)):

| Declaration | Paper (v1.1) / Upstream Reference | Statement |
|---|---|---|
| `Erdos856.erdos_856` | `FormalConjectures/ErdosProblems/856.lean` · Theorem 1 (Eq. 3) | $\forall k \ge 3,\ f_k = \Theta_{\infty}(\mathrm{erdos\_856.answer}\ k)$ |
| `Erdos856.erdos_856_uniform` | §1, Theorem 1 (Eq. 3) | $\exists c, C > 0,\ \forall^{\infty} N,\ \forall k \ge 3,\ c\,A_k(s(N)) \le f_k(N) \le C\,A_k(s(N))$ |
| `Erdos856.phiMax_eq_normalized_deg_poly` | §1–2, Eq. (1) | $\Phi_k(\mathcal{V}, w) = b^{-1} \deg P(x)$ for the inclusion–exclusion polynomial $P(x)$ |
| `Erdos856.A_eq_normalized_deg_poly` | §1–2, Eqs. (1)–(2) | Direct specialization $A_k(s) = (16s)^{-4s} \deg P(x)$ for all $s \ge 1$ |
| `Erdos856.labeling_observation` | §2, Labeling observation | Within-member injectivity implies union injectivity on equal-pairwise-union $k$-tuples ($k \ge 3$) |
| `Erdos856.erdos_856_upper` | §3 | Uniform upper bound $f_k(N) \le C\,A_k(s(N))$ via finite weighted prime labeling + powerful-part split |
| `Erdos856.erdos_856_lower` | §4 | Uniform lower bound $c\,A_k(s(N)) \le f_k(N)$ via uniform coordinate labeling + Markov/collision bounds |
| `Erdos856.mertens_first_bounded`, `mertens_second_bounded` | §3–4 prerequisite | Self-contained Mathlib-only proofs of $\sum_{p \le N} \frac{\log p}{p} = \log N + O(1)$ and $\sum_{p \le N} \frac{1}{p} = \log\log N + O(1)$ |
| `Erdos856.main_package` | Summary entry point | Conjunction bundling `erdos_856`, `erdos_856_uniform`, and `A_eq_normalized_deg_poly` |

---

## Architecture (7 Declaration-Bearing Modules)

- [`Erdos856.lean`](Erdos856.lean): Root barrel importing all 7 modules.
- [`Erdos856/Defs.lean`](Erdos856/Defs.lean): Upstream `FormalConjectures/ErdosProblems/856.lean` definitions (`HasEqualLcmTuple`, `f`, `sum_le_f`, `hasEqualLcmTuple_six_ten_fifteen`; Apache-2.0) and the prime-free finite vector-maximum formula `erdos_856.answer` (`scaleN`, `vecUniverse`, `vecWeight`, `phiMax`, `A`).
- [`Erdos856/Mertens.lean`](Erdos856/Mertens.lean): Self-contained Mathlib-only proofs of Mertens' first and second theorems, `scaleN N = log log N + O(1)`, prime-square tail bound (`∑_{1000 < p ≤ N} 1/p^2 ≤ 1/1000`), and powerful-number reciprocal sum bound (`≤ 4`).
- [`Erdos856/Labeling.lean`](Erdos856/Labeling.lean): Extremal-weight bounds (`A_k(s) ≥ 1`), Henriksson's §2 labeling observation, forward and reverse squarefree-LCM transfers, powerful-part division invariance, the Eq. (1) inclusion–exclusion polynomial normalized-degree theorem, and its direct Eq. (2) specialization `A_eq_normalized_deg_poly`.
- [`Erdos856/UpperBound.lean`](Erdos856/UpperBound.lean): Proof of `erdos_856_upper` (Henriksson §3) via pure `Finset` weighted averaging over prime labelings, exponential tail bound (`j > 4s`), and powerful-part factorization.
- [`Erdos856/LowerBound.lean`](Erdos856/LowerBound.lean): Proof of `erdos_856_lower` (Henriksson §4) via pure `Finset` uniform averaging over coordinate colorings of primes in `(1000, N^{1/100}]`.
- [`Erdos856/Theorem1.lean`](Erdos856/Theorem1.lean): Assembly of `Erdos856.erdos_856` and `Erdos856.erdos_856_uniform`.
- [`Erdos856/Main.lean`](Erdos856/Main.lean): Top-level summary bundle `Erdos856.main_package`.
- [`AxiomAudit.lean`](AxiomAudit.lean), [`VERIFICATION.txt`](VERIFICATION.txt), and [`MANIFEST.sha256`](MANIFEST.sha256): Fully qualified statement lock, axiom audit, local verification record, and SHA-256 checksums.

---

## Build and Verification

Toolchain: `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1` (pinned in `lean-toolchain` and `lake-manifest.json`).

```bash
sha256sum -c --strict MANIFEST.sha256
lake exe cache get
lake build
lake env lean -DwarningAsError=true AxiomAudit.lean
for m in Defs Mertens Labeling UpperBound LowerBound Theorem1 Main; do
  lake env leanchecker "Erdos856.$m" || exit 1
done
```

---

## Licensing, Citation, and Contact

- **Licenses:** Original files under [MIT License](LICENSE); upstream statements copied from `google-deepmind/formal-conjectures` in `Erdos856/Defs.lean` under [Apache License 2.0](LICENSE-APACHE).
- **Author:** Christopher Hamilton, O.D. — [Overview & Write-Ups](https://hamiltoneyeinc.github.io/) · `christopherhamiltonresearch@gmail.com` · ORCID [`0009-0007-5367-8615`](https://orcid.org/0009-0007-5367-8615)
- See [`AUTHORS.md`](AUTHORS.md) and [`CITATION.cff`](CITATION.cff) for full attribution and citation metadata.
