import Mathlib

/-!
# Erdős Problem #856 — Upstream Definitions and Explicit Finite Formula

`HasEqualLcmTuple`, `f`, `sum_le_f`, and `hasEqualLcmTuple_six_ten_fifteen` are copied
from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/856.lean` at
commit `b6773f77069e401e54945f65ec5daab2d0854af1`), Copyright 2026 The Formal Conjectures
Authors, licensed under the Apache License, Version 2.0 (see `LICENSE-APACHE`); modified
only by removing `FormalConjecturesUtil` metadata attributes, module/section wrappers, and
one descriptive docstring paragraph while keeping the definitions, types, and proof of
`sum_le_f` identical.

Also defines the explicit, prime-free finite vector-maximum / polynomial-degree formula
`erdos_856.answer` from Adam Henriksson (2026), *Finite formulas for harmonic sums avoiding
equal least common multiples* (v1.1), Theorem 1 (Eqs. 1–2).
-/

open Filter Asymptotics

namespace Erdos856

/-- A finite set `A` of natural numbers contains `k` distinct elements with the same pairwise least
common multiple: there is a subset `S ⊆ A` of size `k` and a number `L` such that
`lcm a b = L` for all distinct `a, b ∈ S`. -/
def HasEqualLcmTuple (k : ℕ) (A : Finset ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ A ∧ S.card = k ∧ ∃ L : ℕ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.lcm a b = L

/-- $f_k(N)$ is the maximum of $\sum_{n \in A} 1/n$ over all $A \subseteq \{1, \ldots, N\}$ that
contain no `k` distinct elements with the same pairwise least common multiple. -/
noncomputable def f (k N : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ¬ HasEqualLcmTuple k A ∧
    s = ∑ n ∈ A, (n : ℝ)⁻¹}

/-- Every `A ⊆ {1, …, N}` without `k` distinct elements with the same pairwise least common
multiple has harmonic sum at most `f k N`. -/
theorem sum_le_f {k N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hfree : ¬ HasEqualLcmTuple k A) : ∑ n ∈ A, (n : ℝ)⁻¹ ≤ f k N := by
  have hfin : {s : ℝ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ¬ HasEqualLcmTuple k A ∧
      s = ∑ n ∈ A, (n : ℝ)⁻¹}.Finite := by
    refine ((Finset.Icc 1 N).powerset.finite_toSet.image
      (fun A : Finset ℕ => ∑ n ∈ A, (n : ℝ)⁻¹)).subset ?_
    rintro s ⟨B, hB, -, rfl⟩
    exact ⟨B, Finset.mem_coe.2 (Finset.mem_powerset.2 hB), rfl⟩
  exact le_csSup hfin.bddAbove ⟨A, hA, hfree, rfl⟩

/-- The numbers $6$, $10$, $15$ have the same pairwise least common multiple $30$. -/
theorem hasEqualLcmTuple_six_ten_fifteen : HasEqualLcmTuple 3 {6, 10, 15} :=
  ⟨{6, 10, 15}, Finset.Subset.refl _, by decide, 30, by decide⟩

/-! ### Prime-free finite vector model (Henriksson 2026, §1, Eqs. 1–2) -/

/-- The integer harmonic scale `s(N) = max(2, ⌈∑_{j=1}^{⌊log₂ N⌋} 1/j⌉)` (Eq. in §1). -/
def scaleN (N : ℕ) : ℕ :=
  max 2 (Nat.ceil (∑ j ∈ Finset.Icc 1 (Nat.log 2 N), (1 : ℚ) / (j : ℚ)))

/-- A `k`-subset `S` of binary vectors (subsets of `Fin m`) has the forbidden equal-pairwise-union
property: `S.card = k` and every coordinate appearing in `⋃ v ∈ S, v` appears in at least `k - 1`
members of `S` (equivalently, all distinct pairs in `S` have the same union). -/
def HasEqualUnionTuple {m : ℕ} (k : ℕ) (F : Finset (Finset (Fin m))) : Prop :=
  ∃ S : Finset (Finset (Fin m)), S ⊆ F ∧ S.card = k ∧
    ∃ U : Finset (Fin m), ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ∪ v = U

/-- The finite universe `𝒱_s` of binary vectors of length `16 s²` with at most `4 s` ones. -/
def vecUniverse (s : ℕ) : Finset (Finset (Fin (16 * s ^ 2))) :=
  Finset.univ.filter fun v => v.card ≤ 4 * s

/-- The rational weight `(16 s)^{-|v|}` of a binary vector `v` in `𝒱_s`. -/
def vecWeight (s : ℕ) (v : Finset (Fin (16 * s ^ 2))) : ℚ :=
  ((16 * s : ℚ)⁻¹) ^ v.card

/-- The finite extremal weight `Φ_k(𝒱, w)` over all `HasEqualUnionTuple`-free subfamilies of `𝒱`.
Proved equal to the normalized inclusion–exclusion polynomial degree `b⁻¹ deg P` of Eq. (1)
in `Erdos856.Labeling`. -/
noncomputable def phiMax {m : ℕ} (k : ℕ) (V : Finset (Finset (Fin m)))
    (w : Finset (Fin m) → ℚ) : ℝ :=
  sSup {val : ℝ | ∃ F : Finset (Finset (Fin m)),
    F ⊆ V ∧ ¬ HasEqualUnionTuple k F ∧ val = ∑ v ∈ F, (w v : ℝ)}

/-- The explicit, prime-free function `A_k(s) = Φ_k(𝒱_s, (16 s)^{-|v|})` from Eq. (2). -/
noncomputable def A (k s : ℕ) : ℝ :=
  phiMax k (vecUniverse s) (vecWeight s)

/-- The explicit prime-free answer function for `Erdos856.erdos_856` (Henriksson 2026, Theorem 1). -/
noncomputable def erdos_856.answer (k N : ℕ) : ℝ :=
  A k (scaleN N)

end Erdos856
