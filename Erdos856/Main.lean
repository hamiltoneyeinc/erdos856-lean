import Erdos856.Theorem1

open Filter Asymptotics

namespace Erdos856

theorem main_package :
    (∀ k : ℕ, 3 ≤ k → f k =Θ[atTop] erdos_856.answer k) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 3 ≤ k →
      c * erdos_856.answer k N ≤ f k N ∧ f k N ≤ C * erdos_856.answer k N) ∧
    (∀ k s : ℕ, 1 ≤ s →
      A k s = ((polyP k (vecUniverse s) (vecWeight s) ((16 * s) ^ (4 * s))).natDegree : ℝ) /
        (((16 * s) ^ (4 * s) : ℕ) : ℝ)) :=
  ⟨erdos_856, erdos_856_uniform, fun k _ hs => A_eq_normalized_deg_poly k hs⟩

end Erdos856
