import Erdos856.UpperBound
import Erdos856.LowerBound

open Filter Asymptotics

namespace Erdos856

theorem erdos_856_uniform :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 3 ≤ k →
      c * erdos_856.answer k N ≤ f k N ∧ f k N ≤ C * erdos_856.answer k N := by
  obtain ⟨c, hc, hl⟩ := erdos_856_lower
  obtain ⟨C, hC, hu⟩ := erdos_856_upper
  exact ⟨c, C, hc, hC, (hl.and hu).mono fun _ h k hk => ⟨h.1 k hk, h.2 k hk⟩⟩

theorem erdos_856 (k : ℕ) (hk : 3 ≤ k) :
    f k =Θ[atTop] erdos_856.answer k := by
  obtain ⟨c, C, hc, _, h⟩ := erdos_856_uniform
  refine ⟨isBigO_iff.mpr ⟨C, ?_⟩, isBigO_iff.mpr ⟨c⁻¹, ?_⟩⟩
  all_goals
    filter_upwards [h] with N hN
    rw [Real.norm_of_nonneg (f_nonneg hk),
      Real.norm_of_nonneg (show 0 ≤ erdos_856.answer k N from A_nonneg hk)]
  · exact (hN k hk).2
  · rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact (hN k hk).1

end Erdos856
