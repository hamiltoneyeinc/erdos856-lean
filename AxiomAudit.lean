import Erdos856

open Asymptotics

-- Fully qualified statement lock outside `namespace Erdos856`:
example (k : ℕ) (hk : 3 ≤ k) :
    Erdos856.f k =Θ[Filter.atTop] Erdos856.erdos_856.answer k :=
  Erdos856.erdos_856 k hk

#print axioms Erdos856.erdos_856
#print axioms Erdos856.erdos_856_uniform
#print axioms Erdos856.main_package
#print axioms Erdos856.erdos_856_upper
#print axioms Erdos856.erdos_856_lower
#print axioms Erdos856.labeling_observation
#print axioms Erdos856.phiMax_eq_normalized_deg_poly
#print axioms Erdos856.A_eq_normalized_deg_poly
#print axioms Erdos856.mertens_first_bounded
#print axioms Erdos856.mertens_second_bounded
