import Erdos856.Defs

open Finset Polynomial
open scoped Classical

namespace Erdos856

private theorem phiMax_values_finite {m k : ℕ} (V : Finset (Finset (Fin m)))
    (w : Finset (Fin m) → ℚ) :
    {a : ℝ | ∃ F ⊆ V, ¬ HasEqualUnionTuple k F ∧ a = ∑ v ∈ F, (w v : ℝ)}.Finite := by
  refine (V.powerset.finite_toSet.image (fun F => ∑ v ∈ F, (w v : ℝ))).subset ?_
  rintro a ⟨F, hF, -, rfl⟩
  exact ⟨F, mem_powerset.mpr hF, rfl⟩

theorem sum_le_phiMax {m k : ℕ} {V F : Finset (Finset (Fin m))}
    {w : Finset (Fin m) → ℚ} (hFV : F ⊆ V) (hfree : ¬ HasEqualUnionTuple k F) :
    ∑ v ∈ F, (w v : ℝ) ≤ phiMax k V w :=
  le_csSup (phiMax_values_finite (k := k) V w).bddAbove ⟨F, hFV, hfree, rfl⟩

theorem exists_phiMax_attainer {m k : ℕ} (hk : 1 ≤ k) (V : Finset (Finset (Fin m)))
    (w : Finset (Fin m) → ℚ) :
    ∃ F : Finset (Finset (Fin m)), F ⊆ V ∧ ¬ HasEqualUnionTuple k F ∧
      ∑ v ∈ F, (w v : ℝ) = phiMax k V w := by
  have hfree : ¬ HasEqualUnionTuple k (∅ : Finset (Finset (Fin m))) := by
    rintro ⟨S, hS, hcard, -⟩
    rw [← hcard, subset_empty.mp hS] at hk
    exact Nat.not_succ_le_zero _ hk
  have hne : {a : ℝ | ∃ F ⊆ V, ¬ HasEqualUnionTuple k F ∧
      a = ∑ v ∈ F, (w v : ℝ)}.Nonempty :=
    ⟨_, ∅, empty_subset _, hfree, rfl⟩
  obtain ⟨F, hF, hf, he⟩ := hne.csSup_mem (phiMax_values_finite (k := k) V w)
  exact ⟨F, hF, hf, he.symm⟩

theorem one_le_A {k s : ℕ} (hk : 3 ≤ k) : (1 : ℝ) ≤ A k s := by
  have hsub : {∅} ⊆ vecUniverse s := by simp [vecUniverse]
  have hfree : ¬ HasEqualUnionTuple k ({∅} : Finset (Finset (Fin (16 * s ^ 2)))) := by
    rintro ⟨S, hS, hcard, -⟩
    have : k ≤ 1 := by simpa [hcard] using card_le_card hS
    omega
  simpa [vecWeight, A] using sum_le_phiMax (w := vecWeight s) hsub hfree

theorem A_nonneg {k s : ℕ} (hk : 3 ≤ k) : 0 ≤ A k s :=
  zero_le_one.trans (one_le_A hk)

theorem f_nonneg {k N : ℕ} (hk : 3 ≤ k) : 0 ≤ f k N := by
  have hfree : ¬ HasEqualLcmTuple k ∅ := by
    rintro ⟨S, hS, hcard, -⟩
    rw [← hcard, subset_empty.mp hS] at hk
    exact Nat.not_succ_le_zero _ hk
  simpa using sum_le_f (N := N) (empty_subset _) hfree

theorem pairwise_union_mem_cooccur {α : Type*} [DecidableEq α] {k : ℕ} (hk : 3 ≤ k)
    {S : Finset (Finset α)} (hcard : S.card = k) {U : Finset α}
    (hU : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ∪ v = U) :
    ∀ x ∈ U, ∀ y ∈ U, ∃ s ∈ S, x ∈ s ∧ y ∈ s := by
  let misses (x : α) := S.filter (fun s => x ∉ s)
  have hmiss (x : α) (hx : x ∈ U) : (misses x).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra hab
    obtain ⟨haS, hax⟩ := mem_filter.mp ha
    obtain ⟨hbS, hbx⟩ := mem_filter.mp hb
    exact (mem_union.mp ((hU a haS b hbS hab).symm ▸ hx)).elim hax hbx
  intro x hx y hy
  have hxy := (card_union_le (misses x) (misses y)).trans
    (Nat.add_le_add (hmiss x hx) (hmiss y hy))
  obtain ⟨s, hs, hnot⟩ := exists_mem_notMem_of_card_lt_card
    (show (misses x ∪ misses y).card < S.card by omega)
  exact ⟨s, hs, by simpa [misses, hs] using hnot⟩

theorem labeling_observation {α β : Type*} [DecidableEq α] [DecidableEq β] {k : ℕ}
    (hk : 3 ≤ k) (lbl : α → β) {S : Finset (Finset α)} (hcard : S.card = k)
    {U : Finset α} (hU : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ∪ v = U)
    (hinj : ∀ s ∈ S, Set.InjOn lbl (s : Set α)) :
    Set.InjOn lbl (U : Set α) ∧ (S.image (Finset.image lbl)).card = k ∧
      ∀ u' ∈ S.image (Finset.image lbl), ∀ v' ∈ S.image (Finset.image lbl),
        u' ≠ v' → u' ∪ v' = U.image lbl := by
  have hUinj : Set.InjOn lbl (U : Set α) := by
    intro x hx y hy he
    obtain ⟨s, hs, hxs, hys⟩ := pairwise_union_mem_cooccur hk hcard hU x hx y hy
    exact hinj s hs hxs hys he
  have hsub : (S : Set (Finset α)) ⊆ ↑U.powerset := by
    intro s hs
    obtain ⟨t, ht, hts⟩ := exists_mem_notMem_of_card_lt_card
      (show ({s} : Finset (Finset α)).card < S.card by rw [card_singleton]; omega)
    exact mem_powerset.mpr ((hU s hs t ht (Ne.symm (by simpa using hts))) ▸ subset_union_left)
  refine ⟨hUinj, (card_image_of_injOn ((image_injOn_powerset_of_injOn hUinj).mono hsub)).trans
    hcard, ?_⟩
  intro u' hu v' hv hne
  obtain ⟨u, huS, rfl⟩ := mem_image.mp hu
  obtain ⟨v, hvS, rfl⟩ := mem_image.mp hv
  rw [← image_union, hU u huS v hvS (ne_of_apply_ne _ hne)]

theorem squarefree_lcm_primeFactors {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) ∧ (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  refine ⟨?_, ?_⟩
  · rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero ha.ne_zero hb.ne_zero),
      Nat.factorization_lcm ha.ne_zero hb.ne_zero]
    exact fun p => sup_le (ha.natFactorization_le_one p) (hb.natFactorization_le_one p)
  · change (Nat.lcm a b).factorization.support = a.factorization.support ∪ b.factorization.support
    rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.support_sup]

theorem squarefree_eq_iff_primeFactors_eq {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    a = b ↔ a.primeFactors = b.primeFactors := by
  refine ⟨congrArg Nat.primeFactors, fun h => ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree ha, ← Nat.prod_primeFactors_of_squarefree hb, h]

/-- Squarefreeness already supplies positivity, so no interval bound on the family is needed. -/
theorem not_hasEqualLcmTuple_of_primeFactors_image {m k : ℕ} (hk : 3 ≤ k)
    (c : ℕ → Fin m) {A : Finset ℕ} {F : Finset (Finset (Fin m))}
    (hfree : ¬ HasEqualUnionTuple k F) (hsq : ∀ n ∈ A, Squarefree n)
    (hinj : ∀ n ∈ A, Set.InjOn c (n.primeFactors : Set ℕ))
    (himg : ∀ n ∈ A, n.primeFactors.image c ∈ F) : ¬ HasEqualLcmTuple k A := by
  rintro ⟨S, hSA, hcard, L, hL⟩
  have hpf : Set.InjOn Nat.primeFactors (S : Set ℕ) :=
    fun _ ha _ hb => (squarefree_eq_iff_primeFactors_eq (hsq _ (hSA ha)) (hsq _ (hSA hb))).mpr
  have hpair : ∀ u ∈ S.image Nat.primeFactors, ∀ v ∈ S.image Nat.primeFactors,
      u ≠ v → u ∪ v = L.primeFactors := by
    intro _ hu _ hv hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    rw [← (squarefree_lcm_primeFactors (hsq a (hSA ha)) (hsq b (hSA hb))).2,
      hL a ha b hb (ne_of_apply_ne _ hne)]
  obtain ⟨-, hcard', hU⟩ := labeling_observation hk c
    ((card_image_of_injOn hpf).trans hcard) hpair
    (by rintro _ hs; obtain ⟨a, ha, rfl⟩ := mem_image.mp hs; exact hinj a (hSA ha))
  refine hfree ⟨_, ?_, hcard', L.primeFactors.image c, hU⟩
  intro v hv
  rw [image_image] at hv
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
  exact himg a (hSA ha)

theorem not_hasEqualUnionTuple_filter_prime_prod {k s : ℕ} (hk : 3 ≤ k)
    (g : Fin (16 * s ^ 2) → ℕ) (hg : ∀ i, (g i).Prime)
    {A : Finset ℕ} (hfree : ¬ HasEqualLcmTuple k A) :
    ¬ HasEqualUnionTuple k ((vecUniverse s).filter
      (fun v => Set.InjOn g (v : Set _) ∧ (∏ i ∈ v, g i) ∈ A)) := by
  rintro ⟨S, hS, hcard, U, hU⟩
  let p (v : Finset (Fin (16 * s ^ 2))) := ∏ i ∈ v, g i
  have hinj : ∀ v ∈ S, Set.InjOn g (v : Set _) := fun _ hv => (mem_filter.mp (hS hv)).2.1
  have hprime : ∀ v ∈ S, (p v).primeFactors = v.image g := by
    intro v hv
    rw [show p v = ∏ q ∈ v.image g, q from (prod_image (f := id) (hinj v hv)).symm]
    exact Nat.primeFactors_prod (by rintro _ hq; obtain ⟨i, -, rfl⟩ := mem_image.mp hq; exact hg i)
  have hsq : ∀ v ∈ S, Squarefree (p v) := by
    intro v hv
    exact squarefree_prod_of_pairwise_isCoprime
      (fun i hi j hj hij => Nat.coprime_iff_isRelPrime.mp <|
        (Nat.coprime_primes (hg i) (hg j)).mpr (fun h => hij (hinj v hv hi hj h)))
      (fun i _ => (hg i).squarefree)
  obtain ⟨-, hcard', -⟩ := labeling_observation hk g hcard hU hinj
  have hp : Set.InjOn p (S : Set _) := by
    intro v hv t ht h
    have h' := congrArg Nat.primeFactors h
    rw [hprime v hv, hprime t ht] at h'
    exact (card_image_iff.mp (hcard'.trans hcard.symm)) hv ht h'
  refine hfree ⟨S.image p, ?_, (card_image_of_injOn hp).trans hcard,
    ∏ q ∈ U.image g, q, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp (hS hv)).2.2
  · intro _ ha _ hb hne
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
    obtain ⟨hsq', hpf⟩ := squarefree_lcm_primeFactors (hsq v hv) (hsq t ht)
    rw [hprime v hv, hprime t ht, ← image_union, hU v hv t ht (ne_of_apply_ne _ hne)] at hpf
    rw [← Nat.prod_primeFactors_of_squarefree hsq', hpf]

theorem not_hasEqualLcmTuple_div {k u : ℕ} (hu : 0 < u) {A : Finset ℕ}
    (hfree : ¬ HasEqualLcmTuple k A) (hdvd : ∀ a ∈ A, u ∣ a) :
    ¬ HasEqualLcmTuple k (A.image (· / u)) := by
  rintro ⟨S, hS, hcard, L, hL⟩
  refine hfree ⟨S.image (u * ·), ?_,
    (card_image_of_injOn (fun _ _ _ _ => Nat.mul_left_cancel hu)).trans hcard, u * L, ?_⟩
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (hS hq)
    rwa [Nat.mul_div_cancel' (hdvd b hb)]
  · intro _ ha _ hb hne
    obtain ⟨a, haS, rfl⟩ := mem_image.mp ha
    obtain ⟨b, hbS, rfl⟩ := mem_image.mp hb
    rw [Nat.lcm_mul_left, hL a haS b hbS (ne_of_apply_ne _ hne)]

/-! ### The inclusion–exclusion polynomial -/

private noncomputable def forbiddenTuples {m : ℕ} (k : ℕ) (V : Finset (Finset (Fin m))) :
    Finset (Finset (Finset (Fin m))) :=
  V.powerset.filter fun S =>
    S.card = k ∧ ∃ U, ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ∪ v = U

/-- The exponent contribution `b * w` when `b` clears the denominator of `w`. -/
noncomputable def weightNum (b : ℕ) (w : ℚ) : ℕ :=
  ⌊(b : ℚ) * w⌋₊

/-- Henriksson's Eq. (1) for binary vectors, with `D.biUnion id` the union of the
forbidden tuples in `D`. -/
noncomputable def polyP {m : ℕ} (k : ℕ) (V : Finset (Finset (Fin m)))
    (w : Finset (Fin m) → ℚ) (b : ℕ) : Polynomial ℤ :=
  ∑ D ∈ (forbiddenTuples k V).powerset,
    (-1) ^ D.card * X ^ (∑ v ∈ D.biUnion id, weightNum b (w v)) *
      ∏ v ∈ V \ D.biUnion id, (1 + X ^ weightNum b (w v))

private theorem sum_weight_extensions {α : Type*} [DecidableEq α] {U V : Finset α}
    (hUV : U ⊆ V) (n : α → ℕ) :
    (X : Polynomial ℤ) ^ (∑ v ∈ U, n v) * ∏ v ∈ V \ U, (1 + X ^ n v) =
      ∑ F ∈ V.powerset.filter (U ⊆ ·), X ^ (∑ v ∈ F, n v) := by
  rw [prod_one_add, mul_sum]
  simp_rw [prod_pow_eq_pow_sum, ← pow_add]
  have hdisj (T : Finset α) (hT : T ∈ (V \ U).powerset) : Disjoint U T :=
    disjoint_sdiff.mono_right (mem_powerset.mp hT)
  refine sum_nbij' (U ∪ ·) (· \ U) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    exact mem_filter.mpr
      ⟨mem_powerset.mpr (union_subset hUV ((mem_powerset.mp hT).trans sdiff_subset)),
        subset_union_left⟩
  · intro F hF
    exact mem_powerset.mpr (Finset.sdiff_subset_sdiff_left U (mem_powerset.mp (mem_filter.mp hF).1))
  · intro T hT
    rw [union_sdiff_left, Finset.sdiff_eq_self_iff_disjoint.mpr (hdisj T hT).symm]
  · exact fun F hF => union_sdiff_of_subset (mem_filter.mp hF).2
  · intro T hT
    rw [sum_union (hdisj T hT)]

/-- Inclusion–exclusion leaves one monomial per admissible subfamily. -/
theorem polyP_eq_sum_admissible {m : ℕ} (k : ℕ) (V : Finset (Finset (Fin m)))
    (w : Finset (Fin m) → ℚ) (b : ℕ) :
    polyP k V w b = ∑ F ∈ V.powerset.filter (fun F => ¬ HasEqualUnionTuple k F),
      X ^ (∑ v ∈ F, weightNum b (w v)) := by
  let B := forbiddenTuples k V
  let contained (F : Finset (Finset (Fin m))) := B.filter (· ⊆ F)
  let e (F : Finset (Finset (Fin m))) := ∑ v ∈ F, weightNum b (w v)
  have hsub {D} (hD : D ∈ B.powerset) : D.biUnion id ⊆ V :=
    biUnion_id_subset_iff_subset_powerset.mpr <|
      (mem_powerset.mp hD).trans (filter_subset _ _)
  have hforb (F) (hF : F ∈ V.powerset) :
      (contained F).Nonempty ↔ HasEqualUnionTuple k F := by
    constructor
    · rintro ⟨S, hS⟩
      obtain ⟨hSB, hSF⟩ := mem_filter.mp hS
      obtain ⟨-, hcard, hpair⟩ := mem_filter.mp hSB
      exact ⟨S, hSF, hcard, hpair⟩
    · rintro ⟨S, hSF, hcard, hpair⟩
      exact ⟨S, mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_powerset.mpr (hSF.trans (mem_powerset.mp hF)), hcard, hpair⟩,
          hSF⟩⟩
  calc
    polyP k V w b = ∑ D ∈ B.powerset,
        ∑ F ∈ V.powerset.filter (D.biUnion id ⊆ ·), (-1) ^ D.card * X ^ e F := by
      unfold polyP
      refine sum_congr rfl fun D hD => ?_
      rw [mul_assoc, sum_weight_extensions (hsub hD), mul_sum]
    _ = ∑ F ∈ V.powerset, ∑ D ∈ (contained F).powerset, (-1) ^ D.card * X ^ e F := by
      refine sum_comm' fun D F => ?_
      simp only [mem_filter, mem_powerset, biUnion_id_subset_iff_subset_powerset]
      constructor
      · rintro ⟨hb, hf, hd⟩
        exact ⟨fun S hS => mem_filter.mpr ⟨hb hS, mem_powerset.mp (hd hS)⟩, hf⟩
      · rintro ⟨hd, hf⟩
        exact ⟨fun S hS => (mem_filter.mp (hd hS)).1, hf,
          fun S hS => mem_powerset.mpr (mem_filter.mp (hd hS)).2⟩
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun F hF => ?_
      rw [← sum_mul]
      by_cases h : HasEqualUnionTuple k F
      · have hz := congrArg (C : ℤ →+* Polynomial ℤ)
          (sum_powerset_neg_one_pow_card_of_nonempty ((hforb F hF).mpr h))
        simp only [map_sum, map_pow, map_neg, map_one, map_zero] at hz
        simp [h, hz]
      · have he : contained F = ∅ := not_nonempty_iff_eq_empty.mp (mt (hforb F hF).mp h)
        simp [he, h, e]

theorem phiMax_eq_normalized_deg_poly {m k : ℕ} (V : Finset (Finset (Fin m)))
    (w : Finset (Fin m) → ℚ) {b : ℕ} (hb : 0 < b)
    (hw : ∀ v ∈ V, ∃ t : ℕ, 0 < t ∧ w v = (t : ℚ) / b) :
    phiMax k V w = ((polyP k V w b).natDegree : ℝ) / (b : ℝ) := by
  rw [polyP_eq_sum_admissible]
  by_cases hk : 1 ≤ k
  · obtain ⟨F, hF, hfree, hmax⟩ := exists_phiMax_attainer hk V w
    let e (F : Finset (Finset (Fin m))) := ∑ v ∈ F, weightNum b (w v)
    let good := V.powerset.filter (fun F => ¬ HasEqualUnionTuple k F)
    have hFg : F ∈ good := mem_filter.mpr ⟨mem_powerset.mpr hF, hfree⟩
    have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
    have hweight (G) (hG : G ⊆ V) : ∑ v ∈ G, (w v : ℝ) = (e G : ℝ) / (b : ℝ) := by
      simp only [e, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun v hv => ?_
      obtain ⟨t, -, ht⟩ := hw v (hG hv)
      have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
      simp [ht, weightNum, mul_div_cancel₀ _ hbQ]
    have hdegree : (∑ G ∈ good, (X : Polynomial ℤ) ^ e G).natDegree = e F := by
      apply le_antisymm
      · refine natDegree_sum_le_of_forall_le good _ fun G hG => ?_
        rw [natDegree_X_pow]
        obtain ⟨hGV, hGfree⟩ := mem_filter.mp hG
        have hle := sum_le_phiMax (w := w) (mem_powerset.mp hGV) hGfree
        rw [← hmax, hweight G (mem_powerset.mp hGV), hweight F hF] at hle
        exact_mod_cast (div_le_div_iff_of_pos_right hbR).mp hle
      · apply le_natDegree_of_ne_zero
        simp only [finsetSum_coeff, coeff_X_pow, sum_boole]
        have hpos : 0 < (good.filter (fun G => e F = e G)).card :=
          card_pos.mpr ⟨F, mem_filter.mpr ⟨hFg, rfl⟩⟩
        exact_mod_cast hpos.ne'
    rw [← hmax, hweight F hF, hdegree]
  · have hk0 : k = 0 := by omega
    subst k
    have hzero (F : Finset (Finset (Fin m))) : HasEqualUnionTuple 0 F :=
      ⟨∅, empty_subset _, rfl, ∅, by simp⟩
    simp [phiMax, hzero]

/-- Specialization of Eq. (1) (`phiMax_eq_normalized_deg_poly`) to Eq. (2) (`A k s`) for `s ≥ 1`,
using common denominator `b = (16 * s) ^ (4 * s)`. -/
theorem A_eq_normalized_deg_poly (k : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    A k s = ((polyP k (vecUniverse s) (vecWeight s) ((16 * s) ^ (4 * s))).natDegree : ℝ) /
      (((16 * s) ^ (4 * s) : ℕ) : ℝ) := by
  have hb : 0 < (16 * s) ^ (4 * s) := pow_pos (by omega) _
  refine phiMax_eq_normalized_deg_poly (vecUniverse s) (vecWeight s) hb fun v hv => ?_
  have hcard : v.card ≤ 4 * s := (mem_filter.mp hv).2
  refine ⟨(16 * s) ^ (4 * s - v.card), pow_pos (by omega) _, ?_⟩
  unfold vecWeight
  have h16 : (16 * (s : ℚ)) ≠ 0 := by positivity
  rw [inv_pow, eq_div_iff (by positivity : (((16 * s) ^ (4 * s) : ℕ) : ℚ) ≠ 0)]
  push_cast
  rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h16), ← pow_add, Nat.add_sub_of_le hcard]

end Erdos856
