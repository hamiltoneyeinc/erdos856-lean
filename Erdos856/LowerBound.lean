import Erdos856.Labeling
import Erdos856.Mertens

open Finset Filter Real
open scoped Classical Nat

namespace Erdos856

set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

private noncomputable def cutoff (N : ℕ) : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / 100)⌋₊
private noncomputable def largePrimes (N : ℕ) : Finset ℕ := (Icc 1001 (cutoff N)).filter Nat.Prime
private noncomputable def primeMass (N : ℕ) : ℝ := ∑ p ∈ largePrimes N, (p : ℝ)⁻¹

private theorem log_cutoff_bounds :
    ∀ᶠ N : ℕ in atTop, 0 < log (N : ℝ) ∧
      log (N : ℝ) / 200 ≤ log (cutoff N : ℝ) ∧
      log (cutoff N : ℝ) ≤ log (N : ℝ) / 100 := by
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (200 * log 2), eventually_ge_atTop (1 : ℕ)]
    with N hL hN
  change 200 * log 2 ≤ log (N : ℝ) at hL
  let x := (N : ℝ) ^ ((1 : ℝ) / 100)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hx : 0 < x := by positivity
  have hxlog : log x = log (N : ℝ) / 100 := by rw [log_rpow hN']; ring
  have h₂ : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hlarge : 2 ≤ x := (log_le_log_iff (by norm_num) hx).mp (by linarith)
  have hf : x / 2 ≤ (cutoff N : ℝ) := by
    have := Nat.lt_floor_add_one x
    change x / 2 ≤ (⌊x⌋₊ : ℝ)
    linarith
  have hlog := log_le_log (show 0 < x / 2 by positivity) hf
  rw [log_div hx.ne' (by norm_num), hxlog] at hlog
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← hxlog]
  exact log_le_log ((show 0 < x / 2 by positivity).trans_le hf) (Nat.floor_le hx.le)

private theorem prime_bounds :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, 0 < log (N : ℝ) ∧
      |primeMass N - (scaleN N : ℝ)| ≤ D ∧ 2 * D ≤ (scaleN N : ℝ) ∧
      ∑ p ∈ largePrimes N, log (p : ℝ) / p ≤ log (N : ℝ) / 50 := by
  obtain ⟨C₁, h₁, hfirst⟩ := mertens_first_bounded
  obtain ⟨C₂, h₂, hsecond⟩ := mertens_second_bounded
  obtain ⟨C₃, h₃, hscale⟩ := scaleN_sub_log_log_bounded
  let small := ∑ p ∈ (Icc 1 1000).filter Nat.Prime, (p : ℝ)⁻¹
  let D := C₂ + C₃ + log 200 + small
  have hsmall : 0 ≤ small := sum_nonneg fun _ _ => by positivity
  have h200 : 0 < log (200 : ℝ) := log_pos (by norm_num)
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨D, by dsimp [D]; linarith, ?_⟩
  filter_upwards [log_cutoff_bounds, eventually_ge_atTop (3 : ℕ),
    ht.eventually_ge_atTop (200 * max C₁ (log 1000)),
    (tendsto_log_atTop.comp ht).eventually_ge_atTop (2 * D + C₃)] with N hcut hN hL hlarge
  change 200 * max C₁ (log 1000) ≤ log (N : ℝ) at hL
  change 2 * D + C₃ ≤ log (log (N : ℝ)) at hlarge
  obtain ⟨hpos, hlo, hhi⟩ := hcut
  have hC : C₁ ≤ log (cutoff N : ℝ) := by linarith [le_max_left C₁ (log 1000)]
  have hM : 1000 ≤ cutoff N := by
    have hlog : log (1000 : ℝ) ≤ log (cutoff N : ℝ) := by
      linarith [le_max_right C₁ (log 1000)]
    have hp : 0 < (cutoff N : ℝ) := by
      by_contra! h
      rw [le_antisymm h (Nat.cast_nonneg _), log_zero] at hC
      linarith
    exact_mod_cast (log_le_log_iff (by norm_num) hp).mp hlog
  have hsub : largePrimes N ⊆ (Icc 1 (cutoff N)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hp).1; omega,
      (mem_Icc.mp hp).2⟩, hpr⟩
  let P₀ := (Icc 1 1000).filter Nat.Prime
  have hunion : P₀ ∪ largePrimes N = (Icc 1 (cutoff N)).filter Nat.Prime := by
    ext p
    simp only [P₀, largePrimes, mem_union, mem_filter, mem_Icc]
    by_cases hp : p.Prime <;> simp only [hp, and_true, and_false, or_false]
    omega
  have hsplit : small + primeMass N = ∑ p ∈ (Icc 1 (cutoff N)).filter Nat.Prime,
      (p : ℝ)⁻¹ := by
    change (∑ p ∈ P₀, (p : ℝ)⁻¹) + (∑ p ∈ largePrimes N, (p : ℝ)⁻¹) = _
    rw [← sum_union, hunion]
    · simp only [P₀, largePrimes, disjoint_left, mem_filter, mem_Icc]
      omega
  have hdiff : |log (log (cutoff N : ℝ)) - log (log (N : ℝ))| ≤ log 200 := by
    have hlow := log_le_log (show 0 < log (N : ℝ) / 200 by positivity) hlo
    rw [log_div hpos.ne' (by norm_num)] at hlow
    have hu := log_le_log (h₁.trans_le hC)
      (hhi.trans (by linarith : log (N : ℝ) / 100 ≤ log (N : ℝ)))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsec := abs_le.mp (hsecond (cutoff N) (by omega))
  simp only [one_div] at hsec
  rw [← hsplit] at hsec
  have hsc := abs_le.mp (hscale N hN)
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hdiff
  refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩, by linarith [hsc.1], ?_⟩
  · dsimp [D]; linarith only [hsec.1, hsc.2, hdlo]
  · dsimp [D]; linarith only [hsec.2, hsc.1, hdhi, hsmall]
  calc
    _ ≤ ∑ p ∈ (Icc 1 (cutoff N)).filter Nat.Prime, log (p : ℝ) / p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        div_nonneg (log_natCast_nonneg p) (by positivity)
    _ ≤ log (N : ℝ) / 50 := by
      linarith [(abs_le.mp (hfirst (cutoff N) (by omega))).2]

private theorem scale_ratio {s j : ℕ} {l D : ℝ} (hs : 0 < (s : ℝ)) (hD : 0 ≤ D)
    (hsD : 2 * D ≤ s) (hclose : (s : ℝ) - D ≤ l) (hj : j ≤ 4 * s) :
    exp (-8 * D) ≤ (l / (s : ℝ)) ^ j := by
  let x := D / (s : ℝ)
  have hx : 0 ≤ x := by positivity
  have hx' : x ≤ 1 / 2 := (div_le_iff₀ hs).mpr (by linarith)
  have he : exp (-(2 * x)) ≤ 1 - x := by
    rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (2 * x))
      (show 0 ≤ 1 - x by linarith)
    nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]
  have hr : 1 - x ≤ l / (s : ℝ) := by
    dsimp [x]
    rw [← div_self hs.ne', ← sub_div]
    exact div_le_div_of_nonneg_right hclose hs.le
  have hj' : (j : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hj
  calc
    _ ≤ exp (j * -(2 * x)) := by
      apply exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hj' (show 0 ≤ 2 * x by positivity)
      have hsx : (s : ℝ) * x = D := by dsimp [x]; field_simp
      calc
        -8 * D = -(4 * (s : ℝ) * (2 * x)) := by linear_combination 8 * hsx
        _ ≤ _ := by linarith only [h]
    _ = (exp (-(2 * x))) ^ j := exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (he.trans hr) _

/-! ### Finite product weights -/

private noncomputable def mass {ι α : Type*} [Fintype ι] (w : α → ℝ) (t : ι → α) : ℝ :=
  ∏ i, w (t i)

private theorem total_mass {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (w : α → ℝ) (hw : ∑ a, w a = 1) : ∑ t : ι → α, mass w t = 1 := by
  classical
  have he : (Fintype.piFinset fun _ : ι => (univ : Finset α)) = univ := by ext; simp
  simp only [← he, mass, sum_prod_piFinset]
  simp only [hw, prod_const_one]

private theorem pin_mass {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (w : α → ℝ) (hw : ∑ a, w a = 1) (S : Finset ι) (u : S → α) :
    ∑ t ∈ univ.filter (fun t : ι → α => ∀ i : S, t i = u i), mass w t =
      ∏ i : S, w (u i) := by
  classical
  let B (i : ι) : Finset α := if hi : i ∈ S then {u ⟨i, hi⟩} else univ
  have he : Fintype.piFinset B = univ.filter (fun t : ι → α => ∀ i : S, t i = u i) := by
    ext t
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
    constructor
    · intro h i
      simpa [B, i.property] using h i
    · intro h i
      by_cases hi : i ∈ S
      · simpa [B, hi] using h ⟨i, hi⟩
      · simp [B, hi]
  simp only [← he, mass, ← prod_univ_sum]
  calc
    _ = ∏ i, if hi : i ∈ S then w (u ⟨i, hi⟩) else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [B, hi, hw]
    _ = _ := by rw [univ_eq_attach, prod_attach_eq_prod_dite]

private theorem image_mass {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α] (w : α → ℝ)
    (hw : ∑ a, w a = 1) (S : Finset ι) (Q : Finset α) (hcard : S.card = Q.card) :
    ∑ t ∈ univ.filter (fun t : ι → α => Set.InjOn t (S : Set ι) ∧ S.image t = Q), mass w t =
      (S.card ! : ℝ) * ∏ a ∈ Q, w a := by
  classical
  let B (e : S ≃ Q) := univ.filter (fun t : ι → α => ∀ i : S, t i = e i)
  have hB (e : S ≃ Q) (t : ι → α) : t ∈ B e ↔ ∀ i : S, t i = e i := by simp [B]
  have hdisj : ((univ : Finset (S ≃ Q)) : Set (S ≃ Q)).PairwiseDisjoint B := by
    intro e _ e' _ hne
    exact disjoint_left.mpr fun t ht ht' => hne (Equiv.ext fun i =>
      Subtype.ext (((hB e t).mp ht i).symm.trans ((hB e' t).mp ht' i)))
  have hcover : (univ : Finset (S ≃ Q)).biUnion B =
      univ.filter (fun t : ι → α => Set.InjOn t (S : Set ι) ∧ S.image t = Q) := by
    ext t
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, hB]
    constructor
    · rintro ⟨e, he⟩
      refine ⟨fun i hi j hj hij => congrArg Subtype.val
        (e.injective (Subtype.ext ((he ⟨i, hi⟩).symm.trans (hij.trans (he ⟨j, hj⟩))))), ?_⟩
      ext a
      simp only [mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [he ⟨i, hi⟩]
        exact (e ⟨i, hi⟩).property
      · intro ha
        let i := e.symm ⟨a, ha⟩
        exact ⟨i, i.property, (he i).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
    · rintro ⟨hinj, himg⟩
      have hset : t '' (S : Set ι) = (Q : Set α) := by rw [← coe_image, himg]
      have hb : Set.BijOn t (S : Set ι) (Q : Set α) :=
        ⟨hset ▸ Set.mapsTo_image _ _, hinj, hset ▸ Set.surjOn_image _ _⟩
      exact ⟨hb.equiv t, fun _ => rfl⟩
  rw [← hcover, sum_biUnion hdisj]
  have hm (e : S ≃ Q) : ∑ t ∈ B e, mass w t = ∏ a ∈ Q, w a := by
    dsimp only [B]
    rw [pin_mass w hw S, ← prod_coe_sort Q w]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  simp only [hm, sum_const, nsmul_eq_mul, card_univ]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simpa using hcard) : S ≃ Q), Fintype.card_coe]

private theorem pin_const_mass {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (w : α → ℝ) (hw : ∑ a, w a = 1) (S : Finset ι) (p : α) :
    ∑ t ∈ univ.filter (fun t : ι → α => ∀ i ∈ S, t i = p), mass w t = (w p) ^ S.card := by
  classical
  simpa only [Subtype.forall, prod_const, card_univ, Fintype.card_coe] using
    pin_mass w hw S (fun _ => p)

private theorem coordinate_sum {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (w : α → ℝ) (hw : ∑ a, w a = 1) (i : ι) (g : α → ℝ) :
    ∑ t : ι → α, mass w t * g (t i) = ∑ p, w p * g p := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun t : ι → α => t i)
    (t := univ) (fun _ _ => mem_univ _) (fun t => mass w t * g (t i))]
  refine sum_congr rfl fun p _ => ?_
  calc
    _ = ∑ t ∈ univ.filter (fun t : ι → α => t i = p), mass w t * g p :=
      sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
    _ = _ := by
      rw [← sum_mul]
      simpa only [mem_singleton, forall_eq, card_singleton, pow_one]
        using congrArg (· * g p) (pin_const_mass w hw {i} p)

private theorem pair_collision {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (w : α → ℝ) (hw : ∑ a, w a = 1) {a b : ι} (hab : a ≠ b) :
    ∑ t ∈ univ.filter (fun t : ι → α => t a = t b), mass w t = ∑ p, (w p) ^ 2 := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun t : ι → α => t a)
    (t := univ) (fun _ _ => mem_univ _) (mass w)]
  refine sum_congr rfl fun p _ => ?_
  have hfilter : ((univ.filter fun t : ι → α => t a = t b).filter fun t => t a = p) =
      univ.filter (fun t : ι → α => ∀ i ∈ ({a, b} : Finset ι), t i = p) := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun h => ⟨h.2, h.1.symm.trans h.2⟩, fun h => ⟨h.1.trans h.2.symm, h.1⟩⟩
  rw [hfilter, pin_const_mass w hw, card_pair hab]

private theorem collision_mass {α : Type*} [Fintype α] [DecidableEq α] {j : ℕ} (w : α → ℝ)
    (hw : ∑ a, w a = 1) (hw₀ : ∀ a, 0 ≤ w a) :
    ∑ t ∈ univ.filter (fun t : Fin j → α => ¬ Function.Injective t), mass w t ≤
      ((j : ℝ) ^ 2 / 2) * ∑ p, (w p) ^ 2 := by
  classical
  let B := (univ : Finset (Fin j × Fin j)).filter (fun a => a.1 < a.2)
  have hnon (t : Fin j → α) : 0 ≤ mass w t := prod_nonneg fun _ _ => hw₀ _
  calc
    _ ≤ ∑ t : Fin j → α, ∑ a ∈ B, if t a.1 = t a.2 then mass w t else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun t _ => ?_
      by_cases ht : Function.Injective t
      · simpa only [ht, not_true_eq_false, if_false] using
          (sum_nonneg fun a (_ : a ∈ B) => ite_nonneg (hnon t) le_rfl)
      · obtain ⟨a, b, he, hn⟩ := Function.not_injective_iff.mp ht
        have hpair : ∃ q ∈ B, t q.1 = t q.2 := by
          rcases lt_or_gt_of_ne hn with h | h
          · exact ⟨(a, b), by simp [B, h], he⟩
          · exact ⟨(b, a), by simp [B, h], he.symm⟩
        obtain ⟨q, hq, heq⟩ := hpair
        simp only [ht, not_false_eq_true, if_true]
        exact (if_pos heq).ge.trans
          (single_le_sum (f := fun a => if t a.1 = t a.2 then mass w t else 0)
            (fun _ _ => ite_nonneg (hnon t) le_rfl) hq)
    _ = (B.card : ℝ) * ∑ p, (w p) ^ 2 := by
      rw [sum_comm]
      simp_rw [← sum_filter]
      calc
        _ = ∑ _a ∈ B, ∑ p, (w p) ^ 2 :=
          sum_congr rfl fun _ ha => pair_collision w hw (ne_of_lt (mem_filter.mp ha).2)
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
      let B' := B.map (Equiv.prodComm (Fin j) (Fin j)).toEmbedding
      have hd : Disjoint B B' := by
        refine disjoint_left.mpr fun x hx hx' => ?_
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hx'
        exact (lt_asymm (mem_filter.mp hy).2) (mem_filter.mp hx).2
      have hb := card_le_univ (B ∪ B')
      rw [card_union_of_disjoint hd, show B'.card = B.card from card_map _,
        Fintype.card_prod, Fintype.card_fin] at hb
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      exact_mod_cast (show B.card * 2 ≤ j ^ 2 by simpa only [Nat.mul_two, pow_two] using hb)

/-! ### Squarefree products of the truncated primes -/

private noncomputable def eligible (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun n => Squarefree n ∧ n.primeFactors ⊆ largePrimes N

private noncomputable def slice (N j : ℕ) : Finset ℕ :=
  (eligible N).filter fun n => n.primeFactors.card = j

private noncomputable def support (P S : Finset ℕ) : Finset P :=
  univ.filter fun p : P => (p : ℕ) ∈ S

private theorem support_image {P S : Finset ℕ} (h : S ⊆ P) :
    (support P S).image Subtype.val = S := by
  ext p
  constructor
  · rintro hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hq).2
  · exact fun hp => mem_image.mpr ⟨⟨p, h hp⟩, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩

private theorem support_card {P S : Finset ℕ} (h : S ⊆ P) :
    (support P S).card = S.card := by
  rw [← card_image_of_injective _ Subtype.val_injective, support_image h]

private theorem largePrime_prime {N : ℕ} (p : largePrimes N) : (p : ℕ).Prime :=
  (mem_filter.mp p.property).2

private theorem slice_mass {N j : ℕ} (hj : j ≤ 4 * scaleN N) (hlog : 0 < log (N : ℝ))
    (hl : 0 < primeMass N) (hhalf : (scaleN N : ℝ) / 2 ≤ primeMass N)
    (hfirst : ∑ p ∈ largePrimes N, log (p : ℝ) / p ≤ log (N : ℝ) / 50) :
    (1 / 2 : ℝ) * (primeMass N ^ j / (j ! : ℝ)) ≤ ∑ n ∈ slice N j, (n : ℝ)⁻¹ := by
  classical
  let P := largePrimes N
  let l := primeMass N
  let w (p : P) := ((p : ℕ) : ℝ)⁻¹ / l
  let b (t : Fin j → P) := ∏ i, (t i : ℕ)
  let L (t : Fin j → P) := ∑ i, log ((t i : ℕ) : ℝ)
  have hw : ∑ p, w p = 1 := by
    rw [show (∑ p, w p) = (∑ p : P, ((p : ℕ) : ℝ)⁻¹) / l by simp only [w, sum_div],
      sum_coe_sort P (fun p : ℕ => (p : ℝ)⁻¹)]
    exact div_self hl.ne'
  have hw₀ (p : P) : 0 ≤ w p := div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hl.le
  have hnon (t : Fin j → P) : 0 ≤ mass w t := prod_nonneg fun _ _ => hw₀ _
  have ht : ∑ t : Fin j → P, mass w t = 1 := total_mass (ι := Fin j) w hw
  have hjl : (j : ℝ) ≤ 8 * l := by
    have hj' : (j : ℝ) ≤ 4 * (scaleN N : ℝ) := by exact_mod_cast hj
    dsimp [l]
    linarith
  let C := univ.filter fun t : Fin j → P => ¬ Function.Injective t
  let O := univ.filter fun t : Fin j → P => N < b t
  have hC : ∑ t ∈ C, mass w t ≤ (1 : ℝ) / 10 := by
    have hsq : ∑ p, (w p) ^ 2 ≤ (1 / 1000 : ℝ) / l ^ 2 := by
      simp only [w, div_pow, inv_pow, ← sum_div,
        sum_coe_sort P (fun p : ℕ => ((p : ℝ) ^ 2)⁻¹)]
      exact div_le_div_of_nonneg_right
        (by simpa only [P, largePrimes, one_div] using prime_recip_sq_tail (cutoff N))
        (sq_nonneg l)
    calc
      _ ≤ ((j : ℝ) ^ 2 / 2) * ∑ p, (w p) ^ 2 := collision_mass w hw hw₀
      _ ≤ ((8 * l) ^ 2 / 2) * ((1 / 1000) / l ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg j) hjl 2)
          (by norm_num)) hsq (sum_nonneg fun _ _ => sq_nonneg _)
          (div_nonneg (sq_nonneg _) (by norm_num))
      _ = (32 / 1000 : ℝ) * (l ^ 2 / l ^ 2) := by ring
      _ ≤ _ := by rw [div_self (pow_ne_zero _ hl.ne')]; norm_num
  have hLog (t : Fin j → P) : log (b t : ℝ) = L t := by
    dsimp only [b, L]
    rw [Nat.cast_prod, log_prod fun i _ =>
      Nat.cast_ne_zero.mpr (largePrime_prime (t i)).ne_zero]
  have hL₀ (t : Fin j → P) : 0 ≤ L t :=
    sum_nonneg fun _ _ => log_natCast_nonneg _
  have hmoment : ∑ t : Fin j → P, mass w t * L t =
      (j : ℝ) * ((∑ p ∈ P, log (p : ℝ) / p) / l) := by
    simp only [L, mul_sum]
    rw [sum_comm]
    have hcoord (i : Fin j) : (∑ t : Fin j → P, mass w t * log ((t i : ℕ) : ℝ)) =
        ∑ p : P, w p * log ((p : ℕ) : ℝ) := coordinate_sum w hw i (fun p => log ((p : ℕ) : ℝ))
    have he : (∑ p : P, w p * log ((p : ℕ) : ℝ)) = (∑ p ∈ P, log (p : ℝ) / p) / l := by
      rw [← sum_coe_sort P (fun p : ℕ => log (p : ℝ) / p), sum_div]
      refine sum_congr rfl fun p _ => ?_
      dsimp [w]
      rw [div_mul_eq_mul_div, div_eq_mul_inv (log _), mul_comm ((_ : ℝ)⁻¹)]
    rw [sum_congr rfl (fun i _ => (hcoord i).trans he), sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hO : ∑ t ∈ O, mass w t ≤ (4 : ℝ) / 25 := by
    calc
      _ ≤ ∑ t ∈ O, mass w t * L t / log (N : ℝ) := by
        refine sum_le_sum fun t ht' => (le_div_iff₀ hlog).mpr ?_
        have hNb : (N : ℝ) ≤ b t := by exact_mod_cast (mem_filter.mp ht').2.le
        have hN : 0 < (N : ℝ) :=
          lt_of_le_of_ne (Nat.cast_nonneg _) (fun h => by rw [← h, log_zero] at hlog; exact hlog.false)
        exact mul_le_mul_of_nonneg_left ((log_le_log hN hNb).trans_eq (hLog t)) (hnon t)
      _ ≤ (∑ t : Fin j → P, mass w t * L t) / log (N : ℝ) := by
        rw [sum_div]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ =>
          div_nonneg (mul_nonneg (hnon t) (hL₀ t)) hlog.le
      _ ≤ _ := by
        rw [hmoment, ← mul_div_assoc, div_le_iff₀ hlog, div_le_iff₀ hl]
        have h₀ : 0 ≤ ∑ p ∈ P, log (p : ℝ) / p :=
          sum_nonneg fun p _ => div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)
        have hle := mul_le_mul hjl hfirst h₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hl.le)
        linarith only [hle]
  let G := univ.filter fun t : Fin j → P => Function.Injective t ∧ b t ≤ N
  have hG : (1 / 2 : ℝ) ≤ ∑ t ∈ G, mass w t := by
    have hle : (∑ t : Fin j → P, mass w t) ≤
        (∑ t ∈ G, mass w t) + (∑ t ∈ C, mass w t) + ∑ t ∈ O, mass w t := by
      simp only [G, C, O, sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      by_cases hi : Function.Injective t <;> by_cases hb : b t ≤ N <;>
        simp [hi, hb, show (N < b t) ↔ ¬ b t ≤ N from not_le.symm, hnon t]
    linarith only [hle, ht, hC, hO]
  have hspec (t : Fin j → P) (hi : Function.Injective t) :
      Squarefree (b t) ∧ (b t).primeFactors = univ.image (fun i => (t i : ℕ)) := by
    have hinj : Function.Injective (fun i => (t i : ℕ)) := Subtype.val_injective.comp hi
    refine ⟨squarefree_prod_of_pairwise_isCoprime (fun a _ d _ had => ?_)
      (fun i _ => (largePrime_prime (t i)).squarefree), ?_⟩
    · exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (largePrime_prime (t a))
        (largePrime_prime (t d))).mpr (hinj.ne had))
    · dsimp only [b]
      rw [← prod_image (f := fun p : ℕ => p) hinj.injOn]
      exact Nat.primeFactors_prod fun _ hp => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        exact largePrime_prime (t i)
  have hto (t) (ht' : t ∈ G) : b t ∈ slice N j := by
    obtain ⟨hi, hle⟩ := (mem_filter.mp ht').2
    obtain ⟨hsq, hpf⟩ := hspec t hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero, hle⟩,
      hsq, ?_⟩, ?_⟩
    · rw [hpf]
      rintro _ hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact (t i).property
    · have hti : Function.Injective (fun i => (t i : ℕ)) := Subtype.val_injective.comp hi
      rw [hpf, card_image_of_injective _ hti, card_univ, Fintype.card_fin]
  have hfiber (n) (hn : n ∈ slice N j) :
      ∑ t ∈ G.filter (fun t => b t = n), mass w t = (j ! : ℝ) * ((n : ℝ)⁻¹ / l ^ j) := by
    obtain ⟨hn₀, hcard⟩ := mem_filter.mp hn
    obtain ⟨_, hsq, hsub⟩ := mem_filter.mp hn₀
    let Q := support P n.primeFactors
    have hQ : Q.image Subtype.val = n.primeFactors := support_image hsub
    have hQc : Q.card = j := (support_card hsub).trans hcard
    have himage (t : Fin j → P) :
        univ.image t = Q ↔ univ.image (fun i => (t i : ℕ)) = n.primeFactors := by
      change univ.image t = Q ↔ univ.image (Subtype.val ∘ t) = n.primeFactors
      rw [← hQ, ← image_image, (image_injective Subtype.val_injective).eq_iff]
    have hfilter : G.filter (fun t => b t = n) = univ.filter
        (fun t : Fin j → P => Set.InjOn t (↑(univ : Finset (Fin j))) ∧ univ.image t = Q) := by
      ext t
      simp only [G, mem_filter, mem_univ, true_and, coe_univ, Set.injOn_univ, himage]
      constructor
      · rintro ⟨⟨hi, _⟩, he⟩
        exact ⟨hi, (hspec t hi).2.symm.trans (congrArg Nat.primeFactors he)⟩
      · rintro ⟨hi, he⟩
        obtain ⟨hst, hpf⟩ := hspec t hi
        have heq := (squarefree_eq_iff_primeFactors_eq hst hsq).mpr (hpf.trans he)
        exact ⟨⟨hi, heq ▸ (mem_Icc.mp (mem_filter.mp hn₀).1).2⟩, heq⟩
    rw [hfilter, image_mass w hw _ Q (by simpa only [card_univ, Fintype.card_fin] using hQc.symm),
      card_univ, Fintype.card_fin]
    simp only [w, prod_div_distrib, prod_const, hQc, prod_inv_distrib]
    have hp : (∏ p ∈ Q, (p : ℕ)) = n := calc
      _ = ∏ p ∈ Q.image Subtype.val, p :=
        (prod_image (f := fun p : ℕ => p) Subtype.val_injective.injOn).symm
      _ = n := by rw [hQ, Nat.prod_primeFactors_of_squarefree hsq]
    rw [← Nat.cast_prod, hp]
  have he : (∑ t ∈ G, mass w t) =
      (j ! : ℝ) / l ^ j * ∑ n ∈ slice N j, (n : ℝ)⁻¹ := by
    rw [← sum_fiberwise_of_maps_to hto (mass w), mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [hfiber n hn]
    ring
  rw [he] at hG
  have hj₀ : 0 < (j ! : ℝ) := by exact_mod_cast j.factorial_pos
  rw [← mul_div_assoc, div_le_iff₀ hj₀]
  apply (le_div_iff₀ (pow_pos hl j)).mp
  exact hG.trans_eq (by ring)

private theorem coloring_mass {N s k : ℕ} (hs : 0 < s) (hk : 3 ≤ k)
    {F : Finset (Finset (Fin (16 * s ^ 2)))} (hfree : ¬ HasEqualUnionTuple k F) :
    (∑ v ∈ F, ((v.card ! : ℝ) / (16 * s ^ 2 : ℕ) ^ v.card) *
      ∑ n ∈ slice N v.card, (n : ℝ)⁻¹) ≤ f k N := by
  classical
  let m := 16 * s ^ 2
  let P := largePrimes N
  let S (n : ℕ) := support P n.primeFactors
  let I (c : P → Fin m) (n : ℕ) := (S n).image c
  let inj (c : P → Fin m) (n : ℕ) := Set.InjOn c (S n : Set P)
  let X (c : P → Fin m) := (eligible N).filter fun n => inj c n ∧ I c n ∈ F
  let w (_ : Fin m) := (m : ℝ)⁻¹
  have hm : 0 < m := by dsimp [m]; positivity
  have wm : ∑ p, w p = 1 := by simp [w, Nat.cast_ne_zero.mpr hm.ne']
  have hnon (c : P → Fin m) : 0 ≤ mass w c := prod_nonneg fun _ _ => by dsimp [w]; positivity
  have hsub (n) (hn : n ∈ eligible N) : n.primeFactors ⊆ P := (mem_filter.mp hn).2.2
  have hX (c : P → Fin m) : ∑ n ∈ X c, (n : ℝ)⁻¹ ≤ f k N := by
    let c' (p : ℕ) : Fin m := if hp : p ∈ P then c ⟨p, hp⟩ else ⟨0, hm⟩
    have hc (p : P) : c' p = c p := dif_pos p.property
    have he (n) (hn : n ∈ X c) : n.primeFactors = (S n).image Subtype.val :=
      (support_image (hsub n (mem_filter.mp hn).1)).symm
    refine sum_le_f (fun n hn => (mem_filter.mp (mem_filter.mp hn).1).1)
      (not_hasEqualLcmTuple_of_primeFactors_image hk c' hfree
        (fun n hn => (mem_filter.mp (mem_filter.mp hn).1).2.1) ?_ ?_)
    · intro n hn x hx y hy hxy
      change x ∈ n.primeFactors at hx
      change y ∈ n.primeFactors at hy
      rw [he n hn] at hx hy
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
      rw [hc p, hc q] at hxy
      exact congrArg Subtype.val ((mem_filter.mp hn).2.1 hp hq hxy)
    · intro n hn
      have hI : n.primeFactors.image c' = I c n := by
        rw [he n hn]
        dsimp only [I]
        ext x
        constructor
        · intro hx
          obtain ⟨p, hp, hpx⟩ := mem_image.mp hx
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
          exact mem_image.mpr ⟨q, hq, (hc q).symm.trans hpx⟩
        · intro hx
          obtain ⟨q, hq, hqx⟩ := mem_image.mp hx
          exact mem_image.mpr ⟨q, mem_image_of_mem Subtype.val hq, (hc q).trans hqx⟩
      exact hI ▸ (mem_filter.mp hn).2.2
  have hfib (c : P → Fin m) (v) (hv : v ∈ F) :
      (X c).filter (fun n => I c n = v) =
        (slice N v.card).filter (fun n => inj c n ∧ I c n = v) := by
    ext n
    simp only [X, slice, mem_filter]
    constructor
    · rintro ⟨⟨hn, hi, _⟩, he⟩
      have hcard : (I c n).card = n.primeFactors.card :=
        (card_image_of_injOn hi).trans (support_card (hsub n hn))
      exact ⟨⟨hn, hcard.symm.trans (congrArg card he)⟩, hi, he⟩
    · rintro ⟨⟨hn, _⟩, hi, rfl⟩
      exact ⟨⟨hn, hi, hv⟩, rfl⟩
  have hsplit (c : P → Fin m) : ∑ n ∈ X c, (n : ℝ)⁻¹ =
      ∑ v ∈ F, ∑ n ∈ slice N v.card, if inj c n ∧ I c n = v then (n : ℝ)⁻¹ else 0 := by
    rw [← sum_fiberwise_of_maps_to (g := I c) (t := F)
      (fun _ hn => (mem_filter.mp hn).2.2) (fun n => (n : ℝ)⁻¹)]
    exact sum_congr rfl fun v hv => by rw [hfib c v hv, sum_filter]
  have hhit (v : Finset (Fin m)) (n) (hn : n ∈ slice N v.card) :
      ∑ c ∈ univ.filter (fun c : P → Fin m => inj c n ∧ I c n = v), mass w c =
        (v.card ! : ℝ) / (m : ℝ) ^ v.card := by
    obtain ⟨hn, hj⟩ := mem_filter.mp hn
    have hc : (S n).card = v.card := (support_card (hsub n hn)).trans hj
    change (∑ c ∈ univ.filter (fun c : P → Fin m =>
      Set.InjOn c (S n : Set P) ∧ (S n).image c = v), mass w c) = _
    rw [image_mass w wm _ v hc, hc]
    simp only [w, prod_const, inv_pow, div_eq_mul_inv]
  calc
    _ = ∑ c : P → Fin m, mass w c * ∑ n ∈ X c, (n : ℝ)⁻¹ := by
      simp_rw [hsplit, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun v hv => ?_
      rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      change ((v.card ! : ℝ) / (m : ℝ) ^ v.card) * (n : ℝ)⁻¹ = _
      rw [← hhit v n hn, sum_mul, sum_filter]
      exact sum_congr rfl fun c _ => by
        by_cases h : inj c n ∧ I c n = v <;> simp [h]
    _ ≤ ∑ c : P → Fin m, mass w c * f k N :=
      sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hX c) (hnon c)
    _ = f k N := by rw [← sum_mul, total_mass (ι := P) w wm, one_mul]

/-- The lower bound has an absolute constant and a threshold independent of `k`. -/
theorem erdos_856_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ k : ℕ, 3 ≤ k →
      c * erdos_856.answer k N ≤ f k N := by
  obtain ⟨D, hD, hN⟩ := prime_bounds
  refine ⟨(1 / 2) * exp (-8 * D), by positivity, ?_⟩
  filter_upwards [hN] with N h k hk
  obtain ⟨hlog, hclose, hsD, hfirst⟩ := h
  let s := scaleN N
  let m := 16 * s ^ 2
  let l := primeMass N
  have hs : 0 < s := lt_of_lt_of_le (by decide : 0 < 2) (le_max_left _ _)
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
  have hlower : (s : ℝ) - D ≤ l := by
    have := (abs_le.mp hclose).1
    change -D ≤ l - (s : ℝ) at this
    linarith
  have hhalf : (s : ℝ) / 2 ≤ l := by change 2 * D ≤ (s : ℝ) at hsD; linarith
  have hl : 0 < l := (half_pos hs').trans_le hhalf
  obtain ⟨F, hF, hfree, hmax⟩ := exists_phiMax_attainer (show 1 ≤ k by omega)
    (vecUniverse s) (vecWeight s)
  change ((1 / 2) * exp (-8 * D)) * A k s ≤ _
  rw [A, ← hmax, mul_sum]
  refine le_trans (sum_le_sum fun v hv => ?_) (coloring_mass hs hk hfree)
  let j := v.card
  have hj : j ≤ 4 * s := (mem_filter.mp (hF hv)).2
  have hj₀ : 0 < (j ! : ℝ) := by exact_mod_cast j.factorial_pos
  have hweight : (vecWeight s v : ℝ) = ((16 * (s : ℝ))⁻¹) ^ j := by simp [vecWeight, j]
  have hratio := scale_ratio hs' hD.le hsD hlower hj
  change ((1 / 2) * exp (-8 * D)) * (vecWeight s v : ℝ) ≤
    ((j ! : ℝ) / (m : ℝ) ^ j) * ∑ n ∈ slice N j, (n : ℝ)⁻¹
  calc
    _ ≤ (1 / 2 : ℝ) * ((l / s) ^ j * (vecWeight s v : ℝ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio
        (by rw [hweight]; positivity)) (by norm_num)
    _ = (1 / 2 : ℝ) * (l / (m : ℝ)) ^ j := by
      rw [hweight, ← mul_pow]
      have he : l / (s : ℝ) * (16 * (s : ℝ))⁻¹ = l / (m : ℝ) := by
        simp only [m, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp
      rw [he]
    _ = ((j ! : ℝ) / (m : ℝ) ^ j) * ((1 / 2) * (l ^ j / (j ! : ℝ))) := by
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (slice_mass hj hlog hl hhalf hfirst) (by positivity)

end Erdos856
