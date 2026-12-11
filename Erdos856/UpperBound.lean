import Erdos856.Labeling
import Erdos856.Mertens

open Finset Filter
open scoped Nat

namespace Erdos856

section
open scoped Classical

/-! ### Finite labeling mass -/

private theorem product_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ)
    (w : ℕ → ℝ) :
    ∑ g ∈ Fintype.piFinset P, ∏ i, w (g i) = ∏ i, ∑ p ∈ P i, w p :=
  Finset.prod_univ_sum P (fun _ p => w p) |>.symm

private theorem image_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Finset ι) {P Q : Finset ℕ}
    (hQP : Q ⊆ P) (hcard : v.card = Q.card) (w : ℕ → ℝ) (hw : ∑ p ∈ P, w p = 1) :
    ∑ g ∈ (Fintype.piFinset fun _ : ι => P).filter
        (fun g => Set.InjOn g (v : Set ι) ∧ v.image g = Q), ∏ i, w (g i) =
      (v.card ! : ℝ) * ∏ p ∈ Q, w p := by
  let e₀ : v ≃ Q := Fintype.equivOfCardEq (by simpa using hcard)
  let labels (e : v ≃ Q) (i : ι) : Finset ℕ := if hi : i ∈ v then {↑(e ⟨i, hi⟩)} else P
  let block (e : v ≃ Q) := Fintype.piFinset (labels e)
  have hblock (e : v ≃ Q) (g : ι → ℕ) :
      g ∈ block e ↔ (∀ i, g i ∈ P) ∧ ∀ i : v, g i = e i := by
    simp only [block, Fintype.mem_piFinset]
    constructor
    · intro hg
      have he (i : v) : g i = e i := by simpa [labels, i.property] using hg i
      exact ⟨fun i => by
        by_cases hi : i ∈ v
        · rw [he ⟨i, hi⟩]
          exact hQP (e ⟨i, hi⟩).property
        · simpa [labels, hi] using hg i, he⟩
    · rintro ⟨hg, he⟩ i
      by_cases hi : i ∈ v
      · simpa [labels, hi] using he ⟨i, hi⟩
      · simpa [labels, hi] using hg i
  have hdisj : ((univ : Finset (v ≃ Q)) : Set (v ≃ Q)).PairwiseDisjoint block := by
    intro e _ e' _ hne
    refine disjoint_left.mpr fun g hg hg' => hne (Equiv.ext fun i => Subtype.ext ?_)
    exact ((hblock e g).mp hg).2 i |>.symm.trans (((hblock e' g).mp hg').2 i)
  have hcover : (univ : Finset (v ≃ Q)).biUnion block =
      (Fintype.piFinset fun _ : ι => P).filter
        (fun g => Set.InjOn g (v : Set ι) ∧ v.image g = Q) := by
    ext g
    simp only [mem_biUnion, mem_univ, true_and, mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨hg, he⟩ := (hblock e g).mp he
      refine ⟨hg, fun i hi j hj hij => congrArg Subtype.val
        (e.injective (Subtype.ext ((he ⟨i, hi⟩).symm.trans (hij.trans (he ⟨j, hj⟩))))), ?_⟩
      ext p
      constructor
      · rintro hp
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
        rw [he ⟨i, hi⟩]
        exact (e ⟨i, hi⟩).property
      · intro hp
        let i := e.symm ⟨p, hp⟩
        exact mem_image.mpr ⟨i, i.property, (he i).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
    · rintro ⟨hg, hinj, hQ⟩
      let r (i : v) : Q := ⟨g i, hQ ▸ mem_image_of_mem g i.property⟩
      have hr : Function.Bijective r := by
        refine ⟨fun i j h => Subtype.ext (hinj i.property j.property (congrArg Subtype.val h)), ?_⟩
        intro p
        have hp : (p : ℕ) ∈ v.image g := by rw [hQ]; exact p.property
        obtain ⟨i, hi, hip⟩ := mem_image.mp hp
        exact ⟨⟨i, hi⟩, Subtype.ext hip⟩
      exact ⟨Equiv.ofBijective r hr, (hblock (Equiv.ofBijective r hr) g).mpr ⟨hg, fun _ => rfl⟩⟩
  rw [← hcover, sum_biUnion hdisj]
  have hm (e : v ≃ Q) : ∑ g ∈ block e, ∏ i, w (g i) = ∏ p ∈ Q, w p := by
    rw [show block e = Fintype.piFinset (labels e) from rfl, product_mass]
    calc
      _ = ∏ i, if hi : i ∈ v then w (e ⟨i, hi⟩) else 1 := by
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ v <;> simp [labels, hi, hw]
      _ = ∏ i : v, w (e i) := by
        rw [univ_eq_attach, prod_attach_eq_prod_dite]
      _ = ∏ p : Q, w p := Fintype.prod_equiv e _ _ fun _ => rfl
      _ = _ := prod_coe_sort Q w
  simp_rw [hm, sum_const, nsmul_eq_mul]
  change (Fintype.card (v ≃ Q) : ℝ) * _ = _
  rw [Fintype.card_equiv e₀, Fintype.card_coe]

private def primes (N : ℕ) : Finset ℕ := (Icc 1 N).filter Nat.Prime

private noncomputable def primeSum (N : ℕ) : ℝ := ∑ p ∈ primes N, (p : ℝ)⁻¹

private noncomputable def labelWeight (N p : ℕ) : ℝ := (p : ℝ)⁻¹ / primeSum N

private theorem primeSum_pos {N : ℕ} (hN : 3 ≤ N) : 0 < primeSum N :=
  sum_pos' (fun _ _ => by positivity)
    ⟨2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, by omega⟩, Nat.prime_two⟩, by norm_num⟩

private theorem labelWeight_sum {N : ℕ} (hpos : 0 < primeSum N) :
    ∑ p ∈ primes N, labelWeight N p = 1 := by
  simp only [labelWeight, ← sum_div]
  exact div_self hpos.ne'

private theorem primeFactors_subset {N n : ℕ} (hn : n ≤ N) :
    n.primeFactors ⊆ primes N := by
  intro p hp
  obtain ⟨hp', hpd, hn'⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.one_lt.le, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn') hpd).trans hn⟩, hp'⟩

private theorem factors_label_prod {ι : Type*} {N : ℕ} {v : Finset ι} {g : ι → ℕ}
    (hg : ∀ i, g i ∈ primes N) (hinj : Set.InjOn g (v : Set ι)) :
    (∏ i ∈ v, g i).primeFactors = v.image g := by
  classical
  rw [show (∏ i ∈ v, g i) = ∏ p ∈ v.image g, p from (prod_image (f := id) hinj).symm]
  exact Nat.primeFactors_prod (by
    rintro p hp
    obtain ⟨i, -, rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp (hg i)).2)

private noncomputable def slice (F : Finset ℕ) (j : ℕ) : ℝ :=
  ∑ n ∈ F.filter (fun n => n.primeFactors.card = j), (n : ℝ)⁻¹

private theorem slice_nonneg (F : Finset ℕ) (j : ℕ) : 0 ≤ slice F j :=
  sum_nonneg fun _ _ => by positivity

private theorem selection_mass {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hpos : 0 < primeSum N)
    (v : Finset ι) {F : Finset ℕ} (hF : F ⊆ Icc 1 N) (hsq : ∀ n ∈ F, Squarefree n) :
    ∑ g ∈ (Fintype.piFinset fun _ : ι => primes N).filter
        (fun g => Set.InjOn g (v : Set ι) ∧ (∏ i ∈ v, g i) ∈ F),
        ∏ i, labelWeight N (g i) =
      (v.card ! : ℝ) / primeSum N ^ v.card * slice F v.card := by
  let G := Fintype.piFinset fun _ : ι => primes N
  let b (g : ι → ℕ) := ∏ i ∈ v, g i
  let W (g : ι → ℕ) := ∏ i, labelWeight N (g i)
  let B := F.filter fun n => n.primeFactors.card = v.card
  let T := G.filter fun g => Set.InjOn g (v : Set ι) ∧ b g ∈ F
  have hmaps : ∀ g ∈ T, b g ∈ B := by
    intro g hg
    obtain ⟨hg, hi, hb⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨hb, ?_⟩
    exact (congrArg Finset.card (factors_label_prod (Fintype.mem_piFinset.mp hg) hi)).trans
      (card_image_of_injOn hi)
  change ∑ g ∈ T, W g = _
  rw [← sum_fiberwise_of_maps_to hmaps W, slice, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hnF, hncard⟩ := mem_filter.mp hn
  have hfiber : T.filter (fun g => b g = n) =
      G.filter (fun g => Set.InjOn g (v : Set ι) ∧ v.image g = n.primeFactors) := by
    ext g
    simp only [T, mem_filter]
    constructor
    · rintro ⟨⟨hg, hi, -⟩, h⟩
      exact ⟨hg, hi, (factors_label_prod (Fintype.mem_piFinset.mp hg) hi).symm.trans
        (congrArg Nat.primeFactors h)⟩
    · rintro ⟨hg, hi, h⟩
      have hb : b g = n := by
        rw [← Nat.prod_primeFactors_of_squarefree (hsq n hnF), ← h]
        exact (prod_image (f := id) hi).symm
      exact ⟨⟨hg, hi, by rwa [hb]⟩, hb⟩
  rw [hfiber, image_mass v (primeFactors_subset (mem_Icc.mp (hF hnF)).2) hncard.symm _
    (labelWeight_sum hpos)]
  simp only [labelWeight, prod_div_distrib, prod_const, hncard, prod_inv_distrib]
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hsq n hnF)]
  ring

private theorem falling_ratio {s j : ℕ} (hs : 2 ≤ s) (hj : j ≤ 4 * s) :
    Real.exp (-1) ≤ ((16 * s ^ 2 : ℕ).descFactorial j : ℝ) / (16 * (s : ℝ) ^ 2) ^ j := by
  let m := 16 * s ^ 2
  have hm : 0 < (m : ℝ) := by
    have : 0 < s := by omega
    dsimp [m]
    positivity
  have hsmall : 4 * s * 2 ≤ m := by dsimp [m]; nlinarith
  have hsmall' : (4 * (s : ℝ)) * 2 ≤ m := by exact_mod_cast hsmall
  have hjs : (j : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hj
  have hbound : (j : ℝ) * ((j - 1 : ℕ) : ℝ) ≤ m := by
    calc
      _ ≤ (j : ℝ) ^ 2 := by
        have h : ((j - 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
        simpa only [pow_two] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j)
      _ ≤ (4 * (s : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hjs 2
      _ = m := by simp [m]; ring
  have hsum : (∑ i ∈ range j, (i : ℝ)) * 2 = (j : ℝ) * ((j - 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ℝ)) (sum_range_id_mul_two j)
  have hsum' : (2 * ∑ i ∈ range j, (i : ℝ)) / m ≤ 1 :=
    (div_le_iff₀ hm).mpr (by linarith)
  have hi (i : ℕ) (hi : i ∈ range j) : (i : ℝ) / m ≤ 1 / 2 := by
    have hij : (i : ℝ) ≤ j := by exact_mod_cast (mem_range.mp hi).le
    apply (div_le_iff₀ hm).mpr
    linarith
  have hfac (i : ℕ) (hir : i ∈ range j) :
      Real.exp (-(2 * ((i : ℝ) / m))) ≤ 1 - (i : ℝ) / m := by
    let x := (i : ℝ) / m
    change Real.exp (-(2 * x)) ≤ 1 - x
    have hx : 0 ≤ x := by positivity
    have hx' : x ≤ 1 / 2 := hi i hir
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * x))
      (show 0 ≤ 1 - x by linarith)
    nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]
  have hcast : (m : ℝ) = 16 * (s : ℝ) ^ 2 := by simp [m]
  rw [← hcast]
  change Real.exp (-1) ≤ (m.descFactorial j : ℝ) / (m : ℝ) ^ j
  calc
    _ ≤ ∏ i ∈ range j, Real.exp (-(2 * ((i : ℝ) / m))) := by
      rw [← Real.exp_sum]
      apply Real.exp_le_exp.mpr
      simpa only [sum_neg_distrib, ← mul_div_assoc, ← sum_div, ← mul_sum] using neg_le_neg hsum'
    _ ≤ ∏ i ∈ range j, (1 - (i : ℝ) / m) := prod_le_prod (fun _ _ => by positivity) hfac
    _ = _ := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
        ← show ∏ _i ∈ range j, (m : ℝ) = (m : ℝ) ^ j by simp, ← prod_div_distrib]
      refine prod_congr rfl fun i hir => ?_
      have him : i ≤ m := by
        have := mem_range.mp hir
        omega
      rw [Nat.cast_sub him, sub_div, div_self hm.ne']

private theorem scale_ratio {s : ℕ} {l D : ℝ} (hs : 0 < (s : ℝ)) (hl : 0 < l)
    (hD : 0 ≤ D) (hclose : l ≤ s + D) {j : ℕ} (hj : j ≤ 4 * s) :
    Real.exp (-(4 * D)) ≤ ((s : ℝ) / l) ^ j := by
  have hle : l / (s : ℝ) ≤ Real.exp (D / s) := by
    calc
      _ ≤ ((s : ℝ) + D) / s := div_le_div_of_nonneg_right hclose hs.le
      _ = D / (s : ℝ) + 1 := by rw [add_div, div_self hs.ne', add_comm]
      _ ≤ _ := Real.add_one_le_exp _
  have hj' : (j : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hj
  have hpow : (l / (s : ℝ)) ^ j ≤ Real.exp (4 * D) := by
    refine (pow_le_pow_left₀ (by positivity) hle j).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (4 * (s : ℝ)) * (D / s) := mul_le_mul_of_nonneg_right hj' (by positivity)
      _ = _ := by field_simp
  simpa only [Real.exp_neg, ← inv_pow, inv_div] using
    inv_anti₀ (show 0 < (l / (s : ℝ)) ^ j by positivity) hpow

/-! ### Squarefree families -/

private theorem sum_labelWeights {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hpos : 0 < primeSum N) :
    ∑ g ∈ (Fintype.piFinset fun _ : ι => primes N), ∏ i, labelWeight N (g i) = 1 := by
  rw [product_mass]
  simp [labelWeight_sum hpos]

private theorem sum_vecUniverse_card (s : ℕ) (a : ℕ → ℝ) :
    ∑ v ∈ vecUniverse s, a v.card =
      ∑ j ∈ range (4 * s + 1), ((16 * s ^ 2 : ℕ).choose j : ℝ) * a j := by
  have hm : ∀ v ∈ vecUniverse s, v.card ∈ range (4 * s + 1) := by
    intro v hv
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hv).2)
  rw [← sum_fiberwise_of_maps_to hm (fun v => a v.card)]
  refine sum_congr rfl fun j hj => ?_
  have hcard : (vecUniverse s).filter (fun v => v.card = j) =
      (univ : Finset (Fin (16 * s ^ 2))).powersetCard j := by
    ext v
    simp only [vecUniverse, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨And.right, fun h => ⟨h ▸ Nat.le_of_lt_succ (mem_range.mp hj), h⟩⟩
  rw [hcard]
  calc
    _ = ∑ _v ∈ (univ : Finset (Fin (16 * s ^ 2))).powersetCard j, a j :=
      sum_congr rfl fun _ hv => congrArg a (mem_powersetCard.mp hv).2
    _ = _ := by simp [sum_const, nsmul_eq_mul, card_powersetCard]

private theorem squarefree_main {k N s : ℕ} (hk : 3 ≤ k) (hs : 2 ≤ s)
    {D : ℝ} (hD : 0 ≤ D) (hclose : primeSum N ≤ s + D) (hpos : 0 < primeSum N)
    {F : Finset ℕ} (hF : F ⊆ Icc 1 N) (hsq : ∀ n ∈ F, Squarefree n)
    (hfree : ¬ HasEqualLcmTuple k F) :
    ∑ j ∈ range (4 * s + 1), slice F j ≤ Real.exp (1 + 4 * D) * A k s := by
  let l := primeSum N
  let G := Fintype.piFinset fun _ : Fin (16 * s ^ 2) => primes N
  let W (g : Fin (16 * s ^ 2) → ℕ) := ∏ i, labelWeight N (g i)
  let sel (g : Fin (16 * s ^ 2) → ℕ) :=
    (vecUniverse s).filter (fun v : Finset _ => Set.InjOn g (v : Set _) ∧ (∏ i ∈ v, g i) ∈ F)
  let avg := ∑ g ∈ G, W g * ∑ v ∈ sel g, (vecWeight s v : ℝ)
  let c (j : ℕ) := ((16 * s ^ 2 : ℕ).descFactorial j : ℝ) / (16 * (s : ℝ) ^ 2) ^ j *
    ((s : ℝ) / l) ^ j
  have hs' : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hW (g) : 0 ≤ W g := prod_nonneg fun _ _ => by unfold labelWeight; positivity
  have hWs : ∑ g ∈ G, W g = 1 := sum_labelWeights (ι := Fin (16 * s ^ 2)) hpos
  have hsel (g) (hg : g ∈ G) : ∑ v ∈ sel g, (vecWeight s v : ℝ) ≤ A k s := by
    have hg' (i) : (g i).Prime := (mem_filter.mp (Fintype.mem_piFinset.mp hg i)).2
    exact sum_le_phiMax (k := k) (F := sel g) (V := vecUniverse s) (w := vecWeight s)
      (filter_subset _ _) (not_hasEqualUnionTuple_filter_prime_prod hk g hg' hfree)
  have havg : avg ≤ A k s := by
    calc
      avg ≤ ∑ g ∈ G, W g * A k s :=
        sum_le_sum (s := G) fun g hg => mul_le_mul_of_nonneg_left (hsel g hg) (hW g)
      _ = _ := by rw [← sum_mul, hWs, one_mul]
  have hexact : avg = ∑ j ∈ range (4 * s + 1), c j * slice F j := by
    calc
      avg = ∑ v ∈ vecUniverse s, ∑ g ∈ G.filter
          (fun g => Set.InjOn g (v : Set _) ∧ (∏ i ∈ v, g i) ∈ F),
          W g * (vecWeight s v : ℝ) := by
        simp only [avg, mul_sum]
        exact sum_comm' fun g v => by simp [sel, and_assoc, and_left_comm, and_comm]
      _ = ∑ v ∈ vecUniverse s, ((v.card ! : ℝ) / l ^ v.card * slice F v.card) *
          ((16 * (s : ℝ))⁻¹) ^ v.card := by
        refine sum_congr (s₁ := vecUniverse s) rfl fun v _ => ?_
        have h : ∑ g ∈ G.filter (fun g => Set.InjOn g (v : Set _) ∧ (∏ i ∈ v, g i) ∈ F),
            W g = (v.card ! : ℝ) / l ^ v.card * slice F v.card :=
          selection_mass hpos v hF hsq
        rw [← sum_mul, h]
        simp [l, vecWeight]
      _ = _ := by
        rw [sum_vecUniverse_card s (fun j => (j ! : ℝ) / l ^ j * slice F j *
          ((16 * (s : ℝ))⁻¹) ^ j)]
        refine sum_congr rfl fun j _ => ?_
        have hm : 16 * (s : ℝ) ^ 2 = (16 * (s : ℝ)) * s := by ring
        simp only [c, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, hm, mul_pow,
          div_eq_mul_inv, mul_inv, inv_pow]
        calc
          _ = (((j ! : ℝ) * ((16 * s ^ 2 : ℕ).choose j : ℝ)) * ((16 * (s : ℝ)) ^ j)⁻¹ *
              (l ^ j)⁻¹ * slice F j) * 1 := by ring
          _ = _ := by
            rw [← inv_mul_cancel₀ (pow_ne_zero j hs'.ne')]
            ring
  have hlower : Real.exp (-(1 + 4 * D)) * ∑ j ∈ range (4 * s + 1), slice F j ≤ avg := by
    rw [hexact, mul_sum]
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (slice_nonneg F j)
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [neg_add, Real.exp_add]
    exact mul_le_mul (falling_ratio hs hj') (scale_ratio hs' hpos hD hclose hj')
      (Real.exp_nonneg _) (by positivity)
  calc
    _ = Real.exp (1 + 4 * D) * (Real.exp (-(1 + 4 * D)) *
        ∑ j ∈ range (4 * s + 1), slice F j) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlower.trans havg) (Real.exp_nonneg _)

private theorem slice_le {N : ℕ} (hpos : 0 < primeSum N) {F : Finset ℕ}
    (hF : F ⊆ Icc 1 N) (hsq : ∀ n ∈ F, Squarefree n) (j : ℕ) :
    slice F j ≤ primeSum N ^ j / (j ! : ℝ) := by
  have h := selection_mass hpos (univ : Finset (Fin j)) hF hsq
  simp only [card_univ, Fintype.card_fin] at h
  have hle : (j ! : ℝ) / primeSum N ^ j * slice F j ≤ 1 := by
    rw [← h, ← sum_labelWeights (ι := Fin j) hpos]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      prod_nonneg fun _ _ => by unfold labelWeight; positivity
  have hj : 0 < (j ! : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < primeSum N ^ j), one_mul] at hle
  exact (le_div_iff₀ hj).mpr (by rwa [mul_comm])

private theorem squarefree_tail {N s M : ℕ} {D : ℝ} (hclose : primeSum N ≤ s + D)
    (hpos : 0 < primeSum N) {F : Finset ℕ} (hF : F ⊆ Icc 1 N)
    (hsq : ∀ n ∈ F, Squarefree n) :
    ∑ j ∈ Ico (4 * s + 1) M, slice F j ≤ Real.exp (2 * D) := by
  have hexp : Real.exp 2 ≤ (2 : ℝ) ^ 4 := by
    have h := (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).le
    calc
      Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg _) h 2
      _ ≤ _ := by norm_num
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) ^ (4 * s) by positivity)
  calc
    _ = ∑ j ∈ Ico (4 * s + 1) M, (2 : ℝ) ^ (4 * s) * slice F j := by rw [mul_sum]
    _ ≤ ∑ j ∈ Ico (4 * s + 1) M, (2 * primeSum N) ^ j / (j ! : ℝ) := by
      refine sum_le_sum fun j hj => ?_
      have hjs : 4 * s ≤ j := by have := (mem_Ico.mp hj).1; omega
      rw [mul_pow, mul_div_assoc]
      exact mul_le_mul (pow_right_mono₀ (by norm_num) hjs) (slice_le hpos hF hsq j)
        (slice_nonneg F j) (by positivity)
    _ ≤ ∑ j ∈ range M, (2 * primeSum N) ^ j / (j ! : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (fun _ hj => mem_range.mpr (mem_Ico.mp hj).2)
        fun _ _ _ => by positivity
    _ ≤ Real.exp (2 * primeSum N) := Real.sum_le_exp_of_nonneg (by positivity) M
    _ ≤ Real.exp (2 * (s : ℝ) + 2 * D) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (2 : ℝ) ^ (4 * s) * Real.exp (2 * D) := by
      rw [Real.exp_add, mul_comm 2 (s : ℝ), Real.exp_nat_mul, pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _) hexp s)
        (Real.exp_nonneg _)

private theorem squarefree_upper {k N : ℕ} (hk : 3 ≤ k) (hN : 3 ≤ N)
    {D : ℝ} (hD : 0 ≤ D) (hclose : primeSum N ≤ scaleN N + D)
    {F : Finset ℕ} (hF : F ⊆ Icc 1 N) (hsq : ∀ n ∈ F, Squarefree n)
    (hfree : ¬ HasEqualLcmTuple k F) :
    ∑ n ∈ F, (n : ℝ)⁻¹ ≤ (Real.exp (1 + 4 * D) + Real.exp (2 * D)) * A k (scaleN N) := by
  let s := scaleN N
  let M := max (4 * s) (primes N).card + 1
  have hmaps : ∀ n ∈ F, n.primeFactors.card ∈ range M := by
    intro n hn
    have hc := card_le_card (primeFactors_subset (mem_Icc.mp (hF hn)).2)
    exact mem_range.mpr (Nat.lt_succ_of_le (hc.trans (le_max_right _ _)))
  rw [← sum_fiberwise_of_maps_to hmaps (fun n => (n : ℝ)⁻¹)]
  change ∑ j ∈ range M, slice F j ≤ _
  rw [← sum_range_add_sum_Ico (slice F) (show 4 * s + 1 ≤ M from Nat.succ_le_succ (le_max_left _ _))]
  rw [add_mul]
  refine add_le_add (squarefree_main hk (le_max_left _ _) hD hclose (primeSum_pos hN) hF hsq hfree) ?_
  exact (squarefree_tail hclose (primeSum_pos hN) hF hsq).trans
    (le_mul_of_one_le_right (Real.exp_nonneg _) (one_le_A hk))

end

/-! ### Powerful parts -/

private def powerfulPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p), p ^ n.factorization p

private theorem powerfulPart_spec {n : ℕ} (hn : 0 < n) :
    0 < powerfulPart n ∧ powerfulPart n ∣ n ∧ Squarefree (n / powerfulPart n) ∧
      ∀ p ∈ (powerfulPart n).primeFactors, p ^ 2 ∣ powerfulPart n := by
  let S := n.primeFactors.filter (fun p => ¬ 2 ≤ n.factorization p)
  let q := ∏ p ∈ S, p
  have hprime {p : ℕ} (hp : p ∈ n.primeFactors) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hu : 0 < powerfulPart n :=
    prod_pos fun p hp => pow_pos (hprime (mem_filter.mp hp).1).pos _
  have hsq : Squarefree q := by
    refine squarefree_prod_of_pairwise_isCoprime (fun a ha b hb hab => ?_)
      (fun p hp => (hprime (mem_filter.mp hp).1).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hprime (mem_filter.mp ha).1) (hprime (mem_filter.mp hb).1)).mpr hab)
  have hq : q = ∏ p ∈ S, p ^ n.factorization p := by
    refine prod_congr rfl fun p hp => ?_
    obtain ⟨hp, hlt⟩ := mem_filter.mp hp
    have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [show n.factorization p = 1 by omega, pow_one]
  have hmul : powerfulPart n * q = n := by
    rw [hq, powerfulPart, show S = n.primeFactors.filter (fun p => ¬ 2 ≤ n.factorization p) from rfl,
      prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hdiv : powerfulPart n ∣ n := ⟨q, hmul.symm⟩
  refine ⟨hu, hdiv, ?_, ?_⟩
  · have hq' := (congrArg (· / powerfulPart n) hmul).symm
    rw [Nat.mul_div_cancel_left _ hu] at hq'
    rwa [hq']
  · intro p hp
    obtain ⟨hp', hpd, -⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨r, hr, hpr⟩ := (hp'.prime.dvd_finsetProd_iff _).mp hpd
    have h := (Nat.prime_dvd_prime_iff_eq hp' (hprime (mem_filter.mp hr).1)).mp
      (hp'.dvd_of_dvd_pow hpr)
    subst r
    exact (pow_dvd_pow p (mem_filter.mp hr).2).trans (dvd_prod_of_mem _ hr)

private theorem harmonic_sum_upper {k N : ℕ} (hk : 3 ≤ k) (hN : 3 ≤ N)
    {D : ℝ} (hD : 0 ≤ D) (hclose : primeSum N ≤ scaleN N + D)
    {F : Finset ℕ} (hF : F ⊆ Icc 1 N) (hfree : ¬ HasEqualLcmTuple k F) :
    ∑ n ∈ F, (n : ℝ)⁻¹ ≤
      4 * (Real.exp (1 + 4 * D) + Real.exp (2 * D)) * erdos_856.answer k N := by
  let U := (Icc 1 N).filter (fun u => ∀ p ∈ u.primeFactors, p ^ 2 ∣ u)
  let B (u : ℕ) := F.filter (fun n => powerfulPart n = u)
  let K := (Real.exp (1 + 4 * D) + Real.exp (2 * D)) * A k (scaleN N)
  have hn {n : ℕ} (hnF : n ∈ F) : 0 < n := (mem_Icc.mp (hF hnF)).1
  have hmaps : ∀ n ∈ F, powerfulPart n ∈ U := by
    intro n hnF
    obtain ⟨hu, hd, -, hp⟩ := powerfulPart_spec (hn hnF)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hu, (Nat.le_of_dvd (hn hnF) hd).trans
      (mem_Icc.mp (hF hnF)).2⟩, hp⟩
  have hbound (u) (hu : u ∈ U) : ∑ n ∈ B u, (n : ℝ)⁻¹ ≤ (u : ℝ)⁻¹ * K := by
    have hu' : 0 < u := (mem_Icc.mp (mem_filter.mp hu).1).1
    have hsub : B u ⊆ F := filter_subset _ _
    have hdiv : ∀ n ∈ B u, u ∣ n := by
      intro n hb
      obtain ⟨hnF, he⟩ := mem_filter.mp hb
      exact he ▸ (powerfulPart_spec (hn hnF)).2.1
    have hinj : Set.InjOn (· / u) (B u : Set ℕ) := by
      intro n hn' n' hn'' he
      simpa only [Nat.mul_div_cancel' (hdiv n hn'), Nat.mul_div_cancel' (hdiv n' hn'')] using
        congrArg (u * ·) he
    let Q := (B u).image (· / u)
    have hQ : Q ⊆ Icc 1 N := by
      intro a ha
      obtain ⟨n, hb, rfl⟩ := mem_image.mp ha
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hn (hsub hb)) (hdiv n hb)) hu',
        (Nat.div_le_self n u).trans (mem_Icc.mp (hF (hsub hb))).2⟩
    have hsq : ∀ a ∈ Q, Squarefree a := by
      intro a ha
      obtain ⟨n, hb, rfl⟩ := mem_image.mp ha
      obtain ⟨hnF, he⟩ := mem_filter.mp hb
      exact he ▸ (powerfulPart_spec (hn hnF)).2.2.1
    have hQfree : ¬ HasEqualLcmTuple k Q := not_hasEqualLcmTuple_div hu'
      (fun ⟨S, hS, hcard, hL⟩ => hfree ⟨S, hS.trans hsub, hcard, hL⟩) hdiv
    calc
      _ = ∑ n ∈ B u, (u : ℝ)⁻¹ * ((n / u : ℕ) : ℝ)⁻¹ := by
        refine sum_congr rfl fun n hb => ?_
        rw [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (hdiv n hb)]
      _ = (u : ℝ)⁻¹ * ∑ a ∈ Q, (a : ℝ)⁻¹ := by rw [mul_sum, show Q = _ from rfl, sum_image hinj]
      _ ≤ _ := mul_le_mul_of_nonneg_left (squarefree_upper hk hN hD hclose hQ hsq hQfree) (by positivity)
  have hK : 0 ≤ K := mul_nonneg (by positivity) (A_nonneg hk)
  calc
    _ = ∑ u ∈ U, ∑ n ∈ B u, (n : ℝ)⁻¹ :=
      (sum_fiberwise_of_maps_to hmaps (fun n => (n : ℝ)⁻¹)).symm
    _ ≤ ∑ u ∈ U, (u : ℝ)⁻¹ * K := sum_le_sum hbound
    _ ≤ 4 * K := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (powerful_recip_sum_le N) hK
    _ = _ := (mul_assoc _ _ _).symm

/-- The upper bound has an absolute constant and a threshold independent of `k`. -/
theorem erdos_856_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ k : ℕ, 3 ≤ k →
      f k N ≤ C * erdos_856.answer k N := by
  obtain ⟨C₁, h₁, hm⟩ := mertens_second_bounded
  obtain ⟨C₂, h₂, hs⟩ := scaleN_sub_log_log_bounded
  let D := C₁ + C₂
  refine ⟨4 * (Real.exp (1 + 4 * D) + Real.exp (2 * D)), by positivity,
    eventually_atTop.mpr ⟨3, fun N hN k hk => ?_⟩⟩
  have hleft : primeSum N - Real.log (Real.log (N : ℝ)) ≤ C₁ := by
    simpa only [primeSum, primes, one_div] using (le_abs_self _).trans (hm N hN)
  have hright : Real.log (Real.log (N : ℝ)) - scaleN N ≤ C₂ := by
    simpa only [neg_sub] using (neg_le_abs _).trans (hs N hN)
  have hclose : primeSum N ≤ scaleN N + D := by dsimp [D]; linarith only [hleft, hright]
  apply csSup_le
  · have hempty : ¬ HasEqualLcmTuple k ∅ := by
      rintro ⟨S, hS, hcard, -⟩
      rw [subset_empty.mp hS, card_empty] at hcard
      omega
    exact ⟨0, ∅, empty_subset _, hempty, by simp⟩
  · rintro _ ⟨F, hF, hfree, rfl⟩
    exact harmonic_sum_upper hk hN (by positivity) hclose hF hfree

end Erdos856
