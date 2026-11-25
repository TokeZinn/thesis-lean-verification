import Thesis.DayAhead.ForecastingImpact.ShapleyPermutations
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.HasLaw
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Sampling the finite Shapley game

Forecasting chapter, lines 500–540. Exact coalition evaluations under independent
uniform permutations have the factorial Shapley value as their expectation,
satisfy pathwise efficiency at every finite sample size, and converge to the
Shapley value almost surely. Conditional simulation of a coalition is a separate
Monte Carlo average: its law, first moment, and sampling independence must hold
for the selected conditional version at the conditioning point.
-/

noncomputable section
namespace Thesis.DayAhead.ShapleyPermutations

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

section Combinatorics

variable {n : ℕ}

theorem predecessors_eq_map_Iio (π : Equiv.Perm (Fin n)) (i : Fin n) :
    predecessors π i = (Finset.Iio (π i)).map π.symm.toEmbedding := by
  ext j
  rw [predecessors, mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨_, hj⟩
    exact ⟨π j, Finset.mem_Iio.mpr hj, π.symm_apply_apply j⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using Finset.mem_Iio.mp hk

theorem card_predecessors (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (predecessors π i).card = (π i).val := by
  rw [predecessors_eq_map_Iio, card_map, Fin.card_Iio]

theorem notMem_predecessors (π : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∉ predecessors π i := by
  simp [predecessors]

theorem predecessors_mem_powerset_erase (π : Equiv.Perm (Fin n)) (i : Fin n) :
    predecessors π i ∈ (univ.erase i).powerset := by
  rw [mem_powerset, subset_erase]
  exact ⟨subset_univ _, notMem_predecessors π i⟩

theorem card_lt_of_notMem {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    S.card < n := by
  have hle := card_le_card (subset_erase.mpr ⟨subset_univ S, hi⟩)
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hle
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  omega

theorem val_gt_card_of_mem_compl {π : Equiv.Perm (Fin n)} {i : Fin n}
    {S : Finset (Fin n)} (hπ : predecessors π i = S) {y : Fin n}
    (hy : y ∈ (insert i S)ᶜ) : S.card < (π y).val := by
  have hπi : (π i).val = S.card := by rw [← hπ, card_predecessors]
  have hyi : y ≠ i := fun h => (mem_compl.mp hy) (mem_insert_self i S |> fun hm => h ▸ hm)
  have hyS : y ∉ predecessors π i := fun h =>
    (mem_compl.mp hy) (mem_insert_of_mem (hπ ▸ h))
  have hge : S.card ≤ (π y).val := by
    simp only [predecessors, mem_filter, mem_univ, true_and, Fin.lt_def, not_lt] at hyS
    omega
  have hne : (π y).val ≠ S.card := fun h =>
    hyi (π.injective (Fin.ext (by omega)))
  omega

def fiberFwd {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (e₁ : {x : Fin n // x ∈ S} ≃ Fin S.card)
    (e₂ : {x : Fin n // x ∈ (insert i S)ᶜ} ≃ Fin (n - S.card - 1))
    (x : Fin n) : Fin n :=
  if hx : x ∈ S then
    ⟨(e₁ ⟨x, hx⟩).val, lt_trans (e₁ ⟨x, hx⟩).isLt (card_lt_of_notMem hi)⟩
  else if hxi : x = i then
    ⟨S.card, card_lt_of_notMem hi⟩
  else
    have hxc : x ∈ (insert i S)ᶜ := mem_compl.mpr (by simp [hx, hxi])
    ⟨(e₂ ⟨x, hxc⟩).val + S.card + 1, by have := (e₂ ⟨x, hxc⟩).isLt; omega⟩

def fiberBwd {i : Fin n} {S : Finset (Fin n)}
    (e₁ : {x : Fin n // x ∈ S} ≃ Fin S.card)
    (e₂ : {x : Fin n // x ∈ (insert i S)ᶜ} ≃ Fin (n - S.card - 1))
    (k : Fin n) : Fin n :=
  if hk : k.val < S.card then
    (e₁.symm ⟨k.val, hk⟩).1
  else if hki : k.val = S.card then
    i
  else
    (e₂.symm ⟨k.val - S.card - 1, by have := k.isLt; omega⟩).1

theorem fiberBwd_fiberFwd {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (e₁ : {x : Fin n // x ∈ S} ≃ Fin S.card)
    (e₂ : {x : Fin n // x ∈ (insert i S)ᶜ} ≃ Fin (n - S.card - 1))
    (x : Fin n) : fiberBwd e₁ e₂ (fiberFwd hi e₁ e₂ x) = x := by
  by_cases hx : x ∈ S
  · have hfwd : fiberFwd hi e₁ e₂ x =
        ⟨(e₁ ⟨x, hx⟩).val, lt_trans (e₁ ⟨x, hx⟩).isLt (card_lt_of_notMem hi)⟩ := by
      unfold fiberFwd; rw [dif_pos hx]
    rw [hfwd]
    unfold fiberBwd
    rw [dif_pos (e₁ ⟨x, hx⟩).isLt]
    exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, hx⟩)
  · by_cases hxi : x = i
    · have hfwd : fiberFwd hi e₁ e₂ x = ⟨S.card, card_lt_of_notMem hi⟩ := by
        unfold fiberFwd; rw [dif_neg hx, dif_pos hxi]
      rw [hfwd]
      unfold fiberBwd
      rw [dif_neg (Nat.lt_irrefl S.card), dif_pos rfl]
      exact hxi.symm
    · have hxc : x ∈ (insert i S)ᶜ := mem_compl.mpr (by simp [hx, hxi])
      let u := e₂ ⟨x, hxc⟩
      have hlt : u.val + S.card + 1 < n := by have := u.isLt; omega
      have hfwd : fiberFwd hi e₁ e₂ x = ⟨u.val + S.card + 1, hlt⟩ := by
        unfold fiberFwd; rw [dif_neg hx, dif_neg hxi]
      rw [hfwd]
      have hnotlt : ¬ (⟨u.val + S.card + 1, hlt⟩ : Fin n).val < S.card := by
        dsimp; omega
      have hne : (⟨u.val + S.card + 1, hlt⟩ : Fin n).val ≠ S.card := by
        dsimp; omega
      unfold fiberBwd
      rw [dif_neg hnotlt, dif_neg hne]
      have hidx : (⟨(⟨u.val + S.card + 1, hlt⟩ : Fin n).val - S.card - 1,
          by dsimp; have := u.isLt; omega⟩ : Fin (n - S.card - 1)) = u := by
        apply Fin.ext; dsimp; omega
      rw [hidx]
      exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, hxc⟩)

theorem fiberFwd_fiberBwd {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (e₁ : {x : Fin n // x ∈ S} ≃ Fin S.card)
    (e₂ : {x : Fin n // x ∈ (insert i S)ᶜ} ≃ Fin (n - S.card - 1))
    (k : Fin n) : fiberFwd hi e₁ e₂ (fiberBwd e₁ e₂ k) = k := by
  by_cases hk : k.val < S.card
  · let x := e₁.symm ⟨k.val, hk⟩
    have hbwd : fiberBwd e₁ e₂ k = x.1 := by
      unfold fiberBwd; rw [dif_pos hk]
    rw [hbwd]
    unfold fiberFwd
    rw [dif_pos x.2]
    apply Fin.ext
    dsimp
    exact congrArg Fin.val (e₁.apply_symm_apply ⟨k.val, hk⟩)
  · by_cases hki : k.val = S.card
    · have hbwd : fiberBwd e₁ e₂ k = i := by
        unfold fiberBwd; rw [dif_neg hk, dif_pos hki]
      rw [hbwd]
      unfold fiberFwd
      rw [dif_neg hi, dif_pos rfl]
      exact Fin.ext hki.symm
    · have hidx_lt : k.val - S.card - 1 < n - S.card - 1 := by
        have := k.isLt; omega
      let y := e₂.symm ⟨k.val - S.card - 1, hidx_lt⟩
      have hbwd : fiberBwd e₁ e₂ k = y.1 := by
        unfold fiberBwd; rw [dif_neg hk, dif_neg hki]
      rw [hbwd]
      have hyS : y.1 ∉ S := fun h => (mem_compl.mp y.2) (mem_insert_of_mem h)
      have hyi : y.1 ≠ i := fun h =>
        (mem_compl.mp y.2) (by rw [h]; exact mem_insert_self i S)
      unfold fiberFwd
      rw [dif_neg hyS, dif_neg hyi]
      apply Fin.ext
      dsimp [y]
      rw [e₂.apply_symm_apply ⟨k.val - S.card - 1, hidx_lt⟩]
      dsimp
      omega

def fiberPerm {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (e₁ : {x : Fin n // x ∈ S} ≃ Fin S.card)
    (e₂ : {x : Fin n // x ∈ (insert i S)ᶜ} ≃ Fin (n - S.card - 1)) :
    Equiv.Perm (Fin n) where
  toFun := fiberFwd hi e₁ e₂
  invFun := fiberBwd e₁ e₂
  left_inv := fiberBwd_fiberFwd hi e₁ e₂
  right_inv := fiberFwd_fiberBwd hi e₁ e₂

theorem predecessors_fiberPerm {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (e₁ : {x : Fin n // x ∈ S} ≃ Fin S.card)
    (e₂ : {x : Fin n // x ∈ (insert i S)ᶜ} ≃ Fin (n - S.card - 1)) :
    predecessors (fiberPerm hi e₁ e₂) i = S := by
  ext x
  simp only [predecessors, mem_filter, mem_univ, true_and, Fin.lt_def]
  have hfi : (fiberPerm hi e₁ e₂ i).val = S.card := by
    change (fiberFwd hi e₁ e₂ i).val = S.card
    unfold fiberFwd
    rw [dif_neg hi, dif_pos rfl]
  rw [hfi]
  change (fiberFwd hi e₁ e₂ x).val < S.card ↔ x ∈ S
  unfold fiberFwd
  split_ifs with hx hxi
  · exact iff_of_true (e₁ ⟨x, hx⟩).isLt hx
  · exact iff_of_false (Nat.lt_irrefl S.card) hx
  · refine iff_of_false ?_ hx
    dsimp
    omega

def predecessorsFiberEquiv {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    {π : Equiv.Perm (Fin n) // predecessors π i = S} ≃
      ({x : Fin n // x ∈ S} ≃ Fin S.card) ×
        ({x : Fin n // x ∈ (insert i S)ᶜ} ≃ Fin (n - S.card - 1)) where
  toFun := fun ⟨π, hπ⟩ =>
    let hSn : S.card < n := card_lt_of_notMem hi
    let hπi : (π i).val = S.card := by rw [← hπ, card_predecessors]
    ( { toFun := fun x => ⟨(π x.1).val, by
          have hx : x.1 ∈ predecessors π i := hπ ▸ x.2
          simp only [predecessors, mem_filter, mem_univ, true_and, Fin.lt_def] at hx
          omega⟩
        invFun := fun k => ⟨π.symm ⟨k.val, lt_trans k.isLt hSn⟩, by
          have hk' : π.symm ⟨k.val, lt_trans k.isLt hSn⟩ ∈ predecessors π i := by
            simp only [predecessors, mem_filter, mem_univ, true_and, Fin.lt_def,
              Equiv.apply_symm_apply]
            omega
          exact hπ ▸ hk'⟩
        left_inv := fun x => by apply Subtype.ext; simp
        right_inv := fun k => by apply Fin.ext; simp },
      { toFun := fun y => ⟨(π y.1).val - S.card - 1, by
          have hgt := val_gt_card_of_mem_compl hπ y.2
          have := (π y.1).isLt
          omega⟩
        invFun := fun k => ⟨π.symm ⟨k.val + S.card + 1, by omega⟩, by
          rw [mem_compl, mem_insert, not_or]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have hval := congrArg (fun u => (π u).val) h
            simp only [Equiv.apply_symm_apply] at hval
            omega
          · have hpred : π.symm ⟨k.val + S.card + 1, by omega⟩ ∈ predecessors π i :=
              hπ.symm ▸ h
            simp only [predecessors, mem_filter, mem_univ, true_and, Fin.lt_def,
              Equiv.apply_symm_apply] at hpred
            omega⟩
        left_inv := fun y => by
          apply Subtype.ext
          have hgt := val_gt_card_of_mem_compl hπ y.2
          apply π.injective
          apply Fin.ext
          simp only [Equiv.apply_symm_apply]
          omega
        right_inv := fun k => by
          apply Fin.ext
          simp only [Equiv.apply_symm_apply]
          omega } )
  invFun := fun ⟨e₁, e₂⟩ => ⟨fiberPerm hi e₁ e₂, predecessors_fiberPerm hi e₁ e₂⟩
  left_inv := fun ⟨π, hπ⟩ => by
    apply Subtype.ext
    ext x
    change (fiberFwd hi _ _ x).val = (π x).val
    unfold fiberFwd
    split_ifs with hx hxi
    · rfl
    · subst hxi
      dsimp
      rw [← hπ, card_predecessors]
    · have hxc : x ∈ (insert i S)ᶜ := mem_compl.mpr (by simp [hx, hxi])
      have hgt := val_gt_card_of_mem_compl hπ hxc
      dsimp
      omega
  right_inv := fun ⟨e₁, e₂⟩ => by
    apply Prod.ext
    · ext x
      change (fiberFwd hi e₁ e₂ x.1).val = (e₁ x).val
      unfold fiberFwd
      rw [dif_pos x.2]
    · ext y
      change (fiberFwd hi e₁ e₂ y.1).val - S.card - 1 = (e₂ y).val
      unfold fiberFwd
      have hyS : y.1 ∉ S := fun h => (mem_compl.mp y.2) (mem_insert_of_mem h)
      have hyi : y.1 ≠ i := fun h =>
        (mem_compl.mp y.2) (by rw [h]; exact mem_insert_self i S)
      rw [dif_neg hyS, dif_neg hyi]
      dsimp
      omega

theorem card_filter_predecessors_eq {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    ((univ : Finset (Equiv.Perm (Fin n))).filter (fun π => predecessors π i = S)).card =
      S.card.factorial * (n - S.card - 1).factorial := by
  have hSn : S.card < n := card_lt_of_notMem hi
  have hcard1 : Fintype.card ({x : Fin n // x ∈ S} ≃ Fin S.card) = S.card.factorial := by
    have heq : Fintype.card {x : Fin n // x ∈ S} = Fintype.card (Fin S.card) := by simp
    let e0 := Fintype.equivOfCardEq heq
    rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl (Fin S.card))),
      Fintype.card_perm, Fintype.card_fin]
  have hcard2 : Fintype.card ({x : Fin n // x ∈ (insert i S)ᶜ} ≃ Fin (n - S.card - 1)) =
      (n - S.card - 1).factorial := by
    have heq : Fintype.card {x : Fin n // x ∈ (insert i S)ᶜ} =
        Fintype.card (Fin (n - S.card - 1)) := by
      rw [Fintype.card_coe, card_compl, Fintype.card_fin, card_insert_of_notMem hi,
        Fintype.card_fin]
      omega
    let e0 := Fintype.equivOfCardEq heq
    rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl (Fin (n - S.card - 1)))),
      Fintype.card_perm, Fintype.card_fin]
  calc
    ((univ : Finset (Equiv.Perm (Fin n))).filter (fun π => predecessors π i = S)).card
      = Fintype.card {π : Equiv.Perm (Fin n) // predecessors π i = S} := by
          rw [← Fintype.card_subtype]
    _ = Fintype.card (({x : Fin n // x ∈ S} ≃ Fin S.card) ×
          ({x : Fin n // x ∈ (insert i S)ᶜ} ≃ Fin (n - S.card - 1))) :=
          Fintype.card_congr (predecessorsFiberEquiv hi)
    _ = S.card.factorial * (n - S.card - 1).factorial := by
          rw [Fintype.card_prod, hcard1, hcard2]

end Combinatorics

section Sampling

variable {n : ℕ}
variable [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

def uniformMeasure (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    Measure (Equiv.Perm (Fin n)) := (PMF.uniformOfFintype _).toMeasure

instance uniformMeasure_probability : IsProbabilityMeasure (uniformMeasure n) := by
  unfold uniformMeasure
  infer_instance

theorem uniformMeasure_real_singleton (π : Equiv.Perm (Fin n)) :
    (uniformMeasure n).real {π} = (n.factorial : ℝ)⁻¹ := by
  rw [Measure.real, uniformMeasure, PMF.toMeasure_apply_singleton _ π
    (measurableSet_singleton π), PMF.uniformOfFintype_apply,
    Fintype.card_perm, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Exact expectation under a uniform random permutation equals the factorial Shapley value. -/
theorem integral_permContribution_uniform (V : Finset (Fin n) → H) (i : Fin n) :
    ∫ π, permContribution V π i ∂uniformMeasure n = Shapley.shapleyValue V i := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [uniformMeasure_real_singleton]
  have hfib := sum_fiberwise_of_maps_to (s := (univ : Finset (Equiv.Perm (Fin n))))
    (t := (univ.erase i).powerset)
    (fun π _ => predecessors_mem_powerset_erase π i)
    (fun π => (n.factorial : ℝ)⁻¹ • permContribution V π i)
  rw [← hfib]
  unfold Shapley.shapleyValue
  apply sum_congr rfl
  intro S hS
  have hi : i ∉ S := (subset_erase.mp (mem_powerset.mp hS)).2
  have hconst : ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => predecessors π i = S),
      (n.factorial : ℝ)⁻¹ • permContribution V π i =
      ∑ _π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => predecessors π i = S),
        (n.factorial : ℝ)⁻¹ • (V (insert i S) - V S) := by
    apply sum_congr rfl
    intro π hπ
    rw [permContribution, (mem_filter.mp hπ).2]
  rw [hconst, sum_const, card_filter_predecessors_eq hi, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  congr 1
  unfold Shapley.weight
  rw [Fintype.card_fin, Nat.cast_mul, div_eq_mul_inv]

omit [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
  [CompleteSpace H] in
/-- Finite-sample permutation Monte Carlo estimator for feature `i`. -/
def samplePermShapley (B : ℕ) (V : Finset (Fin n) → H)
    (πs : Fin B → Equiv.Perm (Fin n)) (i : Fin n) : H :=
  (B : ℝ)⁻¹ • ∑ b : Fin B, permContribution V (πs b) i

omit [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
  [CompleteSpace H] in
/-- Every positive finite sample of permutations satisfies exact efficiency pathwise. -/
theorem samplePermShapley_efficiency {B : ℕ} (hB : 0 < B) (V : Finset (Fin n) → H)
    (πs : Fin B → Equiv.Perm (Fin n)) :
    (∑ i : Fin n, samplePermShapley B V πs i) = V univ - V ∅ := by
  unfold samplePermShapley
  rw [← smul_sum, sum_comm]
  simp_rw [sum_permContribution, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by positivity : (B : ℝ) ≠ 0), one_smul]

variable [MeasurableSpace H] [BorelSpace H]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem samplePermShapley_unbiased {B : ℕ} (hB : 0 < B) (V : Finset (Fin n) → H)
    (i : Fin n) (πs : Fin B → Ω → Equiv.Perm (Fin n))
    (hlaw : ∀ b, HasLaw (πs b) (uniformMeasure n) μ) :
    ∫ ω, samplePermShapley B V (fun b => πs b ω) i ∂μ = Shapley.shapleyValue V i := by
  let g : Equiv.Perm (Fin n) → H := fun π => permContribution V π i
  have hg : Measurable g := Measurable.of_discrete
  have hint : Integrable g (uniformMeasure n) := Integrable.of_finite
  have hd (b : Fin B) : IdentDistrib (πs b) id μ (uniformMeasure n) :=
    ⟨(hlaw b).aemeasurable, measurable_id.aemeasurable, by
      rw [Measure.map_id, (hlaw b).map_eq]⟩
  have hbint (b : Fin B) : Integrable (g ∘ πs b) μ :=
    ((hd b).comp hg).integrable_iff.mpr (by simpa only [Function.comp_id] using hint)
  change ∫ ω, (B : ℝ)⁻¹ • ∑ b : Fin B, (g ∘ πs b) ω ∂μ = _
  rw [integral_smul, integral_finset_sum _ (fun b _ => hbint b)]
  have hmean (b : Fin B) : ∫ ω, (g ∘ πs b) ω ∂μ = Shapley.shapleyValue V i := by
    rw [(hlaw b).integral_comp hint.aestronglyMeasurable]
    exact integral_permContribution_uniform V i
  simp only [hmean, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by positivity : (B : ℝ) ≠ 0), one_smul]

/-- Strong-law almost-sure convergence of the uniform-permutation Shapley estimator. -/
theorem samplePermShapley_tendsto_ae (V : Finset (Fin n) → H) (i : Fin n)
    (πs : ℕ → Ω → Equiv.Perm (Fin n))
    (hlaw : ∀ b, HasLaw (πs b) (uniformMeasure n) μ)
    (hindep : Pairwise fun b c => πs b ⟂ᵢ[μ] πs c) :
    ∀ᵐ ω ∂μ, Tendsto (fun B => samplePermShapley B V (fun b => πs b.val ω) i)
      atTop (𝓝 (Shapley.shapleyValue V i)) := by
  let g : Equiv.Perm (Fin n) → H := fun π => permContribution V π i
  have hg : Measurable g := Measurable.of_discrete
  have hint : Integrable g (uniformMeasure n) := Integrable.of_finite
  have hd (b : ℕ) : IdentDistrib (πs b) id μ (uniformMeasure n) :=
    ⟨(hlaw b).aemeasurable, measurable_id.aemeasurable, by
      rw [Measure.map_id, (hlaw b).map_eq]⟩
  have h0int : Integrable (g ∘ πs 0) μ :=
    ((hd 0).comp hg).integrable_iff.mpr (by simpa only [Function.comp_id] using hint)
  have hident (b : ℕ) : IdentDistrib (g ∘ πs b) (g ∘ πs 0) μ μ :=
    ((hd b).trans (hd 0).symm).comp hg
  have hind : Pairwise fun b c => (g ∘ πs b) ⟂ᵢ[μ] (g ∘ πs c) :=
    fun b c hbc => (hindep hbc).comp hg hg
  have h := strong_law_ae (fun b => g ∘ πs b) h0int hind hident
  have hmean : ∫ ω, g (πs 0 ω) ∂μ = Shapley.shapleyValue V i := by
    change ∫ ω, (g ∘ πs 0) ω ∂μ = _
    rw [(hlaw 0).integral_comp hint.aestronglyMeasurable]
    exact integral_permContribution_uniform V i
  have hsample (B : ℕ) (ω : Ω) : samplePermShapley B V (fun b => πs b.val ω) i =
      (B : ℝ)⁻¹ • ∑ b ∈ range B, g (πs b ω) := by
    unfold samplePermShapley
    rw [Fin.sum_univ_eq_sum_range (fun b => permContribution V (πs b ω) i) B]
  simpa only [hsample, Function.comp_def, hmean] using h

end Sampling

end Thesis.DayAhead.ShapleyPermutations
