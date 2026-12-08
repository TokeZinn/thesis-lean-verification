import Thesis.Appendices.DayAheadNumerical.GridFits

/-! # Clipping the isotonic projection at the two price bounds -/

noncomputable section
namespace Thesis.DayAhead.GridFits

open Set Filter Topology

/-- Two-sided perturbations which are constant on the level blocks of the
isotonic fit stay in the cone for all sufficiently small parameters. -/
private theorem level_perturbation {n : ℕ} (p d : Vector n) (hp : Monotone p)
    (hd : ∀ i j, p i = p j → d i = d j) :
    ∀ᶠ t : ℝ in 𝓝 0, Monotone (p + t • d) := by
  have pair (i j : Fin n) : ∀ᶠ t : ℝ in 𝓝 0, i ≤ j → p i + t * d i ≤ p j + t * d j := by
    by_cases hij : i ≤ j
    · rcases (hp hij).lt_or_eq with hlt | he
      · have hcont (k : Fin n) : Continuous (fun t : ℝ => p k + t * d k) := by fun_prop
        have h := (isOpen_lt (hcont i) (hcont j)).mem_nhds (x := (0 : ℝ)) (by simpa using hlt)
        filter_upwards [h] with t ht
        exact fun _ => le_of_lt ht
      · exact Eventually.of_forall fun t _ => by rw [he, hd i j he]
    · exact Eventually.of_forall fun _ h => (hij h).elim
  exact eventually_all.mpr fun i => eventually_all.mpr fun j => pair i j

private theorem residual_orthogonal {n : ℕ} (u d : Vector n)
    (hd : ∀ i j, quantityFit u i = quantityFit u j → d i = d j) :
    inner ℝ (u - quantityFit u) d = 0 := by
  let p := quantityFit u
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero (quantitySet_convex n)
    (quantityFit_mem u)).mp (quantityFit_existsUnique n u).choose_spec.1.2
  have hnear := level_perturbation p d (quantityFit_mem u) hd
  have bound {t : ℝ} (ht : Monotone (p + t • d)) : t * inner ℝ (u - p) d ≤ 0 := by
    simpa only [p, add_sub_cancel_left, real_inner_smul_right] using hvar (p + t • d) ht
  obtain ⟨t, ht, htpos⟩ := (hnear.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨s, hs, hsneg⟩ := (hnear.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : Set.Iio (0 : ℝ) ∈ 𝓝[<] 0)).exists
  exact le_antisymm (nonpos_of_mul_nonpos_right (bound ht) htpos)
    (nonneg_of_mul_nonpos_right (bound hs) hsneg)

/-- Original label: `prop:app-isotonic-properties`.
The box-constrained price fit clips the unbounded isotonic projection.
The residual is orthogonal to the clipped vector because clipping is
constant on each fitted level block. -/
theorem priceFit_eq_clip {n : ℕ} (lo hi : ℝ) (h : lo ≤ hi) (u : Vector n) :
    priceFit lo hi h u = WithLp.toLp 2 (fun i => min (max (quantityFit u i) lo) hi) := by
  let p := quantityFit u
  let c : Vector n := WithLp.toLp 2 (fun i => min (max (p i) lo) hi)
  have hc : c ∈ priceSet n lo hi := ⟨fun i j hij =>
    min_le_min (max_le_max (quantityFit_mem u hij) le_rfl) le_rfl,
    fun i => ⟨le_min (le_max_right _ _) h, min_le_right _ _⟩⟩
  have hr : inner ℝ (u - p) c = 0 :=
    residual_orthogonal u c (fun i j he => by
      change min (max (p i) lo) hi = _
      rw [show p i = p j from he])
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero (quantitySet_convex n)
    (quantityFit_mem u)).mp (quantityFit_existsUnique n u).choose_spec.1.2
  apply ((priceFit_existsUnique n lo hi h u).choose_spec.2 c ⟨hc, ?_⟩).symm
  apply (norm_eq_iInf_iff_real_inner_le_zero (priceSet_convex n lo hi) hc).mpr
  intro y hy
  have hcone : inner ℝ (u - p) y ≤ 0 := by
    have hm : p + y ∈ quantitySet n := fun i j hij =>
      add_le_add (quantityFit_mem u hij) (hy.1 hij)
    simpa only [p, add_sub_cancel_left] using hvar (p + y) hm
  have hbox : inner ℝ (p - c) (y - c) ≤ 0 := by
    rw [PiLp.inner_apply]
    apply Finset.sum_nonpos
    intro i _
    change (y i - c i) * (p i - c i) ≤ 0
    rcases le_or_gt (p i) lo with hlo | hlo
    · have hci : c i = lo := by simp [c, max_eq_right hlo, min_eq_left h]
      rw [hci]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hy.2 i).1) (sub_nonpos.mpr hlo)
    · rcases le_or_gt (p i) hi with hhi | hhi
      · have hci : c i = p i := by simp [c, max_eq_left hlo.le, min_eq_left hhi]
        rw [hci, sub_self, mul_zero]
      · have hci : c i = hi := by simp [c, max_eq_left hlo.le, min_eq_right hhi.le]
        rw [hci]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy.2 i).2) (sub_nonneg.mpr hhi.le)
  calc
    inner ℝ (u - c) (y - c) = inner ℝ (u - p) (y - c) + inner ℝ (p - c) (y - c) := by
      rw [← inner_add_left]; congr 1; abel
    _ ≤ 0 := by rw [inner_sub_right, hr, sub_zero]; linarith

end Thesis.DayAhead.GridFits
