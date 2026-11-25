import Thesis.DayAhead.ClearingOperatorPriceCurves.PriceCurveHilbert
import Thesis.DayAhead.ForecastingImpact.EmpiricalGeometry
import Thesis.DayAhead.FunctionalDataAnalysis.LimitTheorems
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! # Empirical coordinate scales, rolling differences and level covariance

These are definitions and analytic identities. Positivity of the observed
sample scales remains a data claim; inverse operators require it explicitly.
-/

noncomputable section
namespace Thesis.DayAhead.EmpiricalCoordinates

open MeasureTheory
open scoped BigOperators
open PriceCurveHilbert

def coordinate (i : Fin 2) : PricePair →L[ℝ] ℝ :=
  (if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    pairEquiv.symm.toContinuousLinearMap

def coordinateLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (i : Fin 2) :
    PriceHilbertSpace μ →L[ℝ] Lp ℝ 2 μ := (coordinate i).compLpL 2 μ

def pairScaling (a b : ℝ) : PricePair →L[ℝ] PricePair :=
  pairEquiv.toContinuousLinearMap.comp
    (((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (b • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp pairEquiv.symm.toContinuousLinearMap)

theorem pairScaling_apply (a b : ℝ) (x : ℝ × ℝ) :
    pairScaling a b (pairEquiv x) = pairEquiv (a * x.1, b * x.2) := by
  change pairEquiv (a * (pairEquiv.symm (pairEquiv x)).1,
    b * (pairEquiv.symm (pairEquiv x)).2) = pairEquiv (a * x.1, b * x.2)
  rw [pairEquiv.symm_apply_apply]

theorem pairScaling_inverse (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (x : PricePair) :
    pairScaling a⁻¹ b⁻¹ (pairScaling a b x) = x := by
  obtain ⟨y, rfl⟩ := pairEquiv.surjective x
  simp only [pairScaling_apply]
  congr 1
  ext <;> simp [ha, hb]

/-- The daily mean squared coordinate norm uses all 24 hours. -/
def dailySquaredScale {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (difference : Fin 24 → H) (coordinate : H →L[ℝ] G) : ℝ :=
  (1 / 24 : ℝ) * ∑ h, ‖coordinate (difference h)‖ ^ 2

def rollingWeight (α : ℝ) (lag : Fin 5) : ℝ := (1 - α) ^ (lag.val + 1)

theorem rollingWeight_pos {α : ℝ} (hα : α < 1) (lag : Fin 5) :
    0 < rollingWeight α lag := pow_pos (sub_pos.mpr hα) _

theorem rolling_denominator_pos {α : ℝ} (hα : α < 1) :
    0 < ∑ lag : Fin 5, rollingWeight α lag :=
  Finset.sum_pos (fun lag _ => rollingWeight_pos hα lag) Finset.univ_nonempty

/-- Original label: `defn:rolling-coordinate-scales`.
Only the five strictly preceding dates enter this formula. At missing dates
the thesis uses the formula only when every referenced observation exists. -/
def rollingSquaredScale (α : ℝ) (dailySquared : ℤ → ℝ) (d : ℤ) : ℝ :=
  (∑ lag : Fin 5, rollingWeight α lag * dailySquared (d - (lag.val + 1))) /
    ∑ lag : Fin 5, rollingWeight α lag

def rollingScale (α : ℝ) (dailySquared : ℤ → ℝ) (d : ℤ) : ℝ :=
  Real.sqrt (rollingSquaredScale α dailySquared d)

theorem rollingSquaredScale_nonneg {α : ℝ} (hα : α < 1)
    (dailySquared : ℤ → ℝ) (hdata : ∀ d, 0 ≤ dailySquared d) (d : ℤ) :
    0 ≤ rollingSquaredScale α dailySquared d := by
  apply div_nonneg _ (rolling_denominator_pos hα).le
  exact Finset.sum_nonneg fun lag _ => mul_nonneg (rollingWeight_pos hα lag).le (hdata _)

section Levels

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Diagonal coordinate scaling on the actual space of Euclidean-valued L² curves. -/
def scalingLp (μ : Measure Ω) (a b : ℝ) :
    PriceHilbertSpace μ →L[ℝ] PriceHilbertSpace μ := (pairScaling a b).compLpL 2 μ

theorem scalingLp_mul (a b c d : ℝ) (f : PriceHilbertSpace μ) :
    scalingLp μ a b (scalingLp μ c d f) = scalingLp μ (a * c) (b * d) f := by
  apply Lp.ext
  filter_upwards [(pairScaling a b).coeFn_compLpL (scalingLp μ c d f),
    (pairScaling c d).coeFn_compLpL f, (pairScaling (a * c) (b * d)).coeFn_compLpL f]
    with u h₁ h₂ h₃
  change scalingLp μ a b (scalingLp μ c d f) u = _ at h₁
  change scalingLp μ c d f u = _ at h₂
  change scalingLp μ (a * c) (b * d) f u = _ at h₃
  rw [h₁, h₂, h₃]
  obtain ⟨x, hx⟩ := pairEquiv.surjective (f u)
  rw [← hx]
  simp only [pairScaling_apply, mul_assoc]

/-- Coordinate-wise reciprocals invert the diagonal map when the two scales are nonzero. -/
theorem scalingLp_inverse (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (f : PriceHilbertSpace μ) :
    scalingLp μ a⁻¹ b⁻¹ (scalingLp μ a b f) = f := by
  apply Lp.ext
  filter_upwards [(pairScaling a⁻¹ b⁻¹).coeFn_compLpL (scalingLp μ a b f),
    (pairScaling a b).coeFn_compLpL f] with u h₁ h₂
  change scalingLp μ a⁻¹ b⁻¹ (scalingLp μ a b f) u = _ at h₁
  change scalingLp μ a b f u = _ at h₂
  rw [h₁, h₂, pairScaling_inverse a b ha hb]

private theorem coordinate_pairEquiv (i : Fin 2) (x : ℝ × ℝ) :
    coordinate i (pairEquiv x) = if i = 0 then x.1 else x.2 := by
  unfold coordinate
  rw [ContinuousLinearMap.comp_apply]
  change (if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)
    (pairEquiv.symm (pairEquiv x)) = _
  rw [pairEquiv.symm_apply_apply]
  split <;> rfl

theorem coordinateLp_scaling (i : Fin 2) (a b : ℝ) (f : PriceHilbertSpace μ) :
    coordinateLp μ i (scalingLp μ a b f) = (if i = 0 then a else b) • coordinateLp μ i f := by
  apply Lp.ext
  filter_upwards [(coordinate i).coeFn_compLpL (scalingLp μ a b f),
    (pairScaling a b).coeFn_compLpL f, (coordinate i).coeFn_compLpL f,
    Lp.coeFn_smul (if i = 0 then a else b) (coordinateLp μ i f)] with u h₁ h₂ h₃ h₄
  change coordinateLp μ i (scalingLp μ a b f) u = _ at h₁
  change scalingLp μ a b f u = _ at h₂
  change coordinateLp μ i f u = _ at h₃
  rw [h₁, h₂, h₄]
  change _ = (if i = 0 then a else b) * (coordinateLp μ i f u)
  rw [h₃]
  obtain ⟨x, hx⟩ := pairEquiv.surjective (f u)
  rw [← hx, pairScaling_apply, coordinate_pairEquiv, coordinate_pairEquiv]
  split <;> rfl

/-- The divisor is the number of retained observations. Applied to centred curves,
this is total empirical variance in a single coordinate. -/
def meanSqNorm {H : Type*} [SeminormedAddCommGroup H] (s : Finset ι) (x : ι → H) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ t ∈ s, ‖x t‖ ^ 2

theorem meanSqNorm_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (s : Finset ι) (x : ι → H) (a : ℝ) :
    meanSqNorm s (fun t => a • x t) = a ^ 2 * meanSqNorm s x := by
  simp only [meanSqNorm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  ring

/-- The multiplicative factor K⁻¹ᐟ² in the level-score analysis, for K > 0. -/
def invRms {H : Type*} [SeminormedAddCommGroup H] (s : Finset ι) (x : ι → H) : ℝ :=
  (Real.sqrt (meanSqNorm s x))⁻¹

theorem meanSqNorm_rescaled {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (s : Finset ι) (x : ι → H) (hx : 0 < meanSqNorm s x) :
    meanSqNorm s (fun t => invRms s x • x t) = 1 := by
  rw [meanSqNorm_smul, invRms, inv_pow, Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']

theorem invRms_smul_mul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (s : Finset ι) (x : ι → H) {a : ℝ} (ha : 0 < a) :
    invRms s (fun t => a • x t) * a = invRms s x := by
  rw [invRms, meanSqNorm_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one, invRms]

/-- The two coordinates of W_level are fitted to the same finite sample of centred curves. -/
def levelScaling (s : Finset ι) (x : ι → PriceHilbertSpace μ) :
    PriceHilbertSpace μ →L[ℝ] PriceHilbertSpace μ :=
  scalingLp μ (invRms s (fun t => coordinateLp μ 0 (x t)))
    (invRms s (fun t => coordinateLp μ 1 (x t)))

theorem levelScaling_unit_variance (s : Finset ι) (x : ι → PriceHilbertSpace μ) (i : Fin 2)
    (hi : 0 < meanSqNorm s (fun t => coordinateLp μ i (x t))) :
    meanSqNorm s (fun t => coordinateLp μ i (levelScaling s x (x t))) = 1 := by
  fin_cases i <;> simpa only [levelScaling, coordinateLp_scaling, if_pos, if_neg, zero_ne_one,
    one_ne_zero] using meanSqNorm_rescaled s (fun t => coordinateLp μ _ (x t)) hi

/-- Any positive preliminary coordinate scales cancel, including the inverse
mean-norm scales in the manuscript's ξ. -/
theorem levelScaling_initial_scales_cancel (s : Finset ι) (x : ι → PriceHilbertSpace μ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : PriceHilbertSpace μ) :
    levelScaling s (fun t => scalingLp μ a b (x t)) (scalingLp μ a b f) =
      levelScaling s x f := by
  simp only [levelScaling, coordinateLp_scaling, if_pos, one_ne_zero, if_false, scalingLp_mul]
  rw [invRms_smul_mul s _ ha, invRms_smul_mul s _ hb]

/-- The Hilbert norm uses the sum of the two squared coordinate L² norms. -/
theorem norm_sq_coordinates (f : PriceHilbertSpace μ) :
    ‖f‖ ^ 2 = ‖coordinateLp μ 0 f‖ ^ 2 + ‖coordinateLp μ 1 f‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, L2.inner_def]
  rw [← integral_add (L2.integrable_inner (𝕜 := ℝ) (coordinateLp μ 0 f) _)
    (L2.integrable_inner (𝕜 := ℝ) (coordinateLp μ 1 f) _)]
  apply integral_congr_ae
  filter_upwards [(coordinate 0).coeFn_compLpL f, (coordinate 1).coeFn_compLpL f]
    with u hq hp
  change coordinateLp μ 0 f u = _ at hq
  change coordinateLp μ 1 f u = _ at hp
  rw [hq, hp]
  obtain ⟨x, hx⟩ := pairEquiv.surjective (f u)
  rw [← hx, coordinate_pairEquiv, coordinate_pairEquiv]
  rfl

/-- The two unit-variance coordinates therefore have total empirical variance two. -/
theorem levelScaling_total_variance (s : Finset ι) (x : ι → PriceHilbertSpace μ)
    (hq : 0 < meanSqNorm s (fun t => coordinateLp μ 0 (x t)))
    (hp : 0 < meanSqNorm s (fun t => coordinateLp μ 1 (x t))) :
    meanSqNorm s (fun t => levelScaling s x (x t)) = 2 := by
  have total (y : ι → PriceHilbertSpace μ) :
      meanSqNorm s y = meanSqNorm s (fun t => coordinateLp μ 0 (y t)) +
        meanSqNorm s (fun t => coordinateLp μ 1 (y t)) := by
    simp only [meanSqNorm, norm_sq_coordinates, Finset.sum_add_distrib, mul_add]
  rw [total, levelScaling_unit_variance s x 0 hq, levelScaling_unit_variance s x 1 hp]
  norm_num

/-- The diagonal map is symmetric in the Euclidean-valued L² inner product. -/
theorem scalingLp_symmetric (a b : ℝ) (f g : PriceHilbertSpace μ) :
    inner ℝ (scalingLp μ a b f) g = inner ℝ f (scalingLp μ a b g) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(pairScaling a b).coeFn_compLpL f, (pairScaling a b).coeFn_compLpL g]
    with u hf hg
  change scalingLp μ a b f u = _ at hf
  change scalingLp μ a b g u = _ at hg
  rw [hf, hg]
  obtain ⟨x, hx⟩ := pairEquiv.surjective (f u)
  obtain ⟨y, hy⟩ := pairEquiv.surjective (g u)
  rw [← hx, ← hy, pairScaling_apply, pairScaling_apply]
  change y.1 * (a * x.1) + y.2 * (b * x.2) = (a * y.1) * x.1 + (b * y.2) * x.2
  ring

/-- On centred data the empirical covariance is the average of the rank-one
operators. Scaling the observations gives the manuscript's W Σ W formula. -/
theorem covariance_scaling (a b : ℝ) (x : ℕ → PriceHilbertSpace μ) (n : ℕ) :
    LimitTheorems.rawSecondMomentOperator (fun t (_ : Unit) => scalingLp μ a b (x t)) n () =
      ((scalingLp μ a b).comp
        (LimitTheorems.rawSecondMomentOperator (fun t (_ : Unit) => x t) n ())).comp
          (scalingLp μ a b) := by
  ext1 f
  apply ext_inner_left ℝ
  intro g
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← scalingLp_symmetric,
    LimitTheorems.inner_rawSecondMomentOperator_apply,
    LimitTheorems.inner_rawSecondMomentOperator_apply]
  simp only [LimitTheorems.scalarProjection, scalingLp_symmetric]

/-- The initial scale is the mean norm of the centred coordinate. -/
def meanCoordinateScale (s : Finset ι) (z : ι → PriceHilbertSpace μ) (i : Fin 2) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ t ∈ s, ‖coordinateLp μ i (z t - EmpiricalGeometry.cellMean s z)‖

/-- Original label: `defn:rolling-coordinate-scales`.
The predecessor is supplied by the caller. For positive fitted scales, the
standardised difference reconstructs the original observation exactly. -/
theorem rolling_difference_reconstruction {q p : ℝ} (hq : 0 < q) (hp : 0 < p)
    (today previous : PriceHilbertSpace μ) :
    previous + scalingLp μ q p (scalingLp μ q⁻¹ p⁻¹ (today - previous)) = today := by
  have hinv := scalingLp_inverse q⁻¹ p⁻¹ (inv_ne_zero hq.ne') (inv_ne_zero hp.ne')
    (today - previous)
  simp only [inv_inv] at hinv
  rw [hinv]
  abel

/-- On any finite-dimensional Hilbert subspace carrying the fitted sample,
the trace of its empirical rank-one covariance is two. The subspace can be
the span of the rescaled observations or the numerical grid space. -/
theorem levelScaling_covariance_trace (s : Finset ι) (x : ι → PriceHilbertSpace μ)
    (hq : 0 < meanSqNorm s (fun t => coordinateLp μ 0 (x t)))
    (hp : 0 < meanSqNorm s (fun t => coordinateLp μ 1 (x t)))
    (E : Submodule ℝ (PriceHilbertSpace μ)) [FiniteDimensional ℝ E]
    (y : ι → E) (hy : ∀ t ∈ s, (y t : PriceHilbertSpace μ) = levelScaling s x (x t)) :
    LinearMap.trace ℝ E ((s.card : ℝ)⁻¹ • ∑ t ∈ s,
      (FunctionalData.tensorProduct (y t) (y t)).toLinearMap) = 2 := by
  rw [← levelScaling_total_variance s x hq hp]
  simp only [meanSqNorm, map_smul, map_sum, smul_eq_mul, FunctionalData.tensorProduct,
    InnerProductSpace.toLinearMap_rankOne, LinearMap.trace_smulRight]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [← hy t ht]
  exact real_inner_self_eq_norm_sq (y t)

end Levels

section ScoreCorrelations

variable {Hour : Type*} [DecidableEq Hour]

/-- Scores of a single component are centred using every retained date at that delivery hour. -/
def hourCentredScore (T : Finset (ℤ × Hour)) (score : ℤ × Hour → ℝ) (t : ℤ × Hour) : ℝ :=
  score t - EmpiricalGeometry.cellMean (T.filter fun u => u.2 = t.2) score

/-- Calendar-day lags keep the delivery hour. The three sums use the same set of pairs. -/
def scoreLagPairs (T : Finset (ℤ × Hour)) (k : ℕ) : Finset (ℤ × Hour) :=
  T.filter fun t => (t.1 + k, t.2) ∈ T

def scoreAutocorrelation (T : Finset (ℤ × Hour)) (score : ℤ × Hour → ℝ) (k : ℕ) : ℝ :=
  let s := scoreLagPairs T k
  let c := hourCentredScore T score
  (∑ t ∈ s, c t * c (t.1 + k, t.2)) /
    (Real.sqrt (∑ t ∈ s, c t ^ 2) * Real.sqrt (∑ t ∈ s, c (t.1 + k, t.2) ^ 2))

theorem scoreAutocorrelation_bound (T : Finset (ℤ × Hour)) (score : ℤ × Hour → ℝ) (k : ℕ)
    (h₁ : 0 < ∑ t ∈ scoreLagPairs T k, hourCentredScore T score t ^ 2)
    (h₂ : 0 < ∑ t ∈ scoreLagPairs T k, hourCentredScore T score (t.1 + k, t.2) ^ 2) :
    |scoreAutocorrelation T score k| ≤ 1 :=
  EmpiricalGeometry.paired_autocorrelation_bound (scoreLagPairs T k) (hourCentredScore T score)
    (fun t => hourCentredScore T score (t.1 + k, t.2)) h₁ h₂

end ScoreCorrelations

end Thesis.DayAhead.EmpiricalCoordinates
