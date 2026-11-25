import Thesis.DayAhead.ClearingOperatorPriceCurves.ImpactThresholds
import Thesis.DayAhead.ClearingOperatorPriceCurves.EquilibriumQuantity

/-! # Marginal and completed-graph midpoints on the same step schedules

Both sides consist of two one-MWh tranches. For the interpolated book, zero-volume
knots start each flat tranche at its order price.
-/

noncomputable section
namespace Thesis.DayAhead.SelectorComparison

open Set Foundations.MarketRepresentation
open Foundations.MarketClearing Sorting Equilibrium MidpointPrice
open ThresholdClearing SeparationAlgebra
open ImpactBaseline ImpactThresholds

private def orders (first second : ℝ) : Tuple LimitOrder :=
  ⟨2, fun i => mkLimitOrder (![first, second] i) 1⟩

/-- Two one-MWh asks at 10 and 30 and two one-MWh bids at 100 and 20. -/
def fourOrders : MarketTuple :=
  taggedConcat (X := MarketOrderPayload) .sell .buy (orders 10 30) (orders 100 20)

private theorem sell_side : sellOrders fourOrders = orders 10 30 :=
  separationComponent_taggedConcat_left (X := MarketOrderPayload) OrderSide.sell OrderSide.buy
    (by decide) (orders 10 30) (orders 100 20)

private theorem buy_side : buyOrders fourOrders = orders 100 20 :=
  separationComponent_taggedConcat_right (X := MarketOrderPayload) OrderSide.sell OrderSide.buy
    (by decide) (orders 10 30) (orders 100 20)

private theorem sell_cut (p : ℝ) : sellCut fourOrders p =
    (if 10 ≤ p then 1 else 0) + (if 30 ≤ p then 1 else 0) := by
  rw [sellCut, sell_side]
  change (∑ i : Fin 2, if (![10, 30] i : ℝ) ≤ p then (1 : Quantity) else 0) = _
  rw [Fin.sum_univ_two]
  rfl

private theorem buy_cut (p : ℝ) : buyCut fourOrders p =
    (if p ≤ 100 then 1 else 0) + (if p ≤ 20 then 1 else 0) := by
  rw [buyCut, buy_side]
  change (∑ i : Fin 2, if p ≤ (![100, 20] i : ℝ) then (1 : Quantity) else 0) = _
  rw [Fin.sum_univ_two]
  rfl

theorem matched_volume : marketEquilibriumQuantity fourOrders = 1 := by
  rw [marketEquilibriumQuantity_eq_bookVolume, sell_side, buy_side]
  change thresholdVolume (![10, 30] : Fin 2 → ℝ) (fun _ => 1)
    (![100, 20] : Fin 2 → ℝ) (fun _ => 1) = 1
  unfold thresholdVolume
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨i, j⟩ _
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;>
      simp only [below, above, Fin.sum_univ_two] <;> norm_num
  · apply le_trans _ (Finset.le_sup (f := _) (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2)))
    simp only [below, above, Fin.sum_univ_two]
    norm_num

theorem marginal_midpoint : marketMidpointPrice fourOrders = 55 := by
  have hpos : fourOrders ∈ MarketImpact.positiveStates := by
    change 0 < marketEquilibriumQuantity fourOrders
    rw [matched_volume]
    exact zero_lt_one
  have hs (p : ℝ) : sellMarginal fourOrders ≤ p ↔ 10 ≤ p := by
    rw [sellMarginal_le_iff fourOrders hpos, matched_volume, sell_cut]
    split_ifs <;> norm_num <;> linarith
  have hb (p : ℝ) : p ≤ buyMarginal fourOrders ↔ p ≤ 100 := by
    rw [le_buyMarginal_iff fourOrders hpos, matched_volume, buy_cut]
    split_ifs <;> norm_num <;> linarith
  have hs' := le_antisymm ((hs 10).mpr le_rfl) ((hs _).mp le_rfl)
  have hb' := le_antisymm ((hb _).mp le_rfl) ((hb 100).mpr le_rfl)
  change (sellMarginal fourOrders + buyMarginal fourOrders) / 2 = 55
  rw [hs', hb']
  norm_num

private def volumes (i : Fin 4) : ℝ := if i.val = 1 ∨ i.val = 3 then 1 else 0

private def priceKnots (bound first second : ℝ) (i : Fin 5) : ℝ :=
  if i.val = 0 then bound else if i.val ≤ 2 then first else second

private def quantityKnots (i : Fin 5) : ℝ :=
  if i.val < 2 then 0 else if i.val < 4 then 1 else 2

/-- The same steps with the Chapter 10 price bounds and interpolation convention. -/
def stepBook : ExcessSupply.Book (-500) 3000 where
  sellCount := 4
  buyCount := 4
  sellPrice := priceKnots (-500) 10 30
  buyPrice := priceKnots 3000 100 20
  sellVolume := volumes
  buyVolume := volumes
  sellVolume_nonneg := by intro i; fin_cases i <;> norm_num [volumes]
  buyVolume_nonneg := by intro i; fin_cases i <;> norm_num [volumes]
  sellPrice_zero := rfl
  buyPrice_zero := rfl
  sellPrice_monotone := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    unfold priceKnots
    split_ifs <;> norm_num <;> omega
  buyPrice_antitone := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    unfold priceKnots
    split_ifs <;> norm_num <;> omega
  sellPrice_bounds := by intro i; unfold priceKnots; split_ifs <;> norm_num [mem_Icc]
  buyPrice_bounds := by intro i; unfold priceKnots; split_ifs <;> norm_num [mem_Icc]

private theorem cumulative_volumes :
    InterpolatedSide.cumulative volumes = quantityKnots := by
  funext i
  fin_cases i <;> norm_num [InterpolatedSide.cumulative, volumes, quantityKnots] <;> norm_cast

private theorem step_curve (bound a b q : ℝ) (hq : q ∈ Ioc 0 2) :
    InterpolatedSide.curve (priceKnots bound a b) (InterpolatedSide.cumulative volumes) q =
      if q ≤ 1 then a else b := by
  have hmono := InterpolatedSide.cumulative_monotone volumes stepBook.sellVolume_nonneg
  have hz := InterpolatedSide.cumulative_zero volumes
  by_cases h : q ≤ 1
  · rw [if_pos h, InterpolatedSide.curve_on_cell _ _ hmono hz (1 : Fin 4) (by
      simpa [InterpolatedSide.cell, cumulative_volumes, quantityKnots] using And.intro hq.1 h)]
    norm_num [cumulative_volumes, priceKnots, quantityKnots, InterpolatedSide.interpolate]
    ring
  · rw [if_neg h, InterpolatedSide.curve_on_cell _ _ hmono hz (3 : Fin 4) (by
      simpa [InterpolatedSide.cell, cumulative_volumes, quantityKnots] using
        And.intro (lt_of_not_ge h) hq.2)]
    norm_num [cumulative_volumes, priceKnots, quantityKnots, InterpolatedSide.interpolate]
    ring

private theorem offered_steps (S : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hS : ∀ q ∈ Ioc (0 : ℝ) 2, S q = if q ≤ 1 then a else b) (p : ℝ) :
    ExcessSupply.offered 2 S p = (if a ≤ p then 1 else 0) + (if b ≤ p then 1 else 0) := by
  by_cases hb : b ≤ p
  · rw [if_pos (hab.trans hb), if_pos hb]
    norm_num
    apply ExcessSupply.offered_eq_depth _ (by norm_num)
    intro q hq
    rw [hS q hq]
    split <;> first | exact hb | exact hab.trans hb
  by_cases ha : a ≤ p
  · rw [if_neg hb, if_pos ha, add_zero]
    apply le_antisymm
    · apply csSup_le (ExcessSupply.offeredSet_nonempty _ _ _)
      rintro q (rfl | ⟨hq, hprice⟩)
      · norm_num
      · by_contra! h
        simp [hS q hq, not_le.mpr h, hb] at hprice
    · apply le_csSup (ExcessSupply.offeredSet_bddAbove _ (by norm_num) _ _)
      exact Or.inr ⟨by norm_num [mem_Ioc], by simpa [hS 1 (by norm_num [mem_Ioc])] using ha⟩
  · rw [if_neg ha, if_neg hb, add_zero]
    apply ExcessSupply.offered_eq_zero
    intro q hq
    rw [hS q hq]
    split_ifs <;> assumption

/-- The interpolated input and four discrete orders give identical price cuts
on each side for every real price, including at the jumps. -/
theorem same_accepted_volumes (p : ℝ) :
    ExcessSupply.offered stepBook.sellDepth stepBook.supply p = (sellCut fourOrders p : ℝ) ∧
    ExcessSupply.offered stepBook.buyDepth (fun q => -stepBook.demand q) (-p) =
      (buyCut fourOrders p : ℝ) := by
  have hd : InterpolatedSide.cumulative volumes (Fin.last 4) = 2 := by
    rw [cumulative_volumes]
    norm_num [quantityKnots]
  change ExcessSupply.offered (InterpolatedSide.cumulative volumes (Fin.last 4)) _ _ = _ ∧
    ExcessSupply.offered (InterpolatedSide.cumulative volumes (Fin.last 4)) _ _ = _
  rw [hd, offered_steps stepBook.supply (by norm_num : (10 : ℝ) ≤ 30) (step_curve (-500) 10 30)]
  rw [offered_steps (fun q => -stepBook.demand q) (by norm_num : (-100 : ℝ) ≤ -20) (by
    intro q hq
    change -InterpolatedSide.curve (priceKnots 3000 100 20)
      (InterpolatedSide.cumulative volumes) q = _
    rw [step_curve 3000 100 20 q hq]
    split_ifs <;> norm_num)]
  rw [sell_cut, buy_cut]
  simp only [neg_le_neg_iff, NNReal.coe_add]
  split_ifs <;> norm_num

private theorem step_excess (p : ℝ) : stepBook.excess p =
    ((if 10 ≤ p then 1 else 0) + (if 30 ≤ p then 1 else 0)) -
    ((if p ≤ 100 then 1 else 0) + (if p ≤ 20 then 1 else 0)) := by
  rw [ExcessSupply.Book.excess, ExcessSupply.excess, (same_accepted_volumes p).1,
    (same_accepted_volumes p).2, sell_cut, buy_cut]
  split_ifs <;> norm_num

/-- The completed zero-excess interval retains both endpoints, although the
ordinary excess can jump at either one. -/
theorem zero_excess_interval :
    CompletedInverse.levelSet (-500) 3000 stepBook.excess 0 = Icc 20 30 := by
  have hmono : Monotone stepBook.excess :=
    ExcessSupply.excess_monotone _ _ stepBook.sellDepth_nonneg stepBook.buyDepth_nonneg _ _
  have hsign (p : ℝ) :
      (p < 20 → stepBook.excess p < 0) ∧ (30 < p → 0 < stepBook.excess p) ∧
      (p < 30 → stepBook.excess p ≤ 0) ∧ (20 < p → 0 ≤ stepBook.excess p) := by
    rw [step_excess]
    split_ifs <;> norm_num <;> grind
  ext p
  change (p ∈ Icc (-500 : ℝ) 3000 ∧ _ ∧ _) ↔ 20 ≤ p ∧ p ≤ 30
  rw [CompletedInverse.leftLim_le_iff _ hmono, CompletedInverse.le_rightLim_iff _ hmono]
  constructor
  · rintro ⟨_, hl, hr⟩
    constructor
    · by_contra! hp
      obtain ⟨x, hx, hx'⟩ := exists_between hp
      exact (not_le_of_gt ((hsign x).1 hx')) (hr x hx)
    · by_contra! hp
      obtain ⟨x, hx, hx'⟩ := exists_between hp
      exact (not_le_of_gt ((hsign x).2.1 hx)) (hl x hx')
  · rintro ⟨hl, hr⟩
    exact ⟨⟨by linarith, by linarith⟩, fun x hx => (hsign x).2.2.1 (hx.trans_le hr),
      fun x hx => (hsign x).2.2.2 (hl.trans_lt hx)⟩

theorem crossing_midpoint : stepBook.crossingPrice = 25 := by
  change (sInf (CompletedInverse.levelSet (-500) 3000 stepBook.excess 0) +
    sSup (CompletedInverse.levelSet (-500) 3000 stepBook.excess 0)) / 2 = 25
  rw [zero_excess_interval, (isLeast_Icc (by norm_num : (20 : ℝ) ≤ 30)).csInf_eq,
    (isGreatest_Icc (by norm_num : (20 : ℝ) ≤ 30)).csSup_eq]
  norm_num

/-- Both operators execute one MWh on these schedules. -/
theorem crossing_volume : EquilibriumQuantity.Book.equilibriumQuantity stepBook = 1 := by
  have hs : stepBook.sellDepth = 2 := by
    change InterpolatedSide.cumulative volumes (Fin.last 4) = _
    rw [cumulative_volumes]
    norm_num [quantityKnots]
  have hb : stepBook.buyDepth = 2 := hs
  have hm : EquilibriumQuantity.Book.matchingSet stepBook = Icc 0 1 := by
    rw [EquilibriumQuantity.Book.matchingSet_eq_source, hs, hb, crossing_midpoint, min_self]
    ext q
    simp only [mem_insert_iff, mem_setOf_eq, mem_Icc]
    constructor
    · rintro (rfl | ⟨hq, hsq, _⟩)
      · norm_num
      · refine ⟨hq.1.le, ?_⟩
        by_contra! hbig
        have hval : stepBook.supply q = 30 := by
          simpa [not_le.mpr hbig] using step_curve (-500) 10 30 q hq
        linarith
    · rintro ⟨hq0, hq1⟩
      rcases hq0.eq_or_lt with heq | hpos
      · exact Or.inl heq.symm
      · have hq : q ∈ Ioc (0 : ℝ) 2 := ⟨hpos, by linarith⟩
        have hsq : stepBook.supply q = 10 := by simpa [hq1] using step_curve (-500) 10 30 q hq
        have hbq : stepBook.demand q = 100 := by simpa [hq1] using step_curve 3000 100 20 q hq
        exact Or.inr ⟨hq, by rw [hsq]; norm_num, by rw [hbq]; norm_num⟩
  rw [EquilibriumQuantity.Book.equilibriumQuantity, hm,
    (isGreatest_Icc (by norm_num : (0 : ℝ) ≤ 1)).csSup_eq]

end Thesis.DayAhead.SelectorComparison
