import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Measurability and boundedness of paths with one-sided limits -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Thesis.Foundations.Preliminary.RegularPaths

universe u v

/-- General ordered-domain helper for the restricted Lᵖ results below. -/
theorem measurable_of_right_continuous
    {α : Type u} {V : Type v} [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    {f : α → V} (hf : ∀ x, ContinuousWithinAt f (Ici x) x) : Measurable f := by
  apply measurable_of_isOpen
  intro U hU
  apply MeasurableSet.of_mem_nhdsGT
  intro x hx
  exact (hf x).mono Ioi_subset_Ici_self (hU.mem_nhds hx)

/-- General compact-domain helper used by the Lᵖ and Skorokhod arguments. -/
theorem bounded_range_of_right_continuous_left_limits
    {α : Type u} {V : Type v} [TopologicalSpace α] [LinearOrder α]
    [CompactSpace α] [PseudoMetricSpace V]
    {f : α → V} (hr : ∀ x, ContinuousWithinAt f (Ici x) x)
    (hl : ∀ x, ∃ l, Tendsto f (𝓝[Iio x] x) (𝓝 l)) :
    Bornology.IsBounded (Set.range f) := by
  rw [← image_univ]
  apply Bornology.isBounded_image_of_isLocallyBounded_of_isCompact isCompact_univ
  intro x
  obtain ⟨l, hl⟩ := hl x
  obtain ⟨L, hL, hLb⟩ := Metric.exists_isBounded_image_of_tendsto hl
  obtain ⟨R, hR, hRb⟩ := Metric.exists_isBounded_image_of_tendsto (hr x)
  refine ⟨L ∪ R, ?_, ?_⟩
  · have h : L ∪ R ∈ 𝓝[Iio x] x ⊔ 𝓝[Ici x] x :=
      mem_sup.mpr ⟨mem_of_superset hL subset_union_left,
        mem_of_superset hR subset_union_right⟩
    simpa only [← nhdsWithin_union, Iio_union_Ici, nhdsWithin_univ] using h
  · rw [image_union]
    exact hLb.union hRb

theorem memLp_restrict_of_right_continuous_left_limits
    {α : Type u} {V : Type v} [TopologicalSpace α] [LinearOrder α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    [NormedAddCommGroup V] [TopologicalSpace.SeparableSpace V]
    {s : Set α} [OrderTopology s] {μ : Measure α} [IsFiniteMeasure (μ.restrict s)]
    (hs : IsCompact s) (hsm : MeasurableSet s) {f : α → V}
    (hr : ∀ x ∈ s, ContinuousWithinAt f (s ∩ Ici x) x)
    (hl : ∀ x ∈ s, ∃ l, Tendsto f (𝓝[s ∩ Iio x] x) (𝓝 l))
    (p : ℝ≥0∞) : MemLp f p (μ.restrict s) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  have hright (x : s) : ContinuousWithinAt (fun y : s => f y) (Ici x) x := by
    exact (hr x x.property).comp continuous_subtype_val.continuousWithinAt
      (fun y hy => ⟨y.property, hy⟩)
  have hleft (x : s) : ∃ l, Tendsto (fun y : s => f y) (𝓝[Iio x] x) (𝓝 l) := by
    obtain ⟨l, hl⟩ := hl x x.property
    refine ⟨l, hl.comp ?_⟩
    exact continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin
      (fun y hy => ⟨y.property, hy⟩)
  have hm : Measurable (fun y : s => f y) := measurable_of_right_continuous hright
  have hb := bounded_range_of_right_continuous_left_limits hright hleft
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  apply MemLp.of_bound (aemeasurable_restrict_of_measurable_subtype hsm hm).aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hsm] with x hx
  exact hC (f x) ⟨⟨x, hx⟩, rfl⟩

theorem memLp_restrict_of_left_continuous_right_limits
    {α : Type u} {V : Type v} [TopologicalSpace α] [LinearOrder α]
    [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
    [NormedAddCommGroup V] [TopologicalSpace.SeparableSpace V]
    {s : Set α} [OrderTopology s] {μ : Measure α} [IsFiniteMeasure (μ.restrict s)]
    (hs : IsCompact s) (hsm : MeasurableSet s) {f : α → V}
    (hl : ∀ x ∈ s, ContinuousWithinAt f (s ∩ Iic x) x)
    (hr : ∀ x ∈ s, ∃ l, Tendsto f (𝓝[s ∩ Ioi x] x) (𝓝 l))
    (p : ℝ≥0∞) : MemLp f p (μ.restrict s) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  have hleft (x : s) : ContinuousWithinAt (fun y : s => f y) (Iic x) x := by
    exact (hl x x.property).comp continuous_subtype_val.continuousWithinAt
      (fun y hy => ⟨y.property, hy⟩)
  have hright (x : s) : ∃ l, Tendsto (fun y : s => f y) (𝓝[Ioi x] x) (𝓝 l) := by
    obtain ⟨l, hr⟩ := hr x x.property
    refine ⟨l, hr.comp ?_⟩
    exact continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin
      (fun y hy => ⟨y.property, hy⟩)
  have hm : Measurable (fun y : s => f y) :=
    measurable_of_right_continuous (α := OrderDual s) hleft
  letI : CompactSpace (OrderDual s) := ‹CompactSpace s›
  have hb := bounded_range_of_right_continuous_left_limits (α := OrderDual s) hleft hright
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  apply MemLp.of_bound (aemeasurable_restrict_of_measurable_subtype hsm hm).aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hsm] with x hx
  exact hC (f x) ⟨⟨x, hx⟩, rfl⟩

section Interval

variable {a b : ℝ} {X : Type v} [EMetricSpace X]

/-- Original label: `lem:regular-paths-bounded-borel`.
The countable open-set test uses distance to the complement. It works for
nonseparable spaces and allows distances between components to be infinite. -/
theorem measurable_limit [MeasurableSpace X] [BorelSpace X]
    {f : Icc a b → X} {g : ℕ → Icc a b → X}
    (hg : ∀ m, Measurable (g m)) (hlim : ∀ t, Tendsto (fun m => g m t) atTop (𝓝 (f t))) :
    Measurable f := by
  apply measurable_of_isOpen
  intro U hU
  let d := fun x : X => Metric.infEDist x Uᶜ
  have hd : Continuous d := Metric.continuous_infEDist
  have hpos (x : X) : 0 < d x ↔ x ∈ U := by
    simp only [d, Metric.infEDist_pos_iff_notMem_closure, hU.isClosed_compl.closure_eq,
      mem_compl_iff, not_not]
  let r := fun k : ℕ => ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hr : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have heq : f ⁻¹' U = ⋃ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, (g m) ⁻¹' (d ⁻¹' Ioi (r k)) := by
    ext t
    have ht : Tendsto (fun m => d (g m t)) atTop (𝓝 (d (f t))) :=
      (hd.tendsto _).comp (hlim t)
    simp only [mem_preimage, mem_iUnion, mem_iInter, mem_Ioi, ← hpos]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := (hr.eventually (gt_mem_nhds h)).exists
      exact ⟨k, eventually_atTop.1 (ht.eventually (lt_mem_nhds hk))⟩
    · rintro ⟨k, N, h⟩
      have hk : 0 < r k := ENNReal.inv_pos.mpr (by simp)
      exact hk.trans_le (ge_of_tendsto ht (eventually_atTop.2 ⟨N, fun m hm => (h m hm).le⟩))
  rw [heq]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      hg m ((isOpen_Ioi.preimage hd).measurableSet)

/-- The next node measured from either end. The grid has m = n + 1 cells. -/
private def node (h x : ℝ) : ℝ := (⌊x / h⌋₊ + 1 : ℝ) * h

private theorem node_bounds {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    x < node h x ∧ node h x ≤ x + h := by
  unfold node
  refine ⟨(div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _), ?_⟩
  rw [add_mul, one_mul]
  exact add_le_add_left ((le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx hh.le))) _

-- The cell indices lie in a finite initial segment of the naturals. Evaluating
-- the path at the corresponding endpoints requires no measurability of f.
omit [EMetricSpace X] in
private theorem measurable_step [MeasurableSpace X] {u : Icc a b → ℝ}
    (hu : Measurable u) (hub : ∀ t, u t ≤ b - a) {h : ℝ} (hh : 0 < h) (eval : ℝ → X) :
    Measurable (fun t => eval (node h (u t))) := by
  let cell : Icc a b → Iic ⌊(b - a) / h⌋₊ := fun t =>
    ⟨⌊u t / h⌋₊, Nat.floor_mono (div_le_div_of_nonneg_right (hub t) hh.le)⟩
  have hc : Measurable cell :=
    (Nat.floor_mono.measurable.comp (hu.div_const h)).subtype_mk
  exact (Measurable.of_discrete (f := fun i : Iic ⌊(b - a) / h⌋₊ =>
    eval ((i.val + 1 : ℝ) * h))).comp hc

/-- Original label: `lem:regular-paths-bounded-borel`.
The uniform grid approaches from the continuous side. The selected nodes
need not be monotone as the number of cells varies. -/
theorem measurable_grid [MeasurableSpace X] [BorelSpace X]
    (hab : a < b) {f : Icc a b → X}
    (hf : (∀ t, ContinuousWithinAt f (Ici t) t) ∨ (∀ t, ContinuousWithinAt f (Iic t) t)) :
    Measurable f := by
  let h := fun n : ℕ => (b - a) / (n + 1 : ℝ)
  have hh (n) : 0 < h n := div_pos (sub_pos.mpr hab) (by positivity)
  have hzero : Tendsto h atTop (𝓝 0) := by
    simpa only [h, Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (b-a)).comp (tendsto_add_atTop_nat 1)
  have hnode (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun n => node (h n) x) atTop (𝓝 x) := by
    have hi : Tendsto (fun n => x + h n) atTop (𝓝 x) := by
      simpa using hzero.const_add x
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
      (fun n => (node_bounds (hh n) hx).1.le) (fun n => (node_bounds (hh n) hx).2)
  let p := projIcc a b hab.le
  have hp (t : Icc a b) : Tendsto p (𝓝 (t : ℝ)) (𝓝 t) := by
    simpa only [p, projIcc_of_mem hab.le t.property] using
      (continuous_projIcc (h := hab.le)).tendsto (t : ℝ)
  rcases hf with hr | hl
  · -- [t_{j-1}, t_j), with b fixed by projection.
    refine measurable_limit (g := fun n t => f (p (a + node (h n) (t.val - a)))) ?_ ?_
    · exact fun n => measurable_step (measurable_subtype_coe.sub_const a)
        (fun t => sub_le_sub_right t.property.2 a) (hh n) (fun x => f (p (a + x)))
    intro t
    apply (hr t).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨(hp t).comp ?_, Eventually.of_forall fun n => ?_⟩
    · simpa only [add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right] using
        (hnode _ (sub_nonneg.mpr t.property.1)).const_add a
    · change t.val ≤ (p (a + node (h n) (t.val - a))).val
      simp only [p, coe_projIcc]
      exact le_max_of_le_right (le_min t.property.2 (by
        linarith [(node_bounds (hh n) (sub_nonneg.mpr t.property.1)).1]))
  · -- (t_{j-1}, t_j], measured backwards from b, with a fixed.
    refine measurable_limit (g := fun n t => f (p (b - node (h n) (b - t.val)))) ?_ ?_
    · exact fun n => measurable_step (measurable_const.sub measurable_subtype_coe)
        (fun t => sub_le_sub_left t.property.1 b) (hh n) (fun x => f (p (b - x)))
    intro t
    apply (hl t).tendsto.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨(hp t).comp ?_, Eventually.of_forall fun n => ?_⟩
    · simpa only [sub_sub_cancel] using
        (hnode _ (sub_nonneg.mpr t.property.2)).const_sub b
    · change (p (b - node (h n) (b - t.val))).val ≤ t.val
      simp only [p, coe_projIcc]
      exact max_le t.property.1 (min_le_of_right_le (by
        linarith [(node_bounds (hh n) (sub_nonneg.mpr t.property.2)).1]))

-- Pick the next index still below the limit, but strictly closer to it.
-- The same construction in the dual order handles approach from above.
private theorem increasing_subseq {T : Type*} [LinearOrder T] [TopologicalSpace T]
    [OrderTopology T] {u : ℕ → T} {t : T}
    (hu : Tendsto u atTop (𝓝 t)) (hf : ∃ᶠ n in atTop, u n < t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (u ∘ φ) ∧ Tendsto (u ∘ φ) atTop (𝓝[<] t) := by
  let S := {n // u n < t}
  have next (i : S) : ∃ j : S, i.val < j.val ∧ u i.val < u j.val := by
    obtain ⟨j, hj, hij, hlt⟩ :=
      (hf.and_eventually ((eventually_gt_atTop i.val).and
        (hu.eventually (lt_mem_nhds i.property)))).exists
    exact ⟨⟨j, hj⟩, hij, hlt⟩
  obtain ⟨n, hn⟩ := hf.exists
  let s : ℕ → S := Nat.rec (motive := fun _ => S) ⟨n, hn⟩ fun _ i => (next i).choose
  let φ := fun k => (s k).val
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k => (next (s k)).choose_spec.1
  refine ⟨φ, hφ, strictMono_nat_of_lt_succ fun k => (next (s k)).choose_spec.2, ?_⟩
  exact tendsto_nhdsWithin_iff.2 ⟨hu.comp hφ.tendsto_atTop,
    Eventually.of_forall fun k => (s k).property⟩

private theorem component_clopen (x : X) : IsClopen (Metric.eball x ∞) := by
  refine ⟨isOpen_compl_iff.mp ?_, Metric.isOpen_eball⟩
  apply EMetric.isOpen_iff.mpr
  intro y hy
  refine ⟨∞, by simp, fun z hz hzx => hy ?_⟩
  change edist y x < ∞
  rw [Metric.mem_eball, edist_comm] at hz
  exact (edist_triangle y z x).trans_lt (ENNReal.add_lt_top.mpr ⟨hz, hzx⟩)

/-- Original label: `lem:regular-paths-bounded-borel`.
A sequence escaping every ball admits a convergent subsequence of times.
Approaching its limit strictly from one side forces a finite distance limit. -/
theorem bounded_by_subsequence {f : Icc a b → X} (t₀ : Icc a b)
    (hfin : ∀ t, edist (f t) (f t₀) < ∞)
    (hl : ∀ t, ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))
    (hr : ∀ t, ∃ l, Tendsto f (𝓝[>] t) (𝓝 l)) :
    Metric.ediam (range f) < ∞ := by
  by_contra hub
  have unbounded (n : ℕ) : ∃ t, (n : ℝ≥0∞) < edist (f t) (f t₀) := by
    by_contra! h
    apply hub
    refine lt_of_le_of_lt (Metric.ediam_le ?_)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top n, ENNReal.natCast_lt_top n⟩)
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact (edist_triangle _ (f t₀) _).trans (add_le_add (h s) (by rw [edist_comm]; exact h t))
  choose u hu using unbounded
  have hescape : Tendsto (fun n => edist (f (u n)) (f t₀)) atTop (𝓝 ∞) :=
    ENNReal.tendsto_nhds_top fun n => (eventually_ge_atTop n).mono fun k hk =>
      lt_of_le_of_lt (by exact_mod_cast hk) (hu k)
  obtain ⟨t, ψ, hψ, ht⟩ := CompactSpace.tendsto_subseq u
  have hdiv := hescape.comp hψ.tendsto_atTop
  have havoid : ∀ᶠ k in atTop, (u ∘ ψ) k < t ∨ t < (u ∘ ψ) k := by
    filter_upwards [hdiv.eventually (lt_mem_nhds (hfin t))] with k hk
    apply lt_or_gt_of_ne
    intro heq
    change edist (f t) (f t₀) < edist (f ((u ∘ ψ) k)) (f t₀) at hk
    exact (lt_irrefl _ (heq ▸ hk))
  have impossible {φ : ℕ → ℕ} (hφ : StrictMono φ) {l : X}
      (hlm : Tendsto (f ∘ (u ∘ ψ) ∘ φ) atTop (𝓝 l)) : False := by
    -- The limit lies in the same finite-distance component as the sequence.
    have hmem : l ∈ Metric.eball (f t₀) ∞ :=
      (component_clopen (f t₀)).isClosed.mem_of_tendsto hlm
        (Eventually.of_forall fun _ => hfin _)
    have heq : edist l (f t₀) = ∞ :=
      tendsto_nhds_unique (hlm.edist tendsto_const_nhds) (hdiv.comp hφ.tendsto_atTop)
    exact (Metric.mem_eball.mp hmem).ne heq
  rcases frequently_or_distrib.mp havoid.frequently with hbelow | habove
  · obtain ⟨φ, hφ, _, hlt⟩ := increasing_subseq ht hbelow
    obtain ⟨l, h⟩ := hl t
    exact impossible hφ (h.comp hlt)
  · obtain ⟨φ, hφ, _, hgt⟩ := increasing_subseq (T := OrderDual (Icc a b)) ht habove
    obtain ⟨l, h⟩ := hr t
    exact impossible hφ (h.comp hgt)

/-- Original label: `lem:regular-paths-bounded-borel`.
Uniform endpoint steps give measurability for either handedness. A continuous
image lies in one finite-distance component. In both boundedness cases a
strictly monotone subsequence forces a finite one-sided distance limit. -/
theorem regular_paths_borel_bounded [MeasurableSpace X] [BorelSpace X]
    (hab : a < b) {f : Icc a b → X}
    (hf : Continuous f ∨
      ((∀ t, ContinuousWithinAt f (Ici t) t) ∧ (∀ t, ∃ l, Tendsto f (𝓝[<] t) (𝓝 l))) ∨
      ((∀ t, ContinuousWithinAt f (Iic t) t) ∧ (∀ t, ∃ l, Tendsto f (𝓝[>] t) (𝓝 l)))) :
    Measurable f ∧ (((∀ x y : X, edist x y < ∞) ∨ Continuous f) →
      Metric.ediam (range f) < ∞) := by
  constructor
  · rcases hf with h | h | h
    · exact h.measurable
    · exact measurable_grid hab (.inl h.1)
    · exact measurable_grid hab (.inr h.1)
  intro h
  let t₀ : Icc a b := ⟨a, le_rfl, hab.le⟩
  have hfin (t) : edist (f t) (f t₀) < ∞ := by
    rcases h with hd | hc
    · exact hd _ _
    · letI : PreconnectedSpace (Icc a b) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
      exact (isPreconnected_range hc).subset_isClopen (component_clopen (f t₀))
        ⟨f t₀, mem_range_self _, by simp⟩ (mem_range_self t)
  apply bounded_by_subsequence t₀ hfin
  · intro t
    rcases hf with h | h | h
    · exact ⟨f t, h.continuousWithinAt⟩
    · exact h.2 t
    · exact ⟨f t, (h.1 t).mono Iio_subset_Iic_self⟩
  · intro t
    rcases hf with h | h | h
    · exact ⟨f t, h.continuousWithinAt⟩
    · exact ⟨f t, (h.1 t).mono Ioi_subset_Ici_self⟩
    · exact h.2 t

end Interval

end Thesis.Foundations.Preliminary.RegularPaths
