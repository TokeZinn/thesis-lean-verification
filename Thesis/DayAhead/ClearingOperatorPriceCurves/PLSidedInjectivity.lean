import Thesis.DayAhead.ClearingOperatorPriceCurves.PLSourceRepresentative
import Thesis.DayAhead.ClearingOperatorPriceCurves.PLParameterMeasure
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Recovery of a normalised finite-affine curve from its sided encoding -/

noncomputable section
namespace Thesis.DayAhead.PLSidedInjectivity

open Set Filter Topology MeasureTheory PiecewiseAffinePriceCurves PriceCurves PriceCurveHilbert
open PLCanonicalEncoding PLSourceRepresentative PLParameterMeasure

/-- A physical curve is identified by its graph on its own domain. The Lean
carrier also stores values of an extension outside that interval. -/
abbrev normalGraph (f : Curve) := (representative f).graph

abbrev pointwise (f : Curve) := encoding (representative f)
abbrev hilbert (f : Curve) := encodingLp lebesgue (representative f)

private theorem encoding_congr {f g : Curve} (h : f.graph = g.graph) : encoding f = encoding g := by
  have incl {a b : Curve} (hsub : a.graph ⊆ b.graph) (x : ℝ)
      (hx : x ∈ Icc a.leftEndpoint a.rightEndpoint) :
      x ∈ Icc b.leftEndpoint b.rightEndpoint ∧ a.price x = b.price x :=
    hsub (show (x, a.price x) ∈ a.graph from ⟨hx, rfl⟩)
  have hf := f.left_nonpos.trans f.right_nonneg
  have hg := g.left_nonpos.trans g.right_nonneg
  have hl := le_antisymm (incl h.ge _ ⟨le_rfl, hg⟩).1.1 (incl h.le _ ⟨le_rfl, hf⟩).1.1
  have hr := le_antisymm (incl h.le _ ⟨hf, le_rfl⟩).1.2 (incl h.ge _ ⟨hg, le_rfl⟩).1.2
  have hbreak : breakpoints f = breakpoints g := by
    ext x
    change (x ∈ Ioo _ _ ∧ x ≠ 0 ∧ ¬AffineNear f x) ↔ (x ∈ Ioo _ _ ∧ x ≠ 0 ∧ ¬AffineNear g x)
    rw [← hl, ← hr]
    refine and_congr_right fun hx => and_congr_right fun _ => not_congr ?_
    apply locallyAffine_congr
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (incl h.le y ⟨hy.1.le, hy.2.le⟩).2
  have hq (u : ℝ) : quantityReal f u = quantityReal g u := by
    by_cases hu : u ≤ 0
    · simp only [quantityReal, if_pos hu]
      apply interpolation_enumeration_congr
      simp only [leftNodes, hl, hbreak]
    · simp only [quantityReal, if_neg hu]
      apply interpolation_enumeration_congr
      simp only [rightNodes, hr, hbreak]
  funext u
  change (quantityReal f u, f.price (quantityReal f u)) =
    (quantityReal g u, g.price (quantityReal g u))
  exact Prod.ext (hq u) ((incl h.le _ (parametriser f u).property).2.trans
    (congrArg g.price (hq u)))

/-- An affine map sends a null set to a null set on each cell. The finite
union includes collapsed sides and endpoints. -/
private theorem null_image (f : Curve) (N : Set ℝ) (hN : volume N = 0) :
    volume (quantityReal f '' N) = 0 := by
  let P := PLCanonicalFiniteAffinity.quantityPartition f
  have hcell (i : Fin P.count) : volume (quantityReal f '' (N ∩ P.piece i)) = 0 := by
    obtain ⟨a, b, hab⟩ := P.affine i
    have him : quantityReal f '' (N ∩ P.piece i) = (fun x : ℝ => a*x+b) '' (N ∩ P.piece i) :=
      image_congr (fun _ hx => hab _ hx.2)
    rw [him]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (by fun_prop) (measure_mono_null inter_subset_left hN)
  apply measure_mono_null _ (measure_iUnion_null hcell)
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨i, hi⟩ := (P.cover u).mp trivial
  exact mem_iUnion.mpr ⟨i, u, ⟨hu, hi⟩, rfl⟩

private theorem eq_at_one_sided_limit {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    {s : Set ℝ} (hs : Dense s) {f g : ℝ → ℝ} (he : EqOn f g (Ioo a b ∩ s))
    {side : Set ℝ} (hside : Ioo a b ⊆ side)
    (hf : ContinuousWithinAt f side x) (hg : ContinuousWithinAt g side x) : f x = g x := by
  let t := Ioo a b ∩ s
  have hcl : x ∈ closure t := by
    apply (closure_minimal (hs.open_subset_closure_inter isOpen_Ioo) isClosed_closure)
    rwa [closure_Ioo hab.ne]
  haveI : (𝓝[t] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique ((hf.mono (inter_subset_left.trans hside)).congr'
    (Filter.mem_of_superset self_mem_nhdsWithin he)) (hg.mono (inter_subset_left.trans hside))

/-- Original label: `prop:sided-parametrisation-injective`.
Equality in L² recovers first the continuous quantity, then the selected
prices on a full-measure physical set, then all prices by their one-sided limits. -/
theorem normalGraph_eq_of_hilbert_eq {f g : Curve} (h : hilbert f = hilbert g) :
    normalGraph f = normalGraph g := by
  have he : pointwise f =ᵐ[lebesgue] pointwise g := by
    filter_upwards [PLParametrisation.coeFn_encodingLp lebesgue _ (admissible (representative f)),
      PLParametrisation.coeFn_encodingLp lebesgue _ (admissible (representative g))] with u hu hv
    exact pairEquiv.injective (hu.symm.trans
      ((congrArg (fun z : PriceHilbertSpace lebesgue => z u) h).trans hv))
  have hqae : quantityReal (representative f) =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)]
      quantityReal (representative g) :=
    (ae_restrict_iff_subtype measurableSet_Icc).mpr (he.mono fun _ h => congrArg Prod.fst h)
  have hq := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (-1 : ℝ) ≠ 1) hqae
    (quantityReal_continuous _).continuousOn (quantityReal_continuous _).continuousOn
  have hl : f.leftEndpoint = g.leftEndpoint := by
    simpa using hq (left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
  have hr : f.rightEndpoint = g.rightEndpoint := by
    simpa using hq (right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
  let N := {u : Parameter | pointwise f u ≠ pointwise g u}
  have hN : volume (Subtype.val '' N) = 0 := (lebesgue_apply N).symm.trans (ae_iff.mp he)
  let bad := quantityReal (representative f) '' (Subtype.val '' N)
  have hbad : volume bad = 0 := null_image _ _ hN
  have hd : Dense badᶜ := Measure.dense_of_ae (μ := volume) (show ∀ᵐ x ∂volume, x ∉ bad from
    compl_mem_ae_iff.mpr hbad)
  have atGood {x : ℝ} (hx : x ∈ Icc f.leftEndpoint f.rightEndpoint) (hxgood : x ∉ bad) :
      selectedPrice f x = selectedPrice g x := by
    obtain ⟨u, hu⟩ := parametriser_surjective (representative f) ⟨x, hx⟩
    have hux : quantityReal (representative f) u = x := congrArg Subtype.val hu
    have huGood : u ∉ N := fun hmem => hxgood ⟨u, ⟨u, hmem, rfl⟩, hux⟩
    have heq : pointwise f u = pointwise g u := not_ne_iff.mp huGood
    have hp := congrArg Prod.snd heq
    change selectedPrice f (quantityReal (representative f) u) =
      selectedPrice g (quantityReal (representative g) u) at hp
    rwa [← hq u.property, hux] at hp
  have hprice (x : ℝ) (hx : x ∈ Icc f.leftEndpoint f.rightEndpoint) :
      selectedPrice f x = selectedPrice g x := by
    rcases lt_or_eq_of_le (hx.1.trans hx.2) with hab | hab
    · rcases lt_or_eq_of_le hx.2 with hxr | rfl
      · exact eq_at_one_sided_limit hxr ⟨le_rfl, hxr.le⟩ hd
          (fun y hy => atGood ⟨hx.1.trans hy.1.1.le, hy.1.2.le⟩ hy.2)
          (fun _ hy => hy.1.le) (selectedPrice_right_continuous f ⟨hx.1, hxr⟩)
          (selectedPrice_right_continuous g ⟨hl ▸ hx.1, hr ▸ hxr⟩)
      · apply eq_at_one_sided_limit hab ⟨hab.le, le_rfl⟩ hd
          (fun y hy => atGood ⟨hy.1.1.le, hy.1.2.le⟩ hy.2) (fun _ hy => hy.2.le)
          (selectedPrice_terminal_left_continuous f hab)
        rw [hr]
        exact selectedPrice_terminal_left_continuous g (hl ▸ hr ▸ hab)
    · have hnot : N ≠ univ := by
        intro hfull
        have hn : lebesgue N = 0 := ae_iff.mp he
        rw [hfull, lebesgue_univ] at hn
        norm_num at hn
      obtain ⟨u, hu⟩ : ∃ u, u ∉ N := by
        by_contra! hmem
        exact hnot (eq_univ_of_forall hmem)
      have hp := congrArg Prod.snd (show pointwise f u = pointwise g u from not_ne_iff.mp hu)
      have hux : quantityReal (representative f) u = x :=
        le_antisymm ((parametriser (representative f) u).property.2.trans (hab ▸ hx.1))
          (hx.2.trans (hab ▸ (parametriser (representative f) u).property.1))
      change selectedPrice f (quantityReal (representative f) u) =
        selectedPrice g (quantityReal (representative g) u) at hp
      rwa [← hq u.property, hux] at hp
  ext ⟨x,y⟩
  change (x ∈ Icc f.leftEndpoint f.rightEndpoint ∧ y = selectedPrice f x) ↔
    (x ∈ Icc g.leftEndpoint g.rightEndpoint ∧ y = selectedPrice g x)
  rw [← hl, ← hr]
  exact and_congr_right fun hx => by rw [hprice _ hx]

/-- Original label: `prop:sided-parametrisation-injective`.
Following the three implications gives both equivalences on physical curves. -/
theorem sided_equivalences (f g : Curve) :
    (normalGraph f = normalGraph g ↔ pointwise f = pointwise g) ∧
    (pointwise f = pointwise g ↔ hilbert f = hilbert g) := by
  have h₁ : normalGraph f = normalGraph g → pointwise f = pointwise g := encoding_congr
  have h₂ (h : pointwise f = pointwise g) : hilbert f = hilbert g := by
    apply Lp.ext
    filter_upwards [PLParametrisation.coeFn_encodingLp lebesgue _ (admissible (representative f)),
      PLParametrisation.coeFn_encodingLp lebesgue _ (admissible (representative g))] with u hf hg
    exact hf.trans ((congrArg pairEquiv (congrFun h u)).trans hg.symm)
  exact ⟨⟨h₁, fun h => normalGraph_eq_of_hilbert_eq (h₂ h)⟩,
    ⟨h₂, fun h => h₁ (normalGraph_eq_of_hilbert_eq h)⟩⟩

/-- The selected physical graphs on their own domains. -/
abbrev NormalisedCurve := range normalGraph

def graphPointwise (f : NormalisedCurve) := pointwise f.property.choose

/-- Original label: `prop:sided-parametrisation-injective`.
The pointwise encoding is injective on the selected physical graphs. -/
theorem graphPointwise_injective : Function.Injective graphPointwise := by
  intro f g h
  exact Subtype.ext (f.property.choose_spec.symm.trans
    (((sided_equivalences _ _).1.mpr h).trans g.property.choose_spec))

def graphEncoding (f : NormalisedCurve) : PriceHilbertSpace lebesgue := hilbert f.property.choose

theorem graphEncoding_normalGraph (f : Curve) :
    graphEncoding ⟨normalGraph f, f, rfl⟩ = hilbert f := by
  let g : NormalisedCurve := ⟨normalGraph f, f, rfl⟩
  have he := sided_equivalences g.property.choose f
  exact he.2.mp (he.1.mp g.property.choose_spec)

/-- Original label: `prop:sided-parametrisation-injective`. -/
theorem graphEncoding_injective : Function.Injective graphEncoding := by
  intro f g h
  exact Subtype.ext (f.property.choose_spec.symm.trans
    ((normalGraph_eq_of_hilbert_eq h).trans g.property.choose_spec))

noncomputable instance : MetricSpace NormalisedCurve :=
  MetricSpace.induced graphEncoding graphEncoding_injective inferInstance

/-- Original label: `prop:sided-parametrisation-injective`.
The distance is the pullback of the L² norm. -/
theorem graphEncoding_isometry : Isometry graphEncoding := Isometry.of_dist_eq fun _ _ => rfl

theorem normalised_dist (f g : NormalisedCurve) : dist f g = ‖graphEncoding f - graphEncoding g‖ :=
  dist_eq_norm (graphEncoding f) (graphEncoding g)

end Thesis.DayAhead.PLSidedInjectivity
