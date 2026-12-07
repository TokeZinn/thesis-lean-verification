import Thesis.DayAhead.ClearingOperatorPriceCurves.FinitePricePathSource
import Thesis.DayAhead.ClearingOperatorPriceCurves.FinitePolygonInverse
import Thesis.DayAhead.ClearingOperatorPriceCurves.PLCanonicalEncoding

/-! # Affinity between consecutive transposed vertex quantities

The finite polygon is transposed as in the supplied proof. Away from every
vertex quantity, one positive-width segment covers the whole quantity gap.
The monotonicity of the completed graph pins its selected inverse to that
segment's affine formula.
-/

noncomputable section
namespace Thesis.DayAhead.FinitePolygonInverseAffinity

open Set Filter Topology CompletedInverse FinitePricePathSource
open FinitePolygonInverse InterpolatedSide

theorem level_strict_order {lo hi q r p s : ℝ} {E : ℝ → ℝ}
    (hE : Monotone E) (hp : p ∈ levelSet lo hi E q)
    (hs : s ∈ levelSet lo hi E r) (hqr : q < r) : p ≤ s := by
  by_contra h
  have hh := hE.rightLim_le_leftLim (lt_of_not_ge h)
  linarith [hp.2.1, hs.2.2]

/-- Original label: `prop:price-impact-curve-properties`.
On the interior of a segment of positive quantity width, the actual
midpoint inverse is precisely the transposed affine interpolation. -/
theorem midpoint_eq_interpolate {lo hi : ℝ} {E : ℝ → ℝ}
    (hE : Monotone E) {a b : ℝ × ℝ} (hp : a.1 ≤ b.1) (hq : a.2 < b.2)
    (hsub : segment ℝ a b ⊆ completedGraph lo hi E)
    {q : ℝ} (hqq : q ∈ Ioo a.2 b.2) :
    midpointPrice lo hi E q = interpolate a.2 b.2 a.1 b.1 q := by
  let line := interpolate a.2 b.2 a.1 b.1
  have hline : ∀ r ∈ Ioo a.2 b.2, line r ∈ levelSet lo hi E r := by
    intro r hr
    have hh := (segment_endpoints_mem hp hq.le ⟨hr.1.le, hr.2.le⟩).1
    simp only [segmentLeft, if_pos hq] at hh
    exact hsub hh
  have hselected : midpointPrice lo hi E q ∈ levelSet lo hi E q :=
    midpointPrice_mem_levelSet lo hi E hE q ⟨line q, hline q hqq⟩
  have hcont : Continuous line := by unfold line interpolate; fun_prop
  have hl : line q ≤ midpointPrice lo hi E q := by
    apply le_of_tendsto (show Tendsto line (𝓝[<] q) (𝓝 (line q)) from
      hcont.continuousAt.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsLT_of_mem ⟨hqq.1, hqq.2.le⟩,
      self_mem_nhdsWithin] with r hr hrq
    exact level_strict_order hE (hline r hr) hselected hrq
  have hu : midpointPrice lo hi E q ≤ line q := by
    apply ge_of_tendsto (show Tendsto line (𝓝[>] q) (𝓝 (line q)) from
      hcont.continuousAt.mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT_of_mem ⟨hqq.1.le, hqq.2⟩,
      self_mem_nhdsWithin] with r hr hqr
    exact level_strict_order hE hselected (hline r hr) hqr
  exact le_antisymm hu hl

/-- Original label: `prop:price-impact-curve-properties`.
A quantity interval containing no polygon vertex lies on one transposed
positive-width piece. The hypotheses refer to the actual completed graph,
not to a certificate assuming the inverse is affine. -/
theorem midpoint_affine_on_vertex_gap {ι : Type*}
    {lo hi u v : ℝ} {E : ℝ → ℝ} (hE : Monotone E)
    (a b : ι → ℝ × ℝ)
    (hp : ∀ i, (a i).1 ≤ (b i).1) (hq : ∀ i, (a i).2 ≤ (b i).2)
    (hgraph : completedGraph lo hi E = ⋃ i, segment ℝ (a i) (b i))
    (huv : u < v)
    (hvertices : ∀ i, (a i).2 ∉ Ioo u v ∧ (b i).2 ∉ Ioo u v)
    (hne : (levelSet lo hi E ((u + v) / 2)).Nonempty) :
    ∃ A B : ℝ, ∀ q ∈ Ioo u v, midpointPrice lo hi E q = A * q + B := by
  let q₀ := (u + v) / 2
  have hq₀ : q₀ ∈ Ioo u v := ⟨by dsimp [q₀]; linarith, by dsimp [q₀]; linarith⟩
  obtain ⟨p₀, hp₀⟩ := hne
  have hm : (p₀, q₀) ∈ ⋃ i, segment ℝ (a i) (b i) := by
    rw [← hgraph]
    exact hp₀
  obtain ⟨i, hsegment⟩ := mem_iUnion.mp hm
  have hvol := ((mem_segment_iff (hp i) (hq i) p₀ q₀).mp hsegment).1
  have ha : (a i).2 ≤ u := by
    by_contra h
    exact (hvertices i).1 ⟨lt_of_not_ge h, hvol.1.trans_lt hq₀.2⟩
  have hb : v ≤ (b i).2 := by
    by_contra h
    exact (hvertices i).2 ⟨hq₀.1.trans_le hvol.2, lt_of_not_ge h⟩
  have hw : (a i).2 < (b i).2 := ha.trans_lt (huv.trans_le hb)
  have hsub : segment ℝ (a i) (b i) ⊆ completedGraph lo hi E := by
    rw [hgraph]
    exact fun _ hz => mem_iUnion.mpr ⟨i, hz⟩
  refine ⟨((b i).1 - (a i).1) / ((b i).2 - (a i).2),
    ((b i).2 * (a i).1 - (a i).2 * (b i).1) / ((b i).2 - (a i).2), ?_⟩
  intro q hqq
  rw [midpoint_eq_interpolate hE (hp i) hw hsub ⟨ha.trans_lt hqq.1, hqq.2.trans_le hb⟩]
  unfold interpolate
  ring

/-- Original label: `prop:price-impact-curve-properties`.
The vertex quantities split the physical domain into singleton prices and
open gaps. On every gap the midpoint price follows one transposed segment. -/
theorem midpointPrice_affine_between_vertices {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (E : ℝ → ℝ) (hE : Monotone E) (buy sell : ℝ)
    (hb : 0 ≤ buy) (hs : 0 ≤ sell) (hl : ∀ p < x 0, E p = -buy)
    (hr : ∀ p, x (Fin.last n) < p → E p = sell)
    (haff : ∀ j : Fin n, ∃ a b : ℝ, ∀ p ∈ Ioo (x j.castSucc) (x j.succ), E p = a * p + b) :
    ∃ V : Finset ℝ, -buy ∈ V ∧ sell ∈ V ∧
      ∀ u ∈ Icc (-buy) sell, ∀ v ∈ Icc (-buy) sell, u < v →
        (∀ z ∈ V, z ∉ Ioo u v) → ∃ A B : ℝ, ∀ q ∈ Ioo u v,
          midpointPrice (x 0) (x (Fin.last n)) E q = A * q + B := by
  classical
  let a : Fin (n + 1) ⊕ Fin n → ℝ × ℝ :=
    Sum.elim (fun i => lower E (x i)) (fun j => upper E (x j.castSucc))
  let b : Fin (n + 1) ⊕ Fin n → ℝ × ℝ :=
    Sum.elim (fun i => upper E (x i)) (fun j => lower E (x j.succ))
  let V := insert (-buy) (insert sell
    (Finset.univ.image (fun i => (a i).2) ∪ Finset.univ.image (fun i => (b i).2)))
  refine ⟨V, by simp [V], by simp [V], ?_⟩
  intro u hu v hv huv hgap
  apply midpoint_affine_on_vertex_gap hE a b
  · rintro (i | j)
    · exact le_rfl
    · exact (hx Fin.castSucc_lt_succ).le
  · rintro (i | j)
    · exact hE.leftLim_le_rightLim le_rfl
    · exact hE.rightLim_le_leftLim (hx Fin.castSucc_lt_succ)
  · rw [completedGraph_eq_polygon x hx E hE haff, polygon_eq_iUnion, iUnion_sum]
    rfl
  · exact huv
  · intro i
    exact ⟨hgap _ (by simp [V]),
      hgap _ (by simp [V])⟩
  · exact ((midpointPrice_properties x hx E hE buy sell hb hs hl hr haff).1 _
      ⟨by linarith [hu.1], by linarith [hv.2]⟩).1

/-- Realise the vertex subdivision as disjoint intervals and singleton cells. -/
private theorem partition_of_vertex_gaps (L R : ℝ) (hLR : L ≤ R) (F : ℝ → ℝ)
    (V : Finset ℝ) (hL : L ∈ V) (hR : R ∈ V)
    (gaps : ∀ u ∈ Icc L R, ∀ v ∈ Icc L R, u < v → (∀ z ∈ V, z ∉ Ioo u v) →
      ∃ A B : ℝ, ∀ q ∈ Ioo u v, F q = A * q + B) :
    Nonempty (PiecewiseAffinePriceCurves.AffinePartition (Icc L R) F) := by
  classical
  let W := V.filter (· ∈ Icc L R)
  have hl : L ∈ W := Finset.mem_filter.mpr ⟨hL, le_rfl, hLR⟩
  have hr : R ∈ W := Finset.mem_filter.mpr ⟨hR, hLR, le_rfl⟩
  let nw : W.Nonempty := ⟨_, hl⟩
  let g := PLCanonicalEncoding.enumeration W nw
  have bounds i : g i ∈ Icc L R := (Finset.mem_filter.mp
    (PLCanonicalEncoding.enumeration_mem W nw i)).2
  have first : g 0 = L := PLCanonicalEncoding.enumeration_first W nw L
    ⟨hl, fun _ ht => (Finset.mem_filter.mp ht).2.1⟩
  have last : g (Fin.last _) = R := PLCanonicalEncoding.enumeration_last W nw R
    ⟨hr, fun _ ht => (Finset.mem_filter.mp ht).2.2⟩
  let G := OfferedPartition.partition g (fun _ => 0) g.monotone monotone_const rfl
  let D := G.restrict (Icc L R) ordConnected_Icc
  refine ⟨{ count := D.count, piece := D.piece, interval := D.interval,
            disjoint := D.disjoint, cover := fun q => by simpa using D.cover q, affine := ?_ }⟩
  intro k
  letI : Fintype (Set.range g) := (Set.finite_range g).fintype
  let i := (Fintype.equivFin (OfferedPartition.Index g)).symm k
  change ∃ A B : ℝ, ∀ q ∈ OfferedPartition.piece g i ∩ Icc L R, F q = A * q + B
  rcases i with v | j | t
  · exact ⟨0, F v.val, fun q hq => by simp [show q = v.val from hq.1]⟩
  · obtain ⟨A, B, h⟩ := gaps _ (bounds j.castSucc) _ (bounds j.succ)
      (g.strictMono Fin.castSucc_lt_succ) (by
        intro z hz hinside
        have hW : z ∈ W := Finset.mem_filter.mpr ⟨hz,
          (bounds j.castSucc).1.trans hinside.1.le, hinside.2.le.trans (bounds j.succ).2⟩
        have hmem : z ∈ range g := by rw [PLCanonicalEncoding.enumeration_range W nw]; exact hW
        obtain ⟨m, rfl⟩ := hmem
        exact OfferedPartition.node_not_open g g.monotone m j hinside)
    exact ⟨A, B, fun q hq => h q hq.1⟩
  · refine ⟨0, 0, fun q hq => False.elim ?_⟩
    fin_cases t
    · have hq' : q < g 0 := by simpa [OfferedPartition.piece] using hq.1
      exact (not_lt_of_ge hq.2.1) (first ▸ hq')
    · have hq' : g (Fin.last _) < q := by simpa [OfferedPartition.piece] using hq.1
      exact (not_lt_of_ge hq.2.2) (last ▸ hq')

/-- Original label: `prop:price-impact-curve-properties`.
The completed inverse has a finite affine partition on its full quantity domain. -/
theorem midpointPrice_affinePartition {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (E : ℝ → ℝ) (hE : Monotone E) (buy sell : ℝ) (hb : 0 ≤ buy) (hs : 0 ≤ sell)
    (hl : ∀ p < x 0, E p = -buy) (hr : ∀ p, x (Fin.last n) < p → E p = sell)
    (haff : ∀ j : Fin n, ∃ a b : ℝ, ∀ p ∈ Ioo (x j.castSucc) (x j.succ), E p = a * p + b) :
    Nonempty (PiecewiseAffinePriceCurves.AffinePartition (Icc (-buy) sell)
      (midpointPrice (x 0) (x (Fin.last n)) E)) := by
  obtain ⟨V, hL, hR, h⟩ := midpointPrice_affine_between_vertices x hx E hE buy sell hb hs hl hr haff
  exact partition_of_vertex_gaps _ _ ((neg_nonpos.mpr hb).trans hs) _ V hL hR h

end Thesis.DayAhead.FinitePolygonInverseAffinity
