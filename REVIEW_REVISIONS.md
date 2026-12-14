# Proof alignment with the thesis

The comparison uses the active `master.tex` at thesis commit `570ab8486c9f3fd9780203cc8e0bc8baa77a8ccf`.

| Manuscript scope | Count |
| --- | ---: |
| Lemmas, propositions, theorems and corollaries | 175 |
| Formal results with a manuscript proof | 130 |
| Formal results stated without a proof | 45 |
| Definitions, axioms, examples and remarks shown for context | 202 |
| Open proof-alignment flags | 0 |

Every formal result links to kernel-checked declarations. For 45 statements the manuscript supplies no proof strategy to compare. For results carried forward, the ledger identifies the earlier review and fingerprints the current statement, proof and implementation. Individual proof-step matches in the explorer identify the relevant Lean declarations. [Complete coverage table](docs/audit-history/CURRENT_FORMAL_COVERAGE.md)

## Proof review

### Regular paths are Borel and bounded

[The interval theorem](Thesis/Appendices/Analysis/RegularPaths.lean) resolves RR-001. The uniform grid samples the right endpoint on each left-closed cell for a càdlàg path, and the left endpoint on each right-closed cell for a càglàd path. The other endpoint of the interval is fixed. Testing open sets by distance to their complements proves measurability without separability or finite distances.

The continuous image of an interval stays in one finite-distance component. Under either boundedness hypothesis, unboundedness would give a sequence escaping all balls about the initial value. Compactness gives a convergent subsequence of times. Its tail avoids the limit time, so one can choose a strictly monotone subsequence. Its one-sided limit forces a finite limiting distance. The more general ordered-domain helpers used elsewhere are unchanged.

**Notation for review.** On [0, 1] at t = 2/5, the right endpoints for two and three cells are 1/2 and 2/3. The downward arrow in the [manuscript proof](https://github.com/TokeZinn/Doctoral-Thesis/blob/570ab8486c9f3fd9780203cc8e0bc8baa77a8ccf/A%20-%20appendices/analysis.tex#L457) works when read as convergence from the right. Monotonicity in the number of cells can fail. The mesh bound gives exactly the convergence used in Lean.

### Published auction knots

The [source space](Thesis/DayAhead/ClearingOperatorPriceCurves/VendorPLSourceCarrier.lean) now allows both lists to omit the upper price bound. The proof uses that bound as an anchor. Positivity of both maximum volumes and of the equilibrium quantity remain part of the domain. The [measurability and second-moment arguments](Thesis/DayAhead/ClearingOperatorPriceCurves/VendorPLSourceTheorem.lean) apply on this full space.

**Convention for review.** The [parser](Thesis/DayAhead/ClearingOperatorPriceCurves/VendorPLParser.lean) follows the proof in Appendix A.4. At equal prices it sorts the cumulative volumes, then differences the running maxima in place. `parsedBook_curves` proves that supply and demand interpolate these knots, including repeated cumulative quantities. The order-based definition earlier in the chapter also breaks ties by volume, there referring to individual increments. `resort_knotOrders_eq_iff` proves that applying this rule again leaves the tuple unchanged exactly when increments are already nondecreasing within every price tie.

With the lower price bound 0 and sell knots (10, 8) and (10, 10), the increments are 8 and 2. At quantity 4 the supply price is 5. Sorting the increments again gives 2 and 8, putting quantity 4 on the plateau at 10. Lean checks both values in `equal_price_example`. This distinguishes the two constructions. The proof of the proposition works with the knot order specified by the appendix.

## Revised proofs

| Formal result | Manuscript argument in Lean |
| --- | --- |
| [Completed inverse of a piecewise-affine excess function](Thesis/DayAhead/ClearingOperatorPriceCurves/FinitePricePathSource.lean) | Horizontal slices of the finite completed polygon give nonempty compact intervals. Order the slices and transpose between successive vertex quantities to obtain a [finite disjoint affine partition](Thesis/DayAhead/ClearingOperatorPriceCurves/FinitePolygonInverseAffinity.lean). |
| [Injectivity of the sided parametrisation](Thesis/DayAhead/ClearingOperatorPriceCurves/PLSidedInjectivity.lean) | Recover the continuous quantity coordinate almost everywhere and then everywhere. Its affine pieces send a null exceptional set to a null set. Recover the price on a dense set, use the prescribed one-sided values at the endpoints, and handle a singleton domain separately. The normalised curves carry the induced metric and isometric embedding. |
| [Grothendieck vector space](Thesis/Foundations/Stochastic/KernelHilbert.lean) | Identify the relation with equality under the difference map. Split span coefficients into positive and negative parts to obtain surjectivity and transport the vector operations. |
| [Executable volume at a uniform price](Thesis/Foundations/MarketClearing/DoctoralResults.lean) | A finite range gives an attained common-price maximum. Bound feasible prefix pairs at a common price and use the last qualifying orders for the reverse bound. |
| [Battery value under scaling](Thesis/DayAhead/Applications/BatteryValuation.lean) | For every positively homogeneous conversion map and scale factor at least one, rescale a feasible schedule, compare payments by the sign of each converted quantity and take maxima. |
| [Clipping the isotonic projection](Thesis/Appendices/DayAheadNumerical/IsotonicClipping.lean) | Perturb the fit along constant level blocks. Residual orthogonality and the coordinatewise clipping inequality give the variational inequality for the bounded fit. |
| [Function on the empty domain](Thesis/Appendices/SetTheory/ZFCFoundations.lean) | Verify both function clauses by vacuity and identify the graph with the empty set. |

The Hilbert score filtration proof now links to the functional analysis appendix. The measurable price-curve encoding proof links to the day-ahead numerical appendix. The extractor records the source file and line of each proof independently of its statement.
