# Thesis Lean Verification

[![Lean Global](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-global.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-global.yml)

Lean 4 and Mathlib formalization of *Mathematical Modelling of Financial Markets*. The active manuscript contains 175 lemmas, propositions, theorems and corollaries. It supplies proofs for 130 of them. The 202 definitions, axioms, examples and remarks appear as context in the explorer. The review explains the endpoint argument for regular paths and the treatment of equal-price auction knots. [Thesis revision 570ab84](https://github.com/TokeZinn/Doctoral-Thesis/tree/570ab8486c9f3fd9780203cc8e0bc8baa77a8ccf) · [Proof alignment review](REVIEW_REVISIONS.md)

Each badge is the GitHub Actions build (`lake build --wfail`) of exactly the modules in that directory; the Global badge builds the whole formalization, audits its axioms and checks the generated thesis-to-Lean bridge data.

| Thesis | Lean | Verified |
|---|---|---|
| **Part I — Market Microstructure Foundations** | `Thesis/Foundations/` | [![Foundations](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-foundations.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-foundations.yml) |
| &nbsp;&nbsp;Ch. 2 Market representations | `Thesis/Foundations/MarketRepresentation/` | [![Market representations](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-market-representation.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-market-representation.yml) |
| &nbsp;&nbsp;Ch. 3 Market actions | `Thesis/Foundations/MarketActions/` | [![Market actions](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-market-actions.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-market-actions.yml) |
| &nbsp;&nbsp;Ch. 4 Market clearing | `Thesis/Foundations/MarketClearing/` | [![Market clearing](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-market-clearing.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-market-clearing.yml) |
| &nbsp;&nbsp;Ch. 5 Stochastic markets | `Thesis/Foundations/Stochastic/` | [![Stochastic markets](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-stochastic.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-stochastic.yml) |
| **Part II — The Day-Ahead Auction** | `Thesis/DayAhead/` | [![Day-ahead auction](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-day-ahead.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-day-ahead.yml) |
| &nbsp;&nbsp;Ch. 2 Clearing operator and price curves | `Thesis/DayAhead/ClearingOperatorPriceCurves/` | [![Clearing operator and price curves](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-day-ahead-price-curves.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-day-ahead-price-curves.yml) |
| &nbsp;&nbsp;Ch. 3 Functional data analysis | `Thesis/DayAhead/FunctionalDataAnalysis/` | [![Functional data analysis](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-day-ahead-fda.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-day-ahead-fda.yml) |
| &nbsp;&nbsp;Ch. 4 Price-curve analysis | `Thesis/DayAhead/PriceCurveAnalysis/` | [![Price-curve analysis](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-day-ahead-price-curve-analysis.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-day-ahead-price-curve-analysis.yml) |
| &nbsp;&nbsp;Ch. 5 Forecasting and market impact | `Thesis/DayAhead/ForecastingImpact/` | [![Forecasting and market impact](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-day-ahead-forecasting.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-day-ahead-forecasting.yml) |
| &nbsp;&nbsp;Ch. 6 Applications | `Thesis/DayAhead/Applications/` | [![Day-ahead applications](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-day-ahead-applications.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-day-ahead-applications.yml) |
| **Part III — The Continuous Intraday Market** | `Thesis/Intraday/` | [![Intraday market](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-intraday.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-intraday.yml) |
| &nbsp;&nbsp;Ch. 2 Limit order books and tuples | `Thesis/Intraday/LOBsAndTuples/` | [![Limit order books and tuples](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-intraday-lobs.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-intraday-lobs.yml) |
| &nbsp;&nbsp;Ch. 3 Inference for point processes | `Thesis/Intraday/InferencePointProcesses/` | [![Inference for point processes](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-intraday-inference.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-intraday-inference.yml) |
| &nbsp;&nbsp;Ch. 4 Simulation of the LOB | `Thesis/Intraday/Simulation/` | [![Simulation of the LOB](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-intraday-simulation.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-intraday-simulation.yml) |
| &nbsp;&nbsp;Ch. 5 Applications | `Thesis/Intraday/Applications/` | [![Intraday applications](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-intraday-applications.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-intraday-applications.yml) |
| **Appendices** | `Thesis/Appendices/` | [![Appendices](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-appendices.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-appendices.yml) |
| Cross-cutting context (thesis-wide definitions and principles) | `Thesis/Context/` | [![Lean Global](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-global.yml/badge.svg?branch=review-revisions)](https://github.com/TokeZinn/thesis-lean-verification/actions/workflows/lean-global.yml) |

Build locally with `lake build` (Lean `v4.30.0-rc2`, Mathlib pinned in `lake-manifest.json`).


## Updating the linked release

Commit the thesis sources first. Record the full thesis commit and the LF-normalized SHA-256 hashes of its tracked TeX, style and bibliography files in `bridge-data/review/snapshot.json`. Compare changed statements, proofs and Lean declarations before renewing the corresponding entries in `block-review.json`. The published review takes precedence over older local audit directories.

With the thesis in the sibling `Doctoral Thesis` directory, run the following release checks.

```sh
python scripts/scrape_thesis_environments.py --rebuild-all-svg
python scripts/build_bridge_inventory.py
lake build --wfail Formalization
python scripts/audit_axioms.py --skip-build
python scripts/generate_graph_artifacts.py --refresh-thesis-metadata
python scripts/audit_formal_scope.py --fail-on-scope-mismatch
```

The optional `--fail-on-incomplete-alignment` check reports open formal-result flags. The public build uses the committed thesis extracts and checks their revision against the review snapshot. Commit the verification artifacts together, then set the resulting full verification commit in the explorer's `src/verification-revision.js`. Publish the thesis and verification commits before the explorer commit so its source links and artifact checkout resolve.
