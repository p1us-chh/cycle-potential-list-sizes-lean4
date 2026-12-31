# Prior-art review for OutletDesign

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Graph signal processing, optimal recovery and source uncertainty
- **Date Checked**: 2026-12-29

## What is being recovered

A graph potential z has Laplacian Kρ - x where ρ is a probability vector and x is an unknown nonnegative rational load of mass K. A common additive level is unknown. Only a nonempty subset of coordinates is measured with deterministic bounded errors. The goal is the actual weighted mean of the potential including its unknown level. If the absolute baseline and a model-implied pooled mean were already given, that special inference question would be unnecessary.

## Search record

The project probes used the original scripts on 2026-12-29 (UTC+8).

- arXiv AND queries combined optimal recovery with graph signals and graph Laplacian, graph quadrature with Laplacian, graphical designs with quadrature, discrete balayage with graph, and optimal recovery with integration and convex functions. They found [Foucart, Liao and Veldt](https://arxiv.org/abs/2304.00474), [Babecki and Shiroma](https://arxiv.org/abs/2209.06349), and [Aleksanyan and Shahgholian](https://arxiv.org/abs/1607.01525). The graph signal paper treats regularization under smoothness models. The boundary sandpile paper concerns a moving boundary. The present graph is fixed.
- Web searches included graph signal recovery, harmonic measure, graph integration, Laplacian quadrature, Dirichlet sampling, worst-case hitting times, and classical optimal quadrature. [Optimal recovery with inaccurate observations](https://arxiv.org/abs/2004.00192) is adjacent. Minimax recovery of linear functionals, interpolation, discrete maximum principles, and two-indistinguishable-input lower bounds are existing methods. No direct Google Scholar or MathOverflow completion is claimed.
- Zenodo returned zero results for optimal recovery with graph signals (retried after an API timeout), optimal quadrature with graph Laplacian, discrete balayage with graph, graph sampling with harmonic measure, absorbing nodes with hitting time, and sparse sampling with cycle graph. The graphical designs query found [an unrelated tool](https://zenodo.org/records/14988934). Grounded Laplacian plus cycle graph found [Pandey](https://zenodo.org/records/20328332), whose abstract reports sums of grounded effective resistances and landmark optimization on paths. An inverse diagonal sum differs from the maximum of a grounded solve against a prescribed weight vector.
- Additional arXiv queries used grounded Laplacian with cycle graph, worst-case hitting time with absorbing, and sensor placement with cycle graph. Only an unrelated electrode study appeared.
- Mathlib searches for optimal recovery, balayage, torsion function, harmonic measure, graph quadrature and grounded Laplacian returned zero lines. A second search including minimax error, optimal quadrature, trapezoid error/bounds, hitting times and graphical design returned 46 lines, including ordinary hitting times and the trapezoidal rule. GitHub searches in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [Physlib](https://github.com/leanprover-community/physlib), and [teorth/erdosproblems](https://github.com/teorth/erdosproblems) gave no hits for optimal recovery, optimal sampling, graph quadrature, grounded Laplacian or balayage. Harmonic measure returned unrelated matches. The main Erdős site blocked access. A [mirror](https://github.com/0bserver07/erdos-navigator) reviewed earlier gave no matches for hitting time or effective resistance in 1,217 records, with 1180–1217 missing statements. No exhaustive repository or literature clearance is claimed.
- All nine OEIS script exceptions on the fingerprints below and their variants were rechecked directly with HTTP 200 and JSON null. The variants are shift by minus one and first differences.

## Fingerprints, tests and verdict

For n = 4 to 18 take the unit cycle with two unit contacts from 0 and floor(n/4) to their forward floor(n/2)-shifts. Observe at 0 and floor(n/3), with uniform target averaging. The maximum grounded potential has reduced numerators `1,12,13,31,11,3,89,393,35,1617,1129,358,897,2934,131` and denominators `8,65,66,105,48,10,314,1078,102,4381,3199,765,2224,7021,279`. A third probe counted optimal three-site masks for unweighted cycles.

The included test used Z3 to maximize indistinguishable differences in 180 rational instances directly from the measurement constraints. SymPy independently constructed a matching pair and estimator. The proposed refinement is an explicit sharp global minimax formula on arbitrary finite connected weighted graphs for nonnegative source uncertainty at fixed mass, arbitrary target and forcing distributions, missing coordinates, bounded error and an unknown additive level. It includes existence, positivity, support, and matching worst-case data. No matching closed theorem appeared in the stated search. General optimal recovery theory might supply another derivation.
