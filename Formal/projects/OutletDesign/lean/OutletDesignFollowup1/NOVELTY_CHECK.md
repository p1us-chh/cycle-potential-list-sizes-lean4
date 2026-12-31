# Prior-art review for OutletDesignFollowup1

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Sparse sampling on cyclic channels, optimal recovery and discrete covering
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

On n = 4 to 18 labelled cycle sites, the counts of optimal three-outlet masks were `4,5,2,14,8,3,20,11,4,26,14,5,32,17,6`. The underlying gap counting is elementary. The other OEIS queries in the group used reduced numerator and denominator fingerprints for the grounded maximum on a cycle with two unit contacts.

The included tests check all 8,174 nonempty masks at n = 3 to 12, with an independent exact Z3 optimization on 116 masks up to n = 6. The identity for a discrete Poisson equation on a segment, cyclic gap coverings and the midpoint product are classical. The proposed refinement combines them with optimal recovery for the nonnegative-load model and an unrestricted estimator. It gives the full set of feasible masks at every specified radius of the form cost(n,d,K,ε), an exact fixed-mask minimax formula and a sharp outlet count. I found no identical theorem in the screen. Classical quadrature or convex recovery work could imply a variant.
