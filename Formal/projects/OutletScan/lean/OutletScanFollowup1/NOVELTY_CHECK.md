# Prior-art review for OutletScanFollowup1

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Inverse transport, cyclic combinatorics and sensor placement
- **Date Checked**: 2026-12-29

## Scope

This is a companion to the periodic-channel first-moment calculation. After scaling by κ and removing a known constant, the scan is a convolution of integer site loads with the quadratic Green kernel. The statements take that explicit scan as input. They use exact rational observations. They do not require importing a proof from a mutable external project.

## Four searches and formal repositories

- The 2026-12-29 (UTC+8) queries used the unmodified project `scripts/novelty_probe.py`. arXiv probes included phase unwrapping with graph Laplacian and finite differences, integer sources with first passage, discrete Poisson source identification, chip firing on cycles, partial observations of hitting times, resistance distance and source localization. [Chip-firing enumeration](https://arxiv.org/abs/1104.0279), [rational normal curves and chip firing](https://arxiv.org/abs/2301.09104), [PURE](https://arxiv.org/abs/1805.00321), [high-order modulo imaging](https://arxiv.org/abs/2504.04228) and [partially observed stopped processes](https://arxiv.org/abs/1201.3767) are related search hits.
- Web searches located [Itoh](https://doi.org/10.1364/AO.21.002470), [robust modulo-one estimation](https://arxiv.org/abs/1803.03669) and [denoising smooth modulo signals on graphs](https://arxiv.org/abs/2009.04859). Local rounding under a half-period constraint, modular reconstruction and the cyclic chip-firing invariant are established ideas. Here the observations are unwrapped. It is the integer second-difference constraint that restricts the possible fractional parts of the first differences.
- Zenodo queries included phase unwrapping on a cycle or graph Laplacian, integer Poisson equations, chip firing with first passage, partial observation, outlet inverse transport and Kirchhoff sensor placement. The integer Poisson query returned [a random geometric torus record](https://zenodo.org/records/23934300) and [a discrete Dirac–Poisson record](https://zenodo.org/records/21069910). The other strict queries were empty.
- Mathlib probes included `phase.?unwrap|chip.?firing|integer.?source|ZMod.*[Ll]aplace` and `outlet.?scan|sensor.?placement|graph.?signal|effective.?resistance|inverse.?transport`. Both returned zero lines. Searches of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [Physlib](https://github.com/leanprover-community/physlib) and [the Erdős repository](https://github.com/teorth/erdosproblems) located no matching formal theorem. The main Erdős site blocked automated access. The [public SQLite mirror](https://github.com/0bserver07/erdos-navigator) had no match for hitting time, effective resistance, first passage or chip firing in 1,217 records. Statements 1180–1217 were missing.
- The OEIS requests below used the observed sequence, its shift by minus one and its first differences. JSON null responses, which cause a script exception, were independently confirmed over HTTP. A finite fingerprint or strict search miss is insufficient to establish novelty.

## Fingerprints and judgment

For one erasure and a single unit, the inter-profile distance scaled by 2n starts 2,3,4,…, an elementary sequence with many hits including [A000027](https://oeis.org/A000027). For two units the gap is always 2 in these units in the experiment. Constant, shifted and differenced probes returned numerous coincidences such as [A040000](https://oeis.org/A040000) and [A000012](https://oeis.org/A000012). With four units the numbers of free-offset fibers start `9,25,55,105,182,294,450,660,935,1287` at n = 3, hitting [A005582](https://oeis.org/A005582) with differences matching [A005581](https://oeis.org/A005581). This is consistent with moving pairs from the hole until it carries at most one unit. Counts with two adjacent erasures and calibration start `5,34,69,125,209,329,494,714,1000,1364`, with null results in all three probes.

Explicit checks of 476 two-hole cases through n = 16 included opposite sites in the four-cycle, the triangle, neighbouring erasures, and pairs at distance two. Chip-firing moves and the count sequence are known. The refinement is a sharp calibrated one-hole stability radius, the full loss of identifiability under a free baseline, and an exact two-erasure classification by geometry and load. I found no equivalent observation theorem in the screen.
