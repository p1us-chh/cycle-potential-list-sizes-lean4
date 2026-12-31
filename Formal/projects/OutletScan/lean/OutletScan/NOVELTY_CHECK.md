# Prior-art review for OutletScan

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Inverse transport, cyclic combinatorics and list reconstruction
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

For two units, counting distinct unordered load pairs with normalized difference span strictly below one at n = 3 through 12 gave `9,17,30,39,56,68,90,105,132,150`. All three queries returned null. A direct enumeration comparison tested 672 bounded-error instances, plus four larger-load cases up to n = 101. Five profiles are simultaneously possible in the five-site example.

The refinement is an exact full list for arbitrary K under a common-offset nuisance parameter with n residue candidates and a sharp example. The result makes no claim of an asymptotic matching lower bound for arbitrarily large n. Neither the underlying phase-unwrapping idea nor basic cyclic inversion is claimed as new.
