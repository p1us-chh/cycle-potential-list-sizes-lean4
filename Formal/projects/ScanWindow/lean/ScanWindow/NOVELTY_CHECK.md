# Prior-Art & Novelty Gate Report: `ScanWindow`

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Discrete inverse problems, extremal cyclic geometry, combinatorics
- **Date Checked**: 2026-12-30

## 1. Cross-disciplinary vocabulary and scope

A cyclic observation at fixed source mass has a quadratic list ceiling for errors strictly below one half. ScanSaturation reduces equality to modular separation at every slope and local integer budget inequalities. That project determines the optimal precision for prime powers and gives sufficient grids more generally. This project addresses arbitrary mixed orders and uses the separate WindowRank lemma for a finite family of rows.

A related pure question is the maximum number of distinct inputs of a partial residue map that violates some divisor congruence on every pair. Equivalently each affine shear of its graph has distinct outputs in the second coordinate. We searched for congruence preservation and interpolation, modular lines and directions, partial transversals, nonattacking queens, CRT codes, mixed-radix digit shifts, ordered codes, finite Kakeya, residue ring projections, tensor and orthogonal representation bounds, phase unwrapping, cyclic packings and Laplacian inverse sources.

## 2. Literature and repositories

- Nine initial arXiv API probes combined largest prime factor, cyclic packing, finite-group windows, nonattacking queens, modular graphs, cyclic Latin squares, mixed-radix transversals, finite ring direction sets, mixed-radix ordered codes, rank, cyclic groups, phase reconstruction and cycle Laplacians. Two additional searches used congruence preserving functions and packing directions over residue rings.
- [Cégielski, Grigorieff and Guessarian](https://arxiv.org/abs/1506.00133) characterize congruence-preserving maps between residue rings. See also [Arithmetical Congruence Preservation](https://arxiv.org/abs/1506.00149) and [Congruence Preservation, Lattices and Recognizability](https://arxiv.org/abs/2410.03785). The present extremal problem asks for partial maps on which each pair violates at least one congruence. The obstructing divisor may vary across pairs.
- [Xiao, Xia and Wang](https://arxiv.org/abs/2002.00087) study robust reconstruction of integer vectors from multidimensional remainders. [Xiao and Xiao](https://arxiv.org/abs/1807.00022) address ambiguity resolution with multiple numbers. These results use different observation families.
- [Dhar](https://arxiv.org/abs/2209.11443) treats maximal Kakeya bounds over general residue rings. The present partial graph has injective projections in all the indicated shear directions. [The Tropical and Zonotopal Geometry of Periodic Timetables](https://doi.org/10.1007/s00454-024-00686-2), Discrete & Computational Geometry (2025), Theorem 4.12, bounds integer points in scaled offset zonotope translates. Here we study uniform separation under all cyclic label changes and a sufficient nonnegative mass budget.
- Nine Zenodo probes targeted largest prime factor, nonattacking queens, unwrapping cycle phases, mixed radix and CRT, graph Jacobian codes, tensor rank, Kakeya, direction sets and congruence preservation. The returned descriptions included a 2026 mixed-radix lattice enumeration method and unrelated physical measurements. No matching extremal statement was identified there.
- We take the separate WindowRank theorem as mathematical input. This check covers the arithmetic capacity, projection threshold and construction. The tensor estimate has its own comparison. We make no novelty claim for the Chinese remainder theorem, the digit expansions, the cyclic Jacobian or the elementary prime-factor quantities themselves.

## 3. OEIS and exact experiments

Each of five fingerprints was queried together with its termwise decrement and first differences.

- Starting with n=2, the reciprocal mesh denominators 4,9,8,25,18,49,16,27,50,121,36 agree with [A253560](https://oeis.org/A253560), n times the largest prime factor q. A129598 also matched this prefix.
- The window capacities 1,1,2,1,2,1,4,3,2,1,4,1,2,3,8 agree with [A052126](https://oeis.org/A052126), n/q.
- The test construction's budget before padding starts 3,4,5,6,7,8,9,10,11,12,14,14,15. Its three queries returned no match, as did the transforms of the previous two fingerprints.
- The sufficient budgets n+n/q matched [A335876](https://oeis.org/A335876). The largest factors themselves matched A006530 and A111089, with A070777 and A070221 among the transformed hits. These coincidences are expected.

Before lock we computed the maximum compatible family by exhaustive clique search for orders two through sixteen. The exact mixed-radix grid was checked against 287,980 pair conditions through order 120 and against 9,450 distinct witness loads by direct convolution through order thirty. Auxiliary time-limited experiments on whether a smaller mass always suffices are inconclusive and do not justify a minimum-budget claim.

## 4. Mathlib and open-problem repositories

Eleven Mathlib probes included largestPrimeFactor, primeFactorsList, mixedRadix, ChineseRemainder, directionProblem, nonattacking, orthogonalRepresentation, list decoding, Kakeya, ModEq and factorization. Prime and congruence arithmetic are established tools.

The searches of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib), and [Erdős problems](https://github.com/teorth/erdosproblems) included direction problems, mixed radix, largest prime factor or divisor, orthogonal representations, tensor rank, Kakeya, nonattacking rows, graph Jacobians and cyclic packing. Broad largest-factor queries and terminology about orthogonality returned hits. No matching statement was apparent. The direct Erdős site returned HTTP 403. We additionally checked 1,217 entries from the [public mirror](https://github.com/0bserver07/erdos-navigator).

## 5. Final novelty verdict

OPEN_REFINEMENT. We seek an exact maximum n/q for pairwise congruence violations on a partial graph and an exact minimum radius for quadratic saturation at every order with the stated sufficient mass. The arithmetic obstruction uses the largest prime factor, strengthening the least-factor bound on mixed orders. We did not locate this joint statement. The search is limited and cannot establish priority.
