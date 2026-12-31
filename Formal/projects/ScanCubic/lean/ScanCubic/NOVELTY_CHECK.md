# Prior-Art & Novelty Gate Report: `ScanCubic`

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Extremal combinatorics, finite harmonic analysis and discrete inverse problems
- **Date Checked**: 2026-12-30

## 1. Cross-disciplinary vocabulary and scope

For an integer source of known total on a cycle, each proposed source may use its own additive calibration. CriticalScan gives a quadratic list bound for error less than one half. ScanSaturation characterizes when it is reached. The present question varies the order itself. How fast can the worst list grow as the unfilled width 1-2e decreases to zero, uniformly over orders, masses and observations? The companion geometric question counts strips missed by all the points of the graph of an arbitrary function on a cyclic group.

Our search included cyclic projections, empty intervals and strips, modular incidence estimates, Kakeya and Furstenberg sets, discrepancy, finite Radon transforms, the large sieve, phase unwrapping, inverse integer sources, list decoding in non-Hamming metrics, the graph Laplacian lattice, chip firing, translated zonotopes, and the sum of element orders in a cyclic group.

## 2. Literature and preprint searches

- Nine arXiv API probes combined bounded-error reconstruction, phase unwrapping, Laplacians, discrepancy of sawtooth functions, modular slopes, finite-field Kakeya, holes in projections, lonely runners, translated zonotopes and noisy sources. These strict conjunctions returned no matching preprints. We supplemented them with broader web searches.
- Six Zenodo searches used Laplacian lattice decoding, finite cyclic Kakeya, unwrapping modular signals, discrepancy and large sieves, integer points in zonotopes, and chip firing. The large-sieve hits included bilinear sums, Sato-Tate distributions and additive number theory. These records did not identify a corresponding cycle-list maximum.
- [Generalised finite Radon transform for N by N images](https://www.sciencedirect.com/science/article/pii/S0262885606001119) studies projection data at composite orders. Fourier analysis of finite projections is established machinery. [Dhar](https://arxiv.org/abs/2209.11443) proves maximal Kakeya estimates over general residue rings. That problem involves large intersection with a line chosen for each direction. Here we count every pair of a slope and an offset for which a whole strip misses a graph, smoothing transversally before the second-moment estimate.
- [List Decoding Reed-Solomon Codes in the Lee, Euclidean, and Other Metrics](https://doi.org/10.4230/LIPIcs.ITCS.2026.106), ITCS 2026, concerns Reed-Solomon evaluation and list decoding under other symbol distances. Our list uses cyclic Poisson potentials modulo a single offset for each source, with an integer simplex constraint.
- As in the companion projects, [Dall and Pfeifle](https://arxiv.org/abs/1404.3876) treat the Laplacian zonotope, and [Ardila, Beck and McWhirter](https://arxiv.org/abs/2004.02952) give a translated integral zonotope enumerator. The projection argument here seeks a bound independent of the order of a contracted cycle Laplacian zonotope. The quadratic ceiling itself is prior input.
- We do not claim novelty for Parseval, finite character orthogonality, the periodic sum estimate for a geometric progression, or the growth of the summatory totient weights. No general Kakeya conjecture or classical arithmetic conjecture is asserted.

## 3. OEIS and exact experiments

The queried sequences each included their termwise decrement and successive differences.

- For orders divisible by every denominator through D, the centered list conjecture gives 1,3,9,17,37,49,91,123,177,217,327,375. This is [A011755](https://oeis.org/A011755), the summatory function of [A002618](https://oeis.org/A002618), d times the totient of d.
- At the full denominator cutoff for a fixed order, the fingerprint 1,3,7,11,21,21,43,43,61,63,111,77 is [A057660](https://oeis.org/A057660), a sum of orders. Its differences matched [A292302](https://oeis.org/A292302).
- At fixed cutoff five over varying orders we obtained 1,3,7,11,21,9,1,11,7,23,1,17,1,3,27,11,1,9. This sequence and its transforms returned no match. The first two sequences returned no match after decrement. A null result carries limited information.

Before lock the independent Python test enumerated 250 fixed observation lists from the raw convolution, checked 116 simultaneous witnesses and 1,000 exact weighted-totient prefix inequalities, and measured each strip count and the smoothed second moment for 50,941 graph and width pairs. The latter covers all graphs normalized at zero for orders through six plus larger examples through order 42. All checks use integers.

## 4. Mathlib and open-problem repositories

Mathlib searches included Furstenberg, Kakeya, largeSieve, emptyInterval, stdAddChar, card_addOrderOf_eq_totient, lonelyRunner, discrepancy and list decoding. Finite characters and order counts are available in the library. We found no implementation of this joint extremal conclusion.

We searched the public archives of [DeepMind formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [Erdős problems](https://github.com/teorth/erdosproblems). Nearby phrases occurred in the large sieve, Kakeya, lonely runner, harmonic analysis and angular momentum files. The Erdős 1097 formal statement concerns integer sets, and Green 43 involves sieving. Direct requests to erdosproblems.com, including a Kakeya search, returned 403. The corresponding [mirror](https://github.com/0bserver07/erdos-navigator) yielded 1,217 searchable entries with a Kakeya hit at 1097 and several Furstenberg hits.

## 5. Final novelty verdict

OPEN_REFINEMENT. We seek the sharp uniform growth exponent three, an order-independent numerical upper bound and a family of exact centered examples attaining the exponent. The exponent is a joint result about all subcritical errors with unbounded order. The numerical constants in the bounds need not be optimal. We did not locate this result in the sources examined. Search coverage is limited and does not establish priority.
