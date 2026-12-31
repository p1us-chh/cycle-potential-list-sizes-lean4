# Prior-Art & Novelty Gate Report: `ScanSaturation`

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Discrete inverse problems, combinatorics of cyclic groups
- **Date Checked**: 2026-12-30

## 1. Cross-disciplinary synonyms and search scope

In the fixed-mass cycle model of OutletScan, each candidate has an independent admissible constant offset. CriticalScan bounds the list by the square of the order for all errors strictly below one half. At one half a different count applies. The present problem asks when the strict bound is attained, at what minimum mass, and how close one must be to the transition.

We searched for list decoding, bounded errors, noisy residues, integer sources, phase unwrapping, chip firing, sampling, cyclic ambiguity, minimum separation in residue classes, lattice packing, translated integral zonotopes, tropical periodic scheduling, scaled zonotopes, integer points, inverse sources and the graph Jacobian. The equivalent geometric question concerns translates of a contracted Laplacian zonotope intersected with the nonnegative source simplex.

## 2. Literature, preprints and repositories

- Nine arXiv API queries paired or combined Laplacian, zonotope and cycle, translated zonotope and lattice points, flatness and integer points, integer source and phase unwrapping, bounded errors and list decoding of noisy residues, phase shifts of cyclic codes and lattices, chip firing and sampling, minimum separation in phase unwrapping, and tropical geometry of periodic zonotopes. A 2026 result by [Chebotarev](https://arxiv.org/abs/2610.14100) concerns the possible spectra of digraph Laplacians. A separate hit concerned Alexander polynomials.
- Six Zenodo queries covered translated zonotopes, phase unwrapping and cycles, noisy cyclic ambiguity, list decoding for inverse sources, graph Jacobian saturation and separation in cyclic residue classes. Among returned descriptions, the PhysInSAR record concerns combining two wrapped interferometric phases. The companion search for CriticalScan also found the 2026 [Emmerson and Buchanan record](https://zenodo.org/records/21282561) involving cycle labels. We treat the labels as prior work.
- [The Tropical and Zonotopal Geometry of Periodic Timetables](https://doi.org/10.1007/s00454-024-00686-2), Discrete & Computational Geometry 73 (2025), Theorem 4.12, bounds the integer points in a translated scaled offset zonotope by a spanning-tree count. The paper gives a tightness result under hypotheses on arc bounds and nondegeneracy. The cycle-space generators of that scheduling problem differ from the vertex Laplacian generators here. The present question also keeps a nonnegative integer source budget.
- [Dall and Pfeifle](https://arxiv.org/abs/1404.3876) study Laplacian zonotopes and their volumes. [Ardila, Beck and McWhirter](https://arxiv.org/abs/2004.02952), Proposition 3.1, give the translated integral zonotope enumerator. We make no novelty claim for the quadratic bound, the generic volume argument, or the phase separation of a finite set on a circle. The contracted image with a fixed source budget requires simultaneous separation at all cyclic slopes and cost control at all sites.
- [Jiang and Zhou](https://arxiv.org/abs/2612.14165) in December 2026 study the Ehrhart theory of edge-generated graphical zonotopes. We found no matching fixed-budget separation criterion there.

## 3. OEIS and numerical fingerprints

We queried three exact sequences, each with its termwise decrement and its first differences. The sequence 4,9,8,25,12,49,16,27,20,121,24,169 starting at order two agrees with [A285109](https://oeis.org/A285109), the order times its least prime divisor. The subsequence 4,9,8,25,49,16,27,121,169,32,289,361 restricted to prime powers and the first valid grid parameters 1,2,3,2,5,3,7,2,3,5,11,4,13,7,5,2 from order one had no returned match. The transformed queries returned no hit. The separate checks of the square bound, successive integer mass bound and even endpoint costs returned ordinary sequences such as A000290, A000027 and A005843. None of these elementary fingerprints establishes priority.

Before lock the Python test evaluated 768 fixed observation lists for orders three through six by enumerating every nonnegative load of the prescribed mass, independently comparing the criterion with three different references. Of these, 44 reached the bound. The experiment also checked 9,450 distinct direct kernel witnesses across orders three through thirty at the proposed minimum mass. Six linear rational SMT queries at orders three and four independently tested both sides of the precision threshold and the mass obstruction. Auxiliary searches for better grids at mixed orders have timeouts and supply no proof.

## 4. Mathlib and open problems

The Mathlib probe included gapPacking, translated zonotopes, Laplacian lattices, the least factor, cyclic packing and list decoding. The arithmetic in ZMod and facts about the least prime factor are standard. We found no matching inverse result.

The shared search for the cycle inverse projects examined public source archives of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [Erdős problems](https://github.com/teorth/erdosproblems) for Laplacian lattices, chip firing, phase unwrapping, zonotopes, integer sources, list decoding and related terms. A hit in the quantum-problems collection did not match. Direct access to erdosproblems.com returned HTTP 403, so the search also covered 1,217 entries of the [Erdős Navigator mirror](https://github.com/0bserver07/erdos-navigator). Coverage is limited and the search cannot establish absence.

## 5. Final novelty verdict

OPEN_REFINEMENT. We seek a data-by-data equality criterion at every subcritical error, the first mass at which equality is possible, an arithmetic obstruction to equality valid for every order, and a matching precision threshold for all prime powers. We provide sufficient grids for mixed orders without asserting optimal precision for all composites. We did not locate this joint statement and do not attribute it to any named open conjecture.
