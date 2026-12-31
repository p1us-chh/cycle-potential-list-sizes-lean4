# Prior-Art & Novelty Gate Report: `CriticalScan`

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Pure Math and CS, inverse problems, arithmetic combinatorics
- **Date Checked**: 2026-12-30

## 1. Cross-disciplinary synonyms and search scope

We study lists of nonnegative integer Poisson sources of prescribed total on a labeled unit cycle with a separate admissible constant offset per candidate. The companion OutletList treats errors strictly below one quarter. The present question uses the full mathematical list outside the validity range of its lifting algorithm. We ask for both extreme list sizes at error exactly one half, the gap between them, the observing data realizing them, and the sharp mass cost.

Search vocabulary included inverse sources, noisy graph Poisson potentials, critical groups, chip firing, harmonic characters, phase unwrapping, infinity-norm lattice list decoding, quotient oscillation, unknown offsets, tropical distances, the cycle Laplacian zonotope, translated integral zonotopes, nonnegative lattice points, second-largest translate counts, and arithmetic Tutte polynomials.

## 2. Literature, preprints and repository findings

- Six successful initial arXiv API probes used strict conjunctions of list decoding, Laplacian, integer, bounded noise, inverse source, cycle, chip firing, potential, sandpile, Laplacian lattice, infinity norm, integer least squares, and unknown offset. One related result was R. B. Ellis, [Discrete Green's functions for products of regular graphs](https://arxiv.org/abs/math/0309080). Some subsequent API calls were rate-limited (HTTP 429). Web searches covered complementary terms and direct arXiv records. No negative inference is drawn from failures.
- Eight initial Zenodo probes included chip firing on cycles, Laplacian lattice, list decoding and Fourier, phase unwrapping, arithmetic Tutte polynomials and tropical sandpiles. Additional queries targeted zonotope defects and maximal translate counts. The [2026 record by Emmerson and Buchanan](https://zenodo.org/records/21282561) uses the classical label of a fixed-mass cycle configuration in a theta-series question. [Nifa](https://zenodo.org/records/23548043) studies a numerical defect for regular-matroid Jacobians. These comparisons use the repository descriptions.
- Dall and Pfeifle, [A Polyhedral Proof of the Matrix Tree Theorem](https://arxiv.org/abs/1404.3876), give prior work on the Laplacian zonotope and its volume. The present scan modulo constants maps to the translate of the image of a cube under the Laplacian. At error one half the cube has side length one. Thus the unconstrained count for an integral center belongs to classical lattice zonotope enumeration.
- Ardila, Beck and McWhirter, [The Arithmetic of Coxeter Permutahedra](https://arxiv.org/abs/2004.02952), Proposition 3.1, give the translated zonotope enumerator. In particular, the general mechanism giving an upper bound at integral translations is prior work. We do not claim priority for this mechanism, the volume bound below the threshold, the cyclic Jacobian, or the existence of a counting formula for the unrestricted zonotope.
- Jiang and Zhou, [h*-polynomial of graphical zonotope](https://arxiv.org/abs/2612.14165), December 2026, consider graphical zonotopes of pseudographs and their Ehrhart theory. The edge-generated graphical zonotope differs from the image of a cube by the vertex Laplacian. We found no assertion there about our intersection with the nonnegative source simplex or its two largest list sizes.
- Our comparison also included standard graph potential theory and chip firing, e.g. [Baker and Shokrieh](https://arxiv.org/abs/1107.1313). The proposed gap and characterization concern all rational observations, including off-center translates where no exact source produces the observation.

## 3. OEIS and numerical fingerprints

The exact Python incidence count for orders 1 through 13, including two auxiliary orders outside the theorem, was 1,5,13,29,51,107,169,341,607,1185,2157,4451,8347. Removing the zero-slope contribution gives 0,2,6,14,20,44,42,86,96,162,110,356,156. The second size from order three is 12,27,47,99,153,309,543,1057,1901,3939,7323. Each sequence, its termwise decrement and its successive differences was queried. The API returned null on all nine, confirmed directly where the helper did not parse null. The corresponding probes for the gap, quadratic bound and even mass price returned familiar sequences including A000079, A000225, A000290 and A005843. These elementary numbers alone carry no novelty.

Before lock we checked direct convolution against 9,110 endpoint witnesses and 3,306 strict-side witnesses. All fixed-data lists at the two proposed endpoint levels were compared to exhaustive nonnegative load enumeration for orders three through six. A separate real-linear SMT test enumerated all fixed-mass loads, giving each selected profile its own offset and requiring one common observation. It confirmed ten SAT or UNSAT predictions at orders three and four. These searches motivated the statement and have finite scope.

## 4. Mathlib and open problems

Single-pattern Mathlib searches included chip firing, sandpile, Laplacian lattice, phaseUnwrap, harmonicMod, zonotope, Ehrhart, arithmetic Tutte, listDecod, lattice point and lapMatrix. Graph Laplacians, cyclic arithmetic and general counting are standard ingredients. The matches for listDecode concerned encoding. No matching inverse list theorem surfaced.

We also searched the current public source archives of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [Erdős problems](https://github.com/teorth/erdosproblems) for the above topic strings. An isolated integer-source phrase in the quantum-problems collection was unrelated. Direct access to erdosproblems.com returned 403. A separate search over 1,217 entries in the [Erdős Navigator mirror](https://github.com/0bserver07/erdos-navigator) found no phrase hit for Laplacian lattice, chip firing or list decoding. Search coverage is necessarily limited.

## 5. Final novelty verdict

OPEN_REFINEMENT. The target combines the explicit cyclic count with the exact second-largest value, a forbidden interval of length exponential in the order, the complete characterization of the two types of centers for orders at least four, and the minimum mass for full saturation. The nonnegativity requirement is material to the two extreme patterns. We found no matching joint statement in the references above. The search does not certify priority and makes no claim of solving a named open conjecture.
