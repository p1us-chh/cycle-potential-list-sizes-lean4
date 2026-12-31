# Prior-Art & Novelty Gate Report: `ScanEntropy`

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Discrete inverse problems, integral convexity, tropical geometry
- **Date Checked**: 2026-12-30

## 1. Question and terminology

Fix total mass K, the order n of a cyclic observation, and one residue of the first moment. The previous endpoint list ceiling in CriticalScan depends exponentially on n. It is achieved for large loads. The present problem is to bound ambiguity in terms of K uniformly in n, obtain the exact order threshold for equality and extend the result to every positive half-integer noise radius.

We searched for chip firing, simultaneous and cluster firing, effective divisors and linear systems on a cycle, graph Jacobians, graph Laplacian lattices, tropical metrics, integer points in tropical polytopes and polytropes, periodic zonotopes, theta functions, discrete convex conjugacy, Legendre transforms, convex integer sequences, list decoding with cyclic or integer constraints, and isolated runs in cyclic binary strings. Searches included direct arXiv and Zenodo probes, domain-specific web searches and MathOverflow. The arXiv API returned results for ten initial queries. A cyclic binary pattern query and some supplementary queries encountered rate limiting. The corresponding topics were also searched through indexed arXiv pages, including discrete convex conjugacy, polytropes, theta functions and forbidden patterns.

## 2. Literature and open repositories

- [Murota, Discrete Convex Analysis, Chapter 8](https://epubs.siam.org/doi/10.1137/1.9780898718508.ch8) and [univariate biconjugacy proof](https://kzmurota.fpark.tmu.ac.jp/paper/biconjprf.pdf) cover discrete conjugacy. [Sumi, §3.4](https://arxiv.org/abs/1809.10987) uses the Legendre transform of quasi-periodic tropical theta functions and gives its dual periodicity. These are established ingredients.
- [Joswig and Kulas](https://arxiv.org/abs/0801.4835) develop ordinary and tropical convexity. [The Tropical and Zonotopal Geometry of Periodic Timetables](https://doi.org/10.1007/s00454-024-00686-2), Discrete & Computational Geometry (2025), includes integer-point bounds on translated zonotopes. The word count below is also the familiar integer count for the projection of an integral cube along its diagonal.
- [Farrell and Levine](https://arxiv.org/abs/1502.04690) study Laplacian lattices of directed graphs. [Klivans](https://www.dam.brown.edu/people/cklivans/Chip-Firing.pdf) describes subset firing. The initial Zenodo searches included cycle plus chip firing, tropical Laplacian polytopes, integer lattice convex conjugates, periodic discrete Legendre transforms and integer list decoding. The especially relevant record [Alternating Slices of the A2k−1 Theta Series](https://zenodo.org/records/21282561) treats cyclic integer profiles, the first moment and quadratic energy by arithmetic slices. We use the standard cyclic energy floor in bounding possible labels. Our question concerns bounded oscillation and nonnegative source mass.
- Local Mathlib searches included discreteLegendre, fenchelConjugate, convexConj, legendreTransform, chip firing, graphJacobian, laplacianLattice, list decoding, tropicalProjective, tropicalCurve, oscillation and zonotope. Searches across Google DeepMind formal-conjectures, PhysLean/Physlib and the public Erdős problem repository did not identify the target. The isolated phrase integer source in OpenQuantumProblems/4 is unrelated. The official Erdős Problems site and its search returned HTTP 403. The text of a 1217-record public problem mirror was checked as a fallback.

## 3. Exact experiments and OEIS

The included Python script computes all scans with integer scaling 2n and compares actual residual ranges. All centered instances through n=8, K=4 were enumerated. It also tests noncentral integer-scaled observations, sparse constructions at larger half-integer radii, and the endpoint firing-mask description.

OEIS was queried with each row, its termwise decrement and its first differences. Sparse alternating supports give 3,7,15,31,63,127,255. Denser variants give 2,3,6,7,13,15,27,31 and 4,9,16,28,50,89,157,276,485,852,1496,2626. The half-integer extension has fingerprints 1,5,19,65,211,665,2059,6305,19171 and 1,7,37,175,781,3367,14197,58975,242461 and 1,9,61,369,2101,11529,61741,325089,1690981. These power differences are familiar, including A001047, A005061 and A005060. Sequence identities are not new claims.

## 4. Novelty assessment

The proposed refinement identifies a sharp fixed-mass bound for each first-moment residue of the nonnegative cycle inverse problem. It determines exactly when that bound can be attained by any observation, provides exact-scan witnesses throughout the permitted range, and gives an order-independent bound on the total list with the correct exponential base in the mass. We found no match for this combined inverse theorem. The total-list prefactor is an upper estimate. This is a provisional research assessment, not a priority claim or the resolution of a named conjecture.
