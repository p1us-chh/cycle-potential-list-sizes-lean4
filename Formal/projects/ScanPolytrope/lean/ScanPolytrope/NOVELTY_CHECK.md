# Prior-Art & Novelty Gate Report: `ScanPolytrope`

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Discrete geometry, extremal directed graphs and integer inverse problems
- **Date Checked**: 2026-12-30

## 1. Question and search vocabulary

After ScanEntropy one can ask for the exact maximum number of integral classes in a translated projected cube at an arbitrary rational width. Equivalently, count lattice points of the dual type-A lattice inside a translate of a dilation of the type-A Voronoi cell, or points in a translated tropical metric ball. Then impose the discrete convexity constraint of the cycle inverse problem and seek the exact order threshold for the translated maximum to be attainable in one residue.

Search vocabulary included translated rational zonotopes, nonintegral lengths, projected hypercubes, type-A root lattices and Voronoi cells, multiple lattice packing, polytropes, tropical balls, integer points, the Hilbert projective metric, offset zonotopes and periodic timetables, directed degree sequences, Turán bounds, circular-arc graphs, majorization and weighted indegree sums. General web, arXiv, Zenodo, MathOverflow and local formalization searches were used.

## 2. Literature and open repositories

- [Ardila, Beck and McWhirter, Proposition 3.1](https://arxiv.org/abs/2004.02952) give the translated integral-zonotope formula. The integer-width projected-cube maximum follows from that theory. [Mehrdad](https://arxiv.org/abs/2611.18633) concerns cores in lattice graphs. [Amini](https://arxiv.org/abs/1007.2456) studies integer flows, orientations and the Voronoi structure.
- [The Tropical and Zonotopal Geometry of Periodic Timetables](https://doi.org/10.1007/s00454-024-00686-2), Discrete & Computational Geometry (2025), Theorem 4.12, bounds translated scaled offset zonotopes by the spanning-tree count. The two-vertex multigraph with K parallel edges yields the bound K in the subunit-width case. The target sharpens this to an exact width-dependent function and continues across all integer boundaries.
- [Joswig and Kulas](https://arxiv.org/abs/0801.4835) develop polytropes. [Approximation and counting in tropical polytopes](https://arxiv.org/abs/1706.06467) includes estimates for integer points. [Tropical Bisectors and Voronoi Diagrams](https://doi.org/10.1007/s10208-021-09538-4) studies the tropical metric. [Tropical Ehrhart theory and tropical volume](https://doi.org/10.1007/s40687-020-00228-1) addresses a different tropical enumeration problem. [Sumi, §3.4](https://arxiv.org/abs/1809.10987) treats the established quasi-periodic Legendre correspondence.
- Ten arXiv and six Zenodo API searches used variants of the above terms. The Zenodo records did not contain the translated extremum. Mathlib was searched for polytrope, zonotope, majorization, Turan, indegree, tropicalProjective, intervalGraph and permutohedron. Its finite simple graph Turán theorem is relevant background. Google DeepMind formal-conjectures and PhysLean/Physlib had broad keyword hits for lattice points, degree sequences and majorization, with no match to this question. The official Erdős site answered HTTP 403. The public Erdős repository and a 1217-record text mirror were checked, including the lattice-point hits 90, 92, 1069 and 1083.

## 3. OEIS and exact checks

The independent Python script enumerates normalized heights on finite phase grids, compares the count with directed anchor products, tests the sharp order obstruction by local curvature, and verifies inverse constructions using rational Legendre transforms. Distinct width staircases were queried in OEIS, including termwise decrements and first differences, with twelve terms per row. The first eight values of each row are

- 1,4,10,24,52,112,232,480
- 1,4,12,28,64,144,304,640
- 1,4,12,32,72,160,352,768
- 1,6,24,90,306,1026,3294,10530
- 1,6,27,99,351,1215,3969,12879
- 1,8,48,240,1152,5376,23808,104448.

The first sequence is A107659, a sum of powers of two. Its differences include A354294, a composition count. These arithmetic coincidences carry no novelty claim. The remaining five fingerprints produced no direct match.

## 4. Assessment

The proposed refinement is the full nonintegral-width staircase for projected cubes together with the precise additional order cost for nonnegative cyclic inversion. The integer-width enumeration, discrete conjugacy and Turán extremal phenomenon are prior tools. This scoped search found no answer to the combined theorem. The classification is provisional and makes no claim to solve a named open conjecture.
