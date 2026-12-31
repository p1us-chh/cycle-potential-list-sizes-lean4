# Prior-Art & Novelty Gate Report: `ScanFarey`

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Integer inverse problems, rational optimization, graph coloring
- **Date Checked**: 2026-12-30

## 1. Scope and vocabulary

ScanSaturation gives a local fixed-data criterion for attaining the quadratic ambiguity bound. ScanWindow resolves the optimum over all data when the total mass is large enough. Here the target is a finite joint optimization valid at every mass. It eliminates the reference loads and the unconstrained rational observations. At the minimum possible mass n+1 the target reduces to placement words with exactly one cyclic descent in their reduced slopes.

We searched for periodic timetables, difference constraints, mean and ratio cycles, Bellman--Ford potentials, graph circular coloring and circular chromatic number, modular colorings and phase unwrapping, Farey rational approximation, Laplacian inverse sources, list decoding, chip firing and cyclic descents. General web, MathOverflow, arXiv and Zenodo searches were included.

## 2. Prior work and public repositories

- [Karp, A characterization of the minimum cycle mean in a digraph](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1977/ERL-m-77-47.pdf) gives the classical minimum-mean-cycle framework. The rational denominator argument is an application of standard difference constraints. [Vince, Star chromatic number](https://people.clas.ufl.edu/avince/files/CircularChromatic.pdf) and [Zhu](https://www.math.nsysu.edu.tw/~zhu/papers/circ/equal.pdf) are related through cyclic separation of graph colors.
- [The Tropical and Zonotopal Geometry of Periodic Timetables](https://doi.org/10.1007/s00454-024-00686-2), Discrete & Computational Geometry (2025), concerns offsets, integer points and periodic feasibility. [Periodic Event Scheduling with Flexible Infrastructure Assignment](https://drops.dagstuhl.de/storage/01oasics/oasics-vol123-atmos2024/OASIcs.ATMOS.2024.4/OASIcs.ATMOS.2024.4.pdf) treats assignment and timing constraints. Here separation is required simultaneously for every modular shear, and a cyclic descent statistic is charged against a nonnegative integer load.
- Eight arXiv and six Zenodo API searches targeted the terms above. Recent Zenodo hits involved circular colorings of specific graph families including Mycielskians, Schrijver graphs, integer distance graphs and Steiner triple systems. The local Mathlib search included circularChromatic, minMeanCycle, bellmanFord, differenceConstraints, farey, cyclicDescent, phaseUnwrap and list decoding. Searches across Google DeepMind formal-conjectures, PhysLean/Physlib and the public Erdős repository gave no match. The official Erdős Problems site answered HTTP 403. A 1217-record text mirror was checked and returned a Farey keyword hit at problem 1005.

## 3. Exact tests and OEIS

The independent Python script uses integer modular distances and exact fractions. It enumerates small orders, checks the local nonnegativity price against the cyclic descent count, and checks mixed-order one-descent certificates for n=12,24,36 at the sharp general upper precision.

OEIS was queried for every fingerprint, its termwise decrement and its first differences. The number of reduced positive fractions of denominator at most n below or at the largest-prime bound starts 1,1,3,1,4,1,11,9,6,1,15,1,8,14,40. The corresponding grid sizes start 4,9,8,25,18,49,16,27,50,121,36,169,98,75,32, a familiar sequence A253560. The auxiliary count of nonconstant monotone words pinned at zero starts 2,9,34,125,461,1715,6434,24309,92377 and agrees with the binomial sequence A010763. The enumerated counts of one-descent extremal words pinned by translation and shear start 1,6,4,600,168. No matching answer to the inverse question was found.

## 4. Assessment

The refinement is the exact reduction to a finite search in which the placement alphabet has size at most n² at the optimum, and the elimination of the load by an exact cyclic descent price. The minimum-mean-cycle principle, circular coloring and the binomial fingerprints are not claimed as new. This gives a finite optimization, with no assertion of polynomial complexity or of a closed form for every mixed order at the smallest mass.
