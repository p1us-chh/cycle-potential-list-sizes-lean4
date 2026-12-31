# Prior-Art & Novelty Gate Report: WindowRank

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Extremal combinatorics, tensor methods, quantum information
- **Date Checked**: 2026-12-30

## 1. Cross-disciplinary synonyms and exact scope

A row is a colour and two words s,b in a mixed alphabet. Distinct rows of one colour must have distinct s. Between any two colours, every two rows must have some coordinate with equal s and unequal b. We seek the product-of-alphabets bound on the total number of rows, with no restriction on the number of colours. In a Bell scenario s is a measurement setting and b an outcome. In a cylinder-packing interpretation s selects a cell in each local table, and b prescribes its contents. In a cyclic application s and b are digits read from two integers. Equality is easy with one colour. The issue is whether multiple colours can do better.

## 2. Papers, repositories and closest comparisons

Twelve arXiv conjunctions and six Zenodo searches covered local orthogonality, orthogonal product bases and states, linear independence, Bell inequalities, unextendibility, direct products of Hamming alphabets, independent transversals, tensor products, exclusivity graphs, finite-ring lines and Kakeya directions, capacity, mutually unbiased bases and Keller tilings. Supplementary web searches included MathOverflow, product-state independence and disjoint affine lines in finite rings. Ordinary tensor dimension counts for pairwise orthogonal product states are standard.

- [Fritz et al.](https://www.nature.com/articles/ncomms3263) and [Sainz et al.](https://arxiv.org/abs/1311.6699) discuss local orthogonality, namely agreement on a setting and disagreement on the outcome in at least one coordinate. That relation and its realization by product vectors are established. We impose it only between colours. Inside a colour even pairwise orthogonality is absent.
- [Demianowicz](https://arxiv.org/abs/2509.26135) studies genuinely unextendible product bases. [Xu et al.](https://arxiv.org/abs/2611.08940) concern distinguishability of five five-partite product states. [Sainz](https://arxiv.org/abs/2611.35841) studies composition of contextuality scenarios. These give useful neighboring questions. The proposed statement is a finite cardinality inequality, with arbitrary outcomes on distinct settings within each colour. We make no assertion about unextendibility or state discrimination.
- An unrestricted single-family version with all pairs exclusive follows by assigning a uniformly random outcome to each local setting. The same argument counts each colour separately in the proposed problem. It does not add the separate bounds because constraints within a colour may overlap.

## 3. OEIS and numerical experiments

The target is structural, with the natural exact maximum equal to a product of the supplied alphabet sizes. Binary alphabets give 1,2,4,8,16,32,64,128,256,512. The motivating cyclic projections give 1,1,1,2,1,2,1,4,3,2,1,4,1,2,3,8 and 1,4,9,8,25,18,49,16,27,50,121,36,169,98,75,32. We queried the raw sequences, their termwise decrements and first differences. They include [A000079](https://oeis.org/A000079), [A052126](https://oeis.org/A052126) and [A253560](https://oeis.org/A253560). No numerical sequence novelty is claimed.

Exact Boolean searches with an oversized row set returned unsatisfiable on the empty alphabet product, individual alphabets of sizes 2, 3, 4 and mixed products (2,2) and (2,3) for the tested colour counts. A larger (2,2,2) attempt reached its time limit and gave no conclusion. Exact symbolic checks of the local matrix identities cover dimensions 2 through 14. The intended cyclic application has also been tested by integer arithmetic through 180. It requires a separate reduction.

## 4. Formal collections

Local Mathlib searches included product bases, unitary groups, Householder reflections, orthonormal bases, tensor product bases, local orthogonality, Bell inequalities, Kakeya, nonlocal games, cross intersection, Keller and orthogonality graphs. General matrix and product APIs are plentiful. Code searches on formal-conjectures, PhysLean / Physlib and teorth/erdosproblems covered nine synonyms. Kakeya and representation-theoretic hits concern separate questions. The main Erdős site returned HTTP 403. A search of an [independent mirror](https://github.com/0bserver07/erdos-navigator) with 1,217 entries found the Kakeya occurrence in problem 1097. Access restrictions are not negative evidence.

## 5. Final novelty verdict

OPEN_REFINEMENT. We found no matching cross-colour count with the injective setting condition. The local relation, reflection trick and use of polynomial specialization are background. The proposed gain is to combine cross-colour orthogonality and within-colour independence. The search does not rule out an abstract theorem with the same consequence, certify priority or establish that the question is a published open conjecture.
