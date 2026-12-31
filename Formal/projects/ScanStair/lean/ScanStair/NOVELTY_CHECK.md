# Prior-Art & Novelty Gate Report: `ScanStair`

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Integer inverse problems, discrete convexity, mixed-radix words
- **Date Checked**: 2026-12-30

## 1. Scope and vocabulary

The sharp precision obstruction and its attainability at mass n+n/q, where q is the largest prime divisor of n, were established by ScanWindow. ScanFarey gives a finite test involving all modular shears of a word and its cyclic descent count. The new question is whether the sharp precision can be attained uniformly using only one extra unit per distinct prime factor. This is a construction of words with few descents. It does not require enumerating the feasible set.

Search terms across combinatorics, number theory, inverse problems and computing included mixed-radix permutation and coloring, congruence-preserving integer-valued maps, modular transversals, Latin squares, cyclic descents, integer convex sequences, chip firing, Green's functions, phase unwrapping and list decoding.

## 2. Prior art and public repositories

- Cégielski, Grigorieff and Guessarian describe ordinary congruence-preserving functions [between finite rings](https://arxiv.org/abs/1506.00133) and [their lifts](https://arxiv.org/abs/1506.00149). Their more recent [Congruence Preservation, Lattices and Recognizability](https://arxiv.org/abs/2410.03785) treats stable lattices. Here selected prefix congruences must survive the correction of a mixed-radix digit shift, while every pair of indices in a phase class must violate some congruence. Simultaneously the cyclic slopes must have few descents.
- Eight arXiv and six Zenodo queries were run. Among the hits were [Ellis on discrete Green's functions](https://arxiv.org/abs/math/0309080), a 2026 [mixed-radix computing proposal](https://zenodo.org/records/18188896), and works on phase reconstruction, polynomial orbits and numerical three-dimensional matching. No matching result was identified. The local Mathlib probes used congruencePreserving, mixedRadix, cyclicDescent, digitShift, convexSequence, phaseUnwrap, chipFiring and latinSquare.
- The Google DeepMind formal-conjectures text scan returned Latin square hits including Erdős 724/725, the Ryser--Brualdi--Stein conjecture and the Rota basis conjecture. PhysLean/Physlib and the public Erdős repository returned no matches. The official Erdős site answered HTTP 403. A 1217-record statement mirror returned Latin squares in problem 724.

## 3. Exact tests and OEIS

The Python tests use exact integer arithmetic, directed distances, divisibility, and an independent reconstruction of the required mass. They check all orders up to 300 and selected larger odd and even orders including 840, 2310 and 3003. A first guess with every staircase period taken to be the longer prefix fails at n=60 on the pair 0 and 30. The revised construction tracks a parity correction.

OEIS was queried on each of four sequences, its termwise decrement and its first differences. The budget sequence starts 3,4,5,6,8,8,9,10,12,12,14 and is [A229109](https://oeis.org/A229109). The actual costs of this construction start 3,4,5,6,7,8,9,10,11,12,14,14,15,16,17,18,19,20,22. The first orders at given numbers of distinct prime factors are familiar primorials. The orders where this particular construction uses more than one descent start 12,20,24,28,30,36,40,42,44,45,48,52,56,60 and match a prefix of [A307517](https://oeis.org/A307517). This last test concerns a construction and makes no optimality claim for individual costs.

## 4. Assessment

The proposed refinement is the uniform budget for all orders, achieved through a correction of the mixed-radix shift preserving its separation under all shears and controlling the winding of its slopes. Neither the arithmetic sequences nor standard facts about mixed radices, Green's functions and congruence-preserving maps are claimed as discoveries. The smallest possible mass at the sharp radius might be lower.
