# Prior-Art & Novelty Gate Report: `RampFamily`

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Pure & Discrete Mathematics / ordered words and discrete inverse problems
- **Date Checked**: 2026-12-29

## 1. Cross-Disciplinary Synonyms & Search Queries

A ramp is the least nonnegative residue of an affine function on a finite cyclic group. Pairwise compatibility means the difference of any two rows has oscillation strictly below the modulus. Terms searched include rational Beatty partitions, disjoint covering systems, balanced words on three letters, Fraenkel's conjecture, superimposition and synchronization of Christoffel words, nested rational Beatty sequences, simultaneous rounding and discrepancy, phase-shifted Fourier matrices, sawtooth functions, and list decoding. Web queries included "nested Beatty sequences", "consecutive letters" with balance and amalgamation, semicircle rotations of Fourier matrices, and projection to balanced words. The triangle subproblem and the full family require separate comparisons.

## 2. Literature, Preprint & Repository Findings (`arxiv` + `zenodo` + Web Search)

Thirteen arXiv probes searched the above terms. Seven Zenodo searches included Christoffel superimposition, Fraenkel / balanced words, rational Beatty coverings, three-letter balance, mechanical words and sawtooth functions on cyclic groups. [Pairwise Precedence Cycles in Balanced Words](https://zenodo.org/records/25732700) is about precedence tournaments. Other archive hits on the Collatz map or a two-adic conjugacy do not study simultaneous ramp differences.

- The three-row obstruction intersects established Beatty theory. For a reference ramp of step one, the two remaining nonzero steps give an exact three-way wrap partition, with sizes 1, b-1, m-b. When these sizes are distinct, the exceptional binary pattern 1,2,4 at modulus 7 is classical. See [Graham and O'Bryant](https://arxiv.org/abs/math/0407306), [Paquin and Reutenauer](https://arxiv.org/abs/1004.1890), and [Schnabel and Simpson](https://arxiv.org/abs/1709.08190) for the Beatty, Christoffel, and small-alphabet perspectives.
- A 2026 preprint of [Tan and Zhang](https://arxiv.org/abs/2609.01570) announces a proof for arbitrarily many **distinct** moduli. We have not audited that proof and do not rely on it. We claim no new solution of Fraenkel's conjecture, including the three-set case. Our mixed-difference argument is a self-contained auxiliary proof. Simultaneous compatibility concerns every pair difference in one family, including constraints corresponding to repeated sizes.
- The applied question is how many candidate labels can occur together in a single noisy observation with an unknown additive calibration. The theorem here treats the normalized obstruction. The reduction from physical scans, integer mass budgets and attainment are separate tasks. We did not locate the resulting joint bound in the material reviewed.

### Shared literature boundary

- Deng, Chang and Yang [arXiv:2605.24479](https://arxiv.org/abs/2605.24479) treat a single weighted chord on a possibly heterogeneous cycle. Their Pareto design question, resistance updates and convergence-rate motivation are prior work.
- Pérez Álvaro and Shen [arXiv:2612.13631v1](https://arxiv.org/abs/2612.13631) treat unweighted edge addition. Section 7 gives an exact result for two edges when four divides n and another for three when six divides n. Their shifted cycle Green function and two-contact Schur test are direct precedents. We use the preprint citation since we did not establish a journal issue.
- Bhoite, Dhuli, Werner and Kansanen [arXiv:2609.29790](https://arxiv.org/abs/2609.29790) study budgeted Kirchhoff-index augmentation by a semidefinite relaxation, rounding and greedy designs for general graphs.
- Le, van der Burg, Heidergott, Lindner and Zocca [arXiv:2603.26414v2](https://arxiv.org/abs/2603.26414) derive first-passage cost moments and gradients in Markov renewal models with random traversal costs. General moment identities and variance optimization already have prior art.
- Chen and Yang, [Ars Combinatoria 127 (2016), 315–328](https://dblp1.uni-trier.de/db/journals/arscom/arscom127.html), address the smallest Kirchhoff indices among unweighted tricyclic graphs. They do not pose a variable-strength spectral-gap maximization problem on a fixed cycle.

A negative search is not a priority proof. Public sources and previous manuscripts may use other formulations. We claim no resolution of a named open problem and no independent priority for the analytic tools. Automated access to the main Erdős site returned 403. A read-only search used the [public mirror](https://github.com/0bserver07/erdos-navigator), with 1,217 records and incomplete late entries. The three additional code search corpora were [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [Erdős problems](https://github.com/teorth/erdosproblems). All searches here have limited coverage.

None of the five network comparators studies this periodic list obstruction. The closest direct dependencies are the earlier scan reconstruction and the rational balanced-word literature.

## 3. OEIS & Small-n Numerical Fingerprint (`novelty_probe.py oeis`)

Exact enumeration for m=2 through 30 gave the anchored maximum 2,3,3,5,3,4 followed by threes. Numbers of compatible third rows were 0,2,2,6,2,8 followed by 2,6 alternately. Numbers of compatible subfamilies containing the two anchors were 1,3,3,15,3,17 followed by 3,7 alternately. A fourth fingerprint was the predicted unanchored maximum starting at n=3, namely 3,3,5,3,4,3,3,5,3,3,3,4,5,3,3,3,3,5,4,3,3,3,5,3,3,4,3,5,3,3. The four strings, termwise decrements and first differences gave JSON null (the script's null parsing was checked with independent HTTP 200 responses). The standalone exact enumerator was also run through period 140, plus Z3 feasibility and exclusion checks for periods 2 through 11.

## 4. Mathlib & Formal Conjectures Check (`novelty_probe.py mathlib`)

Mathlib searches used Beatty, Fraenkel, Sturmian, Christoffel, mechanicalWord, sawtooth, balancedWord, cyclic differences, covering systems, unit residues, list decoding and phase retrieval. Results included ZFC terminology, residue classes and data encoding. Searches of the three code corpora above used Beatty, Fraenkel, balancedWord, sawtooth, Sturmian, mechanicalWord and listDecoding. Nearby hits included OEIS 49473 and Erdős entries 494 and 1002, without the anchored simultaneous bound. The public mirror was queried for balanced-word and list-decoding language.

## 5. Final Novelty Verdict

OPEN_REFINEMENT for the pairwise family problem and its application. The three-row distinct-density case is prior knowledge. There is no priority claim for the ternary partition obstruction or for a classification of words in general. The proposed bound distinguishes periods 5 and 7 after testing the compatibility of the *whole* anchored family. The statement will be used in a load-sensitive scan theorem.
