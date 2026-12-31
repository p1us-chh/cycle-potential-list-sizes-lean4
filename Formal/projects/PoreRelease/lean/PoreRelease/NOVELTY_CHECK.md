# Prior-art review for PoreRelease

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Mathematical chemistry, transport on finite graphs and rational linear algebra
- **Date Checked**: 2026-12-29

## Shared model and search scope

A mobile particle on a cycle jumps to either neighbour at rate one. At site i it binds at rate b κ cᵢ and unbinds at rate b. Escape is through a specified mobile state, either instantly or with a finite positive rate. The results concern finite rational backward equations. When the outlet is averaged, each outlet receives equal weight. This is an ideal transport model, with no empirical claim about a particular molecule or material.

Searches were run on 2026-12-29 (UTC+8) with the project's unmodified `scripts/novelty_probe.py`, web and literature searches, and public source searches. Full per-query logs are retained with the sprint evidence. A strict AND miss is weak evidence. An OEIS JSON null triggers an AttributeError in this version of the script. A separate replay of each affected query recorded HTTP 200 and the literal null. These are reported as no returned entries, with no inference of priority.

[Warr and Cordeiro](https://arxiv.org/abs/1305.3928) give general first-passage moment methods. [Akimoto and Saito](https://arxiv.org/abs/1901.00624) study passage through a directed revolution in a biased quenched trap model. [Guérin et al.](https://doi.org/10.1038/s42004-021-00591-2) treat imperfect reactions in confinement. [Kinetic heterogeneity in mobile–immobile transport](https://www.sciencedirect.com/science/article/pii/S030917082300060X) is an established application area. These works motivate the model and preclude claiming the underlying kinetic equations as new.

## Formal repositories

The Mathlib searches used the local Lean 4.36 checkout. GitHub code search covered [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [the Erdős project](https://github.com/teorth/erdosproblems) with terms including `sorption`, `adsorption`, `reversible trapping`, `first passage`, `hitting time`, `window variance`, `balanced word`, `maximally even` and `trap model`. The results included first-passage percolation and unrelated word hits. I found no matching formal target. Direct search of erdosproblems.com was blocked by robots rules. A read-only search of the [public SQLite mirror](https://github.com/0bserver07/erdos-navigator) found no model match. The mirror reports 1,217 records and a statement snapshot frozen 2026-02-01, with missing statement text for 1180–1217. This is a partial screen.

## Local checks and closest results

- The arXiv probes included `"first passage" "reversible trapping"`, `"trap model" "first passage" variance`, `"mobile immobile" "first passage"`, `"quenched trap model" periodic`, `adsorption "first passage" desorption`, `"window variance" "random walk"`, `"imperfect reactions" "first passage time"` and `"semi-Markov" "first passage" moments`. Reading the nearby work identified above gives a different passage experiment or a general moment scheme. [Bressloff](https://arxiv.org/abs/2503.01308) also treats diffusion-mediated adsorption at a reactive target.
- Zenodo gave no records under `"first passage" "reversible trapping"`, `"first passage time" sorption`, `"residence time" adsorption "pore network"` and `"first passage time" zeolites`. The less restrictive mobile–immobile dispersion query returned [experimental data in fractured chalk](https://zenodo.org/records/22663026). The Lean hitting-time query returned work on trees, cover times and other metrics, with 10 of 19 results shown.
- Web and full-text queries included residence-time disorder, global first-passage variance, heterogeneous waiting times, reversible adsorption, mobile–immobile dispersion, imperfect reactions and random targets on a ring. [Fragrance encapsulation in zeolite X](https://www.sciencedirect.com/science/article/abs/pii/S1387181115002899) motivates the question, without identifying the cyclic graph with that material.
- Independent exact rational matrix inversion tests in `explore.py` use the transient generator before eliminating bound states. For unit κ and b, instantaneous escape and the evenly spaced floor(n/2) units, the variance numerators for n starting at 3 are `176,479,1816,2095,372,6239,103892,73963,38180,30175,103684,55343,10997224`. OEIS returned null for the fingerprint, its minus-one sequence and successive differences.
- Mathlib regex probes for `reversible.?trap|quenched.?trap|sorption|desorption|first.?passage|maximally.?even|balanced.?word|circular.?word|partial.?absorption` found only four unrelated lines on absorption. The broader query found `SimpleGraph.lapMatrix`, stopping times and hitting times.

## Verdict

The proposed refinement is an exact finite identity between the variance of the pooled mobile exit time and a positively weighted sum of all cyclic window discrepancies, with partial escape included. Existence and uniqueness of the coupled moment arrays are part of the claim. No source reviewed states that identity. General backward equations, Green functions and ordinary hitting-time formulas are existing tools. The status records a candidate refinement rather than a named open problem or established priority.
