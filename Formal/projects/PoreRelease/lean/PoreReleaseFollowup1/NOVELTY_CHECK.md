# Prior-art review for PoreReleaseFollowup1

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Mathematical chemistry, transport on finite graphs and cyclic combinatorics
- **Date Checked**: 2026-12-29

## Shared model and search scope

A mobile particle on a cycle jumps to either neighbour at rate one. At site i it binds at rate b κ cᵢ and unbinds at rate b. Escape is through a specified mobile state, either instantly or with a finite positive rate. The results concern finite rational backward equations. When the outlet is averaged, each outlet receives equal weight. This is an ideal transport model, with no empirical claim about a particular molecule or material.

Searches were run on 2026-12-29 (UTC+8) with the project's unmodified `scripts/novelty_probe.py`, web and literature searches, and public source searches. Full per-query logs are retained with the sprint evidence. A strict AND miss is weak evidence. An OEIS JSON null triggers an AttributeError in this version of the script. A separate replay of each affected query recorded HTTP 200 and the literal null. These are reported as no returned entries, with no inference of priority.

[Warr and Cordeiro](https://arxiv.org/abs/1305.3928) give general first-passage moment methods. [Akimoto and Saito](https://arxiv.org/abs/1901.00624) study passage through a directed revolution in a biased quenched trap model. [Guérin et al.](https://doi.org/10.1038/s42004-021-00591-2) treat imperfect reactions in confinement. [Kinetic heterogeneity in mobile–immobile transport](https://www.sciencedirect.com/science/article/pii/S030917082300060X) is an established application area. These works motivate the model and preclude claiming the underlying kinetic equations as new.

## Formal repositories

The Mathlib searches used the local Lean 4.36 checkout. GitHub code search covered [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [the Erdős project](https://github.com/teorth/erdosproblems) with terms including `sorption`, `adsorption`, `reversible trapping`, `first passage`, `hitting time`, `window variance`, `balanced word`, `maximally even` and `trap model`. The results included first-passage percolation and unrelated word hits. I found no matching formal target. Direct search of erdosproblems.com was blocked by robots rules. A read-only search of the [public SQLite mirror](https://github.com/0bserver07/erdos-navigator) found no model match. The mirror reports 1,217 records and a statement snapshot frozen 2026-02-01, with missing statement text for 1180–1217. This is a partial screen.

## Local checks and closest results

- arXiv probes included `"maximally even" energy`, `"balanced words" circular`, `"window variance" "random walk"` and `"balanced words" variance`. [Bushaw, Cody and Leffler](https://arxiv.org/abs/2407.18785) explicitly attribute classical extremal cyclic energy results to Douthett and Krantz. See also [Sidorov](https://arxiv.org/abs/1108.3639) and the [survey of maximal evenness](https://arxiv.org/abs/2407.18768). Web searches used balanced words, mechanical words, convex repulsive lattice energy, cyclic discrepancy and optimal trapping.
- The Zenodo conjunction `cyclic "maximally even"` returned [Axiomatic scale theory](https://zenodo.org/records/4618175) and [a study of equal temperament](https://zenodo.org/records/24218735). `"balanced words" "first passage"` returned no records. These hits matter because a spacing rule alone would be a rediscovery.
- For K = floor(n/2) and n = 3 through 15, the minimum of the uncentered integer cost sum over h and i of h(n−h) times squared h-window population was `6,52,136,585,1116,3280,5336,12505,18482,37332,51744,94129,124600`. The centered version multiplied by n was `8,24,96,171,504,704,1752,2125,4752,5256,10920,11319,22288`. The two OEIS probes, both minus-one probes and both difference probes returned null. Independent enumeration in `explore.py` checks 48,558 integer allocations, including repeated units at a site.
- Mathlib probes for `maximally.?even|balanced.?word|circular.?word`, `mechanical.?word|christoffel|sturmian` and `window.?discrepancy` gave no relevant result. The source searches below supplement this.

## Verdict

The evenly spaced mechanical word and its special role in cyclic energy optimization are classical. The candidate contribution here is the exact release-variance excess for every integer allocation, its simultaneous zero cases across all scales and their interpretation for all outlet resistances. This is a model-specific refinement whose optimization step exploits known ideas. No general priority claim is made for balance, convexity or uniqueness modulo rotation.
