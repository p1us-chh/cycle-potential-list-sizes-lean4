# Prior-art review for PoreReleaseFollowup3

- **Status**: `OPEN_REFINEMENT`
- **Domain**: Mathematical chemistry, transport on finite graphs and inverse problems
- **Date Checked**: 2026-12-29

## Shared model and search scope

A mobile particle on a cycle jumps to either neighbour at rate one. At site i it binds at rate b κ cᵢ and unbinds at rate b. Escape is through a specified mobile state, either instantly or with a finite positive rate. The results concern finite rational backward equations. When the outlet is averaged, each outlet receives equal weight. This is an ideal transport model, with no empirical claim about a particular molecule or material.

Searches were run on 2026-12-29 (UTC+8) with the project's unmodified `scripts/novelty_probe.py`, web and literature searches, and public source searches. Full per-query logs are retained with the sprint evidence. A strict AND miss is weak evidence. An OEIS JSON null triggers an AttributeError in this version of the script. A separate replay of each affected query recorded HTTP 200 and the literal null. These are reported as no returned entries, with no inference of priority.

[Warr and Cordeiro](https://arxiv.org/abs/1305.3928) give general first-passage moment methods. [Akimoto and Saito](https://arxiv.org/abs/1901.00624) study passage through a directed revolution in a biased quenched trap model. [Guérin et al.](https://doi.org/10.1038/s42004-021-00591-2) treat imperfect reactions in confinement. [Kinetic heterogeneity in mobile–immobile transport](https://www.sciencedirect.com/science/article/pii/S030917082300060X) is an established application area. These works motivate the model and preclude claiming the underlying kinetic equations as new.

## Formal repositories

The Mathlib searches used the local Lean 4.36 checkout. GitHub code search covered [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), [PhysLean / Physlib](https://github.com/leanprover-community/physlib) and [the Erdős project](https://github.com/teorth/erdosproblems) with terms including `sorption`, `adsorption`, `reversible trapping`, `first passage`, `hitting time`, `window variance`, `balanced word`, `maximally even` and `trap model`. The results included first-passage percolation and unrelated word hits. I found no matching formal target. Direct search of erdosproblems.com was blocked by robots rules. A read-only search of the [public SQLite mirror](https://github.com/0bserver07/erdos-navigator) found no model match. The mirror reports 1,217 records and a statement snapshot frozen 2026-02-01, with missing statement text for 1180–1217. This is a partial screen.

## Local checks and closest results

- arXiv strict probes included `inverse "mean first passage times" reconstruction`, `"trap landscape" "first passage"`, `"Poisson equation" "cycle graph" integer`, `"residence time" "inverse problem" diffusion` and `"mean hitting times" "inverse problem"`. They returned no entries. `"chip firing" "cycle graph"` found three, including [Karki and Manjunath](https://arxiv.org/abs/2301.09104) and [Schneider](https://arxiv.org/abs/1104.0279).
- Zenodo searches included `"mean first passage time" reconstruction`, `"trap landscape" "first passage"`, `outlet "hitting times" inverse`, `"chip firing" "cycle graph"` and `"trap model" "inverse problem"`. Results included [integer mass profiles on a cycle](https://zenodo.org/records/21282561) and a tool for auditing scientific agents. Web searches also covered inverse diffusion, heterogeneous waiting times, integer Poisson data on cycles and outlet-response reconstruction.
- With κ = 1 and K = floor(n/2), the predicted minimum sup separation of two response vectors, scaled by 2n, starts `2,2,4,3,6,4,6,5,10,6,12,7,10,8,16,9,18` at n = 3. The OEIS query returned [A060681](https://oeis.org/A060681), [A302043](https://oeis.org/A302043) and [A242560](https://oeis.org/A242560). The first is the expected largest divisor gap. A finite prefix overlap does not identify the other sequences with the full answer. At quarter load starting with n = 4 the sequence `3,4,5,6,6,8,8,10,9,12,12,12,12,16,15,18,15` returned null. Shifted and differenced queries returned null for both. The Python probe uses all pairs of allocations in 38 small (n,K) blocks and separate periodic witnesses.
- Mathlib regex `chip.?firing|outlet.?mean|green.?kernel|exit.?time|trap.?model|first.?passage.?time` had no hits. Algebraic building blocks, including Lagrange's theorem for additive subgroups, exist.

## Verdict

The order of a subgroup of a finite cycle and the high-load arithmetic sequence are known. The proposed refinement is the full sub-unit oscillation spectrum for equal-total profile pairs and the inclusive ambiguity threshold for bounded errors at all labelled outlets. A common unknown additive offset within each scan is allowed. The finite model assumes known rates and total load. No matching reconstruction theorem was found in the bounded search.
