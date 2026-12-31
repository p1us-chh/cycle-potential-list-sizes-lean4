# Sharp list sizes for integer sources of a cycle potential

<!-- zenodo:begin -->
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25830201-2878B5)](https://doi.org/10.5281/zenodo.25830201)

[Archived software and manuscript](https://doi.org/10.5281/zenodo.25830201) · [Release v1.0.0](https://github.com/p1us-chh/cycle-potential-list-sizes-lean4/releases/tag/v1.0.0)

The archived PDF identifies the release by version. The PDF on the main branch cites its assigned Zenodo DOI. Both use the same proofs and checks.
<!-- zenodo:end -->

[Manuscript](Paper/Manuscript.pdf) · [LaTeX](Paper/Manuscript.tex) · [Module index](Formal/INDEX.json) · [GitHub](https://github.com/p1us-chh/cycle-potential-list-sizes-lean4)

Haohe Chen · Independent Researcher, Shanghai 200336, China · [ORCID 0009-0007-5511-6050](https://orcid.org/0009-0007-5511-6050)

How many nonnegative integer sources of fixed mass can explain a noisy cycle potential, up to an arbitrary additive constant? Below error $1/4$ the sharp maximum over masses and radii is five for $5\mid n$, four for $7\mid n$ with $5\nmid n$, and three otherwise. As $e$ approaches $1/2$ from below, the largest list over all orders and masses grows as $\Theta((1-2e)^{-3})$. At $1/2$ the two largest levels differ by $2^{n-3}$.

The proof also gives an exact precision test at fixed mass, the mixed-alphabet dimension bound, reconstruction from partial observations and the lattice count for a projected cube. The formal statements use rational observations and radii. The manuscript gives the exact correspondence in Section 16. The constant 36 in the lower estimate comes from `ScanCubic.cubic_lower` in the proof file. The combined target uses 54.

## Results and locked sources

The archive includes 16 primary Lean 4.36.0 targets across 14 isolated Lake projects and 9,828 lines in their `Proof.lean` files. Each link opens a target folder containing the fixed definitions, target, proof, verification entry points, novelty record and an independent experiment. The last column counts proof lines.

| Module | Paper and result | Lines |
| --- | --- | ---: |
| [OutletList](Formal/projects/OutletList/lean/OutletList/) | 1 · Joint fits and exact thresholds | 1,031 |
| [OutletScan](Formal/projects/OutletScan/lean/OutletScan/) | 2 · Complete decoder | 197 |
| [PoreReleaseFollowup3](Formal/projects/PoreRelease/lean/PoreReleaseFollowup3/) | 2 · Divisor spectrum and ambiguity | 373 |
| [RampFamily](Formal/projects/RampFamily/lean/RampFamily/) | 4 · Compatible slopes | 503 |
| [CriticalScan](Formal/projects/CriticalScan/lean/CriticalScan/) | 6 · The two largest lists | 817 |
| [ScanSaturation](Formal/projects/ScanSaturation/lean/ScanSaturation/) | 7 · Saturation criterion | 635 |
| [WindowRank](Formal/projects/WindowRank/lean/WindowRank/) | 8 · Mixed-alphabet dimension bound | 301 |
| [ScanWindow](Formal/projects/ScanWindow/lean/ScanWindow/) | 9 · Window capacity and precision | 618 |
| [ScanFarey](Formal/projects/ScanFarey/lean/ScanFarey/) | 10 · Bounded denominators | 564 |
| [ScanStair](Formal/projects/ScanStair/lean/ScanStair/) | 10 · Prime-factor construction | 514 |
| [ScanCubic](Formal/projects/ScanCubic/lean/ScanCubic/) | 11 · Strip bound and centered count | 828 |
| [OutletScanFollowup1](Formal/projects/OutletScan/lean/OutletScanFollowup1/) | 12 · One and two erasures | 630 |
| [OutletDesign](Formal/projects/OutletDesign/lean/OutletDesign/) | 13 · Minimax error on a graph | 325 |
| [OutletDesignFollowup1](Formal/projects/OutletDesign/lean/OutletDesignFollowup1/) | 13 · Sampling by largest gap | 244 |
| [ScanEntropy](Formal/projects/ScanEntropy/lean/ScanEntropy/) | 14 · Half-integer radii | 875 |
| [ScanPolytrope](Formal/projects/ScanPolytrope/lean/ScanPolytrope/) | 15 · Projected cubes and sharp order | 1,373 |

`PoreReleaseFollowup3` imports `PoreReleaseFollowup1` and, transitively, `PoreRelease`. Their original proofs and lock files are included as two dependencies. They are not counted among the sixteen results. The class file [publmathdeb.cls](https://publi.math.unideb.hu/publmathdeb.cls) is unmodified. The source marks the A4 review geometry separately from the journal's book layout.

## Reproduction

Use Python 3.13 in a clean environment. Extract or clone to a short writable path. The following checks need no Lean build. Python assertions must be enabled.

```sh
python reproduce.py --integrity-only
python -m pip install -r Formal/requirements.txt
python reproduce.py --python-only
python reproduce.py --paper-only
```

The first command checks file hashes, locked file contents, proof hashes, guards and local copies of dependencies. The next checks use the original module experiments. The last command uses pdfLaTeX from a full TeX Live 2025 installation, makes three passes in a temporary directory and saves `build/Manuscript.pdf`. Add `--strict-pdf` to require a byte match on the same TeX system. Different font and engine releases may produce different bytes.

A full proof replay needs Git, Elan, Lean 4.36.0, Lake and the matching Mathlib dependency tree. With a prepared Lake packages directory, pass its path to `--packages`. For a new installation with network access use `--cache`.

```sh
elan toolchain install leanprover/lean4:v4.36.0
python reproduce.py --lean-only --cache
```

Use `python reproduce.py --packages PATH` to run the proofs, experiments and manuscript build together. For a single target use `python Formal/replay.py --only NAME --packages PATH`. The driver invokes the original guard, checks its axiom report and runs `lake env leanchecker` on each named proof. Some byte-locked Lake files list historical roots. Build the named targets through the driver. Only sources in the dependency closure are supplied. Preserve line endings. Formal replay verifies the stated propositions. The correspondence with the mathematical model remains a question for the reader.

No external data, model access or private credentials are needed. The manuscript describes the use of AI in research and writing.

## License and citation

The [MIT license](LICENSE) applies to the original software. The article, figures and any third-party class, template or dependency retain their own rights. Cite the author, paper title, repository and the exact archived software version used for a computation.
