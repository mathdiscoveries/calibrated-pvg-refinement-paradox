# Calibrated verifier refinement paradox and commitment resolution in prover-verifier games (Lean 4)

> Generated and machine-checked by AI systems. No human mathematician has yet refereed the proof.

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of the calibrated verifier refinement paradox, sharp two-action direct-switch constants, multi-action cascade amplification, and commitment resolution in finite prover-verifier games.

Companion write-up and archive: <https://mathdiscoveries.org/results/calibrated-pvg-refinement-paradox>.

## Verification Surface

- `Challenge.lean`: Frozen specification containing all 31 public definitions and 15 compared theorem statements (12 main results + 3 supporting statements).
- `Solution.lean`: Re-exports `CalibratedPvgRefinementParadox` without introducing additional axioms or `sorry`.
- `comparator.json`: Lists all 15 compared theorems (12 main + 3 supporting) under permitted axioms `propext`, `Classical.choice`, and `Quot.sound` (`0 sorry` outside `Challenge.lean`, `0 native_decide`).
- `CalibratedPvgRefinementParadox/Sanity.lean`: Affirmative and negative definition checks across all 31 definitions plus 10 hypothesis-satisfiability witnesses covering all 10 binder-bearing compared theorems.
- `CalibratedPvgRefinementParadox/Verify.lean` and `CalibratedPvgRefinementParadox/axioms.out`: `#print axioms` reports for the 31 explicitly listed declarations (15 compared theorems and 16 supporting lemmas; definitions and `Sanity.lean` checks are not individually queried via `#print axioms`).
- `CalibratedPvgRefinementParadox/receipt.json` and `CalibratedPvgRefinementParadox/fidelity.json`: Kernel verification receipt and automated statement-fidelity assessment (`15 of 15` claims exact, `0` blocking findings).

## Build and Comparator Replay

```sh
lake build CalibratedPvgRefinementParadox Challenge Solution CalibratedPvgRefinementParadox.Sanity
lake env lean CalibratedPvgRefinementParadox/Verify.lean
```

To verify `Challenge.lean` against `Solution.lean` via `comparator.json`, run the Lean `comparator` tool on `comparator.json` after building `Challenge` and `Solution`.

The proof of linear_pvg_stackelberg_eq_best_nash uses finite_minimax_saddle, proved in Commitment.lean.

## Prior Work

Related literature cited in the companion preprint or logged in the literature search:

- C. Anil, G. Zhang, Y. Wu, and R. Grosse, *Learning to give checkable answers with prover-verifier games* (2021), `arXiv:2108.12099`.
- B. Bassan, O. Gossner, M. Scarsini, and S. Zamir, *Positive value of information in games*, Int. J. Game Theory 32 (2003), 17-31, `doi:10.1007/s001820300142`.
- D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of information structures in games*, Theoretical Economics (2016), `doi:10.3982/te1808`.
- N. Bertschinger, D. H. Wolpert, E. Olbrich, and J. Jost, *Value of information in noncooperative games* (2014), `arXiv:1401.0001`.
- D. Blackwell, *Equivalent comparisons of experiments*, Ann. Math. Statist. 24 (1953), 265-272, `doi:10.1214/aoms/1177729032`.
- M. Braverman and S. Garg, *The role of randomness and noise in strategic classification*, FORC (2020), `arXiv:2005.08377`.
- T. Handina and E. Mazumdar, *Understanding model selection for learning in strategic environments*, NeurIPS 37 (2024), `doi:10.52202/079017-2951`.
- M. Hardt, N. Megiddo, C. Papadimitriou, and M. Wootters, *Strategic classification*, ITCS (2016), `arXiv:1506.06980`.
- Y. Kim and J. Lee, *Mitigating legibility tax with decoupled prover-verifier games* (2026), `arXiv:2602.23248`.
- J. H. Kirchner, Y. Chen, H. Edwards, J. Leike, N. McAleese, and Y. Burda, *Prover-verifier games improve legibility of LLM outputs* (2024), `arXiv:2407.13692`.
- Yoon-Jong Lee, *Fault-tolerant scalable oversight: exact minimax thresholds, sycophancy phase transitions, and complexity boundaries in prover-verifier and debate games*, Zenodo (2026), `doi:10.5281/zenodo.25069274`.
- E. Lehrer, D. Rosenberg, and E. Shmaya, *Signaling and mediation in games with common interests*, Games Econ. Behav. 68 (2010), 670-682, `doi:10.1016/j.geb.2009.08.007`.
- J. Perdomo, T. Zrnic, C. Mendler-Dunner, and M. Hardt, *Performative prediction*, ICML (2020), `arXiv:2002.06673`.
- M. D. Reid and R. C. Williamson, *Information, divergence and risk for binary experiments*, J. Mach. Learn. Res. 12 (2011), 731-817, `arXiv:0901.0356`.
- J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Ann. 100 (1928), 295-320, `doi:10.1007/bf01448847`.
- M. Whitmeyer, *In simple communication games, when does ex ante fact-finding benefit the receiver?* (2020), `arXiv:2001.09387`.

Blackwell's theorem is cited as stated in Theorem 1 of J. Rauh, P. K. Banerjee, E. Olbrich, J. Jost, N. Bertschinger, and D. Wolpert, *Coarse-graining and the Blackwell order*, Entropy 19 (2017), no. 10, 527, `arXiv:1701.07602`, `doi:10.3390/e19100527`. The 1953 original was not read.

## Corrections to the Sealed Literature Search Log

The dated literature search log archived with the companion finding (<https://mathdiscoveries.org/results/calibrated-pvg-refinement-paradox>) is preserved unaltered as a sealed record. Two lines in that log overstate results proved elsewhere and are corrected here:

- **Line 3 (opening `Claim`):** States that 0-1 Bayes threshold verification with `|I| = 1` is unconditionally Blackwell-monotone. In fact, for finite alphabets, nonempty finite sets of Helpful and Sneaky laws and prior `α ∈ [0, 1]`, weak monotonicity under deterministic coarsenings `π : Fin m → Fin k` holds for the optimistic verifier-leading Stackelberg commitment value and the best mixed Nash value over unrestricted randomized acceptance rules (Theorem 18, `stackelberg_blackwell_monotone`): neither value is larger in the coarse game than in the fine one. It does not hold for arbitrary Nash equilibrium selection; at prior `1/2`, Theorem 19 (`threshold_arbitrary_nash_nonmonotone`) gives a unique coarse Nash accuracy of `7/10` and a refined threshold Nash equilibrium with accuracy `3/5`.
- **Line 112 (candidate `C15`, Reid & Williamson):** States that "Blackwell refinement is strictly monotone" in the single-agent binary experiment framework. In general, Blackwell refinement is *weakly* monotone rather than strictly monotone: for example, under equal priors with `p = (0.40, 0.35, 0.25)` and `q = (0.15, 0.10, 0.75)`, merging the first two messages changes their posteriors while keeping both above `1/2`, leaving Bayes accuracy unchanged at `3/4`.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` lists shipped files whose bytes differ from those digests: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones. Where there is a folder `paper/`, its own `README.md` names the files there that are copies.
