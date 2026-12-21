# Verification record

Local run on 20 December 2026 with Lean 4.37.0 and Mathlib v4.37.0. The conclusions concern the source files in [SHA256SUMS](SHA256SUMS). Palomar hosted verification and human peer review are separate from these local checks.

The [paper](paper/main.pdf) and [literature record](Literature.md) accompany proof revision [`b066ea4d`](https://github.com/volodimier/triangle-free-sombor-runner-up/tree/b066ea4d0ab4b14fd3a32995aaa9a07372100d59). The paper update leaves the Lean files, verification scripts, dependency pins and Comparator configuration unchanged. We reran `python3 verify.py` on those sources. The build, axiom audit, alignment check, experiments and kernel replay passed. The table below records the original run. A [second environment](#standard-sandbox-review) subsequently passed the standard Comparator checks. Section 10 of the paper maps the seven declarations to the theorem.

## Formal results

| Check | Outcome |
| --- | --- |
| [Build](verification/Build.txt) | Solution built with warnings treated as errors |
| [Axiom audit](Audit.lean) | 191 named results and 78 generated equations and projections checked |
| [Kernel replay](Replay.lean) | 1,064 logical declarations from 63 proof modules accepted |
| [Draft alignment](checks/Alignment.lean) | Direct score definition and all rows of the classification derived in Lean |
| [Comparator](verification/Comparator.json) | All seven target statements matched, axiom checks passed, six kernel checks accepted |
| [Source and metadata checks](verification/Source-check.txt) | 1,681 non-toolchain sources in the specification's import closure matched the pinned Git blobs |

See [Lean.txt](verification/Lean.txt) for the full audit, tests and replay. The local Python executable path has been shortened in this log. The build record combines the initial build of the proof modules with the subsequent build of the final modules and independent specification.

Only the three standard axioms `propext`, `Quot.sound` and `Classical.choice` are permitted. The seven `sorry` placeholders in [Challenge.lean](Challenge.lean) mark the independent questions. [Solution.lean](Solution.lean) imports no part of that file. No solution module uses `sorry`, `admit`, `native_decide` or custom axioms.

The replay starts with an environment containing only external dependencies. It inserts the logical declarations through the Lean kernel again. For five recursive definitions, Lean also produces execution-only helpers with the suffix `_unsafe_rec`. The replay identifies the five helpers by name and checks that their matching logical definitions are present. It omits the helpers from the replay environment, so no proof can rely on them. All logical definitions, including the recursive ones, and all proofs must replay. Other unexpected unsafe or partial declarations cause an error.

## Adversarial checks

- [Integer enumeration](checks/check_runner_up.py) covered 79,797 pairs of graph order and group size through order 400. It generated all 139,719 labelled triangle-free graphs on four to seven vertices, including disconnected graphs. From order eight it used the candidate comparisons and exclusion inequalities. See [counts.log](checks/counts.log).
- [Cutoff search](checks/cutoff_attack.py) tested 14,017 comparisons with integer square root intervals at scale $10^{60}$. It covered all admissible sizes from two through eight for odd orders 5 to 3,999 and five additional odd orders up to $10^{20}+1$. The closest normalized candidate gap in these tests occurred at $(51,7)$. See [cutoff_attack.log](checks/cutoff_attack.log).
- [Interval cross-check](checks/intervals.py) compared all 21,054 score intervals used in the small-order proof with direct sums computed independently at scale $10^{80}$. All direct intervals were contained in the Lean bounds. See [intervals.log](checks/intervals.log).

The Lean proof reduces each of the 7,018 cases below order 120 to inequalities between natural numbers. The [kernel checks](Six/TableCheck.lean) establish those inequalities by reduction in seven blocks. The proof at all larger orders uses analytic inequalities. None of the three Python checks is a premise of any formal result.

## Comparator environment

Two runs with the default inner sandbox encountered host restrictions before any theorem was checked. The first could not create the mount point for [the read-only root directory](verification/Default-filesystem.json). With mount points supplied, the host denied [the loopback network socket](verification/Default-network.json).

The [accepted run](verification/Comparator.json) used a separate workspace with pinned local dependencies and the project built from source. An outer bubblewrap sandbox provided a read-only source tree, writable Lake directory, isolated temporary and home directories and a seccomp filter blocking socket creation. The built-in sandbox was disabled inside that wrapper, so the report records `sandboxed: false`. These conditions differ from a fresh hosted run. The seven targets went through statement comparison and axiom checking, then Lean default, Lean paranoid, lean4lean, NanoDa, con-ron and con-leche. All six accepted.

For reproducible checks on a supported host, use the commands in [README.md](README.md) with the standard sandbox. The local source review used the [Palomar submission tools](https://github.com/PalomarRegistry/PalomarSubmission/tree/376657d4d8127a301358b3f10bbcf535307ef954) for toolchain, import and metadata validation.

## Standard sandbox review

On 21 December 2026 Anthropic’s Claude reviewed revision [`63ca5012`](https://github.com/volodimier/triangle-free-sombor-runner-up/tree/63ca501278817166f57375f992f5c87b4a55f0ea). The reviewer ran `lake comparator --config comparator.json --paranoid` as an unprivileged user in a fresh clone. Comparator built the pinned dependencies inside its standard sandbox. The reviewer then removed the project build output and repeated the command with `--json`.

The second run recorded `sandboxed: true` and `accepted`. We checked the JSON against [comparator.json](comparator.json). All seven statement comparisons, the axiom checks and all six kernel checks passed. The review archive retains the raw JSON with SHA-256 `5b52a8552207dc8bd7cd6750a12595fd9ef850ab6b0bce83e1f2109da797d237`. The [original outer-sandbox report](verification/Comparator.json) remains unchanged.

After review we added source credits and the fixed-size limit in Section 8. The limit explains the cutoff and falls outside the seven formal statements. We reran `python3 verify.py` and the source checks on the unchanged proof inputs. The build, axiom audit, alignment checks, numerical tests, kernel replay and dependency checks passed. Both Comparator runs described in the review were local to the reviewer’s machine. Palomar handles hosted verification separately.
