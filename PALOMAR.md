# Palomar submission record

There are two independent entries. For the unbounded graph and metric TSP reduction, see [parity/README.md](parity/README.md). Set project path to `parity`, comparator path to `parity/comparator.json` and formalization metadata path to `parity/formalization.yaml`. The remainder of this page describes the root polynomial entry.

## What is being submitted

**Uniform decay for parity blocks in TSP inapproximability.** A perfect matching of stubs sees only their bits. Assignments that induce the same bit string therefore survive precisely the same matchings. Taking the most favorable completion of each boundary string leads to two block enumerators. A four-port block can exceed its probabilistic budget near the balanced cut. The pointwise product with a six-port block stays within budget. A comparison of the two polynomials at a common point is essential.

All three statements in [comparator.json](comparator.json) are universal arithmetic theorems. There is no supplied graph, source gap, reduction, oracle, external file or unproved estimate among their inputs. The two natural parameters encode a point of a rational interval. The second must be positive. Every displayed power bound is uniform in the number of repetitions.

| Declaration in TSP.Rates | Meaning |
| --- | --- |
| `uniformDecay` | For the original parity tree and triple star, the cleared square ratio has deficit greater than the squared interval coordinate divided by 32. The theorem includes the resulting estimate on all powers. |
| `mixture` | The product for seven four-port blocks and two six-port blocks is strictly below its comparison polynomial over three transformed intervals, also after any positive power. |
| `weightedMixture` | The corresponding statement holds for 46 and 13 blocks, with two lower intervals and two upper intervals. A two-point arithmetic–geometric mean inequality reduces the large-cut computation to products of degree 100. |

See the [manuscript](paper/metric_tsp_69_68.pdf), especially Sections 14 and 15, and the [margin calculation](paper/quantitative.md). The historic manuscript filename is retained for existing links. The strongest metric ratio discussed in the paper is 8901/8770.

## How to audit the claims

The [challenge](Challenge.lean) imports only Std. It defines coefficient evaluation, block recurrences, the full ordered arm enumeration, Pareto pruning, the interval maps and the three propositions. Only the separate challenge uses statement placeholders. The [solution](Solution.lean) imports the proofs independently. The checker compares their definitions. It never uses the challenge as a proof dependency.

For the mixture, U and V are the theorem arguments. The transformed coordinate is (lU + rV) / (D(U+V)). The endpoint V = 0 is omitted and the right endpoint U = 0 is included. Each omitted positive endpoint is covered by the previous row. For the first row the omitted point is zero. The proof computes the profiles from ordered words and checks the stored tables for equality by kernel reduction. The upper polynomial is an envelope since the largest coefficient can come from a different completion at each index. The role of this construction in the matching argument is explained on pages 17–21.

Lean checks the discrete definitions and inequalities. Interpreting them as a bound on actual random pairings, extending the inequalities to the real variable in the probabilistic proof, realizing the graphs, and proving an NP-hardness reduction require additional reasoning. The paper supplies mathematical arguments for these steps and uses a published bounded-occurrence gap theorem. **No end-to-end complexity or graph-existence claim is submitted.** The conditional transfer interfaces elsewhere in the repository are outside the solution import chain. The [proof guide](PROOFS.md) lists the remaining formalization work.

## Reproduction

Use the commit whose checks you are inspecting and Lean 4.36.0. No Mathlib checkout or binary certificate is required.

```sh
bash scripts/check.sh
lake build
lake env lean Audit.lean
lake build Challenge Solution
lake comparator --config comparator.json
```

The [private CI workflow](.github/workflows/palomar.yml) checks out [PalomarSubmission at its pinned revision](https://github.com/PalomarRegistry/PalomarSubmission/tree/371b10270cd842146ac1d535cfa756092da526ff). It runs the upstream preparation, sandboxed full execution and both report gates on a GitHub-hosted runner. Read-only authentication is limited to fetching this private repository. The two JSON reports are attached to the run. In the upstream preflight contract a ready result has status `pending` with the preparation output `ready=true`. The full gate requires `pass`. Both gates must succeed. These runs are private predictive checks. They do not dispatch to the registry, certify a particular runner capacity or complete editorial review.

## Submission fields

| Field | Value |
| --- | --- |
| Repository | `vltanh/lean4-tsp-inapproximability` |
| Revision | Full 40-character commit of a passing run, obtainable with `git rev-parse HEAD` at that checkout |
| Project directory | Repository root |
| Comparator configuration | `comparator.json` |
| Formalization metadata | `formalization.yaml` |
| License | Apache-2.0 |
| Review | Unchecked by an independent reviewer |

The [submission form](https://submit.palomar-registry.org/) requires a public immutable revision for the standard route. Keep the research private until the responsible maintainer has approved publication, the human credit and licensing. The metadata names The-Anh Vu-Le as proposed author and maintainer. OpenAI Codex (GPT-6) developed the mathematical arguments and generated the Lean, Python and manuscript under user direction. No independent human verification is claimed. Confirm the appropriate responsibility declaration when submitting. For a changed commit, rerun both gates on that revision.
