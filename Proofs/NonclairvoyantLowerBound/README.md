# The `k+1` lower bound for nonclairvoyant deadline algorithms

Formalizes part (b) of the theorem in the write-up `early-expiry-lower-bound.tex`. Every deterministic algorithm that does not know deadlines in advance has competitive ratio at least `k+1`, on `k+4` pages (`h = 4`, `m = 3`). The model of `Model.lean` is used unchanged. Nonclairvoyance is `DeadlineAlgorithm.Nonclairvoyant`, and deadlines are those of `Request.deadline`.

## Translating the write-up to the continuous model

- **Time.** Every unforced request has deadline `1`, and the clock stays below `1`. A round happens at an instant `t` strictly after the clock and before the algorithm's next event on the current input (`exists_gap`). At `t`:
  - requests arrive at the pages that became holes in the last round;
  - at most one pending request has its deadline moved to `t`;
  - the algorithm reacts.

  The algorithm acts identically before `t` on the old and the new input (`events_lt_eq`), because the two inputs agree there (`deadlineAgreeUpTo_of_specs`).
- **Virtual cache.** The write-up assumes a lazy algorithm with a full cache. `Virtual.lean` reads any algorithm through a full cache `W ⊆ V` that contains every page of `V` the algorithm holds. The pages `F` fetched into `W` in a round are at most the algorithm's events in that round.
- **Offline schedules.** `WitN X T c` is a move list from the initial cache that ends with holes `X` and costs at most `c`. It serves every forced request, every request at a page it holds, and every request at a page of `T` (served in advance). Moves at one instant may pass through several pages (`chain`). `Step.transport` carries a schedule through a round.

## Files

| File            | Content                                                                                                                                            |
| --------------- | -------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Specs.lean`    | Requests with a given deadline; the instance of a list of them; agreement before a change                                                          |
| `Offline.lean`  | Offline move lists, passing through pages, and turning a move list into a feasible schedule meeting every deadline                                 |
| `Virtual.lean`  | The virtual full cache                                                                                                                             |
| `Shapes.lean`   | The collections `D_z`, either all nonempty subsets of `L` or all subsets of `L` containing `a`; `γ` (`Gamma`)                                     |
| `Run.lean`      | The state (`Run`), the invariants of normal operation and of Step C, the potential, and one round (`round_core`)                                  |
| `Steps.lean`    | Common facts; assembling the next state from the amortized inequality                                                                             |
| `StepA.lean`, `StepB.lean` | Steps A and B                                                                                                                           |
| `StepC0.lean`   | Step C, (C1): force `a ∈ H` early, set up upper and lower schedules (Table 1)                                                                      |
| `StepC.lean`    | Step C, (C2) while `s` is cached, and (C3)/(C4) when the request at `s` arrives                                                                    |
| `Advance.lean`  | The adversary's choice of step; the construction runs forever                                                                                      |
| `Init.lean`     | The initial state                                                                                                                                  |
| `Final.lean`    | `OPT ≤ B + 4`, `(k+1)·B ≤ ALG + (k+1)² + 5`, and the theorem                                                                                       |

## Accounting

In normal operation the potential is `Φ = (k+1-|𝒞|) + γ`. Inside Step C it is `(k+1-|𝒞|) + [dirty] - [debt]`:
- `dirty` records that a promise was deleted;
- `debt` records that the old request at `q` is still outstanding.

With this potential, each round of Step C satisfies `(k+1)·ΔB + ΔΦ ≤ |F|` on its own. The write-up states the inequality only for Step C as a whole. A round in which no deadline is forced (the end of Step C when `q` was already fetched) is paid in advance by `bonus`. As a result, the number of rounds is at most twice the algorithm's number of fetches.
