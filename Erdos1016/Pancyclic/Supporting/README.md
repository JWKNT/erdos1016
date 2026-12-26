# Supporting mathematics

The [core proof](../Core/Bounds.lean) uses seven files here.

| Supporting files | Use in the core proof |
|---|---|
| [Recurrence](Recurrence.lean), [Encoding](Encoding.lean), [Reduction](Reduction.lean) | Restrict the cycle space to a union of edges. Transport the marked coordinates to a cubic multigraph in [Forest](../Core/Forest.lean). |
| [Circuits](Circuits.lean), [Centers](Centers.lean) | Identify circuits and control neighborhoods of vertices in [Regions](../Core/Regions.lean) and [Interior](../Core/Interior.lean). |
| [Walks](Walks.lean), [LowRuns](LowRuns.lean) | Count nonbacktracking walks and extract circuits for the branching bound in [Regions](../Core/Regions.lean). |

The [direct proof](../../../docs/proof-map.md#direct-recursion) also uses [Intervals](Intervals.lean), [SelectionRule](SelectionRule.lean), [Translate](Translate.lean) and [Contradiction](Contradiction.lean).
The four-edge proof imports none of these four files.

## Shared library

Other theorems use many of the same definitions and lemmas. They keep their original import paths.

| Topic | Sources |
|---|---|
| Pancyclic graphs and iterated logarithms | [Definitions](../../Extremal/Statement.lean), [towers](../../Extremal/Recurrence/LogStarTowers.lean), [shortcut graphs](../../Extremal/Construction/), [greedy unions](../../Extremal/Witness/) |
| Graphs and even edge sets | [Multigraphs](../../Graph/Multigraph/), [cycle spaces](../../CycleSpace/), [linear maps](../../Linear/), [cycles](../../ExactMaximum/Cycles.lean) |
| Cubic reduction and short cycles | [Cubic graphs](../../ExactMaximumSupport/CubicReduction/), [short regions](../../Cycles/Selection/), [cycle lengths](../../Extremal/Capacity/) |
| Walks and cycle counts | [Nonbacktracking walks](../../Nonbacktracking/), [cycle counting](../../Cycles/Counting/), [corridors](../../Cleanup/Corridors/) |
| Cuts and probability | [Boundaries](../../Boundary/), [decompositions](../../Decomposition/), [moments](../../Probability/Moments/), [two-link estimate](../../PolynomialBound/TwoLinkMoment.lean) |

The [library table](../../README.md#which-folder-is-used-by-which-theorem) gives the number of modules used in each folder.
