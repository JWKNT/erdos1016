# Proof map

## Four-edge bounds

[Theorem 1](../paper/elementary/simplified/stronger/pancyclic.pdf) is `Erdos1016.pancyclic_bounds_strong` in [Bounds.lean](../Erdos1016/Pancyclic/Core/Bounds.lean). Both endpoints hold for every integer $n\ge3$. The lemma `Erdos1016.Strong.gap` bounds their difference by four. The [standalone audit](../audits/Pancyclic.lean) checks them with excess defined as the minimum number of edges minus the number of vertices.

| Paper | Lean source | Main declarations |
|---|---|---|
| §2. Binary shortcuts and prefix chords | [Construction](../Erdos1016/Pancyclic/Core/Construction.lean) | `Direct.upper` |
| §3. Even sets, triangles and squares | [Square](../Erdos1016/Pancyclic/Core/Square.lean) | `square` |
| §4. Greedy unions and exact halving | [Recursion](../Erdos1016/Pancyclic/Core/Recursion.lean) | `grow`, `recursion`, `bounds_of_recursion` |
| §5. Reduction to degree three and the forest estimate | [Forest](../Erdos1016/Pancyclic/Core/Forest.lean) | `marked`, `forest` |
| §§5–6. Short cycles and branching | [Regions](../Erdos1016/Pancyclic/Core/Regions.lean) | `packing`, `long_of_hit`, `branching` |
| §6. Small cuts and boundary vertices | [Interior](../Erdos1016/Pancyclic/Core/Interior.lean) | `balls`, `region`, `interior` |
| §6. Components and nearby cycles | [Links](../Erdos1016/Pancyclic/Core/Links.lean) | `large_component`, `small_close`, `link_count`, `geometry` |
| §6. Upper bound on cycle weight | [Moment](../Erdos1016/Pancyclic/Core/Moment.lean) | `moment` |
| §7. Walk and endpoint counts | [Walks](../Erdos1016/Pancyclic/Core/Walks.lean) | `Walk.walk_count`, `Walk.endpoint_bound` |
| §7. Removing common ends and repetitions | [Pairs](../Erdos1016/Pancyclic/Core/Pairs.lean) | `Walk.strip`, `Walk.tail_sum`, `Walk.pairs`, `supply` |

The declarations in the last nine rows belong to `Erdos1016.Strong`.
The [supporting mathematics](../Erdos1016/Pancyclic/Supporting/) includes the shared reductions, circuits and walk counts.

Several details differ in the formal proof.

- A fan handles orders three through six. The construction then uses binary shortcuts.
- Lean counts an initial interval ending at $L$. Thus $L+1$ plays the role of the first missing length. It reserves $2^{\lfloor r/2\rfloor}$ and keeps 16 edges of slack in the greedy sum.
- The forest estimate allows up to $2^{\lfloor s/8\rfloor+1}$ marked edges. The error is the reciprocal of this quantity. An integer bound on powers of two gives the branching estimate.
- Matrix entries count walks with specified first and last directed edges. Removing one common edge at a time gives a factor of $3/2$ at each end. Lean splits the same six dyadic blocks at integer midpoints. It allows one percent loss in each count.

## Direct recursion

The [direct proof](../paper/elementary/simplified/direct/revised/pancyclic.pdf) gives a five-edge interval. Its lower bound is `Erdos1016.Direct.lower`. The same interval follows from Theorem 1 as `Erdos1016.pancyclic_bounds`.

| Paper | Lean source | Main declarations |
|---|---|---|
| Construction | [`Construction`](../Erdos1016/Pancyclic/Core/Construction.lean) | `upper` |
| Greedy unions and tower scales | [`Recurrence`](../Erdos1016/Pancyclic/Supporting/Recurrence.lean) | `greedy`, `findWindow`, `lower_of_loss` |
| Large equal blocks and reserved digits | [`Encoding`](../Erdos1016/Pancyclic/Supporting/Encoding.lean), [`Intervals`](../Erdos1016/Pancyclic/Supporting/Intervals.lean) | `Window.blocks`, `Window.prescribe`, `Window.local_majority`, `Window.global_majority` |
| Selection and translation | [`Circuits`](../Erdos1016/Pancyclic/Supporting/Circuits.lean), [`SelectionRule`](../Erdos1016/Pancyclic/Supporting/SelectionRule.lean), [`Translate`](../Erdos1016/Pancyclic/Supporting/Translate.lean) | `select_cycles`, `half_extend`, `translate` |
| Reduction and realization | [`Reduction`](../Erdos1016/Pancyclic/Supporting/Reduction.lean), [`Centers`](../Erdos1016/Pancyclic/Supporting/Centers.lean) | `reduce`, `sparse` |
| Cycles with few old bits | [`Walks`](../Erdos1016/Pancyclic/Supporting/Walks.lean), [`LowRuns`](../Erdos1016/Pancyclic/Supporting/LowRuns.lean) | `Trials.collide`, `low_cycle` |
| Contradiction | [`Contradiction`](../Erdos1016/Pancyclic/Supporting/Contradiction.lean) | `Model.defeat`, `loss` |

The formal proof makes a few choices to simplify the arithmetic and reuse existing lemmas.

- A fan handles orders three through six. The binary construction then counts the full pieces before the last piece.
- At threshold $t$, `Trace.H` takes the first union of rank at least $t$. Repeating the same union at a skipped rank halves $q$. Thus rank and threshold agree throughout the critical interval. Telescoping differences of densities locate the interval, and induction gives $Q_j\le 32/(2^j+1)$.
- The selection bound rounds $N/(16L)$ down. A basis of short routes between centers realizes the fixed bits.
- The walk count retains degree-two vertices. With $m=\lfloor(\log_2 k)/100\rfloor$, each walk has $116m$ turns. A change costs 15 and a forced turn costs 97. A total cost at most $1455m$ allows at most $97m$ changes and $15m$ forced turns. The resulting packing has $2^{99m}$ cycles of length at most $240m$, with at most $2^{98m}$ restrictions each.

## Earlier proof via the forest estimate

The following sections describe the earlier argument. The cycle-counting theorems still use its forest estimate.

### Witness extraction and recurrence

- `Extremal/Witness/LeastMissing` constructs least-missing-length cycles and stops at the first rank crossing. If the rank jumps, skipped ranks receive no charge. The jump creates no extra selected cycles.
- `Graph/ConnectedCover` counts components on the witness's support vertices. It excludes isolated host vertices.
- `Extremal/Witness/WeightedExtraction` and `CapacityBudget` prove simultaneous edge, rank, component, and tail-weighted budgets for the same extracted union.
- `Extremal/Capacity/ActualRankTail` defines the tail supremum using each graph's actual cycle rank. `Graph/ConnectedCoverage` connects components by bridges. This preserves rank and covered lengths.
- `Graph/CycleRestrictionForest` and `Extremal/Capacity/WitnessOutsideBound` prove the outside forest requirement, uniform projection fibers, and resulting length-count inequality.
- `Extremal/Recurrence/WitnessReduction` checks the forest hypotheses at rank at least `2^(256R)` and derives the recurrence with its explicit error term.
- `LinearExponentialDecay` proves the recurrence's log-star decay. `ShortProofConclusion` transfers this result to the pancyclic lower bound. It combines this bound with the independently reused upper construction.

### Graph and probability reductions

- `Graph/TerminalForest` and `CycleSpace/Graphical/ExceptionalPartners` construct the terminal forest and actual link-to-branch map, including labelled parallel edges.
- `Graph/Multigraph/ConnectedContraction`, `CycleSpace/Graphical/RegionCutLaw`, and `DisjointRegionCuts` prove the exact cut laws for actual connected regions. `Probability/Cylinders/RegionCycleEvents` supplies the internal factors. `Probability/Moments/SmallCutRegionBound` proves the small-cut corollary.
- `Graph/Cubicization/MarkedReduction` constructs the incidence expansion, full two-core, and unmarked degree-two suppression. It preserves cycle rank. It bounds the marked size and component count. It transfers the forest probability in the required direction.
- `Cycles/Selection/ShortRegionPacking` constructs a maximal packing. `ShortRegionObstructions` and `RetainedHighGirth` remove loops, parallel labels, and all short cycles from the actual retained graph.
- `Graph/Multigraph/InducedDeletionBounds` and `Cycles/Selection/RetainedSizeBounds` prove the retained graph's order and full degree deficit. They do not require positive minimum degree.

### Cycle supply and correlations

- `Nonbacktracking/Spectrum/DeficitContinuity`, `DeficitSpectralBound`, and `DeficitTrace` prove the quadratic-pencil and even-trace estimates for graphs with degrees from zero to three.
- `Cycles/Counting/LowDegreeTraceCycles`, `LowDegreeVertexMass`, and `DeficitCutoffParameters` convert these traces to actual cycle weight and vertex loads. `Cycles/Selection/RetainedCycleSupply` assembles the packing, actual retained graph, girth, and mass bound `z/64` in a single construction.
- `Cycles/Geometry/RetainedExteriorLinks` classifies the original exterior components into marked, large-cut, small cyclic, and forest classes. The retained graph contains these actual forest components. Its girth bounds the number of short joining paths.
- `Probability/Avoidance/ExteriorCyclicCount` bounds the small cyclic class. `Probability/Moments/PairQuotientGeometry` and `PairLinkCount` connect the original labelled graph to the quotient links used by the correlation formula.
- `Cycles/Geometry/ActualCycleLinkBound` supplies the full link bound, including the explicit `578(L/D)^2` geometric error. `ForestCutoffParameters` and `ExceptionalLoadCutoffs` prove its uniform numerical estimates.
- `Graph/Multigraph/InducedCycleSeeds` lifts physical cycles of the retained graph into the ambient cycle space. `LengthIndexedFamily` proves exact weight and vertex-load identities. These identities count each physical cycle once, regardless of its root or orientation.
- `Probability/Moments/SeedPairCorrelation`, `SeedFamilyAvoidance`, and `InducedCycleAvoidance` prove the exact normalized pair law and exceptional packing bound. They then prove the actual forest bound `1/2 + 20/z`. Every probability uses the ambient multigraph cycle space.

## Cycle-count theorems

The public endpoints are `Erdos1016.cycleCountTheorem` and `Erdos1016.cycleCountAsymptotic`. The forest estimate is their only deep input.

- `CycleCount/ChordExtension` adds distinct non-edges to a physical graph. The vertex set does not change. Words, cycle words, and connectivity lift. The cycle rank increases by at most the number of chords.
- `CycleCount/IndependentEdges` selects `t` edges by a direct count. Exactly `2^(r-t)` even subgraphs avoid all selected edges. Each selected edge has a third vertex adjacent to its head.
- `CycleCount/TriangleFamily` adds the missing third sides as chords. Each selected edge then lies on a triangle. Each new chord lies on a triangle whose other two sides are old edges.
- `CycleCount/ConnectedBound` counts the cycles of a connected graph. A cycle through a selected edge meets the triangle family. Its lift, and each translate by new triangles, has a forest outside the family. Thus at most `p * 2^r` cycles pass through a selected edge, where `p` is the outside-forest probability of the extension.
- `CycleCount/Bound` applies `ShortProof.FewComponentForestEstimate` to an extension with about `log₂ log₂ r` triangles. `connectByHub` removes the connectivity assumption.
- `CycleCount/Statement` states the bound for Mathlib simple graphs on `Fin n`. It counts cycles by the edge sets of cycle walks. It transfers the bound through `physicalOfSimpleGraph` and Euler's formula.
- `CycleCount/LowerBound` proves that the closed shortcut chain with `j` shortcuts has cyclomatic number `j + 1` and at least `2^j` cycles.
- `CycleCount/Asymptotic` defines the maximum number of cycles at each cyclomatic number. It proves that this maximum, divided by `2^r`, tends to `1/2`.
- `CycleCount/FiniteTypes` transfers the bound through a graph isomorphism to every finite vertex type.

The proof does not suppress vertices and does not search for short cycles. The added chords supply the triangles. Each chord doubles the forest-bearing words, so the count loses nothing.

## Exact-counting theorems

The public endpoints are `Erdos1016.twoTerminalTheorem` and `Erdos1016.noWasteTheorem`. Their proofs do not use the forest estimate.

- `ExactCounting/EdgeParity` defines the parity of an edge set at a vertex. The edge set of a trail has odd parity exactly at its two ends. A path contains no nonempty even set. A nonempty even subset of a cycle is the whole cycle.
- `ExactCounting/EvenSets` proves that an acyclic graph has no nonempty even edge set. A connected graph with cyclomatic number `r` has at most `2^r` even edge sets.
- `ExactCounting/TwoTerminals` proves the two-terminal theorem. The edge sets of the paths between two vertices lie in one coset of the even sets.
- `ExactCounting/Multigraph` treats edge sets of a multigraph with loops and parallel edges. An edge set with at least as many edges as vertices contains a nonempty even set.
- `ExactCounting/Suppression` defines intersecting edge sets: any two nonempty even subsets share an edge. The property survives the suppression of a vertex of degree two.
- `ExactCounting/ShortCycle` assumes that all degrees are at least three and that there are at most nine vertices. It finds at most four edges on at most as many vertices.
- `ExactCounting/DisjointCycles` proves the lemma of Erdős and Pósa by induction. An intersecting edge set on `n` vertices has at most `n + 3` edges.
- `ExactCounting/NoWaste` states and proves the no-waste theorem for Mathlib simple graphs.

## Steps towards the sharp cycle bound

The modules in `PolynomialBound/` contain no endpoint theorem. They prove steps of two results that are not formalized as a whole. The first result is the bound `2^(r-1) + K r 2^(r/2)` for the number of cycles of a graph with cyclomatic number `r`. The second result is the forest estimate with a polynomial error. The manuscript `paper/cycle-count/sharp-cycle-paper.tex` gives the written proofs and states which steps are formalized.

- `PolynomialBound/Separation` treats sets that separate two vertices of a simple graph. Two disjoint connected separators are nested. The resulting order is total, asymmetric, and transitive. Every edge that leaves the block between two separators ends in one of them.
- `PolynomialBound/Chain` enumerates a finite family of pairwise disjoint connected separators in that order. It cuts the chain into pairwise disjoint blocks. Each block contains a prescribed number of separators.
- `PolynomialBound/ParallelLinks` proves the parallel-link lemma. Let two connected sets be joined by a component of the rest. Then any two other components have at most one link, so their region cycle events are not positively correlated. If the forest probability exceeds one half, at most `2^(t+1)` components that join the two sets are cyclic, avoid the marked set, and have at most `t` cut edges.
- `PolynomialBound/LinkBound` uses this count in the link bound of two retained cycles. The bound needs only a forest probability above one half.
- `PolynomialBound/Averaging` proves the second-moment inequality with a pair kernel. It proves that an antisymmetric kernel has at most half of the pair weight, and that a heavy kernel has a heavy row.
- `PolynomialBound/TwoLinkMoment` sorts the pairs of cycles by their exact link number. If the forest probability is at least one half, the pairs with exactly two links have weight at least `μ² - (1 + η) μ`.
- `PolynomialBound/Product` proves the product lemma. Two disjoint regions are independent after conditioning on all other edges. If each parity class of each region has forest proportion at most `a_i`, the forest probability is at most `a₁ a₂`.
- `PolynomialBound/ForestStatement`, `CycleBound`, and `Statement` prove a conditional statement. If the marked forest bound holds with a polynomial error (`PolynomialMarkedBound`), then the number of cycles is at most `(1/2 + r^(-κ)) 2^r`. The hypothesis is not formalized.

## Final assembly

`Probability/Avoidance/FewComponentForest` selects uniform thresholds. It uses the same retained graph for mass and correlations. It proves the marked multigraph forest bound. `MarkedForestReduction` transfers this bound to the original simple graph and witness union. The result is the unconditional `ShortProof.fewComponentForestEstimate`.

The cycle-count proof uses this estimate.
The [pancyclic entry module](../Erdos1016/Pancyclic.lean) derives `mainTheorem` from the four-edge bounds in [Core](../Erdos1016/Pancyclic/Core/).
[Main.lean](../Erdos1016/Main.lean) exposes both sets of results.
