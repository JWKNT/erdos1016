# From the paper to Lean

[Paper](https://github.com/JWKNT/erdos1016/blob/eb51ca68518d8a0ac7581acfed0b0c9d1eaafc18/paper/erdos1016.pdf) · [Core proof](Core/) · [Supporting mathematics](Supporting/) · [Verification](../../Verify.lean)

Start with [Bounds.lean](Core/Bounds.lean). The theorem `Erdos1016.pancyclic_bounds_strong` combines the upper construction with the lower bound.
The lemma [`Erdos1016.Strong.gap`](Core/Recursion.lean) proves that the two endpoints differ by at most four.

## Core proof

| Paper | Lean source | Main declarations |
|---|---|---|
| §2. Binary shortcuts and prefix chords | [Construction](Core/Construction.lean) | `Direct.upper` |
| §3. Even sets, triangles and squares | [Square](Core/Square.lean) | `square` |
| §4. Greedy unions and exact halving | [Recursion](Core/Recursion.lean) | `grow`, `recursion`, `bounds_of_recursion` |
| §5. Reduction to degree three and the forest estimate | [Forest](Core/Forest.lean) | `marked`, `forest` |
| §§5–6. Short cycles and branching | [Regions](Core/Regions.lean) | `packing`, `long_of_hit`, `branching` |
| §6. Small cuts and boundary vertices | [Interior](Core/Interior.lean) | `balls`, `region`, `interior` |
| §6. Components and nearby cycles | [Links](Core/Links.lean) | `large_component`, `small_close`, `link_count`, `geometry` |
| §6. Upper bound on cycle weight | [Moment](Core/Moment.lean) | `moment` |
| §7. Walk and endpoint counts | [Walks](Core/Walks.lean) | `Walk.walk_count`, `Walk.endpoint_bound` |
| §7. Removing common ends and repetitions | [Pairs](Core/Pairs.lean) | `Walk.strip`, `Walk.tail_sum`, `Walk.pairs`, `supply` |

The construction uses the namespace `Erdos1016.Direct`. The other rows use `Erdos1016.Strong`.

## Supporting mathematics

- [Statement](Supporting/Extremal/Statement.lean) defines pancyclicity and the minimum excess. [MinimumEdgesStatement](Supporting/Extremal/MinimumEdgesStatement.lean) relates this excess to the minimum edge count.
- [Shortcut graphs](Supporting/Extremal/Construction/) supply the paths and chords for the construction. [Witnesses](Supporting/Extremal/Witness/) supply cycles of missing lengths.
- [Cycle spaces](Supporting/CycleSpace/) describe even sets. [Cubic reduction](Supporting/Reduction.lean) transports edge coordinates to a multigraph of degree three.
- [Multigraphs](Supporting/Graph/Multigraph/), [nonbacktracking walks](Supporting/Nonbacktracking/), and [cycle counting](Supporting/Cycles/Counting/) supply the counting lemmas.
- [Moments](Supporting/Probability/Moments/) and [the two-link estimate](Supporting/PolynomialBound/TwoLinkMoment.lean) control the contribution of cycle pairs.

## Details of the formalization

- A fan handles orders three through six. The construction then uses binary shortcuts.
- Lean counts an initial interval ending at $L$. Thus $L+1$ plays the role of the first missing length.
  The greedy sum reserves $2^{\lfloor r/2\rfloor}$ and keeps 16 edges of slack.
- The forest estimate allows up to $2^{\lfloor s/8\rfloor+1}$ marked edges. Its error is the reciprocal of this quantity.
- Matrix entries count walks with specified first and last directed edges.
  Removing one common edge at a time gives a factor of $3/2$ at each end.
  Lean splits the six dyadic blocks at integer midpoints.

## Use the results

```lean
import Erdos1016

#check Erdos1016.pancyclic_bounds_strong
#check Erdos1016.Strong.gap
#check Erdos1016.mainTheorem
#check Erdos1016.mainTheorem_integer_excess
```
