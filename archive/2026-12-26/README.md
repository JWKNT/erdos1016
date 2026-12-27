# Erdős problem 1016 — Lean verification

[![Verify Lean theorem](https://github.com/JWKNT/erdos1016/actions/workflows/verify.yml/badge.svg)](https://github.com/JWKNT/erdos1016/actions/workflows/verify.yml)

The [standalone paper](paper/elementary/simplified/stronger/pancyclic.pdf) bounds the minimum number of edges in a pancyclic graph to within four edges. Lean proves the following theorem unconditionally.

```lean
Erdos1016.mainTheorem : Erdos1016.Problem1016.MainTheorem
```

For each integer $n\ge 3$, `Erdos1016.pancyclic_bounds_strong` gives the bounds in Theorem 1.

$$\left\lceil\log_2\frac{n}{96}\right\rceil+\log_* n\le h(n)\le \left\lceil\log_2\frac{n}{8}\right\rceil+\log_* n.$$

Here `h(n)` is the minimum excess of edges over vertices in a simple graph on `n` vertices containing every cycle length from 3 through `n`. The function `log* n` is the least `k` with `n ≤ T(k)`, where `T(0) = 1` and `T(k + 1) = 2 ^ T(k)`.

The lemma `Erdos1016.Strong.gap` proves that the bounds differ by at most four edges.

| Lean sources | Where to start |
|---|---|
| [Core proof](Erdos1016/Pancyclic/Core/) | [Bounds.lean](Erdos1016/Pancyclic/Core/Bounds.lean) combines the construction and the lower bound. |
| [Supporting mathematics](Erdos1016/Pancyclic/Supporting/) | The [guide](Erdos1016/Pancyclic/Supporting/README.md) identifies the lemmas the proof uses and links to the shared library. |

[Import `Erdos1016.Pancyclic`](Erdos1016/Pancyclic.lean) for the bounds and their asymptotic consequences.
`Erdos1016.mainTheorem_integer_excess` uses integer subtraction for the excess.
The [proof map](docs/proof-map.md#four-edge-bounds) matches each section of the paper to Lean.

The [LaTeX source](paper/elementary/simplified/stronger/pancyclic.tex) includes both figures. The [five-page proof](paper/elementary/simplified/simplified.pdf) gives the same bounds in compact form. The [direct proof](paper/elementary/simplified/direct/revised/pancyclic.pdf) and its [three-page version](paper/elementary/simplified/direct/final/pancyclic.pdf) give the five-edge interval `Erdos1016.pancyclic_bounds`.

The [earlier paper](paper/erdos1016.pdf) and its [source](paper/erdos1016.tex) give the proof via the forest estimate. The [`old/`](old/ARCHIVE.md) directory preserves the previous formalization, published paper, and earlier working draft. The active Lean build and current CI certificate exclude this archived material. The website has a separate archive.

## Cycle-count theorems

The cycle-count proofs use the forest estimate. Two further endpoints are unconditional:

```lean
Erdos1016.cycleCountTheorem : Erdos1016.CycleCount.CycleCountStatement
Erdos1016.cycleCountAsymptotic : Erdos1016.CycleCount.AsymptoticCycleCount
```

The first endpoint proves that a simple graph with large cyclomatic number `r` has at most

$$\Bigl(\tfrac12+\frac{21}{\log_2\log_2\log_2 r}\Bigr)2^{r}$$

cycles. The second endpoint proves that the largest number of cycles at cyclomatic number `r`, divided by `2^r`, tends to `1/2`. This is the asymptotic form of a question of Entringer and Slater.

Cycles are Mathlib `SimpleGraph.Walk.IsCycle` objects. The count uses their edge sets, so each cycle is counted once. The cyclomatic number is `edges - vertices + components`. The statements use graphs on `Fin n`. `Erdos1016.cycleCountTheorem_general` gives the same bound on every finite vertex type.

The bound is asymptotic and its threshold is not explicit. The bound is below the elementary bound `2^r` only if `log₂ log₂ log₂ r > 42`. See the [proof map](docs/proof-map.md#cycle-count-theorems) for the modules.

A draft manuscript gives the proof: [PDF](paper/cycle-count/sharp-cycle-paper.pdf) and [LaTeX source](paper/cycle-count/sharp-cycle-paper.tex). The folder [`paper/cycle-count`](paper/cycle-count/README.md) also contains tests on small graphs, earlier drafts, and research notes.

## The exact maximum for large cyclomatic number

```lean
theorem Erdos1016.ExactMaximum.exactMaximum :
    ∃ R : ℕ, ∀ r, R ≤ r → CycleCount.maxCycles r = horakKim r
```

For every sufficiently large cyclomatic number `r`, the largest number of cycles of a simple graph is the number `H(r)` of Horak and Kim:

$$H(2q+1)=2^{2q}+\bigl(2q+\tfrac12\bigr)2^{q}-3q,\qquad H(2q+2)=2^{2q+1}+\bigl(2q+\tfrac92\bigr)2^{q}-3q-4.$$

The theorem is unconditional. It is in [Main.lean](Erdos1016/ExactMaximum/Main.lean), with the upper bound for every simple graph (`upperBoundStatement`), the two parities (`maxCycles_parity`, `maxCycles_formula`), and the second term `ψ(r) - 2^(r-1) = Θ(r 2^(r/2))` (`maxCycles_secondOrder`, `maxCycles_secondOrder_explicit`). The threshold on `r` is not explicit. `CycleCount.maxCycles r` is the largest number of cycles of a simple graph on `Fin n` with cyclomatic number `r`, and `horakKim` is defined in [HorakKim.lean](Erdos1016/ExactMaximum/HorakKim.lean).

The manuscript is [`paper/minimal/exact-maximum`](paper/minimal/exact-maximum/exact-maximum.pdf). The file [`Erdos1016/ExactMaximum/README.md`](Erdos1016/ExactMaximum/README.md) lists the declarations and says who proved which part: Fable 5.2 wrote `Erdos1016/ExactMaximum/`, and Astra wrote `Erdos1016/ExactMaximumSupport/`. The Lean kernel checks the formal statement. It does not check the text of the manuscript, and no referee has read the text. The verification script of this repository does not audit this theorem yet; check it with `lake build` and `#print axioms Erdos1016.ExactMaximum.exactMaximum`, or with the files `audits/ExactMaximumEndpoints.lean` and `audits/ExactMaximumPublicAudit.lean`.

## The sharp cycle bound: a written proof with formalized steps

The same manuscript states a stronger result. A graph with cyclomatic number `r` has at most

$$2^{r-1}+K\,r\,2^{r/2}$$

cycles, for an absolute constant `K`. Examples of Horak and Kim show that the order of the second term is correct. The written proof in that manuscript is **not formalized**; two language models checked it, and no referee has read it. For all sufficiently large `r`, the bound follows from the formalized exact maximum above (`Erdos1016.ExactMaximum.maxCycles_secondOrder_explicit`, with the constant 2). A part of the proof is in research reports in [`paper/cycle-count/research/2026-11-10`](paper/cycle-count/research/2026-11-10).

The modules in `Erdos1016/PolynomialBound/` formalize some steps of the proof: the parallel-link lemma, the link bound without a forest excess, the two-link moment inequality, the order of nested separators with its blocks, and the product lemma for two regions. They contain no endpoint theorem. See the [proof map](docs/proof-map.md#steps-towards-the-sharp-cycle-bound) for the modules, and the manuscript for the list of the steps that are not formalized.

## Exact-counting theorems

Two elementary theorems on paths and cycles are also unconditional. Their proofs do not use the forest estimate.

```lean
Erdos1016.twoTerminalTheorem : Erdos1016.ExactCounting.TwoTerminalStatement
Erdos1016.noWasteTheorem : Erdos1016.ExactCounting.NoWasteStatement
```

The first endpoint concerns a connected simple graph with cyclomatic number `r` and two of its vertices. The graph has at most `2^r` paths between them. If it has exactly `2^r`, then each of these paths has at least `r` edges. The graph without the edges of such a path is acyclic.

The second endpoint concerns a subgraph `W` of a connected simple graph `G`. Suppose that every even edge set of `G` agrees outside `W` with some cycle of `G`. Then the graph without the edges of `W` has no two edge-disjoint cycles. The cyclomatic numbers satisfy `β(G) ≤ β(W) + |V(W)| + 3`.

The second proof contains the lemma of Erdős and Pósa in the language of even edge sets. If any two nonempty even edge sets of a multigraph share an edge, then the multigraph has at most `n + 3` edges on `n` vertices. See the [proof map](docs/proof-map.md#exact-counting-theorems) for the modules.

## Proof structure

1. Build the upper bound from binary shortcuts and a closing edge at each tower prefix.
2. For the lower bound, repeatedly add a cycle of the first missing length. Track the size of the union relative to the size of its cycle space.
3. Group cycles by their edges outside the union. Only a forest outside the union can allow several cycle lengths.
4. Bound the fraction of forests using short cycles and pairs of walks with the same endpoints. The resulting estimate halves the coefficient at each tower level.

After installing the dependencies, check the pancyclic theorem separately.

```sh
lake build Erdos1016.Pancyclic
lake env lean audits/Pancyclic.lean
```

## Verification

The project is pinned to Lean 4.19.0 and the Mathlib revision in `lake-manifest.json`. Mathlib is the only direct package dependency. The other locked packages are its transitive dependencies. Keep the committed lockfile unchanged.

Install [elan](https://github.com/leanprover/elan), Git, and Python 3. Then run:

```sh
git clone https://github.com/JWKNT/erdos1016.git
cd erdos1016
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
python3 -m unittest discover -s scripts -p 'test_*.py'
python3 scripts/verify.py --fresh --jobs 2
```

The verifier rebuilds every active module with bounded parallelism. It checks the unconditional endpoint and expanded mathematical statements. It audits theorem axioms and records source hashes with the evidence. A successful run permits only `propext`, `Classical.choice`, and `Quot.sound`. The verifier rejects admissions and extra axioms. See [verification.md](docs/verification.md) for details.

The active library contains only the import closure of `Erdos1016.lean`. The verifier writes local records under `.verification/`. [GitHub Actions](https://github.com/JWKNT/erdos1016/actions/workflows/verify.yml) repeats fresh verification for each pushed revision. It uploads the report and logs. A passing run certifies its recorded commit. Before you share a verification link, inspect that commit.

No new license is granted for the project sources. Dependencies retain their upstream licenses; see [NOTICE.md](NOTICE.md).
