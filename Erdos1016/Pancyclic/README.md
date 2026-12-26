# The minimum number of edges in a pancyclic graph

[Paper](../../paper/elementary/simplified/stronger/pancyclic.pdf) · [LaTeX](../../paper/elementary/simplified/stronger/pancyclic.tex) · [Proof map](../../docs/proof-map.md#four-edge-bounds)

Start with [Core/Bounds.lean](Core/Bounds.lean). Theorem 1 bounds the minimum excess $h(n)$ for every integer $n \ge 3$.

$$\left\lceil\log_2\frac{n}{96}\right\rceil+\log_* n\le h(n)\le \left\lceil\log_2\frac{n}{8}\right\rceil+\log_* n.$$

- [Core](Core/) contains the proof in the paper. [Construction](Core/Construction.lean) proves the upper bound. [Recursion](Core/Recursion.lean) combines the lower-bound estimates and proves the four-edge gap.
- [Supporting](Supporting/) contains reusable lemmas and the alternative direct argument. Its guide links to the shared mathematics used by other proofs in this repository.

To use only Theorem 1 and its dependencies, import the core module.

```lean
import Erdos1016.Pancyclic.Core.Bounds

#check Erdos1016.pancyclic_bounds_strong
#check Erdos1016.Strong.gap
```

The [public entry module](../Pancyclic.lean) also supplies the asymptotic theorem and the direct argument.
After installing the pinned dependencies, run the [audit](../../audits/Pancyclic.lean) from the repository root.

```sh
lake build Erdos1016.Pancyclic
lake env lean audits/Pancyclic.lean
```
