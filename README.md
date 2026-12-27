# Erdős problem 1016 in Lean

This branch formalizes [Theorem 1 of KNT and Astra 6.3](https://github.com/JWKNT/erdos1016/blob/eb51ca68518d8a0ac7581acfed0b0c9d1eaafc18/paper/erdos1016.pdf) and its asymptotic consequence. A pancyclic graph on $n$ vertices has cycles of every length from $3$ to $n$. Write $n+h(n)$ for the minimum number of edges of such a graph. For every integer $n\ge 3$,

$$
\left\lceil\log_2\frac{n}{96}\right\rceil+\log_{\ast} n
\le h(n)\le
\left\lceil\log_2\frac{n}{8}\right\rceil+\log_{\ast} n.
$$

The endpoints differ by at most four. Here $\log_{\ast} n$ counts applications of the binary logarithm needed to reach a value at most one.

## What to check

- [Challenge.lean](Challenge.lean) defines the minimum, the tower and the iterated logarithm using Mathlib alone. Its two proof placeholders specify the statements for Comparator.
- [Solution.lean](Solution.lean) proves both statements from the [main bounds](Erdos1016/Pancyclic/Core/Bounds.lean) and the [asymptotic corollary](Erdos1016/Pancyclic.lean). It does not import the challenge.
- The [proof map](Erdos1016/Pancyclic/) pairs the sections of the paper with their Lean modules. The [metadata](formalization.yaml) records sources, authorship and AI assistance.

## Reproduce the checks

Install Elan and run the following commands from this branch.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The [Comparator configuration](comparator.json) compares `Erdos1016.Palomar.four_edge_bounds` and `Erdos1016.Palomar.asymptotic` with the challenge. It permits only `propext`, `Quot.sound` and `Classical.choice`.

## License

The [MIT license](LICENSE) applies to this Lean submission snapshot. The paper and historical archive are available separately on [main](https://github.com/JWKNT/erdos1016/tree/main).
