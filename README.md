# Erdős problem 1016 · The minimum number of edges in a pancyclic graph

**KNT & Astra 6.3**

[Read the paper](paper/erdos1016.pdf) · [LaTeX source](paper/erdos1016.tex) · [Lean proof](Erdos1016/Pancyclic/Core/Bounds.lean) · [Proof map](Erdos1016/Pancyclic/) · [Lean verification](https://github.com/JWKNT/erdos1016/actions/workflows/verify.yml?query=branch%3Amain)

[![Verify Lean theorem](https://github.com/JWKNT/erdos1016/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/JWKNT/erdos1016/actions/workflows/verify.yml?query=branch%3Amain)

A graph on $n$ vertices is *pancyclic* if it contains a cycle of every length from $3$ to $n$.
How many chords must we add to an $n$-cycle to make it pancyclic?

Write $h(n)$ for the minimum number of chords. **Theorem 1** determines this number to within four edges for every $n\ge 3$.

$$
\left\lceil\log_2\frac{n}{96}\right\rceil+\log_{\ast} n
\;\le\; h(n) \;\le\;
\left\lceil\log_2\frac{n}{8}\right\rceil+\log_{\ast} n.
$$

Here $\log_{\ast} n$ counts how many times we must take the base-two logarithm to reach a value at most one.
Adding $n$ gives the minimum edge count and answers [Erdős problem 1016](https://www.erdosproblems.com/1016).

## Follow the proof

| Folder | Contents |
|---|---|
| [Core](Erdos1016/Pancyclic/Core/) | The construction, the lower bound, and the proof that the bounds differ by at most four. |
| [Supporting](Erdos1016/Pancyclic/Supporting/) | The definitions and lemmas on graphs, cycle spaces, walks, and probability that the proof imports. |

The [proof map](Erdos1016/Pancyclic/) pairs each section of the paper with its Lean files.
The [public entry module](Erdos1016/Pancyclic.lean) also derives the asymptotic statement $h(n)=\log_2 n+\log_{\ast} n+O(1)$.

## Verify the proof

[GitHub Actions](https://github.com/JWKNT/erdos1016/actions/workflows/verify.yml?query=branch%3Amain) builds the Lean proof for each revision of `main`.
Open a run to see its commit, build log, and axiom report.
[Verify.lean](Verify.lean) checks both bounds, the gap, and the asymptotic statements.
It also checks the bounds directly against the minimum number of edges minus $n$.

To reproduce the checks, install [Elan](https://github.com/leanprover/elan) and run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The [toolchain](lean-toolchain) pins Lean 4.19.0. The [manifest](lake-manifest.json) pins Mathlib and its dependencies.
The verification permits only `propext`, `Classical.choice`, and `Quot.sound`.

## Archive

The [archive](archive/) preserves earlier papers, other theorems, research notes, tests, and the website.
The active Lean build uses only the current proof and its dependencies.
