# Erdős problem 1016 in Lean

This branch ports the [four-edge bounds of KNT and Astra 6.3](https://github.com/JWKNT/erdos1016/blob/eb51ca68518d8a0ac7581acfed0b0c9d1eaafc18/paper/erdos1016.pdf) to Lean 4.37 for Palomar.

The [proof](Erdos1016/Pancyclic/Core/Bounds.lean) gives the minimum number of edges of a pancyclic graph up to four edges for every order at least three. The [entry module](Erdos1016/Pancyclic.lean) derives the asymptotic formula.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The [MIT license](LICENSE) applies to this Lean snapshot. The paper and historical archive are available separately on [main](https://github.com/JWKNT/erdos1016/tree/main).
