# Source and build

The Lean library comes from the `Formalization/` subtree of `KeunyoungJ/Conductor_counting` at commit `1d27c13d8eb4546a013826694269ae569c1ffc61`. The library, Lean toolchain, and Lake dependency manifest match that source snapshot.

## Current manuscript correspondence

The documentation follows *Counting elliptic curves over $\mathbb Q$ by conductor*, using the `main.tex` draft with SHA-256 `78d821d581658a2566ea500a5398ff7a13129687678fa4131ffe2827cdf19e25`. The comparison uses Theorem 1.1 (`thm:main`), the definition of $c$ (`eq:constant`), and the proofs in §§2–4. The English v2 manuscript cited in [References](REFERENCES.md) is an earlier version in the source repository.

## Verification

The [build commands](README.md#build-and-verify) use Lean and Mathlib `v4.36.0-rc1`. `Lean/Checks.lean` queries the axioms of 615 declarations and runs the examples. The quantitative theorem module can also be replayed directly.

```sh
lake env leanchecker --verbose Conductor.QuantitativeCount
```

The axiom queries report `propext`, `Classical.choice`, and `Quot.sound`. The [external mathematical inputs](REFERENCES.md) appear in the theorem signature.
