# Conductor Formalization

A Lean 4 formalization of the main theorem of *Counting elliptic curves over ℚ by conductor*. For an elliptic curve $E/\mathbb Q$ with conductor $N_E$, let $[E]$ denote its $\mathbb Q$-isomorphism class. The theorem counts # Conductor Formalization

A Lean 4 formalization of the main theorem of *Counting elliptic curves over ℚ by conductor*. For an elliptic curve $E/\mathbb Q$ with conductor $N_E$, let $[E]$ denote its $\mathbb Q$-isomorphism class. The theorem counts N(X)=\#\{[E]:N_E<X\}`$, giving each class weight one.

Paper: [arXiv:2612.24983](https://arxiv.org/abs/2612.24983).

## Main theorem

Assuming Vojta’s truncated height inequality for rational points over $\mathbb Q$, the manuscript proves that for every $\epsilon>0$,

$$
N(X)=cX^{5/6}+O_\epsilon(X^{7/9+\epsilon})
\qquad (X\to\infty),
$$

where $c$ is the positive constant below. The [Lean theorem](Lean/Conductor/QuantitativeCount.lean#L90) formalizes the estimate and proves finiteness at every cutoff. It takes the projective rational-point specialization of OpenAI Theorem A as its geometric input and states five local conductor inputs explicitly. The [asymptotic equivalence](Lean/Conductor/GlobalReduction.lean#L106) $N(X)\sim cX^{5/6}$ also follows from the geometric input and the three local inputs at all primes. [References and exact assumptions](REFERENCES.md)

The leading constant is

$$
c\coloneqq 16^{-5/6}V_\infty
\prod_p\left(\sum_{j\ge0}p^{5j/6}\mu_p(j)\right).
$$

Here $V_\infty$ is the area of $0<|4a^3+27b^2|<1$. With $F(A,B)=4A^3+27B^2$ and $f_p$ the local conductor exponent, set $k_p=v_p(16F)-f_p$. Then $\mu_p(j)$ is the Haar measure of pairs in $\mathbb Z_p^2$ that are primitive at $p$ and satisfy $F\ne0$ and $k_p=j$. The full space $\mathbb Z_p^2$ has measure one. In Lean, $c$ is [`Conductor.allConstant`](Lean/Conductor/Density.lean#L47).

## Build and verify

Install Lean through [Elan](https://github.com/leanprover/elan) and run the following from the repository root. Lean and Mathlib are pinned to `v4.36.0-rc1`.

```sh
awk '($1 == "import" || $2 == "import") && $NF ~ /^Mathlib\./ {print $NF}' Lean/Conductor/*.lean |
  sort -u | xargs lake exe cache get
lake build
lake env lean --root=Lean Lean/Checks.lean
```

The first command fetches prebuilt Mathlib dependencies. The last command checks axiom dependencies and runs the examples. The axiom queries report only `propext`, `Classical.choice`, and `Quot.sound`. The six mathematical assumptions appear in the theorem signature. [Toolchain](lean-toolchain) · [Dependency manifest](lake-manifest.json)

## Read the proof

- [Formalization overview](formalization_readme.md) explains the proof and its correspondence with the current manuscript.
- [References](REFERENCES.md) locate the external inputs and describe their use.
- [Source and verification](MIGRATION.md) records the source revision and verification commands.
- [Quantitative proof notes](quantitative_plan.md) give the truncation and lattice estimates in Korean.
