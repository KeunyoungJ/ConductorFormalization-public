# Formalization overview

## The counting theorem

The library counts elliptic curves over $\mathbb Q$ by their global conductor. The type `RationalClass` is the quotient of nonsingular rational Weierstrass equations by rational changes of variables. The theorem `PrimitiveModel.classOf_bijective` identifies its elements with primitive nonsingular integral short models $y^2=x^3+Ax+B$. A pair is primitive when there is no prime $p$ with both $p^4\mid A$ and $p^6\mid B$. For the corresponding model, $F(A,B)=4A^3+27B^2$ and $H(E)=H(A,B)=\max(4|A|^3,27B^2)$. The function `classCount` counts each class with $N_E<X$ once. [Classes](Lean/Conductor/Classes.lean) · [Short models](Lean/Conductor/ShortModel.lean)

The manuscript’s Theorem 1.1 assumes Vojta’s truncated height inequality for rational points over $\mathbb Q$. For each real $\epsilon>0$, the [quantitative Lean theorem](Lean/Conductor/QuantitativeCount.lean#L90) gives

$$
N(X)=cX^{5/6}+O_\epsilon(X^{7/9+\epsilon})
\qquad (X\to\infty).
$$

Its conclusion `ConductorAsymptoticWithError` also gives finiteness at each real cutoff and positivity of $c$, represented by `Conductor.allConstant`. A separate theorem, `conductorAsymptotic_of_theoremA_and_formulas`, proves finiteness, positivity, and the asymptotic equivalence $N(X)\sim cX^{5/6}$ using the first four inputs below. [Definitions](Lean/Conductor/Density.lean#L50) · [Asymptotic equivalence](Lean/Conductor/GlobalReduction.lean#L106)

## External inputs

| Lean argument | Mathematical content |
| --- | --- |
| `Diagonal.OpenAITheoremA` | The degree-one case over $\mathbb Q$ of the truncated Vojta inequality in OpenAI Theorem A. It uses $S=\{\infty\}$, a fixed integral model, and projective height presentations. The exceptional locus and error constant are chosen before the rational point. |
| `Local.OggFormula` | The Ogg–Saito conductor–discriminant formula for a minimal equation, expressed using the geometric component count and the Swan numerator. |
| `Local.BrumerKramerBound` | A local conductor bound written in terms of the finite division field and lower ramification groups. |
| `Local.StabilityInput` | The local conductor exponent is constant in a sufficiently small neighborhood of each nonsingular integral short equation. |
| `Local.PotentiallyMultiplicativeInput` | At $p=2,3$, the local conductor exponents agree for the potentially multiplicative equations in the statement when their values of $-c_6/c_4$ have the same square class. |
| `Local.UnitScaleInput` | At $p=2,3$, the local conductor exponent is invariant under $(A,B)\mapsto(\ell^4 A,\ell^6 B)$ for $p\nmid\ell$. |

The three general local inputs are required at every prime. The final two enter the proof of the row congruences for the quantitative theorem. The theorem signature gives the precise hypotheses, and the reference notes identify the corresponding mathematical sources. [Main theorem](Lean/Conductor/QuantitativeCount.lean#L90) · [References](REFERENCES.md)

## The leading constant

The short equation has discriminant $-16F(A,B)$. Put $k_p=v_p(16F)-f_p$, where $f_p$ is the local conductor exponent. The measure $\mu_p$ is additive Haar measure on $\mathbb Z_p^2$ normalized to give the full space mass one. The notation $\mu_p(j)$ denotes the measure of the pairs that are primitive at $p$ and satisfy $F\ne0$ and $k_p=j$. The real factor $V_\infty$ is the Lebesgue area of $0<|F(a,b)|<1$. The formalization proves $0<V_\infty<\infty$, convergence of the weighted local sums and their Euler product, and

$$
0<c
=16^{-5/6}V_\infty
\prod_p\left(\sum_{j\ge0}p^{5j/6}\mu_p(j)\right)
<\infty.
$$

[Density](Lean/Conductor/Density.lean) · [Real volume](Lean/Conductor/RealVolume.lean) · [Local factors](Lean/Conductor/LocalEuler.lean) · [Euler product](Lean/Conductor/EulerMass.lean)

## Proof structure

### Asymptotic equivalence

1. **Primitive models and the conductor.** The library constructs a global conductor from local exponents and proves the primitive-model correspondence. The local development supplies the reduction tests at $p\ge5$, the finite division-field description of the Swan sum, and the passage from the external conductor formulas to the local bounds used in counting. [Primitive models](Lean/Conductor/Primitive.lean) · [Global conductor](Lean/Conductor/GlobalConductor.lean) · [Local formulas](Lean/Conductor/ConductorFormulas.lean)
2. **Vojta and the height moment.** The proof constructs a projective graph for the diagonal and the configurations over $0,1,\infty$. It verifies the relevant chart geometry, boundary, logarithmic height, and prime-by-prime contact conditions before applying the rational-point inequality. A spacing estimate and a sum over rational ratios and twist fibers give convergence of $\sum_E H(E)^{1/6}N_E^{-s}$ over the classes with $AB\ne0$ for every $s>1$. The condition $AB\ne0$ is equivalent to $j(E)\notin\{0,1728\}$, the range in the manuscript’s `prop:moment`. [Vojta application](Lean/Conductor/GraphVojta.lean) · [Spacing](Lean/Conductor/RationalSpacing.lean) · [Height moment](Lean/Conductor/HeightMoment.lean) · [Global reduction](Lean/Conductor/GlobalReduction.lean)
3. **Fixed-ratio counts and summation.** Inside a height box, the proof handles the integer ratios $q_E=16|F|/N_E$ using congruence conditions and lattice estimates. The local covering bounds control large ratios. Fixed-ratio limits are summed with a summable majorant, and the densities combine into the Euler product. The height moment controls the high-height contribution and a separate estimate controls the two exceptional axes. [Fixed-ratio limits](Lean/Conductor/FixedFiber.lean) · [Uniform cover](Lean/Conductor/UniformCover.lean) · [Summation](Lean/Conductor/Summation.lean) · [Axis count](Lean/Conductor/AxisCount.lean)

### Power-saving error

1. **Möbius truncation.** The height moment gives a tail bound uniform in the conductor cutoff and the height-to-conductor ratio. Möbius inversion on scaled integral pairs gives a truncated sum $S(X,Q)$ over the height box $H\le XQ$. This sum uses $ABF\ne0$. For $1\le Q\le X^{1/2}$, the proof bounds $|N(X)-S(X,Q)|$ by $O_\epsilon(X^{5/6+\epsilon}Q^{-1/6})$ and includes the axes in the final count. [Ratio tail](Lean/Conductor/RatioTail.lean) · [Möbius truncation](Lean/Conductor/MobiusTruncation.lean) · [Uniform truncation estimate](Lean/Conductor/GlobalReduction.lean#L189)
2. **Row congruences and mass.** For $d\mid r$ with $r/d$ squarefree, the allowed values of $B$ in a row with fixed $A$ lie in residue classes modulo $L\le Cr^2$. The proportion in the row is periodic in $A$ with period $M\le Cr$. Its average $\rho(r,d)$ is computed using local Haar masses and the Chinese remainder theorem. The sum $\sum_r r^\sigma\sum_d\rho(r,d)$ converges for every $0<\sigma<1$. [Local rows](Lean/Conductor/LocalRows.lean) · [CRT](Lean/Conductor/RowCRT.lean) · [Weighted row mass](Lean/Conductor/RowMass.lean)
3. **Lattice error and constant identification.** With $Z=XQ$, the row count differs from its volume main term by $O\bigl(\rho(r,d)(dXZ^{-1/6}+rZ^{1/2}+r^2Z^{1/3})\bigr)$. Summing these estimates and taking $Q=X^{1/3}$ gives the required exponent $7/9+\epsilon$. Uniqueness of the normalized limit identifies the resulting main-term constant with $c$. [Lattice discrepancy](Lean/Conductor/RowDiscrepancy.lean) · [Summed estimates](Lean/Conductor/RowEstimates.lean) · [Quantitative theorem](Lean/Conductor/QuantitativeCount.lean)

## Correspondence with the manuscript

The references below follow the current manuscript `main.tex`. Theorem 1.1 (`thm:main`) uses the strict conductor cutoff and the constant $c$ of `eq:constant`. [Manuscript version](MIGRATION.md#current-manuscript-correspondence)

- **§2, spacing.** The manuscript includes the second exceptional divisor $G$ in the boundary and obtains coefficient $n-1$ for its height. Lean uses the projective graph from English v2 and obtains coefficient $n-2$. For each $s>1$, one can choose $n$ with $n/(n-2)<s$, which gives the height moment required in §3. [Graph comparison](Lean/Conductor/GraphComparison.lean) · [Dimension choice](Lean/Conductor/GlobalReduction.lean#L133)
- **§4, truncation and congruences.** Both versions use $ABF\ne0$ in $S(X,Q)$ and include the two axes in the final count. The manuscript extends $w_{r,d}$ to the zero row by $w_{r,d}(0)=w_{r,d}(Cr)$ and its proof takes $C=6^{10}$. Lean defines the row proportions periodically on all integers and proves the needed modulus bounds for some absolute $C$. [Truncated sum](Lean/Conductor/MobiusTruncation.lean#L157) · [Row congruences](Lean/Conductor/RowArithmetic.lean#L122)
- **§4, coefficient and uniform estimate.** The manuscript evaluates the Euler factors of the row sum directly and proves `prop:asymptotic` uniformly for $1\le Q\le X^{1/2}$ before taking $Q=X^{1/3}$. Lean proves the main theorem at $Q=X^{1/3}$, identifies $c$ through the normalized limit from the asymptotic-equivalence proof, and recovers the uniform estimate as a consequence. [Constant identification](Lean/Conductor/QuantitativeCount.lean#L36) · [Uniform truncation estimate](Lean/Conductor/GlobalReduction.lean#L189)

## Build and verification

The [README](README.md#build-and-verify) gives the build and verification commands for Lean and Mathlib `v4.36.0-rc1`. `Checks.lean` queries the axiom dependencies of 615 declarations. The axiom queries report only `propext`, `Classical.choice`, and `Quot.sound`. The mathematical inputs listed above are parameters of the theorems.

The optional Resolution Lean check uses its own pinned revision and compatibility patch. [Resolution Lean](resolution_lean.md)
