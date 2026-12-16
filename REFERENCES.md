# References and external inputs

## Asymptotic equivalence

The standalone proof of $N(X)\sim cX^{5/6}$ follows Theorem 1.1 and equation (10) of the earlier English manuscript v2 in [the pinned Conductor_counting snapshot](https://github.com/KeunyoungJ/Conductor_counting/blob/ec358739912ccc99c1b8b6fbd8a9a8c70b84519c/manuscript/Eng/vojta_conductor_audit_v2.pdf). Access to that snapshot follows the permissions of the original research repository.

| Input | Source and use |
| --- | --- |
| [`OpenAITheoremA`](Lean/Conductor/VojtaInput.lean#L69) | OpenAI, *Vojta’s conjecture and strong Bombieri–Lang*, December 11, 2026, [Theorem A, (1.1), p. 2](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf#page=2). The Lean input takes the degree-one case over $\mathbb Q$, with $S=\{\infty\}$, a fixed model and height presentations. In the checked PDF, SHA-256 is `b99aba8023154463ba36b3dbecee71ec1e15b29153bfe9ed57015be5e3622e7a`. |
| [`Local.OggFormula`](Lean/Conductor/ConductorFormulas.lean#L34) | T. Saito, *Conductor, discriminant, and the Noether formula of arithmetic surfaces*, [Theorem 1 and Corollary 2](https://doi.org/10.1215/S0012-7094-88-05706-7), Duke Math. J. 57 (1988), 151–173. The formula is also stated in [Barrios et al., §2, p. 4](https://link.springer.com/content/pdf/10.1007/s40993-025-00650-w.pdf#page=4). The Lean equation uses the geometric component count and the Swan numerator. |
| [`Local.BrumerKramerBound`](Lean/Conductor/ConductorFormulas.lean#L40) | A. Brumer and K. Kramer, *The conductor of an abelian variety*, Compositio Math. 92 (1994), 227–248. The Swan normalization uses [(2.3), p. 229](https://www.numdam.org/item/CM_1994__92_2_227_0.pdf#page=4) and the conductor uses [(6.1) and Theorem 6.2, p. 243](https://www.numdam.org/item/CM_1994__92_2_227_0.pdf#page=18). For elliptic curves over $\mathbb Q_p$ the bounds are 8, 5, and 2 for $p=2$, $p=3$, and $p\ge5$, respectively. |
| [`Local.StabilityInput`](Lean/Conductor/LocalStrata.lean#L44) | K. Česnavičius and N. Imai, *The remaining cases of the Kramer–Tunnell conjecture*, Compositio Math. 152 (2016), 2255–2268, [Proposition 3.2(i), (iv), author version pp. 6–7](https://arxiv.org/pdf/1504.02546v2#page=6). Applying the identity map on the truncated coefficient rings of $\mathbb Q_p$ gives constancy near each nonsingular integral short equation. |

## Quantitative theorem

The current manuscript states Theorem 1.1 under Vojta’s truncated conjecture for rational points over $\mathbb Q$ and invokes the rational-point case of OpenAI Theorem A in §2. [Vojta, Conjecture 2.3](https://doi.org/10.1155/S1073792898000658) · [Manuscript version](MIGRATION.md#current-manuscript-correspondence)

The quantitative Lean theorem uses the four inputs above and the following two properties at $p=2,3$. These appear as explicit arguments of [the Lean theorem](Lean/Conductor/QuantitativeCount.lean#L90).

| Input | Source and use |
| --- | --- |
| [`Local.PotentiallyMultiplicativeInput`](Lean/Conductor/LocalRows.lean#L139) | N. Freitas and S. Siksek, *Fermat’s last theorem over some small real quadratic fields*, Algebra & Number Theory 9 (2015), 875–895. For potentially multiplicative reduction, equality of the square classes of $-c_6/c_4$ identifies the quadratic extensions used in the conductor calculation. [Lemma 4.3, p. 883](https://msp.org/ant/2015/9-4/ant-v9-n4-s.pdf#page=119) |
| [`Local.UnitScaleInput`](Lean/Conductor/LocalRows.lean#L583) | For $p\nmid\ell$, the change $(x,y)\mapsto(\ell^2x,\ell^3y)$ gives an isomorphism over $\mathbb Q_p$. The two equations have the same tame contribution and the same Galois action on division points, so the lower ramification groups contribute equally to the Swan sum. [Brumer–Kramer (2.3), p. 229](https://www.numdam.org/item/CM_1994__92_2_227_0.pdf#page=4) · [(6.1), p. 243](https://www.numdam.org/item/CM_1994__92_2_227_0.pdf#page=18) |

For the density bounds in §4, the current manuscript cites P. J. Cho and K. Jeong, *On the distribution of analytic ranks of elliptic curves*, Math. Z. 305 (2023), Article 42, Theorem 1.4 at $p\ge5$, and Cowan’s Tables 4.2–4.3 at $p=2,3$. The row-congruence proof also uses Cowan’s small-prime moduli to take $C=6^{10}$.

The local decisions used by the formalization were also compared with [Cowan, *Conductor distributions of elliptic curves*, arXiv v3 §4, Tables 4.1–4.3, pp. 8–10](https://arxiv.org/pdf/2408.09745v3#page=8). Lean establishes the prime-power cover, Euler product, and row congruences from the explicit inputs above.

The [original reference index](https://github.com/KeunyoungJ/Conductor_counting/blob/ec358739912ccc99c1b8b6fbd8a9a8c70b84519c/Reference/README.md) records the manuscript sources and corresponding research results.
