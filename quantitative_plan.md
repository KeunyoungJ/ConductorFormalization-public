# 도체 계수의 오차항 형식화

## 목표와 검증 범위

유리점에 대한 Vojta의 절단 부등식을 가정하고, 각 $\mathbb Q$-동형류에 가중치 1을 주어 $N_E<X$를 센다. 정량 정리는 모든 실수 $\epsilon>0$에 대해

$$
N(X)=cX^{5/6}+O_\epsilon(X^{7/9+\epsilon})\quad(X\to\infty)
$$

를 준다. 원고의 `thm:main`과 `eq:constant`에 대응하는 Lean 명제 `ConductorAsymptoticWithError h`에는 모든 실수 절단에서의 유한성과 `0 < allConstant h`도 포함한다. [원고 판본](MIGRATION.md#current-manuscript-correspondence) · [Lean 진술](Lean/Conductor/Density.lean)

기존 `conductorAsymptotic_of_theoremA_and_formulas`가 주는 유한성, 양성, $N(X)/X^{5/6}\to c$을 사용한다. 기하 입력 `Diagonal.OpenAITheoremA`는 $\mathbb Q$ 위 차수 1에서 쓰는 절단 부등식이다. 기존 국소 입력은 Ogg 공식, Brumer–Kramer 상계, 점별 안정성이다. 정량 정리에는 아래 3절의 $p=2,3$ 국소 전제를 추가한다. [기존 전역 증명](Lean/Conductor/GlobalReduction.lean) · [정량 정리의 전제](formalization_readme.md#external-inputs)

## 1. 높이와 도체의 비율

§3의 `prop:moment`, `prop:tails`에 대응한다. 첫 구현 모듈은 `RatioTail`이다. `PrimitiveModel` 위에서 양의 자연수 값 함수 $N$에 대해

$$
R_N(X,Y)=\{E:N(E)<X,\ A B\ne0,\ YN(E)<H(E)\}
$$

를 정의한다. $s>1$, $X,Y>0$이고 `regularWeight N s`의 합 $M_s$가 수렴하면 집합이 유한하고

$$
\#R_N(X,Y)\le M_s\,X^{s-1/6}/Y^{1/6}
$$

임을 `regularRatioTail_finite_and_ncard_le`로 증명했다. 각 항의 하한은 $Y^{1/6}/X^{s-1/6}$이다. 두 꼬리 정리는 `regularWeight_finite_and_ncard_mul_le`의 합산 논증을 공유한다. [RatioTail](Lean/Conductor/RatioTail.lean) · [Moment](Lean/Conductor/Moment.lean)

`regularRatioTail_of_theoremA`는 `height_moment_of_theoremA`에 $s=1+\epsilon$을 대입한다. 전제는 `Diagonal.OpenAITheoremA`, `ArithmeticInputs`, $\epsilon>0$이다. 원시 대표원의 도체에 대해 모든 $X,Y>0$에 공통인 $C_\epsilon$을 주며, $AB=0$에는 기존 `exceptional_conductor_isBigO`를 쓴다. [GlobalReduction](Lean/Conductor/GlobalReduction.lean) · [AxisCount](Lean/Conductor/AxisCount.lean)

## 2. 정수쌍과 뫼비우스 반전

§4의 `eq:inversion`, `eq:NminusS`, `prop:truncation`에 대응한다. $X\ge1$, $1\le Q\le X^{1/2}$, $Z=XQ$를 공통 범위로 한다. 오차 상수와 $X$의 하한은 $Q$를 양화하기 전에 고정한다.

원고와 Lean에서 절단합 $S(X,Q)$는 $ABF\ne0$인 쌍을 합한다. 두 축에 해당하는 동형류는 전체 도체 계수 $N(X)$에 포함한다.

1. `ShortModel.exists_primitive_scale`와 원시 대표원의 유일성으로 $F\ne0$인 정수쌍을 $(E,\ell)$, $\ell\in\mathbb N_{>0}$에 일대일 대응시킨다. $F$의 스케일링과 $F(E)\ne0$에서 양의 $\ell$의 유일성을 얻는다. $q(A,B)=\ell^{12}q_E$, $H(A,B)=\ell^{12}H(E)$를 확인한다. [Primitive](Lean/Conductor/Primitive.lean) · [Counting](Lean/Conductor/Counting.lean)
2. $\mathcal P_d$는 $p^4\mid d$인 모든 소수에서의 원시성이다. $ABF\ne0$, $H\le Z$인 유한 집합에 대해 $r\mid q$, $r\le Q$, $d\mid r$를 돌며 $\mu(r/d)\mathbf1_{\mathcal P_d}\mathbf1_{16|F|<dX}$를 합한 실수값 함수 $S(X,Q)$를 정의한다. $r$ 절단을 풀면 $d=q$만 남고 $\mathcal P_q\iff\ell=1$이다. 엄격한 도체 절단을 보존한다. [유한 높이 상자](Lean/Conductor/BoxLattice.lean)
3. $r>Q$에서 기여하는 항은 $r/d$가 squarefree이다. $p\mid\ell$이면 $v_p(d)\le3$이므로 $r\mid\ell^4q_E$이다. 따라서 $N_E<X/\ell^8$이고 $H(E)/N_E>Q/(32\ell^4)$이다. 상자 안에서 $q\le32X^{3/2}$이므로 약수 쌍 수는 $\tau(q)^2\ll_\epsilon X^{\epsilon/2}$이다. `divisor_subpower`에 $\epsilon/6$을 쓴다. [DivisorBound](Lean/Conductor/DivisorBound.lean)
4. 1단계에서 $s=1+\epsilon/2$를 쓰면 $\ell$의 지수는 $-6-4\epsilon$이다. $\sum_{\ell\ge1}\ell^{-6}$으로 지배한다. 상자 밖은 $Y=Q$로 처리하고 축은 $X^{5/6}Q^{-1/6}\ge X^{3/4}$로 흡수한다. 이 단계의 결론은 $|N(X)-S(X,Q)|\ll_\epsilon X^{5/6+\epsilon}Q^{-1/6}$이다.

## 3. 행별 합동 조건과 질량

`lem:rows`에서 필요한 것은 $C>0$인 고정 정수 하나와 각 $d\mid r$, $r/d$ squarefree에 대한 행별 잔여류 집합이다. $A$를 고정하면 $B\bmod L$로 조건을 판정하며 $L\le Cr^2$이다. 허용 비율 $w_{r,d}(A)$는 주기 $M\le Cr$로 반복되고 그 한 주기 평균이 $\rho(r,d)$이다. $r=d=1$에서 비율은 1이다.

- $p^k\parallel r$, $i=v_p(d)\in\{k-1,k\}$로 둔다. $p$에서 비원시이면 $i<4$일 때만 허용되고 이때 $k\le4$이다. $p\nmid\ell$일 때 $p$-단위에 의한 스케일링과 국소 도체 지수의 호환성을 확인한다. 특히 $2,3$에서는 변수변환이 분할체와 각 하부 분기군의 고정 분할점 수를 보존한다는 연결이 필요하다. [국소 도체 정의](Lean/Conductor/LocalExponent.lean)
- $p\ge5$에서는 $p\nmid A$일 때 $p^{k+1}\mid F$, $p\mid A$일 때 $p^{k+2}\mid F$를 얻는다. 단위 행의 허용 잉여류는 $A$가 $p$에서 합동일 때 단위 제곱근을 이용한 $B$의 곱셈으로 대응시킨다. $p\mid A$이면 $A^3\bmod p^{k+2}$는 $A\bmod p^k$로 정해진다. $k=1$에서 두 번째 조건은 $p^2\mid B$이다. 원시 조건은 $i\ge4$일 때 적용한다. [LocalRows](Lean/Conductor/LocalRows.lean)
- $p=2,3$에서는 모든 $k\ge1$에 대해 $p^{k+c_p}$로 $k_p\ge k$를 판정하는 고정 $c_p$를 얻는다. $p^4\mid A$, $p^6\mid B$의 동시 판정을 위해 $c_p\ge6$을 택한다. CRT에서 $C=2^{c_2}3^{c_3}$으로 둔다. [LocalStrata](Lean/Conductor/LocalStrata.lean) · [RowArithmetic](Lean/Conductor/RowArithmetic.lean)

원시식에서 $v_p(16F)\ge24$이면 `coeff_valuation_of_large_disc`로 $(v_p(A),v_p(B))$는 $2$에서 $(0,1),(2,4)$, $3$에서 $(1,0),(3,3)$이다. $c_4=-48A$, $c_6=-864B$이므로 $3v_p(c_4)<v_p(16F)$이고 $v_p(j(E))<0$이다. 이 범위에서 $-c_6/c_4$의 제곱류가 같으면 국소 도체 지수가 같다는 귀결을 사용한다. 계수의 고정 정밀도 합동으로 생기는 단위 비의 제곱근을 Hensel 보조정리로 올린다. $f_p\le8$이므로 $p^{k+8}\mid 16F$ 여부와 그 아래의 판별식 지수만 필요하다. $v_p(16F)<24$에서는 $k_p\le23$이라 유한 개의 기존 층 정밀도의 최댓값을 쓴다. [LocalRows](Lean/Conductor/LocalRows.lean) · [Freitas–Siksek, Algebra & Number Theory 9 (2015), Lemma 4.3, p. 883](https://msp.org/ant/2015/9-4/ant-v9-n4-s.pdf#page=119)

원시 잔여류 중 $p^{k+8}\mid16F$이면 $F\ne0$인 모든 올림이 허용된다. 유한 잔여류 집합을 정한 뒤 Haar 평균과 격자점 계수에서 $F=0$을 제외한다. [LocalRowAverage](Lean/Conductor/LocalRowAverage.lean)

중국인의 나머지 정리로 행의 비율을 곱한다. 각 소수에서 원시 부분의 비율은 `primeCoverMass h p k` 이하이다. 이를 위해 정밀도를 공통으로 세분한 뒤 `exists_primitiveModel_residue`로 각 허용 잔여류의 원시 정수 대표원을 만든다. 비원시 부분은 $k\le4$일 때 최대 $p^{-10}$이다. 원시 덮개의 국소 질량을 $b_p(k)$라고 쓰면

$$
0\le \rho(r,d)\le \prod_{p^k\parallel r}\bigl(b_p(k)+\mathbf{1}_{k\le4}p^{-10}\bigr).
$$

$0<\sigma<1$에서 약수 개수에 $\eta=(1-\sigma)/2$를 써서 $\tau(r)\ll_\eta r^\eta$를 얻는다. 위 곱의 소수 거듭제곱 인수의 가중 꼬리를 `summable_of_prime_power_bound`로 합산하므로 $\sum_{r\ge1}r^\sigma\sum_d\rho(r,d)<\infty$이다. 여기와 아래의 $d$-합은 $d\mid r$이고 $r/d$가 squarefree인 항에 한정한다. [RowMass](Lean/Conductor/RowMass.lean) · [CoverDensity](Lean/Conductor/CoverDensity.lean) · [CoverSummability](Lean/Conductor/CoverSummability.lean)

## 4. 부피와 격자점 오차

- `eq:volume`에서 $Y=dX/16\le Z/16$이다. 기존 `realVolume_realBox_scale`로 $Y=1$에 환원한다. $H>Z/Y$로 잘리는 부분은 $a<0$이고 $4|a|^3>Z/Y-1$이다. `RealVolume`의 단면 상계를 적분해 $O((Z/Y)^{-1/6})$을 얻고 $Y^{5/6}$을 곱한다. 두 실수 좌표축은 측도 0이다. [BoxArea](Lean/Conductor/BoxArea.lean) · [RealVolume](Lean/Conductor/RealVolume.lean)
- `eq:lattice-count`는 세로와 가로 단면에 `interval_discrepancy`를 차례로 적용한다. $A,B,F$의 부호로 영역을 나누어 축을 제외하고 각 단면을 구간으로 만든다. 세로 오차는 $O(Cr^2\sum_A w(A))$이다. 가로 구간마다 법 $Cr$의 각 등차수열 오차를 $w$로 가중하면 $O(Cr\rho)$이다. 가로 추정을 $b$에 대해 적분하면 $O(\rho r Z^{1/2})$을 얻는다. $r\le Q\le Z^{1/3}$을 써서 세로 오차를 $O(\rho r^2 Z^{1/3})$으로 제한한다. [LatticeInterval](Lean/Conductor/LatticeInterval.lean) · [LatticePlane](Lean/Conductor/LatticePlane.lean) · [BoxDiscrepancy](Lean/Conductor/BoxDiscrepancy.lean)

결론은 $T_{r,d}$와 $16^{-5/6}V_\infty(dX)^{5/6}\rho(r,d)$의 차이가 절댓값으로 $O(\rho(r,d)(dXZ^{-1/6}+rZ^{1/2}+r^2Z^{1/3}))$이라는 것이다. 상수는 $X,Q,r,d$에 대해 균일해야 한다.

## 5. 합산과 주정리

`eq:S-lattice`로 유한합 순서를 교환한다. $\delta=\min(\epsilon,1/12)$, $\sigma=1-\delta$를 택하면 3단계에서 $r\le Q$의 $r\rho$ 합은 $O_\delta(Q^\delta)$이고 $r>Q$의 $d^{5/6}\rho$ 합은 $O_\delta(Q^{-1/6+\delta})$이다. 다음 상수는 절대수렴하며 $X,Q,\epsilon$에 독립이다.

$$
K=16^{-5/6}V_\infty
\sum_{r\ge1}\sum_d\mu(r/d)d^{5/6}\rho(r,d).
$$

2단계와 4단계를 합치면 $N(X)-KX^{5/6}$의 절댓값은 $O_\epsilon(X^\epsilon(X^{5/6}Q^{-1/6}+X^{1/3}Q^{4/3}))$이다. $Q=X^{1/3}$에서 두 지수는 $5/6-1/18=1/3+4/9=7/9$이다. $\epsilon=1/36$으로 한 번 특수화하면 $7/9+1/36<5/6$이다. `tendsto_div_mainScale_of_isBigO`와 영문 v2의 정규화 극한의 유일성으로 $K=c$를 얻고, 모든 $\epsilon>0$에 대한 부등식에 대입한다. 이 경로는 원고의 `eq:constant`를 기존 Lean 정리로 식별한다. [Tail](Lean/Conductor/Tail.lean) · [GlobalReduction](Lean/Conductor/GlobalReduction.lean)

## Lean 증명과 원고의 대응

국소 정밀도는 작은 소수에서 $k+c_p$, $p\ge 5$에서 가로 $k$와 세로 $2k$이다. CRT에서 얻은 모듈러스의 상계 $M\le Cr$, $L\le Cr^2$를 격자점 추정에 사용한다. 각 국소 조건의 Haar 질량은 원시 덮개의 질량과, $k\le 4$에서만 추가되는 비원시 질량 $p^{-10}$의 합으로 지배한다.

| 모듈 | 선행 결과 | 다음 단계로 넘길 결론 |
| --- | --- | --- |
| [MobiusTruncation](Lean/Conductor/MobiusTruncation.lean), [GlobalReduction](Lean/Conductor/GlobalReduction.lean) | 원시화, `RatioTail`, 약수 상계 | `mobiusTruncation_of_theoremA`의 균일한 $N-S$ 상계 |
| [LocalRows](Lean/Conductor/LocalRows.lean), [LocalRowAverage](Lean/Conductor/LocalRowAverage.lean), [RowArithmetic](Lean/Conductor/RowArithmetic.lean) | 단위 스케일링, 작은 소수의 정밀도, [CRT](Lean/Conductor/RowCRT.lean) | `rowCongruences_of_wild`의 행별 합동 판정, 행 비율의 주기, $\rho(r,d)$와 평균의 일치 |
| [RowMass](Lean/Conductor/RowMass.lean) | `LocalRows`, `CoverSummability` | `summable_weighted_rowMass`의 $0<\sigma<1$ 가중 질량의 가합성 |
| [RowDiscrepancy](Lean/Conductor/RowDiscrepancy.lean), [RowEstimates](Lean/Conductor/RowEstimates.lean) | 행 조건, 단면 추정과 부피 스케일링 | `row_count_error`가 `eq:lattice-count`를 주고 절단합의 오차를 합산 |
| [QuantitativeCount](Lean/Conductor/QuantitativeCount.lean) | 뫼비우스 절단, 절단합의 오차, 영문 v2 극한 | $Q=X^{1/3}$에서의 $7/9+\epsilon$ 오차와 $K=c$의 식별 |

`Local.PotentiallyMultiplicativeInput`은 음의 $j$-값매김에서 Freitas–Siksek Lemma 4.3의 도체 지수 비교를 사용한다. `Local.UnitScaleInput`은 $p\nmid\ell$에서 가중 단위 스케일에 대한 국소 도체의 동형 불변성이다. $p\ge5$에서는 계수 판정으로 이를 유도했고, $p=2,3$에서는 두 사실을 최종 정리에 명시했다. [국소 전제](Lean/Conductor/LocalRows.lean) · [공리 조회](Lean/Checks.lean)
