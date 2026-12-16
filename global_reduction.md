# 높이 모멘트와 높이 상자의 계수

2026-12-15 · [영문 v2 §§2–4](https://github.com/KeunyoungJ/Conductor_counting/blob/ec358739912ccc99c1b8b6fbd8a9a8c70b84519c/manuscript/Eng/vojta_conductor_audit_v2.tex) · RES-044 · RP-297–300 · [문헌과 판본](https://github.com/KeunyoungJ/Conductor_counting/blob/ec358739912ccc99c1b8b6fbd8a9a8c70b84519c/Reference/README.md#2026년-12월-15일-영문-원고의-도체-차원과-절단-높이)

`conductorAsymptotic_of_theoremA_and_formulas`는 OpenAI Theorem A의 유리점 특수화와 국소 산술 입력 세 개에서 영문 v2 Theorem 1.1의 점근식과 식 (10)의 상수를 얻는다. `truncated100_of_theoremA`로 그래프의 절단 부등식을 유도한 뒤 `conductorAsymptotic_of_graph_and_formulas`에 적용한다. `Graph.schemeComparison`과 높이 상자의 `verifiedBoxEstimates`도 증명했다. [전역 Lean 정리](Lean/Conductor/GlobalReduction.lean) · [기하 입력](Lean/Conductor/VojtaInput.lean) · [국소 입력](local_conductor.md#외부-입력의-경계)

정량 오차항 $O_\epsilon(X^{7/9+\epsilon})$은 두 국소 전제를 더한 `conductorAsymptoticWithError_of_theoremA_and_formulas`로 얻는다. [정량 정리](Lean/Conductor/QuantitativeCount.lean#L90) · [정량 증명](quantitative_plan.md)

## 외부 정리와 기하학적 적용의 경계

[OpenAI, 2026-12-11, Theorem A, (1.1), p. 2](https://github.com/KeunyoungJ/Conductor_counting/blob/ec358739912ccc99c1b8b6fbd8a9a8c70b84519c/Reference/README.md#2026년-12월-15일-영문-원고의-도체-차원과-절단-높이)에서 쓰는 결론은 [VojtaInput](Lean/Conductor/VojtaInput.lean)의 `Vojta.Inequality`이다. 기초체 $\mathbb Q$, 차수 상한 1, $S=\{\infty\}$에서 판별식 항이 0이다. 양의 유리수 $\tau$를 먼저 고정한다. 고정된 진닫힌집합 $Z\supseteq D$와 양의 정수 $C$가 존재해 모든 $P\in W(\mathbb Q)\setminus Z$에서

$$
h_K(P)+h_D(P)\le\sum_{p\in\operatorname{contact}(P)}\log p+\tau h_L(P)+C
$$

가 성립하는 것이 이 명제의 내용이다. 접촉 집합은 소수의 유한집합이다. $Z$의 진부분집합 조건은 공간 $W$에서 검사한다. $Z$가 모든 유리점을 포함할 가능성은 `TruncatedInequality` 자체에 남겨 둔다.

`HeightData`는 이 결론을 적을 자료이다. 임의의 자료에 정리를 적용할 수 없다. [GraphScheme](Lean/Conductor/GraphScheme.lean)에서 정역적 사영 모형과 축소 경계를 구성했다. [GraphComparison](Lean/Conductor/GraphComparison.lean)은 사영 높이의 세 조합으로 `ChartComparison`을 준다. 전체 모형의 매끄러움은 `Graph.smooth_toSpec`으로, 축소 경계의 아핀 야코비안 판정은 [GraphSNC](Lean/Conductor/GraphSNC.lean)의 `boundary_hasCrossingCharts`로 증명했다. [GraphLogCanonical](Lean/Conductor/GraphLogCanonical.lean)의 `projectiveTruncation_iff`는 `TruncatedInequality`의 두 높이의 합을 $h_{K_W+D}$의 사영 계수로 쓰고 각 소수에서 원시 좌표의 환원으로 접촉을 판정한다. 이 동치에는 Theorem A를 쓰지 않는다. [선다발과 높이](graph_model.md#전역-선다발과-두-사영-높이의-차)에서 이 조합이 원문 2쪽에서 지정한 두 사영 높이의 차와 일치함을 확인했다.

### 원고의 순차 블로업과 그래프의 관계

1. $V=(\mathbb P^1)^n$의 좌표를 $[a_i:b_i]$로 둔다. $D_0$는 각 좌표가 $0,1,\infty$인 인자들의 합이다. 세 점 $P_c=(c,\ldots,c)$를 먼저 블로업하고, 작은 대각선의 엄격 변환을 다시 블로업한다. $E$는 첫 세 예외인자의 당김의 합, $G$는 둘째 예외인자다. $D=(\pi^{-1}D_0)_{\rm red}$, $L=\pi^*\mathcal O(1,\ldots,1)$로 고정한다. `OpenTuple`은 모든 성분이 $0,1$을 피하고 적어도 두 성분이 다른 유리 튜플이다. 일부 좌표의 일치는 허용한다.
2. 사영 모형을 구체화할 때 $V$ 위의 네 유리사상의 그래프 폐포를 쓴다. 세 점의 선형식은 각각 $a_i,b_i,a_i-b_i$이다. 각 식에 나머지 좌표에서 $a_j,b_j$ 중 하나씩을 곱한 모든 단면이 한 사상을 준다. 네 번째는 $a_i b_j-a_j b_i$에 $i,j$ 이외의 좌표를 같은 방법으로 채운 단면들이다. 모두 다중차수 $(1,\ldots,1)$이다. 첫 세 중심은 서로소이다. 마지막 아이디얼을 첫 블로업에 당기면 국소적으로 첫 예외인자의 가역 아이디얼과 엄격 변환의 아이디얼의 곱이다. 공통 가역 인수를 떼어도 사영 비율은 같다. 이 사실로 그래프 폐포와 순차 블로업의 동일성을 확인하는 것이 원고와의 대응이다. Lean에서는 그래프 자체의 차트를 직접 계산한다. 그래프 폐포이므로 사영성을, 원래 열린 부분과 동형이므로 쌍유리성과 $L$의 bigness를 확인할 수 있다. 실제 구현에는 $2^n$개 좌표의 전개 없이 유한 인덱스의 곱을 사용한다.
3. [BlowupChart](Lean/Conductor/BlowupChart.lean)에서 여차원 $r$인 중심의 법선 좌표를 $z,z w_i$로 놓고 `normalJacobian_det`로 정수 계수 다항식 야코비안의 행렬식 $z^{r-1}$을 계산했다. 첫 중심에서 `boundary_pullback`은 전체 경계 방정식과 축소 경계 방정식의 차이인 $z^{n-1}$을 준다. `diagonal_ideal_first`는 대각선의 당김을 $(z(w_i-1))_i$로 계산한다. 두 번째 차트 $w_i=1+v e_i$, $e_0=0,e_j=1$에서 `diagonal_ideal_second`가 이를 $(zv)$로 계산한다. 이 등식은 $z=0$ 위에서도 유효하다. 첫 중심 밖의 대각선에서는 공통 인수 $z$ 없이 차이 좌표를 쓴다.
4. 원고에서는 두 중심의 여차원 $n,n-1$과 $G$가 $D$의 성분이 아니라는 사실을 사용한다. Lean에서는 그래프 차트의 축소 방정식과 미분 행렬식을 직접 계산한다. $A_c,B$를 각 방향의 사영 초평면류라 하고 $E=3L-\sum_c A_c$, $G=L-B-E$를 대입하면 [GraphCartier](Lean/Conductor/GraphCartier.lean)의 두 사영 가중치가 다음 식의 계수와 일치한다.

$$
K_W\sim-2L+(n-1)E+(n-2)G,\qquad
D\sim 3L-(n-1)E.
$$

### 높이 자료와 비교

기약 정수쌍에서 $U_i=\max(|a_i|,b_i)$이다. 위 네 단면족 각각에서 남은 좌표를 곱해 채우기 전의 식들을 $f_j$라 하자. $I_j$는 그 식이 쓰는 좌표 집합이다. 각 족마다

$$
g=\gcd_j|f_j|,\qquad
\rho=\max_j\frac{|f_j|}{\prod_{i\in I_j}U_i},\qquad
h_{\rm ideal}=\log g-\log\rho
$$

를 쓴다. [SectionHeight](Lean/Conductor/SectionHeight.lean)에서 다음의 사영 높이 공식을 확인했다. 채운 좌표 전체의 최대 절댓값은 $(\prod_i U_i)\rho$이다. 공약수는 각 추가 좌표의 $\gcd(a_i,b_i)=1$ 때문에 $g$와 같다. 따라서 이 사영사상의 높이는 $\sum_i\log U_i-h_{\rm ideal}$이다. 해당 사상의 선다발은 세 점에서는 $L-E_c$, 대각선에서는 $L-E-G$이다. 이 두 종류의 계산으로 `markedHeight`가 $E$, `totalHeight`가 $E+G$, 그 차 `exceptionalHeight`가 $G$에 대응한다. 사영 인수별 전이함수와 국소 단원을 확인했다. `ProjectiveWeight.difference_height`가 그래프의 모든 유리 표시에서 두 생성 선다발의 사영 높이 차와 좌표로 계산한 높이를 동일시한다.

[DiagonalHeight](Lean/Conductor/DiagonalHeight.lean)에서 공약수와 실수 노름을 직접 정의했다. 세 점의 공약수는 서로소이고 그 곱이 대각선 소행렬식 전체의 공약수를 나눈다. `markedContent_dvd_total`로 유한 자리 기여의 비음성을 얻는다. $0<m=\min u_i<M=\max u_i\le1/2$이면 대각선 노름은 $M-m$이고 세 점 노름의 곱은 $M/2$ 이상이다. `exceptionalHeight_lower`가 다음 부등식을 준다.

$$
h_G^{\rm coord}\ge-\log(1-m/M)-\log 2 .
$$

[GraphReduction](Lean/Conductor/GraphReduction.lean)은 원시화한 Segre 좌표의 환원이 경계 지지에 속하는 조건을 증명한다. `meetsMark_iff`와 `primeSum_contactPrimes_le`는 합동식 판정과 소수합 상계를 제공한다. `Graph.schemeComparison`의 세 높이 오차와 고정하여 제외하는 소수의 개수는 모두 0이다.

`Graph.lift`는 Segre 단면을 직접 대입한다. `Graph.dense`와 `Graph.principal`은 동차 다항식을 매개변수의 다항식으로 당겨 증명한다. `ChartComparison.avoid`는 $W\setminus Z$의 역상 안에 주 열린집합을 잡아 그 다항식에 $X_1-X_0$을 곱한다. 이 다항식이 영이 아닌 튜플은 모두 작은 대각선을 피한다. 사영 사상 아래 $Z$의 상 전체를 계산할 필요가 없다. 다항식과 오차 상수는 $Y$를 양화하기 전에 고정된다.

## Lean으로 연결한 함의

| 원고 | 모듈과 결과 |
| --- | --- |
| §2 `eq:vojta` | [GraphLogCanonical](Lean/Conductor/GraphLogCanonical.lean)의 `log_presentation`과 `log_height`는 로그 표준 인자의 차트 계수와 사영 높이 조합을 확인한다. `projectiveTruncation_iff`가 같은 절단 부등식의 두 표현을 연결한다. `Graph.truncated100_of_theoremA`가 그래프의 부등식을 외부 정리에서 유도한다. |
| §2 `eq:diagonal` | [DiagonalReduction](Lean/Conductor/DiagonalReduction.lean)의 `diagonalBound_of_truncated`가 첫 예외인자 두 항을 소거한다. 고정된 나쁜 소수 집합과 높이 오차는 상수에 포함한다. |
| Lemma 2.1 | [RealSpacing](Lean/Conductor/RealSpacing.lean)은 $U(u_i)M\ge1$과 오목성을 사용한다. $\alpha=n/(n-2)$일 때 $1\le K Y^\alpha(M^\tau-m^\tau)$를 얻는다. [ChartPacking](Lean/Conductor/ChartPacking.lean)은 $\lfloor KY^\alpha u^\tau\rfloor$별 유한 부분집합에 다변수 보간을 적용해 원소 수를 다항식 총차수로 제한한다. 이 상계로 전체 유한성을 먼저 증명한다. |
| Lemma 2.1 전체 유리수 | [RationalSpacing](Lean/Conductor/RationalSpacing.lean)의 `spacing_of_truncated`가 $1-u$와 양수에서의 역수를 쓴다. 세 정수의 최대치와 근기는 보존된다. 지표 $Y$는 $2Y$로 늘린다. 세 번의 두 갈래 덮개에서 중복을 허용하여 상수 8을 쓴다. |
| Lemma 2.2 | [RationalSeries](Lean/Conductor/RationalSeries.lean)는 $u=0,1$에 가중치 0을 부여한다. $R/U^{1-2\tau}\le1$은 유한하고 나머지는 이진 구간에 따라 합산한다. $\alpha<s,\ 2s\tau\le\delta$이면 공비 $2^{\alpha-s}$가 1 미만이다. `rational_series_of_theoremA`는 주어진 $s>1$, $\delta>0$에서 이 두 조건을 만족하는 차원과 허용오차를 고른다. |
| Proposition 3.1 | [TwistFiber](Lean/Conductor/TwistFiber.lean)는 같은 $u$에서 $3(a-a')=2(b-b')$를 쓴다. 각 소수에서 원시성과 꼬임 여부가 같으면 두 지수쌍이 일치한다. $B$의 부호와 $6R$ 위의 꼬임 소수 부분집합으로 고정된 $(u,d)$의 원소 수를 $2\cdot 2^{\omega(6R)}$로 제한한다. [HeightMoment](Lean/Conductor/HeightMoment.lean)는 $\delta=(s-1)/12$를 써서 이 중복도와 $d^{-s}$의 합을 처리한다. |
| Theorem 1.1의 높은 부분 | `moment_at_99_97`은 $n=100,\tau=10^{-4},s=99/97$에 위 함의를 적용한다. `height_moment_of_theoremA`는 원고 Proposition 3.1의 모든 $s>1$에서 수렴을 준다. |

## 높이 상자 안의 계수

$T=X^{1/8}$, $Z=T^9$이다.

1. **격자점 오차**. [LatticeInterval](Lean/Conductor/LatticeInterval.lean)은 열린 끝점과 닫힌 끝점 모두에 대해 구간의 격자점 수와 길이/$M$의 차이를 2로 제한한다. [LatticePlane](Lean/Conductor/LatticePlane.lean)은 두 방향의 단면에 이 상계를 적용하고 Fubini로 유한합과 적분을 교환한다. [BoxDiscrepancy](Lean/Conductor/BoxDiscrepancy.lean)는 $F$의 부호와 $b\le0$ 여부에 따라 높이 상자를 네 부분으로 나눈다. `latticeDiscrepancy_48`은 $Z\ge1$, $Y>0$, $M>0$ 및 모든 잔여류 집합에 대해 원고의 `eq:lattice`를 상수 48로 증명한다.
2. **고정 절단과 면적**. [BoxArea](Lean/Conductor/BoxArea.lean)는 스케일을 바꿔 부피를 $Y^{5/6}$과 높이 상한 $Z/Y$인 정규화 영역의 부피로 분리한다. 고정 $Y=cX$에서 $Z/Y\to\infty$이므로 정규화 영역이 전체 실수 영역으로 증가한다. 이 면적 극한과 격자점 오차로 고정 잔여류 집합의 정규화 극한을 얻는다.
3. **큰 소수의 제곱 인수**. [MidPrimeSquare](Lean/Conductor/MidPrimeSquare.lean)는 $T<p\le T^3$에서 $p\nmid A$이면 각 행의 $B$가 두 잔여류에 들어가고, $p\mid A$이면 두 계수가 모두 $p$의 배수임을 이용한다. 아래의 노름 계수로 $p>T^3$인 경우를 처리한다. [LargePrimeSquare](Lean/Conductor/LargePrimeSquare.lean)는 두 계수축을 더해 $H\le T^9$, $F\ne0$, $p^2\mid F$인 어떤 $p>T$가 있는 정수쌍이 $O(T^{13/2})$개임을 증명한다.
4. **큰 비율과 고정 비율**. [LargeRatio](Lean/Conductor/LargeRatio.lean)는 모든 소인수가 $T$ 이하인 $q_E>T$에서 $T<r\le T^2$인 약수를 뽑고 가합 덮개를 적용한다. [SquareTail](Lean/Conductor/SquareTail.lean)은 이 추정과 $p>T$의 기여를 합쳐 목표 지수 $(13/2+2/97)/8$을 얻는다. [FixedFiber](Lean/Conductor/FixedFiber.lean)는 유한 소수 절단의 극한을 CRT로 계산하고, 빠진 소수의 원시성 실패와 양의 지수를 $p^2\mid F$로 제어한다. $P<p\le T$의 오차는 $6V_\infty c^{5/6}X^{5/6}/P+288X^{11/16}$ 이하이다. $p>T$에는 위 $O(T^{13/2})$ 상계를 적용한다. `majorant_of_discrepancy`에 48을 대입하면 $q\le X^{1/8}$에서 $(V_\infty+96)q^{5/6}b(q)$를 얻는다.

### 노름 방정식의 정수 합동식 증명

$F=\ell p^2$에서 $(27B)^2-27\ell p^2=-108A^3$이다. $AB\ell\ne0$일 때 $27\ell=dt^2$로 쓰고 제곱인수가 없는 $d$와 양의 정수 $t$를 택한다. $g=\gcd(27|B|,tp)$로 나누면 $x^2-dy^2=N$, $\gcd(x,y)=1$이고, $x=27|B|/g$, $y=tp/g$, $N=-108A^3/g^2$이다. $d=1$도 허용한다.

[NormFiber](Lean/Conductor/NormFiber.lean)는 $r=x/y\bmod |N|$과 $\lfloor\log_2y\rfloor$가 같은 두 양의 원시 해가 동일함을 증명한다. 두 해를 $(x,y),(u,v)$라 하면 $k=(xu-dyv)/N$은 정수이고 $k(xv+uy)=xy+uv$이다. 같은 이진 구간에 있어 $0<k<2$이며 $k=1$과 노름식으로 두 좌표가 일치한다. [NormRoots](Lean/Conductor/NormRoots.lean)는 홀수 소수 거듭제곱에서 단위 근을 두 개 이하로, 2의 거듭제곱에서 네 개 이하로 제한한다. $p\mid d$이면 법 $p$에서는 근이 하나이고 더 높은 소수 거듭제곱에서는 근이 없다. CRT로 전체 근을 $2\cdot2^{\omega(|N|)}$개 이하로 제한한다.

[DivisorBound](Lean/Conductor/DivisorBound.lean)와 [NormBound](Lean/Conductor/NormBound.lean)는 공약수의 선택, 합동근, 이진 구간을 합쳐 정규화 전 방정식 $x^2-dy^2=N_0$의 양의 해를 $0<y\le Y$에서 $O_e(|N_0|^{2e}Y^e)$개로 제한한다. 이 상계는 임의의 $e>0$에 대해 성립한다. [FarPrimeSquare](Lean/Conductor/FarPrimeSquare.lean)는 $p>T^3$이면 $|\ell|\le2T^3$, $|A|\le T^3$, $|N_0|\le108T^9$, $(tp)^2\le54T^9$임을 쓴다. 구현에는 $Y=\lfloor54T^9\rfloor$와 $e=1/100$을 사용한다. 고정 $A,\ell$의 해에 $B$의 부호를 더하고 $A,\ell$를 합산하면 $O(T^{6+27/100})$이다. 공개 정리는 이를 중간 범위와 합치기 위해 $O(T^{13/2})$로 쓴다. 이번 증명에는 외부 문헌 입력을 추가하지 않았다.

## 기하학적 적용과 검증 범위

[GraphVojta](Lean/Conductor/GraphVojta.lean)는 [그래프 자체의 차트 덮개](graph_model.md#전체-스킴의-차트-덮개), [에탈 경계 좌표](graph_model.md#경계의-단순-정규-교차), [선다발과 높이](graph_model.md#전역-선다발과-두-사영-높이의-차), [정수 모형](graph_model.md#유리점-높이와-정수-모형)을 함께 사용한다. 순차 블로업과 그래프의 전역 동형은 이 경로에서 요구하지 않는다. [외부 입력](graph_model.md#theorem-a의-유리점-특수화)은 원문의 유리점 특수화이며 일반 수체에 대한 정리나 그 효과적 알고리즘의 Lean 증명은 포함하지 않는다. [Resolution Lean 차트 검증](resolution_lean.md)
