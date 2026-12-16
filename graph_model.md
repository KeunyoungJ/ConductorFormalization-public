# 대각선 그래프와 사영 차트

2026-12-15 · [영문 v2 §2의 대각선 논증](https://github.com/KeunyoungJ/Conductor_counting/blob/ec358739912ccc99c1b8b6fbd8a9a8c70b84519c/manuscript/Eng/vojta_conductor_audit_v2.tex) · RES-044 · RP-297, 300 · [전역 형식화](global_reduction.md) · [문헌](https://github.com/KeunyoungJ/Conductor_counting/blob/ec358739912ccc99c1b8b6fbd8a9a8c70b84519c/Reference/README.md#2026년-12월-15일-영문-원고의-도체-차원과-절단-높이)

[주정리](Lean/Conductor/GlobalReduction.lean)의 `conductorAsymptotic_of_theoremA_and_formulas`는 [OpenAI Theorem A의 유리점 특수화](#theorem-a의-유리점-특수화)에서 `TruncatedInequality (Graph.schemeData 100) (1/10^4)`를 유도한다. 그래프의 공간, 경계, 두 선다발의 높이와 소수별 접촉은 아래와 같이 구성했다.

## 사영 그래프의 정의와 검증 범위

$[a_i:b_i]$를 $n$개 사영직선의 좌표로 쓴다. $a_i,b_i,a_i-b_i$의 세 족과 $a_i b_j-a_j b_i$의 한 족을 고른다. 각 식의 지지 밖에서 한 좌표씩 곱한 모든 단면을 모아 다중차수 $(1,\ldots,1)$의 사영 방향 네 개를 만든다. 같은 방향 안에 중복 단면이 있어도 된다. $i=j$인 소행렬식 항은 항상 0이다.

1. [GraphModel](Lean/Conductor/GraphModel.lean)의 `affine`은 $[x_i:1]$과 네 방향의 Segre 좌표 $F_k(x)$를 준다. [ProjectiveClosure](Lean/Conductor/ProjectiveClosure.lean)의 `equations`는 $\mathbb Q[Y_k]\to\mathbb Q[x_i]$, $Y_k\mapsto F_k(x)$의 핵에 들어가는 최대 동차 아이디얼 $I$이다. 이는 소 아이디얼이다. 모형을 $\operatorname{Proj}\mathbb Q[Y_k]$ 안의 $V_+(I)$로 잡는다. 분모가 사라지는 곳에서 불필요한 성분이 생기지 않도록 동차 핵 전체를 쓴다.
2. [GraphScheme](Lean/Conductor/GraphScheme.lean)은 이 닫힌집합의 소멸 아이디얼 층으로 `scheme n`을 만든다. 아핀 덮개마다 radical 아이디얼의 몫이므로 축소이고, $n\ge2$에서 $I$에 해당하는 일반점의 폐포 전체이므로 기약이다. `integral`, `closedImmersion`, `proper`를 증명했다. 0차 부분환은 상수환 $\mathbb Q$와 동형이다. `underlying`은 높이 계산에 사용한 공간과 스킴의 위상을 연결한다. `boundaryIdeal`도 소멸 아이디얼 층으로 구성하여 축소성과 닫힌 몰입을 확인했다.
3. `Rational n`은 각 밑점에 유리수 또는 $\infty$를 쓰고, 방향마다 유리 벡터를 쓰는 표시이다. Segre 벡터가 영이 아니고 동차 소 아이디얼이 위 공간에 속해야 한다. 방향의 배수를 바꾼 여러 표시는 허용한다. [GraphRationalPoint](Lean/Conductor/GraphRationalPoint.lean)의 `Rational.toMorphism`은 각 표시에서 `Spec ℚ ⟶ scheme n`을 구성한다. 피벗 하나를 1로 맞춘 뒤 닫힌 몰입의 보편성으로 그래프를 통과한다. `toMorphism_apply`와 `toMorphism_over`는 위상점과 기초체의 사상을 확인한다. 타원곡선의 유리 동형류 계수와 이 표시의 중복은 무관하다.
4. `OpenTuple`의 모든 튜플은 그래프에 올라간다. 일반점의 동차 아이디얼 밖의 다항식에서 적당한 동차 성분을 뽑아 $F_k$를 대입하면 영이 아닌 다항식이 된다. 여기에 $\prod_i x_i(x_i-1)$과 $x_j-x_i$ 한 개를 곱하고 $\mathbb Q$의 무한성을 쓰면 비어 있지 않은 모든 열린집합에 이런 튜플의 상이 있다. `dense`와 `principal`은 각각 조밀성과 주 열린집합에 의한 국소화를 증명한다.

## 높이와 유한 자리

[IntegralHeight](Lean/Conductor/IntegralHeight.lean), [ProjectivePadding](Lean/Conductor/ProjectivePadding.lean), [SectionHeight](Lean/Conductor/SectionHeight.lean)에서 공약수가 $g>0$인 정수 벡터의 Mathlib 로그 높이를 $\log\max|z_i|-\log g$로 계산한다. 기약쌍에서 채운 단면족의 공약수와 실수 최대 노름을 계산하여 [GraphSections](Lean/Conductor/GraphSections.lean)의 두 공식을 얻는다. $L$을 밑점의 합, $A_0,A_\infty,A_1,B$를 순서대로 네 방향의 사영 초평면류라 쓰고, 같은 문자에 $h$를 붙여 사영 높이를 나타낸다.

$$
\sum_c h_{A_c}=3h_L-h_{\rm marked},\qquad
h_B=h_L-h_{\rm total}.
$$

[GraphComparison](Lean/Conductor/GraphComparison.lean)에서 아래 조합의 높이는 사영 높이들의 선형결합으로 정의했다. `schemeComparison`은 이 조합으로 오차 0, 제외 소수 집합 $\varnothing$인 비교를 증명한다.

$$
(n-1)L-\sum_c A_c-(n-2)B,\qquad
3L-(n-1)(3L-\sum_c A_c),\qquad L .
$$

[차트별 인자 계산](#표준-인자와-경계의-차트-계산)에서 이 세 조합의 계수를 확인했다. 특히 $E_c=L-A_c$, $E=\sum_cE_c$, $G=L-B-E$를 대입하면 첫 조합은 $-2L+(n-1)E+(n-2)G$이다. 두 조합의 합은 $L+(n-2)G$가 된다.

[GraphBoundary](Lean/Conductor/GraphBoundary.lean)에서 좌표 $i$만 바꿔 얻는 두 Segre 좌표를 $Y_+,Y_-$라 한다. 어떤 $i$에서 모든 이런 쌍이 $Y_+Y_-(Y_+-Y_-)=0$을 만족하면 경계에 속한다. 이 식은 지지집합을 판정한다. [GraphReduction](Lean/Conductor/GraphReduction.lean)은 전체 Segre 벡터를 원시 정수 벡터로 만들어 모든 소수에서 영이 아닌 환원점을 구하고, $I$의 정수환으로의 축약에 속한 모든 방정식이 환원 후 성립함을 증명한다. $x_i=a_i/b_i$가 기약이면 $b_iY_+=a_iY_-$가 성립한다. 적어도 한 쌍이 영벡터가 아니므로 경계 밖의 유리점에서 `reduction_marked_iff`는 접촉과 $p\mid a_i b_i(a_i-b_i)$인 $i$의 존재를 동치로 준다. 방향 벡터의 원래 식들이 동시에 사라지는 소수도 포함한다.

## 두 유한 표지점을 함께 덮는 차트

[GraphChart](Lean/Conductor/GraphChart.lean)에서 서로 다른 피벗 $i,j$를 택한다. 모든 밑점에서 $b$를 고르고 세 표지점에서 각각 $i$, 소행렬식에서 $(j,i)$를 택하며 나머지 인수는 $b$로 채운 Segre 좌표를 $Y_k$라 하자. $Y_k=1$로 정규화한다. 차트의 독립변수는 $t_i=z$, $t_j=r$, $t_a=e_a$ ($a\ne i,j$)이고 $e_i=0$, $e_j=1$이다.

$$
w_a=1+(z-1)r e_a,\qquad u_a=1+zr e_a,\qquad
x_a=zw_a,\qquad x_a-1=(z-1)u_a.
$$

네 방향에는 $w_a,1,u_a,e_a-e_b$를 넣고 같은 방식으로 단면을 채운다. 그 Segre 벡터를 $V(t)$라 하자. `affine_down`은 $F(x(t))=z^2(z-1)^2r\,V(t)$를, `chart_pivot`은 $V_k(t)=1$을 준다. $z$는 밑점의 $i$번째 좌표에서, $r$은 $u_j-w_j$에서, 나머지 $e_a$는 소행렬식 $(a,i)$에서 읽는다. 원래 열린집합에서는

$$
z=x_i,\qquad r=\frac{x_j-x_i}{x_i(x_i-1)},\qquad
e_a=\frac{x_a-x_i}{x_j-x_i}.
$$

[ChartRing](Lean/Conductor/ChartRing.lean)의 `same_equations`는 두 다항식 매개화의 동차 핵이 일치함을 증명한다. 양쪽에서 분모가 사라지지 않는 곳의 항등식을 다항식 항등식으로 옮겼다. `chart_kernel`은 각 동차 성분에 $Y_k$의 거듭제곱을 곱해 같은 차수로 맞춘다. `chartEquiv`는 다음 $\mathbb Q$-대수 동형이다.

$$
\mathbb Q[Y_\bullet]/(I+(Y_k-1))\simeq\mathbb Q[t_1,\ldots,t_n].
$$

[ChartJacobian](Lean/Conductor/ChartJacobian.lean)의 `boundary_support`와 `jacobian_det`는 다음을 준다. 야코비안 계산은 $\mathbb Z$ 위에서 하고 경계의 지지는 임의의 정역 위에서 확인했다.

$$
B_{\rm red}=z(z-1)\prod_{a\ne i}w_a u_a,\qquad
J=(z(z-1))^{n-1}r^{n-2},\qquad
J B_{\rm red}=r^{n-2}\prod_a x_a(x_a-1).
$$

마지막 식은 `log_identity`이다. $r=0$에서 $B_{\rm red}=z(z-1)$이다. 전체 차트에서의 소멸 아이디얼과 야코비안 판정은 [다음 절](#경계의-단순-정규-교차)에 정리했다.

## 전체 스킴의 차트 덮개

[ProjectiveFrame](Lean/Conductor/ProjectiveFrame.lean)은 동차 소 아이디얼의 몫환에서 분수체를 취해 임의의 스킴 점의 Segre 좌표를 정규화한다. 다항식 항등식은 피벗에서 동차화해 매개화의 열린 부분에서 모든 점으로 옮긴다. [GraphTensor](Lean/Conductor/GraphTensor.lean)의 `coordinatesAt_factor`는 네 방향과 각 밑좌표로 전체 Segre 좌표를 복원한다. [GraphFrames](Lean/Conductor/GraphFrames.lean)의 `directionsAt_proportional`은 한 방향의 원래 단면들이 영벡터가 아니면 그 방향의 좌표가 단면들의 비율로 정해짐을 보인다.

- [GraphFiniteCover](Lean/Conductor/GraphFiniteCover.lean)는 유한 대각선의 원상 전체에서 공통 피벗을 고른다. $0$ 위에서는 영이 아닌 영점 방향을, $1$ 위에서는 영이 아닌 $1$ 방향을 쓴다. 소행렬식 방향의 차이 관계가 해당 지표에서 영이 아닌 소행렬식 피벗을 준다. [GraphInversion](Lean/Conductor/GraphInversion.lean)은 모든 좌표에서 $[a:b]\mapsto[b:a]$를 적용할 때 동차 핵이 보존됨을 보이고 무한대 위의 다항식 차트를 얻는다. 두 차트 모두 [GraphAffineChart](Lean/Conductor/GraphAffineChart.lean)의 같은 스킴 동형 구성을 쓴다.
- 대각선 밖에서는 각 밑점에서 분자와 분모 중 영이 아닌 쪽을 독립적으로 고른다. [GraphMixedParametrization](Lean/Conductor/GraphMixedParametrization.lean)의 `mixed_equations`는 그 다항식 매개화의 동차 핵을 확인한다. [GraphMixedRing](Lean/Conductor/GraphMixedRing.lean)의 `mixedBaseEquiv`는 네 원래 방향 단면의 선택된 곱이 가역인 곳에서 그래프의 좌표환을 밑공간의 다항식환 국소화와 동일시한다. [GraphMixedChart](Lean/Conductor/GraphMixedChart.lean)의 `mem_mixedOpen`은 스킴 점이 해당 기본 열린집합에 들어가는 조건을 확인한다.
- [GraphMixedChart](Lean/Conductor/GraphMixedChart.lean)의 `schemeChart_cover`와 `smooth_toSpec`은 세 종류의 차트가 모든 스킴 점을 덮고 $W$가 $\mathbb Q$ 위에서 상대 차원 $n$으로 매끄러움을 증명한다. $n=100$에 적용된다.

## 경계의 단순 정규 교차

[NormalCrossings](Lean/Conductor/NormalCrossings.lean)와 [GraphCrossings](Lean/Conductor/GraphCrossings.lean)는 다음 야코비안 판정을 사용한다. 유한 차트와 역수 차트에서 $i$행에 $z(z-1)$, 나머지 행에 $w_a u_a$를 둔다. 혼합 차트에서는 $t_a(t_a-1)$을 쓴다. 행을 $i,j,\{a\ne i,j\}$ 순서로 놓으면 편미분 행렬이 삼각형이 된다. 각 행 $f_a$와 $\partial_a f_a$는 서로소다. 두 인수 $w_a,u_a$에는 $z w_a+(1-z)u_a=1$을 쓴다.

- `TriangularBoundary.squarefree`와 `radical`은 전체 곱 $B$가 제곱인수를 갖지 않고 $(B)$가 radical임을 보인다. 각 소 아이디얼 $\mathfrak p$에서 그 안에 들어가는 행만 남기고 나머지를 좌표변수로 바꾸면 행렬식이 $\mathfrak p$ 밖에 있다. 남기지 않은 인수들의 곱은 국소환의 단원이다. `CrossingsAt`은 이 분해와 행렬식 조건을 함께 요구한다.
- [GraphBoundaryChart](Lean/Conductor/GraphBoundaryChart.lean)는 세그레 좌표의 경계 3차식을 모든 스킴 점에서 판정한다. 혼합 차트에서는 선택한 피벗 $s$의 세제곱을 곱해 분모를 지운다. [GraphSNC](Lean/Conductor/GraphSNC.lean)의 `chartMap`은 $R=\mathbb Q[t_1,\ldots,t_n]_s$의 스펙트럼에서 $W$로 가는 열린 몰입이다. 앞의 두 차트에서는 $s=1$이다.
- `boundary_hasCrossingCharts`는 실제 `boundaryIdeal`의 닫힌 몰입의 상에 대해 `HasCrossingCharts`를 증명한다. 모든 점에서 열린 근방이 있고 그 근방의 축소 경계의 소멸 아이디얼은 $R$에서 $(B)$이다. $B$는 영인자가 아니며 위 야코비안 판정이 성립한다. 이 정리는 프로젝트에서 정의한 아핀 차트 판정으로 SNC 조건을 표현한다.

[JacobianEtale](Lean/Conductor/JacobianEtale.lean)의 `coordinateMap_etale`는 다항식 좌표변환을 관계식 $y_i(t)-X_i$로 발표하고 기본 열린집합의 국소화 발표와 합성한다. 행렬식이 가역인 곳에서 Mathlib의 에탈 조건을 얻는다. [GraphEtaleCrossings](Lean/Conductor/GraphEtaleCrossings.lean)의 `boundary_hasEtaleCrossingCharts`는 모든 점에 대해 그래프의 자리스키 열린 근방에서 $\mathbb Q$ 위의 에탈 사상을 구성한다. 근방의 축소 경계 지지는 이 사상으로 당긴 좌표 초평면들의 합집합이다.

## 표준 인자와 경계의 차트 계산

[GraphChartCoordinates](Lean/Conductor/GraphChartCoordinates.lean)의 `chartPull_ambient`와 `chartPull_base`는 같은 열린 몰입으로 당겨 온 세그레 좌표비가 아래 계산의 밑좌표 $[a_i:b_i]$임을 확인한다. $A$는 정규화된 밑좌표에서 선택한 세 표지 방향 단면의 곱, $M$은 선택한 소행렬식 단면이다. $B$는 위의 축소 경계 방정식이다. [GraphDivisor](Lean/Conductor/GraphDivisor.lean)의 `chart_divisor_equations`는 각 차트의 좌표환에서 다음 두 식을 증명한다. $\doteq$는 이 환의 단원을 곱한 차이까지 일치한다는 뜻이다.

$$
\prod_i a_i b_i(a_i-b_i)\doteq A^{n-1}B,\qquad
\det(b_i\partial_j a_i-a_i\partial_j b_i)_{i,j}\doteq A M^{n-2}.
$$

유한 차트에서는 $A=z(z-1)$, $M=z(z-1)r$이다. 역수 차트에서는 $a,b$ 교환으로 부호만 바뀐다. 혼합 차트에서는 $AM=s$가 단원이고 미분 행렬은 대각 원소가 $\pm1$이다. $x_i=a_i/b_i$이므로 위 행렬식을 $(\prod_i b_i)^2$으로 나눈 값이 $dx_1\wedge\cdots\wedge dx_n$의 차트 계수이다. 나눗셈은 함수체에서만 쓴다. [GraphDifferential](Lean/Conductor/GraphDifferential.lean)은 국소화 환 위의 켈러 미분 기저를 만들고 그 기저가 공통 함수체의 미분 기저로 옮겨짐을 증명한다. `genericVolume_eq_smul_chartBasis`는 최고차 외적의 계수가 위 계산에서 얻은 `volumeCoefficient`와 같음을 증명한다.

[GraphFunctionField](Lean/Conductor/GraphFunctionField.lean)의 `chartPull_embedding`은 모든 좌표환을 원래 매개화의 $\mathbb Q(x_1,\ldots,x_n)$에 단사로 넣는다. [GraphGenericFrame](Lean/Conductor/GraphGenericFrame.lean)의 `chartFactor_ratio`는 각 사영 인수의 피벗 비율을 계산한다. 일반점 $[x_i:1]$에서 선택한 밑좌표의 곱, 세 표지 방향의 곱, 소행렬식 단면을 $\ell,A_*,M_*$라 하면 $\prod b_i=\ell^{-1}$, $A=A_*\ell^{-3}$, $M=M_*\ell^{-1}$이다.

[GraphTransition](Lean/Conductor/GraphTransition.lean)은 다음 차트의 세그레 피벗이 가역인 기본 열린집합에서 각 인수의 비율이 가역임을 확인한다. 이 열린집합은 두 차트의 교집합을 포함한다. 정수 지수 $(l,a,m)$에 대한 전이함수는 $\ell^l A_*^a M_*^m$의 차트 간 비율이며, 세 차트에서 합성 법칙을 만족한다. [GraphCartier](Lean/Conductor/GraphCartier.lean)의 `Presents`는 국소 계수에 이 피벗 단항식과 **차트 좌표환의 단원**을 곱해 공통 유리함수를 얻는 조건이다.

| 차트 계수 | 지수 $(l,a,m)$ | 공통 유리함수 |
|---|---|---|
| 표준 미분형식의 계수 | $(n-1,-1,-(n-2))$ | $1$ |
| 축소 경계 $B$ | $(3-3(n-1),n-1,0)$ | $\prod_i x_i(x_i-1)$ |
| 두 계수의 곱 | $(1-2(n-2),n-2,-(n-2))$ | $\prod_i x_i(x_i-1)$ |

[GraphLogCanonical](Lean/Conductor/GraphLogCanonical.lean)의 `log_presentation`, `logWeight_formula`, `log_height`는 마지막 행을 증명하고 그 지수로 합친 사영 높이가 기존 `canonicalHeight + boundaryHeight`와 같음을 보인다. $G=\sum_c A_c-2L-B_{\rm minor}$로 쓰면 $K_W+D\sim L+(n-2)G$의 계수이다. 여기서 $B_{\rm minor}$는 네 번째 사영 초평면류이다. `log_differential_presentation`은 $dx_1\wedge\cdots\wedge dx_n/\prod_i x_i(x_i-1)$에 경계 방정식을 곱해 로그 표준 인자의 사영 가중치를 확인한다. `canonical_transition`은 표준 미분형식의 기저 변환이 사영 전이함수에 두 차트의 단원 비율을 곱한 것임을 보인다. [Checks.lean](Lean/Checks.lean)에서 $n=100$을 대입하면 세 지수가 $(-195,98,-98)$임을 확인한다.

[GraphBig](Lean/Conductor/GraphBig.lean)의 `base_big_by_ratios`는 $L$의 1차 단면 $1,x_1,\ldots,x_n$이 모든 피벗에서 정칙임을 확인한다. 그 비율들은 대수적으로 독립이고 함수체를 생성한다. `chartEmbedding_generates`는 각 차트 좌표환의 상을 포함하는 부분체가 이 함수체 전체임을 보인다. `BigByRatios`는 이 구체적인 충분조건을 표현한다.

## 유리점 높이와 정수 모형

- [GraphPointHeight](Lean/Conductor/GraphPointHeight.lean)는 실제 유리점 사상에서 피벗별 좌표비를 읽는다. 각 사영 인수의 `Projectivization` 점이 피벗과 무관함을 증명하고, 밑좌표가 $[1:0]$일 때의 높이 0까지 포함해 `ProjectiveWeight.height_fromPivot`으로 기존 높이와 대조했다.
- [GraphIntegralModel](Lean/Conductor/GraphIntegralModel.lean)은 동차 아이디얼을 $\mathbb Z$로 축약해 하나의 사영 모형을 고정하고 `integral_proper`를 증명한다. 원시 정수 세그레 좌표는 `Proj.fromOfGlobalSections`를 통해 $\operatorname{Spec}\mathbb Z$ 위의 단면을 준다. [GraphIntegralContact](Lean/Conductor/GraphIntegralContact.lean)의 `contact_on_integralScheme`은 모든 소수에서 이 단면의 경계 접촉을 기존 소수 집합과 동일시한다.
- [GraphIntegralCharts](Lean/Conductor/GraphIntegralCharts.lean)는 사영 차트의 0차 부분환에서 계수의 $\mathbb Z\to\mathbb Q$ 변경이 영이 아닌 정수들에 대한 국소화라고 증명한다. [GraphGenericFiber](Lean/Conductor/GraphGenericFiber.lean)의 `genericFiber_pullback`와 `genericBoundary_pullback`은 정수 모형과 경계의 일반 섬유를 기존 그래프와 축소 경계에 각각 대응시킨다. 같은 모듈에서 정수 단면의 유일성과 차트에서 당겨 온 경계 이상층이 영인자가 아닌 원소 하나로 생성됨을 증명했다.
- [GraphSchemeTruncation](Lean/Conductor/GraphSchemeTruncation.lean)의 `integralTruncation_iff`는 이렇게 평가한 높이와 실제 정수 모형의 접촉으로 쓴 부등식을 기존 절단 부등식과 연결한다. 유한한 소수 집합 $S$를 빼는 비용은 $\sum_{p\in S}\log p$로 통제한다. `conductorAsymptotic_of_integral_and_formulas`는 이 결론을 입력으로 받는다.

## 전역 선다발과 두 사영 높이의 차

[GraphGenericPoint](Lean/Conductor/GraphGenericPoint.lean)의 `chartEmbedding_glues`는 두 피벗의 곱을 가역화한 Proj 기본 열린집합에서 분수의 평가를 비교한다. 각 차트의 환 준동형 $\rho_i:R_i\hookrightarrow K$는 같은 사상 $\operatorname{Spec}K\to W$를 유도한다. [CartierAtlas](Lean/Conductor/CartierAtlas.lean)에서는 이 사상이 두 차트의 섬유곱으로 올라가고, 그 섬유곱 위의 정칙함수를 일반점에서 읽는 사상이 단사임을 증명했다. 따라서 두 차트의 정칙함수 사이에서 함수체로 확인한 곱셈 등식은 실제 교집합과 그 임의의 당김에서도 성립한다.

[CartierSystem](Lean/Conductor/CartierSystem.lean)은 유한 단면족 $(s_c)_c$와 차트별 피벗 $p_i$를 쓴다. $a_{ic}=s_c/s_{p_i}$가 $R_i$에 있고 $a_{i,p_i}=1$이다. 교집합에서 $a_{i,p_j}a_{jc}=a_{ic}$이므로 전이함수 $a_{i,p_j}$의 역원은 $a_{j,p_i}$다. `changeFrame_cocycle`과 `changeFrame_pull`은 세 차트에서의 합성과 당김을 증명한다. 이 자료로 선다발과 생성 단면을 표시한다. 유리점 사상 $P$의 차트를 바꾸면 좌표 벡터가 영이 아닌 배수만큼 바뀐다. `point_eq`는 모든 $P:\operatorname{Spec}\mathbb Q\to W$에서 같은 사영점을 얻는다는 정리다.

[CartierHeight](Lean/Conductor/CartierHeight.lean)의 `Presentation`은 이런 선다발의 정수 거듭제곱을 텐서곱한다. 차트별 생성원 $g_i$에 대해 유리 단면 $s$가 전역 정칙일 조건은 모든 $s/g_i$가 $\rho_i(R_i)$에 속하는 것이다. `section_glues`는 이 국소 계수들이 전이함수로 연결됨을 보인다. [GraphCartierHeight](Lean/Conductor/GraphCartierHeight.lean)에서 그래프의 생성원은 기존 `ProjectiveWeight.pivot`과 일치한다. `base_bundle_big`은 위의 단면 비율 증명을 전역 단면에 적용한다.

[LogCanonicalBundle](Lean/Conductor/LogCanonicalBundle.lean)은 $K_W+D$를 유리 최고차 미분형식 $\omega$ 하나로 식별한다. 차트에서 경계 이상층을 생성하는 영인자가 아닌 원소를 $f_i$, 정칙 켈러 미분의 기저를 $b_{ia}$라 쓰면 다음이 성립한다.

$$
\rho_i(f_i)g_i\rho_i(u_i)\,\omega=\bigwedge_a b_{ia},\qquad
u_i\in R_i^\times,\qquad
\omega=\frac{\bigwedge_a dx_a}{\prod_a x_a(x_a-1)}.
$$

우변은 정칙 기저를 함수체에 옮긴 뒤 취한 외적이다. `log_bundle_isLogCanonical`은 같은 $\omega\ne0$가 모든 차트에서 이 식을 만족함을 증명한다. 따라서 생성원 $g_i$를 $g_i\omega$로 보내면 각 차트에서 경계를 따라 단순극을 허용한 최고차 미분형식의 생성원을 얻는다.

[CartierDifference](Lean/Conductor/CartierDifference.lean)는 지수 $m_d$를 $m_d^+-m_d^-$로 나눈다. 양쪽에서 각 단면족을 $m_d^\pm$번 반복해 모든 곱단면을 취한다. 빈 곱의 단면은 $1$이다. `difference_frame`, `difference_transition`, `difference_section`은 두 선다발의 차로 바꿔도 생성원과 전이함수, 전역 단면의 접합이 보존됨을 증명한다. Mathlib의 `Height.logHeight_fun_prod_eq`로 모든 유리점에 대해

$$
h_+(P)-h_-(P)=\sum_d m_d h_d(P)
$$

를 얻는다. `ProjectiveWeight.difference_height`는 이 차를 기존 `evaluatedHeight`와 연결한다. 이 경로에서는 선다발을 카르티에 자료로 다룬다. 일반 Picard 군이나 임의의 두 Weil 높이의 유계차 정리는 사용하지 않는다.

## Theorem A의 유리점 특수화

[OpenAI 원문 (1.1), p. 2](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf#page=2)의 정리와 바로 아래의 사영 높이 지정 방식을 대조했다. PDF의 SHA-256은 [문헌 색인](https://github.com/KeunyoungJ/Conductor_counting/blob/ec358739912ccc99c1b8b6fbd8a9a8c70b84519c/Reference/README.md)에 기록한 `b99aba8023154463ba36b3dbecee71ec1e15b29153bfe9ed57015be5e3622e7a`와 일치한다.

[VojtaInput](Lean/Conductor/VojtaInput.lean)의 `OpenAITheoremA`는 외부 정리에서 필요한 부분을 명제로 정의한다. 기초체와 점의 체는 $\mathbb Q$, 차수 상한은 $1$, $S=S_0=\{\infty\}$, $\epsilon$은 양의 유리수다. 판별식 항은 $\log 1=0$이다. 유한한 유리 차트 덮개, 두 사영 높이의 차로 표시한 두 선다발, 1차 단면으로 bigness를 확인하는 경우로 한정한다. 진닫힌 예외집합과 양의 정수 상수를 점과 정수 단면보다 먼저 고정한다. 유효 계산이나 임의의 상수를 지정하는 결론을 요구하지 않는다.

[GraphVojta](Lean/Conductor/GraphVojta.lean)의 `vojtaPair`, `vojtaModel`, `log_difference_isLogCanonical`, `base_difference_big`이 이 입력의 기하학적 조건을 충족한다. `vojta_inequality`는 그래프의 모든 유리점 사상에 대한 부등식이다. `integralTruncation_of_theoremA`는 유리 표시에서 정수 단면을 공급하고 유한 접촉 집합을 정확히 식별한다. `truncated100_of_theoremA`에서 $n=100$, $\epsilon=10^{-4}$을 대입한다. [주정리](Lean/Conductor/GlobalReduction.lean)의 `conductorAsymptotic_of_theoremA_and_formulas`는 이 결과와 세 국소 산술 입력을 사용한다. 외부 정리 자체의 증명은 Lean 검사 범위에 포함되지 않는다.
