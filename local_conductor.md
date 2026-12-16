# 국소 도체와 밀도 설계

2026-12-15 · [영문 v2 §§3–4.3](https://github.com/KeunyoungJ/Conductor_counting/blob/ec358739912ccc99c1b8b6fbd8a9a8c70b84519c/manuscript/Eng/vojta_conductor_audit_v2.tex) · RES-044, RP-298–300 · [문헌 및 확인 범위](https://github.com/KeunyoungJ/Conductor_counting/blob/ec358739912ccc99c1b8b6fbd8a9a8c70b84519c/Reference/README.md#2026년-12월-15일-lean-국소-도체-설계)

영문 v2의 `ConductorAsymptotic h`와 현 원고의 목표 `ConductorAsymptoticWithError h`는 같은 도체 계수와 Euler 곱 상수를 쓴다. 유리 동형류마다 원시 단축식을 하나 정해 $N_E<X$를 센다. `h : ArithmeticInputs`는 모든 소수의 국소 산술 명제에 대한 증명이다. `conductorAsymptotic_of_estimates`는 `h`와 `Estimates h bound`로 영문 v2의 점근식을 얻는다. 저널 정리는 Lean 명제의 전제로 둔다. [Lean 진술](Lean/Conductor/Density.lean)

## 국소 도체

[LocalExponent](Lean/Conductor/LocalExponent.lean)에서 $K=\mathbb Q_p$로 놓는다. $p=2$이면 $\ell=3$, 그 밖에는 $\ell=2$이다. `divisionField`는 대수적 폐포에서 $\ell P=0$인 영점 이외의 점들의 $x,y$ 좌표를 모두 첨가한 $L=K(E[\ell])$이다. `lowerGroup`은 $\mathcal O_L$의 모든 원소에 대해 $\sigma x-x\in\mathfrak m_L^{i+1}$인 자기동형의 집합 $G_i$이다. 정수환은 정수적 폐포로, 유일한 극대 아이디얼은 Jacobson 근기로 표현한다.

`IsSwan p W s`는 유한 차원성, $g_0>0$, 각 고정점 수가 $\ell^{d_i}$ 꼴이고 $d_i\le2$라는 조건과 함께 충분히 큰 모든 $n$에 대해 다음 등식을 요구한다. $g_i=\# G_i$이고 $d_i=\dim E[\ell]^{G_i}$이다.

$$
\sum_{i=1}^{n}g_i(2-d_i)=g_0s .
$$

고정점 수에는 무한원점도 들어간다. 이 등식으로 정수 나눗셈의 내림을 피하고 `IsSwan.unique`를 증명했다. `HasExponent`는 비특이식의 모든 최소식에서 좋은 축소면 $0$, 곱셈적이면 $1$, 가법적이면 $2+s$를 요구한다. 두 최소식의 판별식 값이 같으므로 두 변수변환의 스케일의 값도 같고 $c_4$의 값도 같다. `minimal_reduction_iff`가 축소형의 독립성을 증명한다. `hasExponent_of_swan`과 `HasExponent.unique`가 Swan 항의 존재에서 국소 지수의 존재와 유일성을 준다. 특이식의 함수값은 편의상 $0$으로 연장하고 계수와 측도에서 특이식을 제외한다.

### 외부 입력의 경계

| 명제 | 필요한 내용과 확인 범위 |
| --- | --- |
| `OggFormula p` | 최소식에서 $g_0(\delta+1-m)=g_0t+S$인 양의 자연수 $m$이 존재한다. $\delta$는 최소판별식 지수, $t$는 축소형이 정하는 tame 항, $S$는 Swan 분자이다. [ConductorFormulas](Lean/Conductor/ConductorFormulas.lean)에서 이 등식으로 `ArithmeticInput.swanExists`와 `ArithmeticInput.oggSaito`를 유도했다. |
| `BrumerKramerBound p` | $g_0t+S\le g_0 B_p$는 Brumer–Kramer 정리 6.2의 $g=e_K=1$ 특수화이다. $d=\lfloor2/(p-1)\rfloor\le2$이므로 $\lambda_p(d)=p\lfloor d/p\rfloor$이다. `conductorBound`를 Lean에서 계산해 $p=2,3,\ge5$ 순서로 상한 $8,5,2$를 얻었다. |
| `StabilityInput p` | Česnavičius–Imai Proposition 3.2(iv)에서 각 비특이 정수 단축식 주변의 도체 지수가 일정하다는 결론만 쓴다. 정확한 합동류와 가측성 증명에 사용한다. 전역 도체의 구성에는 필요하지 않다. |

### Swan 분자의 유한성과 정수성

1. [SmallTorsion](Lean/Conductor/SmallTorsion.lean)에서 $\ell=2$는 3차식 $\Psi_2^2$, $\ell=3$은 4차식 $\Psi_3$을 쓴다. 후자는 $2P=-P$에서 덧셈 공식의 분모를 없애 얻는다. 두 경우 모두 한 $x$ 위에 최대 두 점이 있고 무한원점을 포함해 $\#E[\ell]<\ell^3$이다. [DivisionField](Lean/Conductor/DivisionField.lean)는 두 좌표의 유한성과 대수적 폐포의 자기매장에 대한 안정성으로 분할체가 유한 갈루아임을 증명한다. 고정점은 $\ell$로 소멸하는 유한 부분군이므로 크기는 $\ell^d$이고 위의 상계로 $d\le2$이다. `fixedTorsion_log`가 자연수 로그가 정확히 $d$를 돌려줌을 보인다.
2. [TorsionRoots](Lean/Conductor/TorsionRoots.lean)에서 비특이식에 대해 두 다항식의 분리성을 증명한다. $P_2=\Psi_2^2$라 쓰면 $\Psi_3'=3P_2$이고 $(P_2')^2=(48X+4b_2)P_2-16\Psi_3$이다. $P_2$의 근에서 $P_2'$가 사라지면 곡선의 두 편미분이 사라진다. 그러므로 두 다항식에 공통근이 없고 $\Psi_3$에도 중근이 없다. 모든 근에서 실제 분할점을 얻는다. [SwanSum](Lean/Conductor/SwanSum.lean)의 `torsion_descends`가 두 좌표를 분할체로 내린다. 서로 다른 $x$의 개수가 $\ell$보다 크므로 자명한 분기군의 고정점 수는 정확히 $\ell^2$이다.
3. [LowerGroups](Lean/Conductor/LowerGroups.lean)에서 정수환의 Noether 성질과 Krull 교차 정리를 쓴다. 모든 $G_i$에 속하는 자기동형은 정수환을 원소별로 고정하며 따라서 그 분수체에서도 항등이다. 유한한 자기동형군과 하부 분기군의 감소성으로 충분히 큰 $i$에서 $G_i=\{1\}$이다. `swanTerm_eventually_zero`와 `swanNumerator_stable`은 $S=\sum_{i\ge1}g_i(2-d_i)$가 실제 유한합이고 부분합과 일치함을 보인다. `swanExists_iff_dvd`는 Swan 정수의 존재를 $g_0\mid S$와 동치로 만든다.
4. [ConductorFormulas](Lean/Conductor/ConductorFormulas.lean)에서 `swan_integral_of_ogg`는 $g_0(\delta+1-m)=g_0t+S$에서 나눗셈 없이 $g_0\mid S$를 얻는다. $m$은 기하적 특수섬유의 성분을 중복도 없이 센 수이며 Lean 진술에는 양의 정수라는 성질만 남겼다. `exponent_le_scaled`는 `HasExponent p W f`에서 $g_0 f\le g_0t+S$를 준다. 좋은 축소와 곱셈적 축소에서는 $S\ge0$만 쓰고 가법적 축소에서는 등식을 얻는다. $g_0>0$을 소거하여 $f\le\delta$와 $f\le B_p$를 얻는다. `arithmeticInput_of_formulas`가 기존 인터페이스를 채운다.

[문헌 대조](https://github.com/KeunyoungJ/Conductor_counting/blob/ec358739912ccc99c1b8b6fbd8a9a8c70b84519c/Reference/README.md#2026년-12월-15일-lean-국소-도체-설계)에서 Brumer–Kramer (2.3), (6.1)의 유한 분할점 공식과 Ogg–Saito 등식을 결합했다. Barrios 외의 출판본 §2, p. 4에서 대조한 이 등식은 이전의 $f\le\delta$보다 강하다. 이 외부 입력과 Brumer–Kramer 상한 및 국소 상수성은 Lean 정리의 전제이다. `lowerGroup`의 정수환 및 Jacobson 근기 표기와 유한 분할점 표현이 출판된 국소체 공식의 특수화라는 대응까지 이 입력에 포함한다. 국소체의 일반 도체 이론 전체를 Lean에서 재구성하지 않았다.

### 전역 도체

[GlobalConductor](Lean/Conductor/GlobalConductor.lean)의 `localIndex_le`는 Ogg–Saito와 [`valuation_Δ_sub_minimal`](Lean/Conductor/LocalReduction.lean)을 합쳐 $f_p\le v_p(-16F)$를 준다. 따라서 $N_E$는 $|-16F|$의 소인수에 대한 유한 곱으로 정의할 수 있다. `conductor_factorization`은 모든 소수에서 $v_p(N_E)=f_p$를 증명한다. `localIndex_tame`은 $p\ge5$에서 이미 증명한 최소성과 축소형 판정에 $f_p\le2$를 적용해 v2의 식 `eq:tame`을 얻는다. `conductor_dvd`와 `sq_dvd_conductor`가 기존 주정리의 `hd`와 `hAdd`를 공급한다.

## 고정된 지수의 합동 판정

[LocalStrata](Lean/Conductor/LocalStrata.lean)의 `stratum p h k`는 $\mathbb Z_p^2$에서 $p$-원시이고 $\Delta=-16F\ne0$이며 $v_p(\Delta)=k+f_p$인 집합이다. `ratio_eq_iff_strata`는 원시 비특이 정수 쌍과 $q>0$에 대해 모든 소수에서 해당 집합에 들어가는 조건과 $q_E=q$가 동치임을 보인다. $q=0$은 `fiber_zero`로 따로 처리한다.

1. 비특이점 $x$에서는 국소 지수를 고정하는 정밀도, $6$, $v_p(\Delta(x))+1$의 최댓값으로 원시성, 도체 지수, 판별식 지수를 함께 고정한다.
2. 특이점에서는 $k+B_p+1$자리까지 판별식이 사라지는 근방을 쓴다. $B_p$는 위 상한이다. 목표 집합의 점은 $v_p(\Delta)\le k+B_p$라서 그 근방에 없다.
3. 각 근방은 열린 합동류다. $\mathbb Z_p^2$ 전체의 콤팩트성으로 유한 부분덮개를 뽑아 정밀도의 최댓값을 취한다. `stratum_residues`는 어떤 $n=n(p,k)$와 유한한 $S\subseteq(\mathbb Z/p^n)^2$에 대해 소속 조건이 $S$로 환원됨을 증명한다.

이로써 Cowan §4 Tables 4.1–4.3에서 v2가 사용하는 판정을 출판된 일반 정리와 Lean 유도로 확보한다. $2,3$에서 표의 행별 분류, 최소 정밀도, 명시적 비율을 전제하지 않는다. `stratum_residues`는 존재 정리이므로 실제 표를 출력하는 알고리즘은 제공하지 않는다. [검사 예제](Lean/Checks.lean)는 $(A,B)=(0,16)$에서 $(u,r,s,t)=(2,0,0,4)$를, $(-27,783)$에서 $(3,3,0,0)$을 적용한다. 바뀐 식의 판별식은 각각 $-27,-496$으로 해당 소수의 단위이고 입력 아래 도체 지수는 모두 $0$이다.

## 국소 밀도와 부피의 형식화

국소 산술과 국소 상수성에는 위 외부 입력을 사용한다.

| 원고 | Lean에서 확인한 내용 |
| --- | --- |
| §4.1 국소 측도 | `haarProbability_residues`는 $\mathbb Z_p^2$의 질량을 1로 두고 $S\bmod p^n$의 질량을 $\#S/p^{2n}$으로 계산한다. 두 좌표의 정규화된 Haar 측도의 곱을 이용한다. 특이집합은 각 세로 단면에 점이 최대 두 개라 영측도다. `hasSum_localDensity`는 disjoint 층의 전체 질량이 $1-p^{-10}$임을 보인다. [ResidueMeasure](Lean/Conductor/ResidueMeasure.lean) |
| §4.1 Lemma 4.1 | $p\ge5$에서 $p\mid q_E$이면 $p^2\mid F$이고, $F=0\bmod p^2$인 합동류는 최대 $3p^2$개다. $k\ge1$의 단위 $A$ 부분은 $p^{2k}$ 기준 비율이 최대 $2p^{-k-1}$이다. 가법적 부분에서 두 항이 각각 사라지면 필요한 계수 자리 수의 합이 $m-1$ 이상이다. 상쇄되는 경우 $v_p(A)=2,v_p(B)=3$임을 증명했다. $p=2,3$에서는 $p^{k-v_p(16)}\mid F$와 제곱근의 합동 조건을 정리했다. [CongruenceCover](Lean/Conductor/CongruenceCover.lean) |
| §4.3 유한 소수 절단 | `finite_strata_residues`는 임의의 유한 소수 집합에서 $k=v_p(q)$의 정확한 국소 조건들을 하나의 합동류 집합으로 모은다. 정수 계수 쌍의 소속 조건과 비율 $\prod_{p\in P}\mu_p(v_p(q))$를 함께 증명했다. [ResidueCRT](Lean/Conductor/ResidueCRT.lean) |
| §4.2 부피 | `realRegion_volume_lt_top`과 `realVolume_pos`로 $0<V_\infty<\infty$를 증명했다. $a<-1$에서 세로 단면 길이를 $(-a)^{-3/2}$로 제어했다. `realVolume_discriminantRegion`은 양의 절단 $Y$에서 높이 제한 전 부피가 $V_\infty Y^{5/6}$임을 증명한다. [RealVolume](Lean/Conductor/RealVolume.lean) |

위의 `arithmeticInput_of_formulas`로 Swan 항을 연결했다. Cowan의 표나 행별 밀도는 가정에 들어가지 않는다.

### 균일한 덮개와 합산

1. [ScaledResidues](Lean/Conductor/ScaledResidues.lean)에서 가법적 부분을 두 항의 개별 소멸과 상쇄로 나눠 센다. 상쇄 시 소수 거듭제곱을 제거한 뒤 남은 제곱근을 세며, 두 좌표를 공통 모듈러스로 올리는 인수도 반영한다. 큰 지수에서 가능한 $(v_p(A),v_p(B))$는 $p=2$에서 $(0,1),(2,4)$이고 $p=3$에서 $(1,0),(3,3)$이다. `exists_tame_cover`는 비율 $5p^{-k-1}$ 이하, `exists_wild_cover`는 $p^{17}p^{-k}$ 이하의 덮개를 준다. $k=1$인 tame 덮개는 $p^2\mid F$인 합동류 전체를 쓴다.
2. [UniformCover](Lean/Conductor/UniformCover.lean)와 [CoverSummability](Lean/Conductor/CoverSummability.lean)는 모든 $r\ge1$에서 $r\mid q_E$를 덮는 $r^2$ 합동류와 비율 $b(r)$을 구성하고, 서로소 곱에 대한 곱셈성과 $0<\sigma<1$에서 $\sum_r r^\sigma b(r)$의 수렴을 증명한다. [CoverDensity](Lean/Conductor/CoverDensity.lean)는 $p$-원시인 유한 합동류에 전역 원시 정수 모델을 잡고, 정확한 층의 Haar 질량도 덮개 비율 이하임을 증명한다.
3. [LocalEuler](Lean/Conductor/LocalEuler.lean)는 각 국소 급수와 Euler 곱의 수렴 및 양성을, [EulerMass](Lean/Conductor/EulerMass.lean)는 유한 소수 지지에서의 곱 전개와 가합 우세함수로 v2 식 `eq:mass`를 증명한다. $k=0$인 국소 질량으로 나누지 않으므로 해당 질량이 $0$이어도 전개가 유효하다. [AxisCount](Lean/Conductor/AxisCount.lean)는 $r$을 고정한 뒤 부호와 계수의 소인수 지수를 세어 두 예외족의 $O_\epsilon(X^{1/2+\epsilon})$을 얻는다.

### 전역 추정으로의 연결

`conductorAsymptotic_of_theoremA_and_formulas`는 `OggFormula`, `BrumerKramerBound`, `StabilityInput`과 [OpenAI Theorem A의 유리점 특수화](graph_model.md#theorem-a의-유리점-특수화)에서 주정리를 증명한다. [사영 그래프](Lean/Conductor/GraphVojta.lean)에 대한 절단 부등식을 Lean에서 유도한다. 격자점 오차, 큰 비율, 고정 비율 극한을 포함한 높이 상자 안의 추정은 `verifiedBoxEstimates`로 연결된다. [전역 형식화의 범위](global_reduction.md) · [최종 조건부 정리](Lean/Conductor/GlobalReduction.lean)

검증 명령과 공개 정리 수는 [형식화 기록](formalization_readme.md#build-and-verification)에 있다.
