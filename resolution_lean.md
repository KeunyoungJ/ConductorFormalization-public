# Mathlib과 Resolution Lean의 대수기하 사용 범위

기본 Conductor 빌드는 Mathlib을 사용한다. Resolution Lean의 블로업 차트와의 호환성은 아래 별도 검사에서 확인한다. OpenAI Theorem A의 의존 범위는 [문헌 목록](REFERENCES.md)에 있다.

## Mathlib에서 가져온 도구

- Mathlib의 `Proj.basicOpenIsoSpec`과 `Proj.basicOpenIsoAway`로 사영 기본 열린집합과 동차 국소화의 0차 부분을 연결한다. [ProjectiveChart](Lean/Conductor/ProjectiveChart.lean)는 피벗을 1로 보내는 대입을 그 환 위에 정의하고, 그래프에 속하는 조건을 대입의 핵으로 표현한다.
- [GraphAffineChart](Lean/Conductor/GraphAffineChart.lean)는 Mathlib의 소멸 아이디얼 층과 닫힌 부분스킴의 아핀 덮개를 쓴다. `affineChartIso`는 공통 피벗 열린집합을 실제 다항식환의 스펙트럼과 동형으로 만든다. `smooth_affineChart`는 Mathlib의 아핀 공간 매끄러움에서 구조 사상의 상대 차원 $n$을 얻는다. `exists_openChart_lift`가 모든 `OpenTuple`의 올림이 이 열린집합들에 들어감을 보인다. [GraphMixedChart](Lean/Conductor/GraphMixedChart.lean)는 같은 Mathlib의 아핀 국소화와 매끄러움 API로 전체 덮개를 완성한다. [전체 스킴의 차트 덮개](graph_model.md#전체-스킴의-차트-덮개)
- [GraphRationalPoint](Lean/Conductor/GraphRationalPoint.lean)는 비영 사영 좌표를 피벗으로 골라 유리 표시를 실제 스킴 사상 `Spec ℚ ⟶ scheme n`으로 옮긴다. Mathlib의 닫힌 몰입 보편성과 `Spec`의 충실충만성을 사용한다.
- [SmallTorsion](Lean/Conductor/SmallTorsion.lean)의 `three_torsion_root`는 Mathlib의 `addX_self_of_Y_ne`와 `den_duplication_eq_zero_iff`를 사용한다. 두 배점의 기울기와 원래 곡선식을 수동으로 전개하던 증명을 줄였다.

## Resolution Lean의 재사용과 검증

[resolutionorg/hironaka의 고정 커밋](https://github.com/resolutionorg/hironaka/commit/044d89c9455859446fc5e986667319f910e15f4b)은 Lean 4.35.0을 쓴다. [4.36 호환 패치](hironaka-4.36.patch)는 스칼라 탑의 타입 인수를 명시하고, 다음 합성에서 이미 제공되는 properness의 보조 선언을 제거한다. 두 수정은 원래 명제를 유지한다.

[ResolutionChecks](Lean/ResolutionChecks.lean)에서 `blowUp.isBlowUp`과 `blowUp.iUnion_range_chart_of_span_eq`의 공리를 검사했다. `CoordinateSubspace.chartSubst_X`로 좌표 원점의 블로업 차트가 기존 `normalMap`과 일치함을 보였다. `smoothOfRelativeDimension_modelBlowUp`으로 첫 중심의 모형과 접선 방향이 하나인 두 번째 중심의 모형이 매끄럽다는 정리도 확인했다. 이것은 원고의 두 중심에 쓰이는 아핀 모형이다. 전역 사영 그래프를 두 순차 블로업과 동일시하는 명제는 아직 남아 있다.

[검증 스크립트](scripts/check_resolution.py)는 위 고정 판본의 소스에서 필요한 모듈의 의존 관계를 읽고, 호환 패치를 작업 디렉터리 안의 복사본에 적용해 현재 Mathlib과 함께 빌드한다. Resolution Lean의 전체 패키지 대신 이 검사에 필요한 34개 모듈을 빌드한다. 저장소 루트에서 다음과 같이 실행한다. `HIRONAKA_SOURCE`는 위 고정 판본의 소스 디렉터리이다.

```sh
lake build
lake env python3 scripts/check_resolution.py "$HIRONAKA_SOURCE"
```
