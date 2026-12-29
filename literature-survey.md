# 선행연구 조사 (2026-12)

여섯 아이디어 각각에는 가까운 선행연구가 있다. 아래 조사는 비교 대상을 정하기 위한 것으로, 이 조합의 최초성은 확인하지 않았다.

| 아이디어 | 가장 가까운 선행연구 | 겹치는 정도 |
| --- | --- | --- |
| 1. 명제 = 확률 공간의 점 | Logical Induction(2016), 확률 논리 | 높음 |
| 2. 공리 = 벡터, 조합 = 합 | Order Embeddings(2016), 부분공간 임베딩(2025), 잠재공간 추론(2019) | 중간: 합 대신 포함·교집합을 씀 |
| 3. 벡터 조합으로 목표 도달 | 잠재공간 추론(2019), 전제 선택 임베딩 | 중간: 탐색 길잡이로만 쓰임 |
| 4. 강화학습으로 공식 활용 | AlphaProof(2024), HTPS(2022), Seed-Prover(2025) | 매우 높음: 현재 주류 |
| 5. 1차원을 넘는 증명 | 증명망(1987), 깊은 추론, 퍼스의 존재 그래프, AlphaGeometry | 높음: 이론은 있으나 AI 탐색과의 결합은 적음 |
| 6. 확산 모델로 증명 초안 | Diffusion-Proof(2026), Pythagoras-Prover-Diffusion(2026) | 중간: 단어(토큰) 단위 확산만 있음 |

참고로 Lean 증명은 겉보기와 달리 1차원이 아니다. 전술(tactic)은 여러 하위 목표의 트리를 다루고, 최종 증명 항은 트리나 DAG(방향 비순환 그래프) 구조다.

## 1. 명제를 확률 공간의 점으로

수학 명제에 확률을 매기는 연구는 "논리적 불확실성" 분야로 자리 잡았다.

- [Logical Induction](https://arxiv.org/abs/1609.03543) (Garrabrant 외, 2016): 수학 명제마다 확률을 매기고, 증명이 쌓일수록 그 확률이 참값으로 수렴하는 알고리즘.
- [A Formal Approach to the Problem of Logical Non-Omniscience](https://arxiv.org/abs/1707.08747) (2017)
- 확률 논리, 마르코프 논리 네트워크

확률 공간에서 명제는 보통 "점"이 아니라 "사건(집합)"이다. A가 B를 함의한다는 것은 A의 집합이 B의 집합에 포함된다는 뜻이므로, 영역으로 표현하는 편이 논리 구조를 더 잘 담는다.

## 2–3. 공리를 벡터로, 조합을 합으로

대부분의 연구는 "합" 대신 "포함"이나 "교집합"을 연산으로 쓴다. 단순한 합은 교환법칙 때문에 순서와 구조가 사라지고, 같은 공리를 두 번 더하면 값이 달라진다(논리에서 A와 A를 합쳐도 A다).

| 연구 | 연도 | 연산 방식 |
| --- | --- | --- |
| [Native Logical and Hierarchical Representations with Subspace Embeddings](https://arxiv.org/html/2508.16687v1) | 2025 | 개념 = 부분공간, 그리고 = 교집합, 또는 = 합, 부정 = 직교여공간 |
| [Mathematical Reasoning in Latent Space](https://arxiv.org/abs/1909.11851) (Lee, Szegedy 외) | 2019 | 수식 변형을 잠재 벡터 공간 안에서 여러 단계 수행 |
| [Order-Embeddings of Images and Language](https://arxiv.org/abs/1511.06361) (Vendrov 외) | 2016 | 함의 관계 = 벡터의 좌표별 크기 순서 |
| [Premise Selection by Deep Graph Embedding](https://arxiv.org/abs/1709.09994) (FormulaNet) | 2017 | 수식 그래프를 벡터로 바꿔 쓸 공리·정리를 고름 |
| [Graph Representations for Higher-Order Logic and Theorem Proving](https://arxiv.org/abs/1905.10006) (HOList) | 2019 | 같은 방식, 대규모 정리 라이브러리 |

벡터 공간은 "어느 방향으로 가야 할지"를 알려주는 길잡이로는 쓸모 있지만 그 자체가 증명이 되지는 못한다. 잠재공간 추론도 몇 단계를 넘어가면 오차가 쌓인다.

## 4. 강화학습으로 공식 활용 학습

| 시스템 | 연도 | 방식 | 대표 성과 |
| --- | --- | --- | --- |
| [AlphaProof](https://research.google/pubs/olympiad-level-formal-mathematical-reasoning-with-reinforcement-learning/) (DeepMind) | 2024, Nature 2025 | AlphaZero식 강화학습 + Lean | IMO 2024 은메달 수준(28/42) |
| [HyperTree Proof Search](https://arxiv.org/abs/2205.11491) (Meta) | 2022 | 하위 목표를 동시에 펼치는 하이퍼트리 탐색 + 온라인 학습 | 아이디어 5와도 연결 |
| [Seed-Prover 1.5](https://arxiv.org/abs/2512.17260) (ByteDance) | 2025 | 대규모 강화학습 + Lean | miniF2F 99.6%, IMO 2025 5/6문제 |

[From Solvers to Research (2026)](https://arxiv.org/abs/2607.07779)에 따르면 올림피아드 수준 벤치마크는 사실상 포화됐다. 연구 수준 문제에서는 2026년 1월 기준 AI가 주도해 완전히 푼 에르되시 문제가 4개 남짓이며, 새로운 통찰이 오래 필요한 문제는 여전히 어렵다.

## 5. 1차원을 넘는 증명

| 연구 | 증명의 모양 | 방사형 증명과의 관계 |
| --- | --- | --- |
| 증명망(Girard, 1987), [Proof Nets and the Identity of Proofs](https://arxiv.org/abs/cs/0610123) | 증명 = 그래프, 순서만 다른 증명을 하나로 합침 | 순서를 없앤 2차원 증명의 대표 |
| 깊은 추론, 구조 계산법(Guglielmi 외) | 수식 안 어디서든 규칙 적용 | 여러 곳에서 동시에 퍼지는 증명 |
| [퍼스의 존재 그래프](https://plato.stanford.edu/archives/fall2011/entries/peirce-logic) | 종이 평면에 원을 그려 논리를 표현 | 말 그대로 "면으로 하는" 논리 |
| 겐체 자연연역 | 증명 = 나무 | 이미 2차원 |
| [AlphaGeometry](https://www.nature.com/articles/s41586-023-06747-5) (2024) | 전제에서 사실을 모두 앞으로 퍼뜨린 뒤 목표를 찾음 | 방사형 확장과 가장 가까운 AI 시스템 |
| [HyperTree Proof Search](https://arxiv.org/abs/2205.11491) (2022) | 목표에서 하위 목표가 동시에 갈라짐 | 목표 쪽에서 퍼지는 방사형 |

증명은 본래 DAG이고 1차원 글은 그 그래프를 한 줄로 펼친 것이다. 그래서 새 방향은 "고차원 증명이 존재하느냐"보다 "공리 쪽과 목표 쪽에서 동시에 퍼뜨려 만나는 지점을 학습으로 찾느냐"에 가깝다.

## 6. 확산 모델로 증명 초안 만들기

| 연구 | 연도 | 방식 | 결과 |
| --- | --- | --- | --- |
| [Diffusion-Proof](https://arxiv.org/abs/2606.19315) (Wang 외) | 2026 | 7B 마스크·블록 확산 모델이 증명 전체를 쓰고, 두 번째 확산 모델이 Lean 검증에서 틀린 구간을 앞뒤 맥락으로 고침 | 같은 데이터의 자기회귀 모델보다 miniF2F +6.14%p, ProofNet +1.61%p |
| [Pythagoras-Prover-Diffusion-4B](https://huggingface.co/Pythagoras-LM/Pythagoras-Prover-Diffusion-4B) | 2026 | 블록 확산 Lean 증명기 | miniF2F 63.3% (같은 계열 자기회귀 모델 86.1%) |
| [Diffusion of Thought](https://arxiv.org/abs/2402.07754) | 2024 | 확산 모델로 사고의 사슬 생성 | 확산 모델도 단계적 추론 가능 |

이 연구들은 모두 단어(토큰) 단위 확산이다. 블록 확산은 블록 안에서만 양방향이고 블록끼리는 여전히 왼쪽에서 오른쪽 순서라서, 결국 1차원 글을 만든다. 증명 구조 자체(DAG)를 그래프 확산 모델로 생성하는 연구는 찾지 못했다. 이 부분이 아이디어 5와 6을 잇는 빈틈이다.

증명은 "높은 확률"이 아니라 "정확히 맞음"을 요구하므로, 확산 모델은 초안과 수정 담당으로 쓰고 최종 판정은 Lean이 하는 구조가 현재 가장 유망하다.

## 탐색 방식의 추가 비교 대상

- [Magic Templates](https://doi.org/10.1016/0743-1066(91)90026-L)는 목표의 요구를 이용해 전방 평가를 좁힌다. 현재 실험의 `cone_forward`는 명제 수준에서 관련 규칙을 추리는 단순 대조군이다. 변수 바인딩을 다루는 전체 Magic Sets 구현과는 차이가 있다.
- [Aesop](https://github.com/leanprover-community/aesop)은 Lean에서 여러 하위 목표와 규칙의 우선순위를 다룬다. [Incremental Forward Reasoning for White-Box Proof Search](https://doi.org/10.1007/978-3-032-22752-2_14)는 전방 규칙을 부분 적용한 결과의 재사용을 다룬다.
- [Lean Graph Search](https://arxiv.org/abs/2610.22339)는 정리 사이의 의존 관계를 따라 보조정리를 찾는다. 정리 검색의 성능과 실제 증명 성공률을 따로 평가할 때 참고한다.

따라서 두 방향을 함께 쓰는 것만으로 연구의 새로움을 주장하기 어렵다. [다음 실험](docs/research-plan.md)에서는 관련 규칙을 얼마나 미리 조사할지와 여러 하위 목표에서 공동으로 쓰는 전제를 언제 확장할지를 비교한다.

## 검증할 연구 질문

1. 기호 증명과 확률·벡터 표현을 한 탐색기 안에서 같이 쓰는 체계
2. 공리 쪽과 목표 쪽에서 동시에 퍼지는 양방향 탐색을 강화학습으로 배우는 방법
3. "합"이 논리 연산과 맞도록 설계된 벡터 공간
4. 토큰이 아니라 증명 그래프(DAG)를 직접 생성하는 확산 모델
