# 광장으로 공동 연구하기

[llm-agora의 검토 버전](https://github.com/qkaTlehdrnf/llm-agora/tree/0a52bc67561e0219fec724332e655c4d6972c061)에서 작업 단위, 변경 요청, 위임, 메시지 버스, 산출물 분담 원칙을 가져왔다. 수학 저장소의 증명기는 광장을 설치하지 않고도 실행할 수 있다.

## 작업과 증명을 다른 그래프로 관리하는 이유

| 대상 | 한 항목의 의미 | 완료의 근거 |
| --- | --- | --- |
| 광장 작업 | 정책 구현, 평가 실행, 결과 재현과 같은 산출물 단위 | 담당자가 제출한 산출물과 별도 검토 기록 |
| 증명 후보 | 가정이 주어진 목표와 그 목표에 적용 가능한 여러 규칙 | 특정 규칙에 필요한 전제를 전부 충족 |
| 검증된 증명 | 실제 사용한 규칙과 그 전제의 순서 | 원본 입력으로 재생 성공, Lean 단계에서는 커널 검증까지 성공 |

규칙 하나를 시도할 때마다 광장에 작업을 만들면 상태 변경과 기록 비용이 탐색에 섞인다. 광장에는 실험의 입력 버전, 담당 역할, 재현 명령과 결과 위치를 남긴다. 탐색기의 세부 상태는 한 실행 안에서 관리한다. 추정한 작업 관계나 에이전트의 동의 수는 증명에 사용하지 않는다.

## 다음 실험의 역할과 순서

[과제 원본](../coordination/plan.json)에서 `assigned_agent`는 제안한 역할 이름이다. 실제 배정·완료 기록은 아니다. 아래 산출물은 다음 실험에서 만들 예정이다.

| 단계 | 과제 | 담당 역할 | 결과물 |
| --- | --- | --- | --- |
| 1 | protocol | 설계 | 문제 분리와 비용 산정 기준 |
| 2 | cases | 자료 생성 | 새 평가 문제 생성기 |
| 2 | policy | 탐색 | 제한된 깊이의 선별과 공유 전제 선택 |
| 2 | checker | 검증 | 별도 재생 검사와 오답 사례 |
| 3 | measure | 평가 | 문제별 비교표 |
| 4 | audit | 재현 | 독립 실행 기록과 진행·보류 근거 |

2단계의 세 과제는 규격이 고정되면 동시에 진행할 수 있다. 검증 담당은 증명기 내부의 성공 플래그 없이 문제와 규칙 순서만 받는다. [광장 헌법 10조](https://github.com/qkaTlehdrnf/llm-agora/blob/0a52bc67561e0219fec724332e655c4d6972c061/CONSTITUTION.md#L114-L119)에 맞춰 산출물마다 작성 역할을 하나만 두며, 작성한 역할이 자신의 결과를 최종 판정하지 않는다.

## 실행 확인

Linux와 Python 3.10 이상에서 별도 가상 환경을 사용한다. 이미 같은 버전이 설치되어 있으면 실행과 검사만 하면 된다.

```bash
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install 'git+https://github.com/qkaTlehdrnf/llm-agora.git@0a52bc67561e0219fec724332e655c4d6972c061'
python3 coordination/preview.py
python3 -m unittest discover -s tests -v
```

[미리보기](../coordination/preview.py)는 광장의 Project와 Task 모델로 계획을 읽는다. 임시 디렉터리에서 `submit_request`, `submit_docs`, `review_request(force_mock=True)`를 거쳐 저장된 과제의 진행 순서를 다시 확인한다. 누락된 선행 과제, 의존 순환, 중복 산출물 경로, 명시한 검토자의 자기 심사를 거부한다. 순서는 `protocol` → `cases, checker, policy` → `measure` → `audit`이다. 저장소 초기화, Git 훅 설정, 외부 모델 호출, 실시간 작업 배정은 하지 않는다.

## 실제 병렬 실행에 앞서

검토 버전에서 [작업 관계의 방향](https://github.com/qkaTlehdrnf/llm-agora/blob/0a52bc67561e0219fec724332e655c4d6972c061/src/link_inference/pipeline.py#L37-L59)은 정렬된 후보 순서를 따를 수 있다. 필수 선후 관계는 계획의 `prerequisite_task_ids`로 명시한다. [검사기](https://github.com/qkaTlehdrnf/llm-agora/blob/0a52bc67561e0219fec724332e655c4d6972c061/src/validator.py#L130-L156)는 활성 `blocks`의 순환을 검사한다.

임시 데이터로 `spec`이 `search`의 선행 과제인 상황을 만들었다. 역방향 차단 관계는 순환으로 거부됐다. 그러나 `spec`이 미완료일 때도 서로 다른 두 역할에 대한 [위임](https://github.com/qkaTlehdrnf/llm-agora/blob/0a52bc67561e0219fec724332e655c4d6972c061/src/call.py#L899-L944)이 모두 성공했고 `assigned_agent`는 비어 있었다. 모의 심사를 통한 `in_progress` 변경도 가능했다. 위임 응답만으로 작업의 독점권을 판단할 수 없다.

실제 운영에서는 다음 사항을 구현하고 별도 검증할 예정이다.

1. [JSON 상태 저장](https://github.com/qkaTlehdrnf/llm-agora/blob/0a52bc67561e0219fec724332e655c4d6972c061/src/store.py#L68-L78)은 한 조정 프로세스에 맡긴다. 선행 결과와 버전을 확인하고 같은 과제의 활성 배정이 없는 경우에만 담당자와 만료 시각을 함께 기록한다. 중복 메시지는 실행 ID로 걸러낸다.
2. 작업자는 별도 브랜치에서 지정한 산출물을 제출한다. 공통 규격이 바뀌면 해당 버전에 의존하는 실험은 재검토 대상으로 표시한다. [메시지 버스](https://github.com/qkaTlehdrnf/llm-agora/blob/0a52bc67561e0219fec724332e655c4d6972c061/src/bus.py#L1-L22)는 전달용으로 쓰고, 재현에 필요한 근거는 버전 관리되는 결과에 포함한다.
3. 검토자는 원본 문제·코드 버전·시드·명령·예산·검증 결과를 대조한다. 역할 이름이 다르더라도 같은 계정으로 작업할 수 있으므로 실제 검토 독립성은 별도로 확인한다. 미리보기는 역할 간의 구조만 검사한다.
