"""Offline preview of a research plan. No git operations or worker launches."""
import json
from graphlib import TopologicalSorter
from pathlib import Path, PurePosixPath
from tempfile import TemporaryDirectory

from llm_agora.src.call import GwangjangCLI
from llm_agora.src.models import Project, Task

PLAN = Path(__file__).with_name("plan.json")


def stages(tasks):
    """Use declared dependencies only. A stage assumes prior work has passed."""
    by_id = {t.id: t for t in tasks}
    if len(by_id) != len(tasks):
        raise ValueError("duplicate task id")
    paths = set()
    deps = {}
    for task in tasks:
        path = PurePosixPath(task.context["artifact"])
        if (not path.parts or path.is_absolute() or ".." in path.parts
                or path in paths or not task.assigned_agent):
            raise ValueError(f"{task.id}: invalid artifact or owner")
        paths.add(path)
        deps[task.id] = set(task.prerequisite_task_ids)
        if deps[task.id] - by_id.keys():
            raise ValueError(f"{task.id}: missing dependency")

    order = TopologicalSorter(deps)
    order.prepare()
    waves, ancestors = [], {}
    while order.is_active():
        wave = sorted(order.get_ready())
        for key in wave:
            task = by_id[key]
            ancestors[key] = set(deps[key])
            for parent in deps[key]:
                ancestors[key].update(ancestors[parent])
            for ref in task.context.get("reviews", []):
                if ref not in ancestors[key] or by_id[ref].assigned_agent == task.assigned_agent:
                    raise ValueError(f"{key}: review must be independent and downstream")
        waves.append(wave)
        order.done(*wave)
    return waves


def preview(plan):
    """Exercise Agora's request and document interfaces against a fresh store."""
    project = Project.model_validate(plan["project"])
    tasks = [Task(project_id=project.id, **item) for item in plan["tasks"]]
    waves = stages(tasks)
    project.tasks = [t.id for t in tasks]
    with TemporaryDirectory() as directory:
        cli = GwangjangCLI(directory)

        def call(method, **params):
            response = cli.call(method, params)
            if not response["ok"]:
                raise ValueError(response["error"])
            return response["result"]

        for obj in [project, *tasks]:
            is_task = isinstance(obj, Task)
            reason = obj.action if is_task else obj.goal
            req = call("submit_request", agent_id="preview", target_id=obj.id,
                       request_type="create_task" if is_task else "create_project",
                       payload=obj.model_dump(mode="json"), rationale=reason)
            rid = req["request_id"]
            if is_task:
                call("submit_docs", agent_id="preview", request_id=rid,
                     docs={"task_justification": reason})
            # This only checks API compatibility, never mathematical correctness.
            decision = call("review_request", request_id=rid, force_mock=True)
            if decision["decision"] != "approve":
                raise ValueError(decision["review_note"])
        if stages(cli.store.list_tasks()) != waves:
            raise ValueError("plan changed after Agora round trip")
    return waves


if __name__ == "__main__":
    plan = json.loads(PLAN.read_text(encoding="utf-8"))
    for i, wave in enumerate(preview(plan), 1):
        print(f"{i}. {', '.join(wave)}")
