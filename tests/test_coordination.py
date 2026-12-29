"""Optional integration checks with the pinned llm-agora installation."""
import json
import unittest
from graphlib import CycleError
from importlib.util import find_spec


@unittest.skipUnless(find_spec("llm_agora"), "install llm-agora for integration checks")
class PreviewTests(unittest.TestCase):
    def setUp(self):
        from coordination.preview import PLAN, preview
        self.plan = json.loads(PLAN.read_text(encoding="utf-8"))
        self.preview = preview
        self.tasks = {t["id"]: t for t in self.plan["tasks"]}

    def test_mock_round_trip(self):
        self.assertEqual(self.preview(self.plan), [
            ["protocol"], ["cases", "checker", "policy"], ["measure"], ["audit"]
        ])

    def test_duplicate_output(self):
        self.tasks["policy"]["context"]["artifact"] = self.tasks["cases"]["context"]["artifact"]
        with self.assertRaises(ValueError):
            self.preview(self.plan)

    def test_missing_prerequisite(self):
        self.tasks["cases"]["prerequisite_task_ids"].append("missing")
        with self.assertRaises(ValueError):
            self.preview(self.plan)

    def test_cycle(self):
        self.tasks["protocol"]["prerequisite_task_ids"].append("audit")
        with self.assertRaises(CycleError):
            self.preview(self.plan)

    def test_reviewer_cannot_own_reviewed_work(self):
        self.tasks["audit"]["assigned_agent"] = self.tasks["policy"]["assigned_agent"]
        with self.assertRaises(ValueError):
            self.preview(self.plan)
