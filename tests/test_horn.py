import unittest
from itertools import combinations

from toy.benchmark import FAMILIES, instances, random_instances
from toy.logic import Problem, Rule, closure, verifies
from toy.search import POLICIES, solve


class ProofTests(unittest.TestCase):
    def test_zero_budget(self):
        for name in POLICIES:
            p = Problem(frozenset({0}), (Rule((0,), 1),), 0)
            self.assertEqual(solve(p, name, 0).proof, ())
            not_yet = Problem(p.facts, p.rules, 1)
            self.assertIsNone(solve(not_yet, name, 0).proof)
            self.assertTrue(verifies(not_yet, solve(not_yet, name, 1).proof))

    def test_joint_premises_and_invalid_certificates(self):
        p = Problem(frozenset({0}), (Rule((0,), 1), Rule((0, 1), 2)), 2)
        self.assertTrue(verifies(p, (0, 1)))
        for bad in (None, (), (1,), (1, 0), (0,), (0, -1), (0, 2), (0, True)):
            self.assertFalse(verifies(p, bad))
        for name in POLICIES:
            self.assertIsNone(solve(p, name, 1).proof)

    def test_shared_premise(self):
        p = Problem(frozenset({0}), (
            Rule((0,), 1), Rule((1,), 2), Rule((1,), 3), Rule((2, 3), 4),
        ), 4)
        for name in POLICIES:
            out = solve(p, name, 5)
            self.assertTrue(verifies(p, out.proof))
            self.assertEqual(len(out.proof), 4)
            self.assertEqual(out.opened, 5 if name == "tree" else 4)

    def test_or_and_duplicate_premises(self):
        p = Problem(frozenset(), (
            Rule((0,), 2), Rule((), 1), Rule((1, 1), 2)
        ), 2)
        for name in POLICIES:
            out = solve(p, name, 4)
            self.assertTrue(verifies(p, out.proof))
            if name == "tree":
                self.assertEqual(out.opened, 4)

    def test_relevance_counts_unfired_alternatives(self):
        p = Problem(frozenset({0}), (
            Rule((0,), 1), Rule((1,), 2), Rule((4,), 2), Rule((0,), 3),
        ), 2)
        out = solve(p, "cone_forward", 2)
        self.assertEqual(out.prepass, 3)
        self.assertEqual(out.opened, 2)
        self.assertEqual(out.proof, (0, 1))

    def test_no_circular_justification(self):
        p = Problem(frozenset(), (Rule((0,), 1), Rule((1,), 0)), 1)
        self.assertFalse(verifies(p, (0, 1)))
        for name in POLICIES:
            if name in ("tree", "memo"):
                with self.assertRaises(ValueError):
                    solve(p, name, 10)
            else:
                self.assertIsNone(solve(p, name, 10).proof)

    def test_all_four_atom_ordered_programs(self):
        # Head is greater than every premise. Ten possible unary/binary rules,
        # facts among 0..2, fixed goal 3. 1024 programs x 8 starting sets.
        rules = [Rule(body, h) for h in range(4) for n in (1, 2)
                 for body in combinations(range(h), n)]
        self.assertEqual(len(rules), 10)
        for mask in range(1 << len(rules)):
            chosen = tuple(r for i, r in enumerate(rules) if mask & (1 << i))
            for initial in range(8):
                p = Problem(frozenset(i for i in range(3) if initial & (1 << i)), chosen, 3)
                expected = p.goal in closure(p)
                for name in POLICIES:
                    out = solve(p, name, 64)
                    self.assertEqual(out.proof is not None, expected, (mask, initial, name))
                    if expected:
                        self.assertTrue(verifies(p, out.proof), (mask, initial, name))

    def test_budgets_are_prefixes(self):
        for (p, n) in [instances(f, 13) for f in FAMILIES] + [random_instances(1234)]:
            truth = closure(p)
            self.assertIn(p.goal, truth)
            self.assertNotIn(n.goal, truth)
            for name in POLICIES:
                full = solve(p, name, 256)
                self.assertIsNone(solve(n, name, 256).proof)
                for b in (0, 1, 32, 64, 128):
                    out = solve(p, name, b)
                    self.assertLessEqual(out.opened, b)
                    self.assertEqual(out.proof, full.proof if full.opened <= b else None)
