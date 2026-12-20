"""Synthetic Git regression tests for the advisory quoted-name checker."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CHECK = Path(__file__).resolve().with_name("check-quoted-removals.py")


class QuotedRemovalsTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.git("init", "-q")
        self.git("config", "user.email", "test@example.invalid")
        self.git("config", "user.name", "Preflight test")

    def git(self, *args):
        return subprocess.check_output(("git", *args), cwd=self.root, text=True).strip()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def commit(self, msg):
        self.git("add", ".")
        self.git("commit", "-qm", msg)
        return self.git("rev-parse", "HEAD")

    def prune(self, provider, consumers):
        self.write("OAI/Provider.lean", provider)
        for path, code in consumers.items():
            self.write(path, code)
        base = self.commit("Before pruning")
        self.write("OAI/Provider.lean", "")
        self.commit("Prune provider")
        return subprocess.check_output(
            (sys.executable, str(CHECK), base), cwd=self.root, text=True
        ).splitlines()

    def test_retained_raw_names_direct_and_indirect(self):
        result = self.prune(
            "namespace OAI.Provider\n-- Comment removed with the declaration.\npublic theorem needed : True := trivial\nend OAI.Provider\n",
            {"OAI/Tactic.lean": "def direct := mkConst `OAI.Provider.needed\n"
             "def indirect := callHelper `OAI.Provider.needed\n"},
        )
        self.assertEqual(result, [
            f"OAI/Tactic.lean:{n}: retained quote OAI.Provider.needed; "
            "declaration header removed in OAI/Provider.lean" for n in (1, 2)
        ])

    def test_only_code_quotes_are_reported_with_original_line_numbers(self):
        quote = chr(96) + "OAI.Provider.needed"
        code = "\n".join([
            f"-- {quote}",
            f"/-! outer /- nested {quote} -/",
            f"still in the outer comment {quote} -/",
            f'def ordinary := "escaped quote \\" and {quote}"',
            f'def raw := r#"raw string {quote}',
            f'more raw string {quote}"#',
            f'def real := mkConst {quote} -- {quote}',
            f'def commentFollowedByCode := /- {quote} -/ useName {quote}',
        ])
        result = self.prune(
            "namespace OAI.Provider\ntheorem needed : True := trivial\nend OAI.Provider\n",
            {"OAI/Tactic.lean": code},
        )
        self.assertEqual(result, [
            f"OAI/Tactic.lean:{n}: retained quote OAI.Provider.needed; "
            "declaration header removed in OAI/Provider.lean" for n in (7, 8)
        ])

    def test_namespace_collision_does_not_warn(self):
        result = self.prune(
            "namespace OAI.Other\ntheorem needed : True := trivial\nend OAI.Other\n",
            {"OAI/Tactic.lean": "def direct := mkConst `OAI.Provider.needed\n"},
        )
        self.assertEqual(result, [])

    def test_computed_checked_and_out_of_scope_names_do_not_warn(self):
        result = self.prune(
            "namespace OAI.Provider\ntheorem needed : True := trivial\nend OAI.Provider\n",
            {"OAI/Tactic.lean": "def computed := mkConst (`OAI.Provider ++ Name.mkSimple \"needed\")\n"
             "def checked := mkConst ``OAI.Provider.needed\n",
             "Other/Tactic.lean": "def direct := mkConst `OAI.Provider.needed\n"},
        )
        self.assertEqual(result, [])


if __name__ == "__main__":
    unittest.main()
