"""Test suite for the Lean verification of the improved Carmichael-number bounds.

Run from anywhere:

    python tests/test_lean_verification.py -v

What is tested
--------------
1. The Lean library builds (``lake build``) with no errors and no ``sorry``.
2. The library sources contain no ``sorry``/``admit``/``axiom``/``native_decide``.
3. ``#print axioms`` for every main theorem lists only Lean's three standard axioms
   (``propext``, ``Classical.choice``, ``Quot.sound``).
4. Concrete instances compile: 561, 2821, 8911 via Larsen's construction; 1105, 1729,
   2465, 6601, 41041 via Korselt; 15, 341 and 7 are proved *not* Carmichael.
5. Negative tests: false claims (15 is Carmichael, a wrong modulus in the construction,
   the comparison theorem with kappa = 1) are rejected by Lean.
6. Audit self-test: the checks of (1)-(3) really catch a ``sorry`` and a smuggled ``axiom``.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_TESTS = ROOT / "tests" / "lean"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Every theorem whose axioms are audited, grouped as in the write-up.
MAIN_THEOREMS = [
    # arithmetic core
    "CarmichaelBounds.prime_dvd_pow_sub_self",
    "CarmichaelBounds.korselt",
    "CarmichaelBounds.korselt_of_prod_primes",
    "CarmichaelBounds.larsen_product_isCarmichael",
    # Theorem 3'
    "CarmichaelBounds.error_term_le",
    "CarmichaelBounds.error_term_small",
    "CarmichaelBounds.paper_condition_implies_new",
    "CarmichaelBounds.upsilon_admissible",
    # admissibility of the improved parameters
    "CarmichaelBounds.key_asymp",
    "CarmichaelBounds.Params.eventually_one_le_logA",
    "CarmichaelBounds.Params.eventually_interval_budget",
    "CarmichaelBounds.Params.eventually_threshold",
    "CarmichaelBounds.Params.window_scale",
    "CarmichaelBounds.Params.W_div_V",
    "CarmichaelBounds.Params.lemma4_bound",
    "CarmichaelBounds.Params.eventually_logΦ_le",
    "CarmichaelBounds.Params.eventually_VW_le",
    "CarmichaelBounds.Params.eventually_log_2WlogY_le",
    "CarmichaelBounds.Params.eventually_overlap",
    "CarmichaelBounds.Params.eventually_pigeonhole",
    "CarmichaelBounds.Params.eventually_sizes",
    "CarmichaelBounds.Params.eventually_theorem4_hyps",
    "CarmichaelBounds.Params.eventually_final_count",
    # the improved theorem and the comparison with Larsen's Theorem 1
    "CarmichaelBounds.Params.window_bounds",
    "CarmichaelBounds.improved_theorem",
    "CarmichaelBounds.larsen_theorem1_of_improved",
    "CarmichaelBounds.larsen_theorem1",
    "CarmichaelBounds.interval_ratio_tendsto_zero",
    "CarmichaelBounds.count_ratio_tendsto_top",
]

EXAMPLE_THEOREMS = [
    "carmichael_561", "carmichael_2821", "carmichael_8911", "carmichael_1105",
    "carmichael_1729", "carmichael_2465", "carmichael_6601", "carmichael_41041",
    "not_carmichael_15", "fermat_pseudoprime_341", "not_carmichael_341",
    "not_carmichael_prime",
]

# negative test file -> text that must appear in Lean's error output
NEGATIVE_TESTS = {
    "FalseCarmichael15.lean": "is false",
    "WrongModulus.lean": "is false",
    "NeedsKappaLtOne.lean": "unsolved goals",
}


# --------------------------------------------------------------------------- helpers

def say(msg: str = "") -> None:
    """Print next to unittest's own (stderr) output so the report reads in order."""
    print(msg, file=sys.stderr, flush=True)


def _env() -> dict[str, str]:
    """Environment with elan's default install directory (``~/.elan/bin``) on PATH."""
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        env["PATH"] = os.pathsep.join([str(elan_bin), env.get("PATH", "")])
    return env


def _lake() -> str:
    exe = shutil.which("lake", path=_env()["PATH"])
    if exe is None:
        raise unittest.SkipTest("`lake` not found: install elan / Lean 4 first")
    return exe


def run_lake(*args: str, timeout: int = 3600) -> tuple[int, str]:
    proc = subprocess.run(
        [_lake(), *args], cwd=ROOT, env=_env(), capture_output=True, text=True,
        encoding="utf-8", errors="replace", timeout=timeout,
    )
    return proc.returncode, proc.stdout + proc.stderr


def lean_file(path: Path) -> tuple[int, str]:
    return run_lake("env", "lean", path.relative_to(ROOT).as_posix())


def parse_axioms(output: str) -> dict[str, set[str]]:
    """Parse ``#print axioms`` output into {declaration: {axioms}}."""
    found: dict[str, set[str]] = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output):
        found[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", output):
        found[m.group(1)] = set()
    return found


def audit(output: str) -> list[str]:
    """Problems that would make a proof unacceptable: `sorry`, or non-standard axioms."""
    problems = []
    if re.search(r"declaration uses [`']sorry", output):
        problems.append("declaration uses sorry")
    for name, axioms in parse_axioms(output).items():
        bad = axioms - STANDARD_AXIOMS
        if bad:
            problems.append(f"{name} depends on non-standard axioms {sorted(bad)}")
    return problems


def errors_in(output: str) -> list[str]:
    return [line for line in output.splitlines() if re.search(r"(^|: )error[:(]", line)]


def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)   # block and doc comments
    return re.sub(r"--[^\n]*", "", src)               # line comments


# --------------------------------------------------------------------------- tests

class Test1Build(unittest.TestCase):
    def test_library_builds_without_errors_or_sorry(self):
        code, out = run_lake("build")
        self.assertEqual(code, 0, f"lake build failed:\n{out[-4000:]}")
        self.assertEqual(errors_in(out), [])
        self.assertNotRegex(out, r"declaration uses [`']sorry")
        say(f"\n    lake build: OK ({out.strip().splitlines()[-1]})")


class Test2Sources(unittest.TestCase):
    def test_no_sorry_admit_axiom_or_native_decide(self):
        files = [ROOT / "CarmichaelBounds.lean", *sorted((ROOT / "CarmichaelBounds").glob("*.lean"))]
        self.assertGreaterEqual(len(files), 6)
        forbidden = {
            "sorry": r"\bsorry\b", "admit": r"\badmit\b",
            "axiom declaration": r"(?m)^\s*(private\s+|protected\s+)?axiom\b",
            "native_decide": r"\bnative_decide\b", "implemented_by": r"implemented_by",
        }
        for f in files:
            code = strip_comments(f.read_text(encoding="utf-8"))
            for what, pattern in forbidden.items():
                self.assertIsNone(re.search(pattern, code), f"{what} found in {f.name}")
        say(f"\n    scanned {len(files)} source files: no sorry/admit/axiom/native_decide")


class Test3Axioms(unittest.TestCase):
    def test_main_theorems_use_only_standard_axioms(self):
        code, out = lean_file(LEAN_TESTS / "AxiomAudit.lean")
        self.assertEqual(code, 0, out)
        found = parse_axioms(out)
        missing = [t for t in MAIN_THEOREMS if t not in found]
        self.assertEqual(missing, [], "theorems missing from the axiom audit")
        self.assertEqual(audit(out), [])
        say()
        for name in MAIN_THEOREMS:
            say(f"    {name.removeprefix('CarmichaelBounds.'):45s} axioms: "
                  f"{', '.join(sorted(found[name]))}")


class Test4Examples(unittest.TestCase):
    def test_concrete_carmichael_numbers(self):
        code, out = lean_file(LEAN_TESTS / "Examples.lean")
        self.assertEqual(code, 0, out)
        self.assertEqual(errors_in(out), [])
        found = parse_axioms(out)
        self.assertEqual([t for t in EXAMPLE_THEOREMS if t not in found], [])
        self.assertEqual(audit(out), [])
        say("\n    kernel-checked: " + ", ".join(EXAMPLE_THEOREMS))


class Test5Negative(unittest.TestCase):
    def test_false_claims_are_rejected(self):
        for name, expected in NEGATIVE_TESTS.items():
            with self.subTest(file=name):
                code, out = lean_file(LEAN_TESTS / "negative" / name)
                self.assertNotEqual(code, 0, f"{name} unexpectedly compiled:\n{out}")
                self.assertTrue(errors_in(out), f"{name}: no error reported")
                self.assertIn(expected, out)
                first = errors_in(out)[0]
                say(f"\n    {name}: rejected ({first.split('error', 1)[1][:70].strip(': ')}...)")


class Test6AuditSelfTest(unittest.TestCase):
    """The audit must catch the two ways of faking a proof."""

    def test_audit_catches_sorry(self):
        code, out = lean_file(LEAN_TESTS / "audit" / "UsesSorry.lean")
        self.assertEqual(code, 0, "the sorry file should compile (with a warning)")
        problems = audit(out)
        self.assertTrue(any("sorry" in p for p in problems), out)
        self.assertTrue(any("sorryAx" in p for p in problems), out)
        say(f"\n    UsesSorry.lean flagged: {problems}")

    def test_audit_catches_smuggled_axiom(self):
        code, out = lean_file(LEAN_TESTS / "audit" / "UsesAxiom.lean")
        self.assertEqual(code, 0, "the axiom file should compile")
        problems = audit(out)
        self.assertTrue(any("fifteen_is_carmichael" in p for p in problems), out)
        say(f"\n    UsesAxiom.lean flagged: {problems}")


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):   # theorem names contain non-ASCII (Φ, ₂, ...)
        stream.reconfigure(encoding="utf-8", errors="replace")
    unittest.main(verbosity=2)
