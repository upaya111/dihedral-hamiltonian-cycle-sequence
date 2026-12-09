#!/usr/bin/env python3
"""Audit the Lean 4 formalization in lean/:
1. Checks that no forbidden escape hatches (sorry, admit, axiom, native_decide,
   unsafe, partial, implemented_by) appear anywhere in lean/DihedralSeq*.
2. Runs Lean.collectAxioms across EVERY constant in all 9 modules and across
   all public source-level theorems, asserting 0 non-standard axioms.
"""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"

SUBMODULES = [
    "DihedralSeq/Basic.lean",
    "DihedralSeq/SyncAndSymmetry.lean",
    "DihedralSeq/CriticalExponent.lean",
    "DihedralSeq/ComplexityAndAbelian.lean",
    "DihedralSeq/Toeplitz.lean",
    "DihedralSeq/MoveSequence.lean",
    "DihedralSeq/SixAssignments.lean",
    "DihedralSeq/DihedralGeneral.lean",
]

FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by)\b")


def check_hygiene() -> None:
    hits = []
    for rel in ["DihedralSeq.lean"] + SUBMODULES:
        path = LEAN_DIR / rel
        for lineno, line in enumerate(path.read_text().splitlines(), 1):
            # Ignore comments-only lines? No: scan raw source strictly!
            if FORBIDDEN.search(line):
                hits.append(f"{rel}:{lineno}: {line.strip()}")
    if hits:
        print("HYGIENE CHECK FAILED:")
        for h in hits:
            print(" ", h)
        sys.exit(1)
    print("Hygiene check (sorry/admit/axiom/native_decide/unsafe/partial/implemented_by): CLEAN (0 hits)")


def collect_source_theorems() -> list[tuple[str, int, str]]:
    """Return list of (module_rel, line_count, full_theorem_name)."""
    all_thms: list[tuple[str, str]] = []
    per_mod = []
    total_lines = len((LEAN_DIR / "DihedralSeq.lean").read_text().splitlines())
    for rel in SUBMODULES:
        lines = (LEAN_DIR / rel).read_text().splitlines()
        total_lines += len(lines)
        ns_stack: list[str] = []
        mod_count = 0
        for line in lines:
            m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", line)
            if m_ns:
                ns_stack.append(m_ns.group(1))
            m_end = re.match(r"^end\s+([A-Za-z0-9_.]+)", line)
            if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
                ns_stack.pop()
            m_thm = re.match(r"^(?:@\S+\s+)*theorem\s+([A-Za-z0-9_.\x27]+)", line)
            if m_thm:
                prefix = ".".join(ns_stack)
                tname = m_thm.group(1).rstrip(".")
                full = (prefix + "." if prefix else "") + tname
                all_thms.append((rel, full))
                mod_count += 1
        per_mod.append((rel, len(lines), mod_count))
    print(f"Total Lean lines (root + 8 modules): {total_lines}")
    for rel, lc, tc in per_mod:
        print(f"  {rel:42s} {lc:5d} lines  {tc:3d} public theorems")
    return [(r, 0, n) for r, n in all_thms]


def run_axiom_audit(thm_names: list[str]) -> None:
    lean_src = [
        "import DihedralSeq",
        "import Lean",
        "open Lean",
        "#eval show CoreM Unit from do",
        "  let env ← getEnv",
        "  let mods := #[",
        "    `DihedralSeq.Basic,",
        "    `DihedralSeq.SyncAndSymmetry,",
        "    `DihedralSeq.CriticalExponent,",
        "    `DihedralSeq.ComplexityAndAbelian,",
        "    `DihedralSeq.Toeplitz,",
        "    `DihedralSeq.MoveSequence,",
        "    `DihedralSeq.SixAssignments,",
        "    `DihedralSeq.DihedralGeneral,",
        "    `DihedralSeq",
        "  ]",
        "  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]",
        "  let mut totalConsts := 0",
        "  let mut badConsts := 0",
        "  for m in mods do",
        "    let some idx := env.getModuleIdx? m",
        '      | throwError s!"module not found: {m}"',
        "    for (n, _) in env.constants.map₁.toList do",
        "      if env.getModuleIdxFor? n == some idx then",
        "        totalConsts := totalConsts + 1",
        "        let axs ← Lean.collectAxioms n",
        "        let badAx := axs.filter (fun a => !allowed.contains a)",
        "        if !badAx.isEmpty then",
        "          badConsts := badConsts + 1",
        '          IO.println s!"BAD_CONST: {n} -> {badAx}"',
        "  let srcNames : Array String := #[",
    ]
    for nm in thm_names:
        lean_src.append(f'    "{nm}",')
    lean_src.extend([
        "  ]",
        "  let mut zeroAx := 0",
        "  let mut stdAx := 0",
        "  let mut missing := 0",
        "  let mut badThms := 0",
        "  for s in srcNames do",
        '    let n := s.splitOn "." |>.foldl Name.mkStr Name.anonymous',
        "    if !env.contains n then",
        "      missing := missing + 1",
        '      IO.println s!"MISSING: {s}"',
        "    else",
        "      let axs ← Lean.collectAxioms n",
        "      let badAx := axs.filter (fun a => !allowed.contains a)",
        "      if !badAx.isEmpty then",
        "        badThms := badThms + 1",
        '        IO.println s!"BAD_THM: {s} -> {badAx}"',
        "      else if axs.isEmpty then",
        "        zeroAx := zeroAx + 1",
        "      else",
        "        stdAx := stdAx + 1",
        '  IO.println s!"CONSTANTS: total={totalConsts}, bad={badConsts}"',
        '  IO.println s!"PUBLIC_THEOREMS: total={srcNames.size}, missing={missing}, zeroAx={zeroAx}, stdAx={stdAx}, bad={badThms}"',
        "  if badConsts > 0 || badThms > 0 || missing > 0 then",
        '    throwError "Axiom audit failed!"',
    ])
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=LEAN_DIR,
        input="\n".join(lean_src) + "\n",
        text=True,
        capture_output=True,
    )
    if res.stdout:
        print(res.stdout.rstrip())
    if res.stderr:
        print(res.stderr.rstrip(), file=sys.stderr)
    if res.returncode != 0:
        sys.exit(res.returncode)


def main() -> None:
    check_hygiene()
    thms = collect_source_theorems()
    run_axiom_audit([n for _, _, n in thms])
    print("AXIOM AUDIT PASSED!")


if __name__ == "__main__":
    main()
