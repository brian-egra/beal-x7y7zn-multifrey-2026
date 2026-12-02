#!/usr/bin/env python3
"""
Negative-control tamper suite and AST audit (zero-assert, zero-float, zero-numpy/math).
Runs 4 Python negative controls + 2 live PARI/GP negative controls (6 total).
Fails loudly (exit 1) if PARI/GP binary 'gp' is missing unless --skip-gp is passed.
"""
import argparse
import ast
import os
import shutil
import subprocess
import sys
from pathlib import Path


FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath"}


def audit_ast(py_files):
    for p in py_files:
        tree = ast.parse(p.read_text(), filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise RuntimeError(f"AST_AUDIT_FAILURE: ast.Assert found in {p.name}:{node.lineno}")
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise RuntimeError(f"AST_AUDIT_FAILURE: float literal {node.value!r} found in {p.name}:{node.lineno}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    top = alias.name.split(".")[0]
                    if top in FORBIDDEN_IMPORTS:
                        raise RuntimeError(f"AST_AUDIT_FAILURE: forbidden import {alias.name!r} in {p.name}:{node.lineno}")
            if isinstance(node, ast.ImportFrom) and node.module:
                top = node.module.split(".")[0]
                if top in FORBIDDEN_IMPORTS:
                    raise RuntimeError(f"AST_AUDIT_FAILURE: forbidden import from {node.module!r} in {p.name}:{node.lineno}")
    print(f"[PASS] AST audit: {len(py_files)}/{len(py_files)} Python scripts have 0 assert nodes, 0 float literals, 0 numpy/math imports")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--skip-gp",
        action="store_true",
        help="Skip live PARI/GP negative controls when gp is unavailable (prints explicit SKIP).",
    )
    args = parser.parse_args()

    script_dir = Path(__file__).resolve().parent
    engine_py = script_dir / "k7_level_q2cubed_engine.py"
    this_py = Path(__file__).resolve()
    gp_script = script_dir / "verify_multifrey_certificates.gp"

    # 1. Static AST audit across all Python scripts in scripts/
    audit_ast([engine_py, this_py])

    # 2. Baseline positive check under PYTHONOPTIMIZE=1 (--no-write preserves checksums)
    env_opt = dict(os.environ)
    env_opt["PYTHONOPTIMIZE"] = "1"
    base = subprocess.run(
        [sys.executable, "-O", str(engine_py), "--no-write"],
        env=env_opt,
        capture_output=True,
        text=True,
    )
    if base.returncode != 0 or "ALL_EXACT_INTEGER_ANNIHILATORS_ZERO" not in base.stdout:
        raise RuntimeError(f"TAMPER_SUITE_FAILURE: Baseline failed (rc={base.returncode}): {base.stderr}")
    print("[PASS] Baseline k7_level_q2cubed_engine.py under PYTHONOPTIMIZE=1 -> exit=0")

    # 3. Four live Python negative controls (all must exit non-zero)
    for mode in ("tamper_a3_e1", "tamper_a3_e2", "tamper_a7", "tamper_sn"):
        res = subprocess.run(
            [sys.executable, "-O", str(engine_py), "--no-write", "--tamper", mode],
            env=env_opt,
            capture_output=True,
            text=True,
        )
        if res.returncode == 0:
            raise RuntimeError(f"TAMPER_SUITE_FAILURE: {mode} was NOT rejected!")
        last_err = (res.stderr.strip().splitlines() or ["nonzero"])[-1]
        print(f"[PASS] Negative control {mode:<16} -> rejected (exit={res.returncode}): {last_err}")

    # 4. Two live PARI/GP negative controls (mandatory unless --skip-gp)
    gp_bin = shutil.which("gp")
    if gp_bin is None:
        if args.skip_gp:
            print("[SKIP] PARI/GP binary not on PATH; skipped live GP tamper checks via --skip-gp (4/4 Python passed, GP NOT run)")
            return 0
        raise RuntimeError(
            "TAMPER_SUITE_FAILURE: PARI/GP binary 'gp' not found on PATH "
            "(install pari-gp or pass --skip-gp for the Python-only subset)"
        )

    for env_key, label in (("GP_TAMPER_MODE", "GP_TAMPER_MODE=1"), ("GP_TAMPER_SPLIT", "GP_TAMPER_SPLIT=1")):
        gp_env = dict(os.environ)
        gp_env[env_key] = "1"
        gp_res = subprocess.run(
            [gp_bin, "-q", "-s", "128M", str(gp_script.name)],
            cwd=str(script_dir),
            env=gp_env,
            capture_output=True,
            text=True,
        )
        if gp_res.returncode == 0:
            raise RuntimeError(f"TAMPER_SUITE_FAILURE: {label} was NOT rejected!")
        last_line = (gp_res.stdout.strip().splitlines() or ["nonzero"])[-1]
        print(f"[PASS] Negative control {label:<16} -> rejected (exit={gp_res.returncode}): {last_line}")

    print("ALL_6_NEGATIVE_CONTROL_TESTS_PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
