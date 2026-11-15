#!/usr/bin/env python3
"""Compare the numbers of the statements in the two forms of each minimal paper.

The script builds the designed form and the plain form of each paper with tectonic, in a
temporary folder, and reads the labels that LaTeX writes. It checks two things:

  * the two forms have the same labels, apart from the figures that the plain form does not have;
  * each labelled theorem, lemma, proposition, corollary and equation, and each section of the
    first level, has the same number in the two forms.

A figure can have another number, because the plain form has fewer figures. A subsection can have
another number, because the plain form has another introduction.

    python3 plain/compare_numbers.py

Exit code 0 if the numbers agree for the three papers, and 1 if not. The script needs tectonic.
make_plain.py does the other check: every statement and every proof has the same text.
"""
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPERS = ["forest", "pancyclic", "exact-maximum"]
SAME_NUMBER = ("thm", "lem", "prop", "cor", "eq")


def labels(folder, name, work):
    """Build <name>.tex of a paper folder, and return {label: number} from its .aux file."""
    subprocess.run(
        ["tectonic", "--keep-intermediates", "--outdir", str(work), f"{name}.tex"],
        cwd=folder, check=True, capture_output=True,
    )
    found = {}
    for line in (work / f"{name}.aux").read_text(encoding="utf-8").splitlines():
        match = re.match(r"\\newlabel\{([^}@]*)\}\{\{([^}]*)\}", line)
        if match:
            found[match[1]] = match[2]
    return found


def compare(paper, work):
    designed = labels(ROOT / paper, paper, work)
    plain = labels(ROOT / paper, f"{paper}-plain", work)
    problems = []
    for label in sorted(set(designed) - set(plain)):
        if not label.startswith("fig:"):
            problems.append(f"the plain form has no label {label}")
    for label in sorted(set(plain) - set(designed)):
        problems.append(f"the designed form has no label {label}")
    checked = 0
    for label, number in designed.items():
        kind = label.split(":")[0]
        first_level = kind == "sec" and "." not in number
        if label in plain and (kind in SAME_NUMBER or first_level):
            checked += 1
            if plain[label] != number:
                problems.append(f"{label} is {number} in the designed form and {plain[label]} in the plain form")
    print(f"{paper}: {checked} statements, equations and sections have the same number"
          + ("" if not problems else f"; {len(problems)} problems"))
    for problem in problems:
        print(f"  {problem}")
    return not problems


def main():
    with tempfile.TemporaryDirectory() as folder:
        results = [compare(paper, pathlib.Path(folder)) for paper in PAPERS]
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
