"""Compare the paper's proof citations with the Lean dependency audit."""

from pathlib import Path
import json
import re


def same(label, actual, expected):
    if actual != expected:
        raise SystemExit(f"{label}\nFound {actual}\nExpected {expected}")


def read_tex(path):
    def include(match):
        return read_tex(path.parent / (match[1] + ".tex"))

    return re.sub(r"\\input\{([^}]+)\}", include, path.read_text())


def paper_results():
    tex = read_tex(Path("paper/parity_tsp.tex"))
    events = re.compile(
        r"\\begin\{(?:theorem|lemma|proposition|corollary)\}\s*\\label\{([^}]+)\}"
        r"|\\begin\{proof\}(?:\[(.*?)\])?(.*?)\\end\{proof\}", re.S
    )
    labels, citations = set(), {}
    current = None
    for event in events.finditer(tex):
        label, heading, body = event.groups()
        if label:
            if label in labels:
                raise SystemExit(f"Duplicate result {label}")
            current = label
            labels.add(label)
        else:
            if heading:
                current = re.search(r"\\ref\{([^}]+)\}", heading)[1]
            if not current or current in citations:
                raise SystemExit(f"Ambiguous proof at {event.start()}")
            citations[current] = set(re.findall(r"\\ref\{([^}]+)\}", body))
            current = None
    same("Proof labels", set(citations), labels)
    return {n: cites & labels for n, cites in citations.items()}


def audit_coverage():
    audit = Path("scripts/Audit.lean").read_text()
    libs = {"Parity", "TSP"}
    files = {f"{d}.{p.stem}" for d in libs for p in Path(d).glob("*.lean")}
    entries, goals = set(), set()
    for path in Path("palomar").glob("*/comparator.json"):
        cfg = json.loads(path.read_text())
        entries.add(cfg["solution_module"])
        goals.update(cfg["theorem_names"])
        for field in ("challenge_module", "solution_module"):
            src = path.parent / (cfg[field].split(".")[-1] + ".lean")
            statements = re.findall(r"^theorem (\w+)[^\n]*(.*?)(?=\n\S|\Z)",
                                    src.read_text(), re.M | re.S)
            names = {name for name, body in statements
                     if field == "solution_module" or re.search(r"\bsorry\b", body)}
            same(str(src), names, {g.split(".")[-1] for g in cfg["theorem_names"]})
        metadata = (path.parent / "formalization.yaml").read_text()
        same(str(path), set(re.findall(r"^\s+lean: (\S+)", metadata, re.M)),
             set(cfg["theorem_names"]))
    same("Audit imports", set(re.findall(r"^import all (\S+)", audit, re.M)),
         libs | files | entries)
    block = audit.split("meta def solutionResults")[1].split("meta def standardAxioms")[0]
    same("Compared results", set(re.findall(r"\x60\x60([\w.]+)", block)), goals)


def check_routes():
    paper = paper_results()
    lean, labels = {}, {}
    rows = Path(".lake/route_deps.tsv").read_text().splitlines()
    for line in rows:
        _, name, refs, _ = line.split("\t")
        label, = set(refs.split(",")) & paper.keys()
        labels[name] = label
    for line in rows:
        _, name, _, deps = line.split("\t")
        label = labels[name]
        lean.setdefault(label, set()).update(labels[d] for d in deps.split(",") if d)
        lean[label].discard(label)
    same("Paper results outside the Lean proof", set(paper) - set(lean), {"thm:hardness"})
    for label in lean:
        same(label, lean[label], paper[label])
    print("Proof dependencies agree. The application theorem requires a separate realization proof.")


if __name__ == "__main__":
    audit_coverage()
    check_routes()
