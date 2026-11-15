#!/usr/bin/env python3
"""Write the plain forms of the three minimal papers.

Each paper of this folder has two forms. The designed form (for example forest/forest.tex) has a
title block, the proof in a few numbered sentences, boxed statements, idea and notation boxes,
and annotated figures. The plain form (forest/forest-plain.tex) is an ordinary LaTeX article: an
abstract, an introduction, statements and proofs, and the figures that such an article has.

This script makes the plain form from the designed source and from a recipe (forest.py,
pancyclic.py and exact_maximum.py in this folder). It copies every statement and every proof
without a change, so the two forms have the same mathematics and the same statement numbers. A
recipe has the abstract, the changes of the introduction, the prose that takes the place of each
box, and the decision for each figure.

    python3 plain/make_plain.py             write <paper>/<paper>-plain.tex for the three papers
    python3 plain/make_plain.py --check     exit code 1 if a written file is not the output
    python3 plain/make_plain.py --digests   print the digest of each box, for a recipe

The script stops with an error, and writes nothing for that paper, in each of these cases:
  * an edit of a recipe does not apply exactly once;
  * a box has no entry in the recipe, or the recipe replaces a box whose text has changed;
  * a figure has no decision, or the text refers to a figure that is removed;
  * a statement or a proof of the plain form is not the statement or the proof of the source.
So a change of a designed paper goes into the plain paper, or the script says where a recipe
needs a change.
"""
import hashlib
import importlib.util
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
PAPERS = ["forest", "pancyclic", "exact_maximum"]

BOX = re.compile(r"^\\begin\{(idea|notation|fineprint)\}(\{.*\})?\n", re.M)
FIGURE = re.compile(r"^\\begin\{figure\}.*?^\\end\{figure\}\n", re.M | re.S)
STATEMENT = re.compile(
    r"^\\begin\{(theorem|lemma|proposition|corollary|proof)\}(.*?)^\\end\{\1\}", re.M | re.S
)
FIGURE_MENTION = re.compile(r"\s*\(Figure~\\ref\{fig:[a-z]+\}\)")
# Commands and environments of the designed style. None of them is in a plain paper.
DESIGNED_ONLY = [
    "\\begin{idea}", "\\begin{notation}", "\\begin{fineprint}", "maintheorem", "\\step{",
    "\\needroom", "\\fronthead", "\\contentsblock", "\\maketitleblock", "\\papertitle",
    "\\sffamily", "\\textsf", "leftmargin=", "\\newpage",
]
# The designed figures have two colours. The plain figures are black and grey.
FIGURE_COLOURS = {"accent": "black", "warm": "black", "ink": "black", "slate": "darkgray"}
FIGURE_STYLES = r"""\tikzset{
  vtx/.style={circle, fill=black, inner sep=1.35pt},
  port/.style={circle, draw=black, fill=white, line width=0.8pt, inner sep=1.5pt},
  edge/.style={line width=0.55pt},
  hot/.style={line width=1.1pt},
  cool/.style={line width=1.1pt},
  region/.style={draw=black, fill=black!7, line width=0.6pt, rounded corners=6pt},
  note/.style={font=\footnotesize},
}"""
TIKZ_LIBRARIES = [
    ("decorations.markings", "decoration"),
    ("arrows.meta", "Stealth"),
    ("positioning", " of "),
    ("calc", "($"),
]


class Stop(Exception):
    """The source and the recipe do not agree."""


def load_recipe(name):
    spec = importlib.util.spec_from_file_location(name, HERE / f"{name}.py")
    if spec is None or spec.loader is None:
        raise Stop(f"no recipe {name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def found(pattern, text, what):
    """The match of a pattern that the text must have."""
    match = re.search(pattern, text, re.M)
    if match is None:
        raise Stop(f"the source has no {what}")
    return match


def read_source(path):
    """The text of a paper, with the files of sections/ in the place of their \\input lines."""
    text = path.read_text(encoding="utf-8")

    def include(match):
        return (path.parent / f"{match[1]}.tex").read_text(encoding="utf-8")

    return re.sub(r"^\\input\{(sections/[a-z]+)\}\n", include, text, flags=re.M)


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:12]


def boxes(text):
    """Each box of the text: (start, end, kind, first line, body, whole block)."""
    for match in BOX.finditer(text):
        closing = f"\\end{{{match[1]}}}\n"
        end = text.index(closing, match.end())
        yield (match.start(), end + len(closing), match[1], match[0].rstrip("\n"),
               text[match.end():end], text[match.start():end + len(closing)])


def do_figures(text, decisions, name):
    """Keep or remove each figure. Return the text and the labels of the figures that stay."""
    seen = []

    def handle(match):
        labels = re.findall(r"\\label\{(fig:[a-z]+)\}", match[0])
        if len(labels) != 1:
            raise Stop(f"{name}: a figure has {len(labels)} labels")
        seen.append(labels[0])
        choice = decisions.get(labels[0])
        if choice == "keep":
            return recolour(match[0], name)
        if choice == "drop":
            return ""
        raise Stop(f"{name}: the recipe has no decision for the figure {labels[0]}")

    text = FIGURE.sub(handle, text)
    unknown = sorted(set(decisions) - set(seen))
    if unknown:
        raise Stop(f"{name}: the recipe names figures that the source does not have: {unknown}")
    return re.sub(r"\n{3,}", "\n\n", text), [label for label in seen if decisions[label] == "keep"]


def recolour(figure, name):
    """Put black and grey in the place of the two colours of a designed figure."""
    start = figure.index("\\caption{")
    drawing, rest = figure[:start], figure[start:]
    for colour, grey in FIGURE_COLOURS.items():
        drawing = re.sub(rf"\b{colour}\b", grey, drawing)
        if re.search(rf"\b{colour}\b", rest):
            raise Stop(f"{name}: the caption of a figure has the word {colour}")
    return drawing + rest


def do_boxes(text, entries, name):
    """Put prose in the place of each idea box and notation box. Fine print becomes a remark."""
    parts, position, index = [], 0, 0
    for start, end, kind, first, body, block in boxes(text):
        parts.append(text[position:start])
        position = end
        if kind == "fineprint":
            parts.append("\\begin{remark}\n" + body + "\\end{remark}\n")
            continue
        if index == len(entries):
            raise Stop(f"{name}: the recipe has no entry for the box {first}")
        key, action = entries[index]
        index += 1
        if key != first:
            raise Stop(f"{name}: box {index} of the source is {first}, and the recipe has {key}")
        if action[0] == "unbox":
            parts.append(action[1] + body)
        elif action[0] == "replace":
            if digest(block) != action[1]:
                raise Stop(f"{name}: the box {first} has changed (digest {digest(block)}). "
                           "Read the box, change the prose of the recipe, and put in this digest.")
            parts.append(action[2].strip("\n") + "\n")
        else:
            raise Stop(f"{name}: unknown action {action[0]} for the box {first}")
    if index != len(entries):
        raise Stop(f"{name}: the recipe has {len(entries)} box entries, and the source has {index}")
    parts.append(text[position:])
    return "".join(parts)


def replace_command(text, command, opening, closing):
    """\\command{...} becomes opening ... closing. The braces of the argument can be nested."""
    token = "\\" + command + "{"
    parts, position = [], 0
    while (start := text.find(token, position)) >= 0:
        depth, index = 1, start + len(token)
        while depth:
            if text[index] == "\\":
                index += 2
                continue
            depth += {"{": 1, "}": -1}.get(text[index], 0)
            index += 1
        parts += [text[position:start], opening, text[start + len(token):index - 1], closing]
        position = index
    parts.append(text[position:])
    return "".join(parts)


def mechanical(text, theorem_name):
    """The changes that need no decision: the same for the source and for the plain text."""
    if len(re.findall(r"\\begin\{maintheorem\}", text)) != 1:
        raise Stop("a paper has one main theorem")
    head = "\\begin{theorem}" + (f"[{theorem_name}]" if theorem_name else "")
    text = re.sub(r"\\begin\{maintheorem\}\{[^{}]*\}", lambda _: head, text)
    text = text.replace("\\end{maintheorem}", "\\end{theorem}")
    text = replace_command(text, "step", "\\emph{", "}")
    text = re.sub(r"^\\needroom\{[^{}]*\}\n", "", text, flags=re.M)
    text = re.sub(r"(\\begin\{(?:enumerate|itemize)\})\[leftmargin=[^\]]*\]", r"\1", text)
    return re.sub(r"(\\begin\{thebibliography\}\{\d+\})\\small", r"\1", text)


def statements(text):
    """The statements and the proofs of a text, without figures and without layout."""
    result = []
    for match in STATEMENT.finditer(text):
        body = FIGURE_MENTION.sub("", FIGURE.sub("", match[2] + "\n"))
        result.append((match[1], re.sub(r"\s+", " ", body).strip()))
    return result


def math_macros(text):
    """The macros of style/preamble.tex that the text uses."""
    preamble = (ROOT / "style" / "preamble.tex").read_text(encoding="utf-8")
    marker = "% ---------- macros of the mathematics ----------\n"
    lines = []
    for line in preamble[preamble.index(marker) + len(marker):].splitlines():
        match = re.match(r"\\newcommand\{\\([A-Za-z]+)\}", line)
        if not match:
            if line.strip():
                raise Stop(f"style/preamble.tex: the line is not a macro of the mathematics: {line}")
            continue
        if re.search(re.escape("\\" + match[1]) + r"(?![A-Za-z])", text):
            lines.append(line)
    return "\n".join(lines)


def preamble(recipe, source, body, kept):
    date = found(r"^\\renewcommand\{\\paperdate\}\{(.*)\}$", source, "date")[1]
    metadata = found(r"^\\hypersetup\{pdftitle=.*\}$", source, "line with the PDF title")[0]
    source_name = pathlib.Path(recipe.SOURCE).name
    lines = [
        f"% {recipe.HEADER}",
        f"% It is an ordinary article with the statements and the proofs of {source_name}.",
        "%",
        f"% The script ../plain/make_plain.py writes this file from {source_name} and from the recipe",
        f"% ../plain/{recipe.__name__}.py. Do not change this file by hand: change the source or the",
        "% recipe, and run the script.",
        f"% Build: tectonic --keep-logs {pathlib.Path(recipe.OUTPUT).name}",
        "\\documentclass[11pt]{article}",
        "\\usepackage[letterpaper,margin=1in]{geometry}",
        "\\usepackage[T1]{fontenc}",
        "\\usepackage{lmodern}",
        "\\usepackage{amsmath,amssymb,amsthm}",
    ]
    if kept:
        figures = "".join(FIGURE.findall(body))
        libraries = [library for library, sign in TIKZ_LIBRARIES if sign in figures]
        lines.append("\\usepackage{tikz}")
        if libraries:
            lines.append("\\usetikzlibrary{" + ",".join(libraries) + "}")
    lines += [
        "\\usepackage{url}",
        "\\usepackage[hidelinks]{hyperref}",
        "",
        "\\newtheorem{theorem}{Theorem}[section]",
        "\\newtheorem{lemma}[theorem]{Lemma}",
        "\\newtheorem{proposition}[theorem]{Proposition}",
        "\\newtheorem{corollary}[theorem]{Corollary}",
        "\\theoremstyle{remark}",
        "\\newtheorem*{remark}{Remark}",
        "\\numberwithin{equation}{section}",
        "\\setlength{\\emergencystretch}{2em}",
        "",
        "% Lean identifiers: typewriter, breakable at dots and underscores.",
        "\\DeclareUrlCommand\\lean{\\urlstyle{tt}}",
        "",
        math_macros(recipe.ABSTRACT + body),
    ]
    if kept:
        lines += ["", FIGURE_STYLES]
    lines += [
        "",
        metadata,
        "",
        f"\\title{{{recipe.TITLE}}}",
        "\\author{KNT, Astra, Fable~5.2\\thanks{Astra and Fable~5.2 are language models.",
        "  Section~\\ref{sec:status} states the part of each author.}}",
        f"\\date{{{date}}}",
        "",
        "\\begin{document}",
        "\\maketitle",
        "",
        "\\begin{abstract}",
        recipe.ABSTRACT.strip("\n"),
        "\\end{abstract}",
        "",
    ]
    return "\n".join(lines) + "\n"


def body_of(source):
    """The text of a paper from its first section to its end."""
    return source[source.index("\\section{"):source.index("\\end{document}")]


def show_digests(name):
    recipe = load_recipe(name)
    for _, _, kind, first, _, block in boxes(body_of(read_source(ROOT / recipe.SOURCE))):
        if kind != "fineprint":
            print(f"{name}  {digest(block)}  {first}")


def make(name):
    """The plain form of one paper: its text, its recipe, and what it has."""
    recipe = load_recipe(name)
    source = read_source(ROOT / recipe.SOURCE)
    body = body_of(source)

    text, kept = do_figures(body, recipe.FIGURES, name)
    text = do_boxes(text, recipe.BOXES, name)
    for number, (old, new) in enumerate(recipe.EDITS, 1):
        if text.count(old) != 1:
            raise Stop(f"{name}: edit {number} applies {text.count(old)} times, not once:\n{old}")
        text = text.replace(old, new)
    text = mechanical(text, recipe.MAIN_THEOREM_NAME)

    for word in DESIGNED_ONLY:
        if word in text:
            raise Stop(f"{name}: the plain text still has {word}")
    for label in re.findall(r"\\ref\{(fig:[a-z]+)\}", text):
        if label not in kept:
            raise Stop(f"{name}: the plain text refers to the removed figure {label}")
    before, after = statements(mechanical(body, recipe.MAIN_THEOREM_NAME)), statements(text)
    for index, (old, new) in enumerate(zip(before, after), 1):
        if old != new:
            raise Stop(f"{name}: statement or proof {index} ({old[0]}) is not that of the source:\n"
                       f"  source: {old[1][:300]}\n  plain:  {new[1][:300]}")
    if len(before) != len(after):
        raise Stop(f"{name}: the source has {len(before)} statements and proofs, the plain text {len(after)}")
    return preamble(recipe, source, text, kept) + text + "\\end{document}\n", recipe, len(before), kept


def main(arguments):
    check, show = "--check" in arguments, "--digests" in arguments
    failed = False
    for name in PAPERS:
        if show:
            show_digests(name)
            continue
        try:
            text, recipe, count, kept = make(name)
        except Stop as stop:
            print(f"error: {stop}")
            failed = True
            continue
        target = ROOT / recipe.OUTPUT
        if check:
            current = target.read_text(encoding="utf-8") if target.exists() else None
            state = "is the output of the script" if current == text else "is NOT the output of the script"
            failed = failed or current != text
            print(f"{recipe.OUTPUT} {state}")
        else:
            target.write_text(text, encoding="utf-8")
            print(f"{recipe.OUTPUT}: {count} statements and proofs as in {recipe.SOURCE}, "
                  f"{len(kept)} figures ({', '.join(kept) or 'none'})")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
