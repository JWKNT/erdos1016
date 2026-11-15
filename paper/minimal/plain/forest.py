"""Recipe for the plain form of the forest paper. make_plain.py describes the format."""

SOURCE = "forest/forest.tex"
OUTPUT = "forest/forest-plain.tex"
HEADER = "The forest paper in plain LaTeX."
TITLE = r"The forest proportion of a random even subgraph"
MAIN_THEOREM_NAME = "Forest estimate"

ABSTRACT = r"""
An even subgraph of a graph is a set of edges that meets every vertex an even number of times.
Let $\Gamma$ be a connected graph of large rank $r$ in which a small set $P$ of vertices is
marked and all other vertices have degree three. We prove that, for a uniformly random even
subgraph of $\Gamma$, the edges without an end in $P$ form a forest with probability at most
$\frac12+20/\log\log\log r$. The constant $\frac12$ cannot be lowered. The proof is a
second-moment argument for the cycles of moderate length that are components of the random even
subgraph. The estimate has a formal proof in Lean~4, and the Lean kernel has checked it.
"""

# One figure stays: the definition of a link, which the whole proof uses.
FIGURES = {
    "fig:outside": "drop",
    "fig:links": "keep",
    "fig:twocycles": "drop",
    "fig:split": "drop",
}

BOXES = [
    (r"\begin{idea}{the proof in three steps}", ("replace", "43ec2d41b029", r"""
The proof of Theorem~\ref{thm:forest} has three steps. First, if $\Gamma-P$ has many pairwise
disjoint short cycles, the estimate follows from Lemma~\ref{lem:smallcuts}. So we may delete a
small maximal family of them, and a graph $J$ of large girth remains. Second, the graph $J$ has
many cycles with between $6\log r$ and $\log r\sqrt{\log\log r}$ edges. Their total weight
$\sum_C2^{-|C|}$ is at least $(\frac18-o(1))\ln\log\log r$ (Lemma~\ref{lem:weight}). Third, for
such a cycle $C$, the event that $C$ is a component of $\xi$ has probability at least
$2^{-|C|}$, and then the outside part of $\xi$ is not a forest. Most pairs of these events are
correlated by a factor of at most two (Lemma~\ref{lem:link}). With this factor two, the second
moment of a weighted number $Z$ of these events is at most $2\mu^{2}+K\mu$, and
Lemma~\ref{lem:second} then gives $\PP(Z=0)\le\half+K/(4\mu)$.
""")),
    (r"\begin{notation}{regions and the random even subgraph}", ("replace", "de4dc134cd68", r"""
For a set $A$ of vertices of a multigraph $G$, let $\delta A$ be the set of the edges with
exactly one end in $A$. A \emph{region} is a nonempty set $A$ of vertices such that $G[A]$ is
connected. A region is \emph{cyclic} if $G[A]$ contains a cycle. Throughout, $\xi$ is a uniformly
random element of $\Z(G)$. For a region $A$, the \emph{cut event} $\cO_A$ is the event
$\xi\cap\delta A=\emptyset$.
""")),
    (r"\begin{idea}{the correlation of two cut events}", ("unbox", "")),
    (r"\begin{idea}{the content of this section}",
     ("unbox", "We first describe the content of this section.\n")),
    (r"\begin{notation}{the setting of this section}", ("replace", "8262a25538b2", r"""
Throughout this section, $\Gamma$ is a connected subcubic multigraph, and $U$ is a set of its
vertices such that every vertex outside $U$ has degree $3$. We suppose that $J=\Gamma-U$ is a
simple graph of girth greater than $D$, where $D\ge3$ is an integer, and we put
$s=\lfloor(D-1)/2\rfloor$. The \emph{girth} is the length of a shortest cycle. Let $L\ge1$ be an
integer, and let $\mathcal{C}$ be the set of the cycles of $J$ of length at most $L$. Let $v$ be
the number of vertices of $J$, and let $d_J=\sum_{u\in V(J)}(3-\deg_Ju)$ be its \emph{deficit}.
This is the number of edges between $V(J)$ and $U$, so $d_J\le3|U|$.
""")),
]

EDITS = [
    # The introduction starts with the question and the result.
    (r"""\section{The estimate}\label{sec:intro}

\subsection{The result}

""", r"""\section{Introduction}\label{sec:intro}

The even subgraphs of a graph are the sets of edges that meet every vertex an even number of
times. They form a vector space over $\mathbb{F}_2$, and we consider a uniformly random element
of this space. Let the graph be large, and let all vertices outside a small marked set $P$ have
degree three. We ask how often the edges of the random even subgraph without an end in $P$ form
a forest. The main result, Theorem~\ref{thm:forest}, is that the probability of this event is at
most $\frac12+o(1)$, and the constant $\frac12$ cannot be lowered. A bound of this kind limits
the number of cycles that meet $P$: the edges of such a cycle without an end in $P$ form a
proper subset of a cycle, hence a forest.

We begin with the definitions.
"""),
    # References to the figures that are removed.
    (r"""the set of its edges without an end in $P$ (Figure~\ref{fig:outside}). We""",
     r"""the set of its edges without an end in $P$. We"""),
    (r"""with at most $t$ edges (Figure~\ref{fig:twocycles}). For a link that is an edge,""",
     r"""with at most $t$ edges. For a link that is an edge,"""),
    ("The construction has two steps\n(Figure~\\ref{fig:split}).", "The construction has two steps."),
    # The caption of the figure of links says what the labels in the drawing said.
    ("  \\node[note, text=black] at (3,1.05) {two links: the edge $e$ and the component $Y_1$};\n", ""),
]
