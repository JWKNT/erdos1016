"""Recipe for the plain form of the pancyclic paper. make_plain.py describes the format."""

SOURCE = "pancyclic/pancyclic.tex"
OUTPUT = "pancyclic/pancyclic-plain.tex"
HEADER = "The pancyclic paper in plain LaTeX."
TITLE = r"The minimum number of edges in a pancyclic graph:\\ a short proof"
MAIN_THEOREM_NAME = None

ABSTRACT = r"""
A graph on $n$ vertices is pancyclic if it has a cycle of every length from $3$ to $n$. Let
$n+h(n)$ be the least number of edges of such a graph. We prove that
\[
  \log_2n+\log^{*}n-O(1)\;\le\;h(n)\;\le\;\lfloor\log_2n\rfloor+\log^{*}n+1 .
\]
This answers Problem~\#1016 of Erd\H{o}s. The lower bound follows from an estimate for random
even subgraphs, which a companion paper proves. The upper bound is a construction. Both bounds
are formalised in Lean~4.
"""

# One figure stays: the construction of the upper bound.
FIGURES = {
    "fig:tower": "drop",
    "fig:necklace": "keep",
}

BOXES = [
    (r"\begin{notation}{even subgraphs and outside parts}", ("replace", "28c186408863", r"""
For a graph $G$, an \emph{even subgraph} is a set of edges that meets every vertex an even
number of times. With symmetric difference as addition, the even subgraphs form a vector space
$\Z(G)$ over $\mathbb{F}_2$. Its dimension is the \emph{rank}
$\beta(G)=|E(G)|-|V(G)|+\comp(G)$, where $\comp(G)$ is the number of components. A cycle is a
nonzero element of $\Z(G)$, so a graph of rank $r$ has at most $2^{r}-1$ cycles.

Let $W$ be a subgraph of $G$, with $r=\beta(G)$, $t=\beta(W)$ and $m=|E(W)|$. For an even
subgraph $\xi$ we call $\xi\sm E(W)$ its \emph{outside part}. The map $\xi\mapsto\xi\sm E(W)$ is
linear on $\Z(G)$ with kernel $\Z(W)$. So there are $2^{r-t}$ outside parts. Let $p(G,W)$ be the
proportion of the outside parts that are forests. Each outside part comes from $2^{t}$ even
subgraphs. So $p(G,W)$ is also the probability that $\xi\sm E(W)$ is a forest, for a uniformly
random $\xi\in\Z(G)$.
""")),
    (r"\begin{idea}{outline of the proof}", ("replace", "ce76569c1421", r"""
The proof uses a number $\Phi(R)\le1$ that measures how well a graph of rank at least $R$ can
fill an interval of cycle lengths. In a graph with many cycle lengths we find a small subgraph
$W$ that already contains the short cycles (Lemma~\ref{lem:witness}). By the forest estimate for
$W$, the number $\Phi$ decreases by a factor of almost two when the rank grows from $R$ to
$2^{256R}$ (Proposition~\ref{prop:halving}). The number of these steps below a rank $r$ is
$\lgs r-O(1)$.
""")),
    (r"\begin{idea}{outline of the construction}", ("replace", "618d3527e132", r"""
The construction is a chain of $k$ segments of one long cycle (Figure~\ref{fig:necklace}).
Segment $i$ has a chord between its two ends. So a path can pass it in two ways, and the two
ways differ in length by $2^{i}$. The chain therefore has $2^{k}$ paths of consecutive lengths,
and it uses $k$ chords. A few more chords close shorter and shorter initial parts of the chain,
and these give the short cycles. The construction follows~\cite{KNT}.
""")),
]

EDITS = [
    (r"""\section{The result}
""", r"""\section{Introduction}
"""),
    # The table of the two pairs of bounds becomes a sentence.
    (r"""\begin{center}\small
\begin{tabular}{@{}p{5.4cm}p{3.9cm}p{4.3cm}@{}}
\toprule
 & \textsf{\textbf{lower bound for $h(n)$}} & \textsf{\textbf{upper bound for $h(n)$}}\\
\midrule
Bondy~\cite{Bondy}, stated without proof & $\log(n-1)-1$ & $\log n+\lgs n+O(1)$\\
Theorem~\ref{thm:main} & $\log n+\lgs n-A$ & $\lfloor\log n\rfloor+\lgs n+1$\\
\bottomrule
\end{tabular}
\end{center}

A count of cycles gives the lower bound of Bondy: a connected graph""",
     r"""Bondy~\cite{Bondy} stated without proof that
\[
  \log(n-1)-1\;\le\;h(n)\;\le\;\log n+\lgs n+O(1).
\]
A count of cycles gives his lower bound: a connected graph"""),
    # The outline of the proof, which the designed paper has as five sentences on its first page.
    (r"""the forest estimate, which we state in
Section~\ref{sec:input}.
""", r"""the forest estimate, which we state in
Section~\ref{sec:input}.

We outline the proof of the lower bound. A pancyclic graph with $n$ vertices and $n+h$ edges has
rank $h+1$, and its cycles have $n-2$ different lengths. A graph of rank $r$ has fewer than
$2^{r}$ cycles. This gives only $h\ge\log n-1$. For a better bound, take a small subgraph $W$
that already contains cycles of all short lengths. A cycle through an edge of $W$ is determined
by its part outside $W$, up to at most $|E(W)|$ lengths, and this part is a forest. By the forest
estimate, at most $\half+o(1)$ of all outside parts are forests. So the largest possible density
of cycle lengths decreases by a factor of almost two when the rank grows from $R$ to $2^{256R}$.
The halving repeats at each scale of a tower of exponentials, and this gives the term $\lgs n$
(Section~\ref{sec:lower}). For the upper bound, $k$ chords with path lengths $1,2,4,\dots$ give
$2^{k}$ consecutive cycle lengths, and $\lgs k$ further chords supply the short lengths
(Section~\ref{sec:upper}).
"""),
]
