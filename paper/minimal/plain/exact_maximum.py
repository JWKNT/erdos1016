"""Recipe for the plain form of the maximum-cycles paper. make_plain.py describes the format."""

SOURCE = "exact-maximum/exact-maximum.tex"
OUTPUT = "exact-maximum/exact-maximum-plain.tex"
HEADER = "The maximum-cycles paper in plain LaTeX."
TITLE = r"The maximum number of cycles in a graph of large rank"
MAIN_THEOREM_NAME = None

ABSTRACT = r"""
Let $\psi(r)$ be the largest number of cycles in a graph of cyclomatic number $r$. We prove that,
for all sufficiently large $r$,
\[
  \psi(2q+1)=2^{2q}+\bigl(2q+\tfrac12\bigr)2^{q}-3q,\qquad
  \psi(2q+2)=2^{2q+1}+\bigl(2q+\tfrac92\bigr)2^{q}-3q-4 .
\]
Cubic graphs of Horak and Kim have these numbers of cycles. In particular
$\psi(r)\sim2^{r-1}$, which Entringer and Slater conjectured in 1981. The proof uses an estimate
for random even subgraphs, which a companion paper proves. The theorem has a formal proof in
Lean~4, and the Lean kernel has checked it.
"""

# Five figures stay: the extremal graph, and the four structures that the proofs are about.
FIGURES = {
    "fig:ring": "keep",
    "fig:plan": "drop",
    "fig:outside": "drop",
    "fig:links": "drop",
    "fig:local": "drop",
    "fig:layers": "keep",
    "fig:free": "drop",
    "fig:ladder": "keep",
    "fig:gadgets": "drop",
    "fig:turn": "drop",
    "fig:glue": "keep",
    "fig:shapes": "drop",
    "fig:endpiece": "drop",
    "fig:slabs": "drop",
    "fig:chain": "keep",
}

BOXES = [
    # Section 1
    (r"\begin{idea}{cycles and outside parts}", ("unbox", "")),
    # Section 2
    (r"\begin{notation}{multigraphs, cuts, regions and outside parts}", ("replace", "95f847c367b0", r"""
From here on a graph may have loops and parallel edges. We say \emph{multigraph} to stress
this, and \emph{simple graph} to exclude it. A loop adds two to the degree of its vertex. A loop is
a cycle of length one, and two parallel edges form a cycle of length two. A multigraph is
\emph{cubic} if every vertex has degree three, and \emph{subcubic} if every vertex has degree at
most three. The \emph{girth} is the length of a shortest cycle. We write $c(G)$ for the number of
cycles of $G$. If we replace an edge by a path, the rank and the number of cycles do not change.
So $\psi(r)$ is also the largest number of cycles of a multigraph of rank $r$.

For a set $A$ of vertices, $G[A]$ is the induced subgraph, $G-A$ is $G[V(G)\sm A]$, and
$\delta A$ is the set of edges with exactly one end in $A$. A \emph{region} is a nonempty set $A$
such that $G[A]$ is connected. A region is \emph{cyclic} if $G[A]$ contains a cycle. A
\emph{cyclic cut} is a set $\delta X$ such that $G[X]$ and $G-X$ each contain a cycle; its
\emph{size} is $|\delta X|$.

Throughout, $\xi$ is a uniformly random element of $\Z(G)$. For a region $A$, the event
$\cO_A$ is the event $\xi\cap\delta A=\emptyset$. For a set $P$ of vertices and an even subgraph
$\xi$, the \emph{outside part} of $\xi$ is $\xi\cap E(G-P)$, the set of its edges without an end
in $P$. We write $q(G,P)$ for the probability that the outside part of $\xi$ is a forest.
""")),
    # Section 4
    (r"\begin{idea}{the content of the lemma}", ("unbox", "The lemma says the following.\n")),
    # Section 5
    (r"\begin{idea}{the results of this section}", ("unbox", "This section has two results.\n")),
    (r"\begin{idea}{the content of Lemma~\ref{lem:path}}", ("replace", "f0b130ebb0c3", r"""
The next lemma has no hypothesis on the number of paths. It compares $N$ with a pole that has
exactly two vertices in each layer between the ports; $N$ has $2\Delta$ vertices more. So at most
$6\Delta+2$ vertices of $N$ lie outside the thin layers, and $\Delta$ is at most the rank of $J$.
Between two thin layers a cycle has at most two ways to continue. Statement~(d) counts the
cycles by their edges on $A$. It follows that a pole in which $J$ has a small rank has few cycles.
""")),
    (r"\begin{idea}{outline of the proof of Proposition~\ref{prop:thin}}",
     ("unbox", "We outline the proof of the next proposition.\n")),
    # Section 6
    (r"\begin{idea}{the results of this section}", ("unbox", "")),
    (r"\begin{idea}{outline of the proof of Theorem~\ref{thm:fourcut}}",
     ("unbox", "We outline the proof of Theorem~\\ref{thm:fourcut}.\n")),
    # Section 7
    (r"\begin{idea}{outline of the proof}", ("unbox", "We outline the proof.\n")),
    (r"\begin{notation}{joins and forest proportions}", ("replace", "4695bc3f606a", r"""
Let $N$ be a connected subcubic multigraph. Its vertices of degree less than three are its
\emph{boundary vertices}, and its \emph{deficit} $d(N)$ is the sum of $3-\deg v$ over all
vertices $v$. A count of edge ends gives
\begin{equation}\label{eq:deficit}
  |V(N)|=2\beta(N)-2+d(N).
\end{equation}
Let $T$ be a set of boundary vertices of even size. A \emph{$T$-join} of $N$ is a set of edges
in which the vertices of $T$ have odd degree and all other vertices have even degree. There are
$2^{\beta(N)}$ of them. The \emph{forest proportion} of $T$ is the proportion of the $T$-joins that
are forests, and $T$ is \emph{rigid} if every $T$-join is a forest. For $T=\emptyset$ the
$T$-joins are the even subgraphs, only the empty one is a forest, and the forest proportion is
$2^{-\beta(N)}$.

We also fix two constants: $R_{*}=R_{1/20}$ and $B=2R_{*}+2^{100}+1$, with $R_{1/20}$ as in
Section~\ref{sec:layers}. Then $\Theta_{1/20}(k)+k\le B(k+1)^{2}$ for all $k\ge1$.
""")),
    (r"\begin{idea}{outline of Lemmas~\ref{lem:fullfive} and~\ref{lem:piecesfive}}", ("replace", "ade8df5a2b04", r"""
Lemma~\ref{lem:affine} needs a girth that grows with the number of boundary vertices. For a
bounded number of boundary vertices, girth five is sufficient (Lemma~\ref{lem:piecesfive}).
Girth four is not sufficient: in a ladder, the two ends of one rail form a rigid set. The proof
has two steps. First, a multigraph of girth five with a full pair is small. It consists of
capped ladders, and a capped ladder has many cycles with at most four edges
(Lemma~\ref{lem:fullfive}). Second, a large piece with a forest proportion of at least
$\frac35$ is thin and long. So it contains many disjoint parts that are thin and long. Such a
part has many disjoint slabs. For one of the slabs, a rigid set of the part would give a full
pair in the slab. So the part has no rigid set, and each part loses a fixed proportion of the
forests.
""")),
    (r"\begin{notation}{constants and short cycles for the rest of this section}", ("replace", "0faeb37b8bb0", r"""
We fix the following constants and notions for the rest of this section. The numbers $C_0$ and
$C_1$ are as in Lemma~\ref{lem:affine}, and $F_0$ is as in Lemma~\ref{lem:piecesfive}. Let
$\Lambda_0\ge7$ be a fixed integer such that every integer $d\ge\Lambda_0$ satisfies
\[
  \bigl(C_0\log(d+2)\bigr)^{C_0+9}\le d,\qquad (d+2)^{C_0}\le2\,d^{\,C_0},\qquad d^{2}\ge20\,C_1 .
\]
Then $C_0\log(d+2)\le d$. Let $C_2\ge4$ be a number with $C_2\ge F_0(2\Lambda)$ for
$4\le\Lambda<\Lambda_0$. For an integer $\Lambda\ge4$ we put $\Phi(\Lambda)=C_1\Lambda^{4}$ if
$\Lambda\ge\Lambda_0$, and $\Phi(\Lambda)=C_2$ if $\Lambda<\Lambda_0$. A cycle is
\emph{$\Lambda$-short} if $\Lambda\ge\Lambda_0$ and its length is less than
$C_0\log(\Lambda+2)$. So no cycle is $\Lambda$-short if $\Lambda<\Lambda_0$. For a multigraph $G$
and a set $P$ of vertices, $\nu_\Lambda(G,P)$ is the largest number of pairwise disjoint
$\Lambda$-short cycles of $G-P$.
""")),
    (r"\begin{idea}{two links give a separator}", ("unbox", "")),
    (r"\begin{idea}{the purpose of the packing bound}", ("unbox", "")),
]

EDITS = [
    (r"""\section{The result and the plan}\label{sec:intro}

\subsection{The result}

""", r"""\section{Introduction}\label{sec:intro}

This paper determines the largest number of cycles in a graph of a given cyclomatic number, for
all large values of this number. We begin with the definitions and the earlier results.

"""),
    # The earlier results are a paragraph, not a list.
    (r"""in a graph of rank $r$.
\begin{itemize}[leftmargin=1.4em]
\item Entringer""", r"""in a graph of rank $r$.
Entringer"""),
    (r"""conjectured that $\psi(r)\sim2^{r-1}$.
\item Aldred""", r"""conjectured that $\psi(r)\sim2^{r-1}$.
Aldred"""),
    (r"""$\psi(r)\le\frac{15}{16}2^{r}$.
\item Alahmadi""", r"""$\psi(r)\le\frac{15}{16}2^{r}$.
Alahmadi"""),
    (r"""has at most $2^{r-1}$ cycles.
\item Horak""", r"""has at most $2^{r-1}$ cycles.
Horak"""),
    (r"""\end{equation}
\end{itemize}
For odd rank""", r"""\end{equation}
For odd rank"""),
    # The three cases are in the text, not in a chart.
    (r"""\subsection{The three cases of the proof}
""", r"""\subsection{Outline of the proof}
"""),
    (r"""For the upper bound there are three cases (Figure~\ref{fig:plan}). A \emph{cyclic cut} is a set of
edges whose deletion leaves two parts that each contain a cycle. The number $H(r)-2^{r-1}$ is of
order $r\,2^{r/2}$, so the three bounds give the theorem (Section~\ref{sec:proof}).
""", r"""For the upper bound there are three cases. A \emph{cyclic cut} is a set of edges whose deletion
leaves two parts that each contain a cycle. In Case~1 the graph $G$ has a cyclic cut of at most
three edges. Then $G$ has at most $2^{r-1}+O(2^{r/2})$ cycles
(Proposition~\ref{prop:threecut}). In Case~2 the graph $G$ has no such cut, and it has a cycle
of length four. Then $G$ is a ring, with at most $H(r)$ cycles, or $G$ has fewer than $2^{r-1}$
cycles (Theorem~\ref{thm:fourcut} and Corollary~\ref{cor:ringmax}). In Case~3 the graph $G$ has
no such cut and no cycle of length four. Then $G$ has girth at least five, and it has fewer than
$2^{r-1}$ cycles (Theorem~\ref{thm:half}). The number $H(r)-2^{r-1}$ is of order $r\,2^{r/2}$,
so the three bounds give the theorem (Section~\ref{sec:proof}).
"""),
    (r"""\subsection{Outside parts and the forest estimate}

""", ""),
    (r"""its \emph{outside part} (Figure~\ref{fig:outside}). If a cycle meets""",
     r"""its \emph{outside part}. If a cycle meets"""),
    # The order of the sections, at the end of the outline.
    (r"""forests (Section~\ref{sec:half}).

\subsection{Authorship and verification}\label{sec:status}
""", r"""forests (Section~\ref{sec:half}).

The paper has this order. Section~\ref{sec:tools} states the results of~\cite{Forest} that we
use. Section~\ref{sec:leading} proves that $\psi(r)\le(\half+o(1))2^{r}$.
Section~\ref{sec:layers} has a lemma on distance layers, and Section~\ref{sec:poles} counts the
paths between two given ends. Section~\ref{sec:cuts} counts the cycles of the rings and has
Cases~1 and~2. Section~\ref{sec:half} has Case~3, and Section~\ref{sec:proof} completes the
proof of Theorem~\ref{thm:exact}.

\subsection{Authorship and verification}\label{sec:status}
"""),
    # References to the figures that are removed.
    (r"""by an edge to $B$ (Figure~\ref{fig:links}). Let $\ell(A,B)$""",
     r"""by an edge to $B$. Let $\ell(A,B)$"""),
    (r"""from $G[X^{+}]$ (Figure~\ref{fig:local}). For each edge""",
     r"""from $G[X^{+}]$. For each edge"""),
    (r"""leads to $L_{i-1}$ (Figure~\ref{fig:free}). Two consecutive""",
     r"""leads to $L_{i-1}$. Two consecutive"""),
    ("into a pole $N'$\n(Figure~\\ref{fig:gadgets}) and apply", "into a pole $N'$\nand apply"),
    (r"""before $\tau_i$ (Figure~\ref{fig:turn}). Then it turns""",
     r"""before $\tau_i$. Then it turns"""),
    (r"""of two shapes (Figure~\ref{fig:shapes}).""", r"""of two shapes."""),
    (r"""of the first tile (Figure~\ref{fig:endpiece}), and let $Z$""",
     r"""of the first tile, and let $Z$"""),
    (r"""$M$ is rigid (Figure~\ref{fig:slabs}).""", r"""$M$ is rigid."""),
]
