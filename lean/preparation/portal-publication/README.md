# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The playable 1-2-3 Conjecture (Anholcer et al., Conjecture 25)

## Original statement

    Let $G=(V,E)$ be a finite simple graph without isolated edges, let $\mathbb F$ be any field, and let $A\subseteq\mathbb F$ be any infinite set. Initially all edges are unweighted, and each edge $e\in E$ has an offer budget $f(e)=3$.
    
    In each round, Lister chooses a nonempty set $X$ of currently unweighted edges and an available value $a\in A$. After seeing both choices, Painter chooses any subset $X'\subseteq X$, possibly empty, and permanently assigns the offered value to every edge in $X'$. The available set becomes $A\setminus\{a\}$. For an edge $e$ that remains unweighted, its new budget is $f(e)-1$ if $e\in X\setminus X'$ and $f(e)$ otherwise.
    
    Painter loses if any still-unweighted edge has $f(e)=0$. When every edge has a weight and $w:E\to\mathbb F$ is the resulting weighting, Painter wins exactly when every edge $uv\in E$ satisfies
    $$
    \sum_{\substack{e\in E\\u\in e}} w(e) \ne \sum_{\substack{e\in E\\v\in e}} w(e).
    $$
    Is Painter guaranteed a winning strategy for every such $G$, $\mathbb F$, and $A$? This is $f$-unbalanceability for the stated initial budget.
    
    Keusch proved the ordinary 1-2-3 conjecture for weights in $\{1,2,3\}$. Theorem 18 of the source paper concerns vertex paintability of hypergraphs. The fixed fully unbalanced example from TrureTuring uses three copies of one three-vertex hyperedge over $\mathbb F_3$, with polynomial $p=(x_0+x_1-x_2)^3$, edge density $1$, and Alon–Tarsi number $4$. This example refutes the two hypergraph polynomial bounds in Conjectures 4 and 28.

## Source or original work

    Marcin Anholcer et al., “Alon–Tarsi for hypergraphs,” arXiv:2501.00157v2 (18 August 2026). Section 4, Conjecture 25, printed and PDF p. 18, with Definitions 23–24 on pp. 17–18. Restated in Section 5 on printed and PDF p. 19.

## Definitions and assumptions

    An isolated edge is a connected component isomorphic to $K_2$. Isolated vertices are allowed. Definition 23 requires a nonempty set of available values in every position. The initially infinite set stays infinite after any finite number of rounds.
