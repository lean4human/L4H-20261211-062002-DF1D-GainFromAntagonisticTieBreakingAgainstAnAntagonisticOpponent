# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Unilateral tie-breaking changes against an antagonistic opponent

## Original statement

    Let $S\subseteq\mathbb{Z}_{>0}$ be any nonempty subtraction set and $h\in\mathbb{Z}_{\ge 0}$ any initial heap size. For a pair of tie-breaking conventions $X$, let $o_X^1(h)$ and $o_X^2(h)$ denote the first and second players' totals in pure subgame-perfect equilibrium. The first letter of $X$ gives the first player's convention and the last gives the second player's convention. Write $\mathrm{F}$ for friendly tie-breaking and $\mathrm{A}$ for antagonistic tie-breaking.
    
    Is it true that a player whose opponent already uses antagonistic tie-breaking can never strictly increase their own total by switching from friendly to antagonistic tie-breaking? Equivalently, do both inequalities hold for every $S$ and $h$?
    
    $$
    o_{\mathrm{AvA}}^2(h)\le o_{\mathrm{AvF}}^2(h),\qquad
    o_{\mathrm{AvA}}^1(h)\le o_{\mathrm{FvA}}^1(h).
    $$

## Source or original work

    Anjali Bhagat, Tanmay Kulkarni, Urban Larsson and Divya Murali. Tie-breaking in self interest cumulative subtraction games. Second arXiv version, January 2026. Problem Six in Section Six, page thirteen. Definition Two in Section Two, pages four and five, gives the outcome function.

## Definitions and assumptions

    The players alternate removing pebbles from a single heap and keep what they remove. A removal of $s$ pebbles from a heap of size $h$ is legal when $s\in S\cap\{1,\ldots,h\}$. When no move is legal, the remaining payoff pair is $(0,0)$. Each player commits to a deterministic tie-breaking convention before play and uses it throughout the game.
    
    At each heap the first coordinate refers to the player about to move. Write $d(X)$ for the pair of conventions with the two roles exchanged. The candidate payoff pair for a legal removal of $s$ is
    
    $$
    \bigl(s+o_{d(X)}^2(h-s),\ o_{d(X)}^1(h-s)\bigr).
    $$
    
    The mover chooses a candidate that maximizes their own payoff. Among candidates tied at that maximum, a friendly mover maximizes the other player's payoff and an antagonistic mover minimizes it.
