# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kurkov’s conjecture on the recurrence for logarithmic polynomials in OEIS A263634

## Original statement

    Let $A=\mathbb{Q}[x_1,x_2,\ldots]$. Consider the family $(L_n)_{n\ge 1}$ of polynomials in $A$ specified by the formal generating function
    
    $$\log\!\left(1+\sum_{i\ge 1}x_i\frac{t^i}{i!}\right)=\sum_{n\ge 1}L_n\frac{t^n}{n!}.$$
    
    Define $R(1,k)=x_k$ for each integer $k\ge 1$. For integers $n\ge 2$ and $k\ge 1$, define
    
    $$R(n,k)=R(n-1,k+1)-\sum_{j=1}^{n-1}\binom{n-2}{j-1}R(j,k)R(n-j,1).$$
    
    Show that a family satisfying the generating-function identity exists and that, for every such family and every integer $n\ge 1$,
    
    $$R(n,1)=L_n.$$

## Source or original work

    Mikhail Kurkov, The On-Line Encyclopedia of Integer Sequences, A263634, FORMULA, 30 March 2025.

## Definitions and assumptions

    The $x_i$ are independent indeterminates. The generating-function equality is in the formal power series ring $A[[t]]$.
