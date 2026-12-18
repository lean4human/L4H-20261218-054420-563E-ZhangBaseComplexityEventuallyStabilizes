# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zhang’s Question Three on eventual stability of integer-base complexity

## Original statement

    Let $\ell>1$ be an integer. For a positive multiple $u$ of $\ell$, let $\lVert u\rVert_\ell$ be the least number of copies of $\ell$ needed to express $u$ using only addition, multiplication, and parentheses. Define
    $$
    A_\ell=\left\{u\in\ell\mathbb{Z}_{>0}\mid
    \lVert \ell^m u\rVert_\ell=m+\lVert u\rVert_\ell
    \text{ for every }m\in\mathbb{Z}_{\ge0}\right\}.
    $$
    
    Does every positive multiple $n$ of $\ell$ admit a nonnegative integer $m_0$ such that $\ell^{m_0}n\in A_\ell$?

## Source or original work

    Pengcheng Zhang, The Two-Complexity of Even Positive Integers, Integers 24 (2024), article A109, Section 4, Question 3, page 10.

## Definitions and assumptions

    The base $\ell$ is an integer with $\ell>1$. The starting value $n$ is a positive integer divisible by $\ell$. Repeated addition of $\ell$ represents every positive multiple of $\ell$, so each minimum in the question is attained.
