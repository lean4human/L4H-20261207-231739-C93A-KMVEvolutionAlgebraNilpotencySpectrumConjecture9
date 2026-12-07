# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kaygorodov, Martín González and Viruel’s Conjecture 9 on the Spectrum of Nilpotency Indices of Evolution Algebras

## Original statement

    For every infinite field $K$ and integers $n\ge 0$ and $k\ge 1$, there exists an $n$-dimensional nilpotent evolution $K$-algebra of ordinary nilpotency index $k+1$ if and only if at least one of the following holds.
    
    1. There is an integer $a$ with $0\le a\le n-1$ and $k=2^a$.
    2. The binary expansion of $k$ has at least two nonzero digits and $\lfloor\log_2 k\rfloor+s_2(k)\le n-1$, where $s_2(k)$ counts the nonzero binary digits of $k$.
    
    An evolution $K$-algebra is a $K$-vector space with a $K$-bilinear product and a natural basis $(e_i)$ satisfying $e_i e_j=0$ for distinct indices. This condition makes the product commutative. The ordinary lower powers are
    $$
    A^1=A,\qquad A^m=\sum_{i=1}^{m-1} A^i A^{m-i}\quad(m\ge 2),
    $$
    where $UV$ is the $K$-linear span of all $uv$ with $u\in U$ and $v\in V$. The sum is a sum of subspaces over all positive splits of $m$. Ordinary nilpotency index $k+1$ means $A^{k+1}=\{0\}$ and $A^k\ne\{0\}$. The bound $n-1$ is computed in the integers, including at $n=0$.

## Source or original work

    Conjecture 9 (Spectrum of nilpotency indices), §2.3, p. 29 of arXiv:2610.22248v1, submitted 15 October 2026. The definition of the ordinary lower powers is in §1.1, p. 3.

## Definitions and assumptions

    $K$ is any infinite field, $n$ is a nonnegative integer, and $k$ is a positive integer. The algebra is finite dimensional and its bilinear multiplication admits a natural basis.
