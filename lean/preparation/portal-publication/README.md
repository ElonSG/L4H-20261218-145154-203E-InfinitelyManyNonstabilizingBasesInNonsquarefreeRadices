# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Infinitely many coprime bases with nonstabilizing tetration congruence speed in every non-squarefree radix

## Original statement

    For every non-squarefree integer radix $r>1$, there are infinitely many integer tetration bases $a>1$ with $\gcd(r,a)=1$ whose radix-$r$ congruence speed is not eventually constant.

## Source or original work

    Marco Ripà and Gabriele Di Pietro, A compact notation for peculiar properties characterizing integer tetration, Notes on Number Theory and Discrete Mathematics, volume 32, issue 3, 2026, pages 477–496. Appendix B, Conjecture 3.1, printed pages 493–494.

## Definitions and assumptions

    A radix is squarefree if no square of a prime divides it. Write $T_0(a)=1$ and $T_{b+1}(a)=a^{T_b(a)}$ for the tower of base $a$ at nonnegative integer heights. Let $s_b^{(r)}(a)$ be the greatest integer $k\geq 0$ for which $T_b(a)\equiv T_{b+1}(a)\pmod{r^k}$. At a positive integer height $b$, the congruence speed is $v_b^{(r)}(a)=s_b^{(r)}(a)-s_{b-1}^{(r)}(a)$. This speed is eventually constant if there are an integer $B\geq 1$ and a nonnegative integer $v$ such that $v_b^{(r)}(a)=v$ for every integer $b\geq B$.
