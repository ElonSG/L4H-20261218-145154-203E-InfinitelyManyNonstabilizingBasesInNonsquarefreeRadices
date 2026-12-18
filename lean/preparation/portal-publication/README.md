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

## Source attribution

Authors: Marco Ripà, Gabriele Di Pietro

Location: Appendix B, Conjecture 3.1, the assertion about infinitely many coprime bases for each non-squarefree radix. Printed pages 493–494, PDF pages 17–18.

Marco Ripà and Gabriele Di Pietro posed the coprime-infinitude assertion in Conjecture 3.1. Marco Ripà proved it in Theorem 4.1 of his subsequent preprint by finding infinitely many prime bases in a reduced arithmetic progression for each non-squarefree radix.
Marco Ripà 与 Gabriele Di Pietro 在猜想 3.1 中提出了互素底数的无穷性断言。Marco Ripà 在后续预印本的定理 4.1 中证明了这一断言。他对每个非平方自由进制构造了一个含无穷多个素数底数的既约等差数列。

Previous manuscript commit: `0a7aca64c46da2cf3355f03ffdecd5c54ffa615b`

## 中文题名

每个非平方自由进制中同余速度不最终恒定的互素迭幂底数有无穷多个

## 中文题面

对每个大于一的非平方自由整数进制 $r$，都有无穷多个整数迭幂底数 $a>1$ 满足 $\gcd(r,a)=1$，且在进制 $r$ 下的同余速度不最终恒定。

## 中文假设

如果没有任何素数的平方整除一个进制，该进制就是平方自由的。用 $T_0(a)=1$ 和 $T_{b+1}(a)=a^{T_b(a)}$ 定义底数为 $a$、高度为非负整数的幂塔。令 $s_b^{(r)}(a)$ 为使 $T_b(a)\equiv T_{b+1}(a)\pmod{r^k}$ 成立的最大整数 $k\geq 0$。在正整数高度 $b$，同余速度为 $v_b^{(r)}(a)=s_b^{(r)}(a)-s_{b-1}^{(r)}(a)$。若存在整数 $B\geq 1$ 和非负整数 $v$，使得对所有整数 $b\geq B$ 都有 $v_b^{(r)}(a)=v$，则称同余速度最终恒定。

## 中文来源说明

Marco Ripà 与 Gabriele Di Pietro，《刻画整数迭幂特殊性质的简洁记号》，载于 Notes on Number Theory and Discrete Mathematics，2026 年，第 32 卷第 3 期，第 477–496 页。附录 B，猜想 3.1，印刷页第 493–494 页。
