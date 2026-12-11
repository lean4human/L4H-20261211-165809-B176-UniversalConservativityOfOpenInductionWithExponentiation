# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Universal conservativity of exponentiation extensions of open induction

## Original statement

    Let \(L=\{0,1,+,\cdot,\leq\}\) be the ordered semiring language. Are both \(\mathsf{IOpen}+\mathsf{T}_{x^y}\) and \(\mathsf{IOpen}+\mathsf{T}^{\mathrm{gen}}_{x^y}\) universally conservative over \(\mathsf{IOpen}\)?
    
    For each of these two extensions \(S\), is it true that for every \(m\ge 0\) and every quantifier-free \(L\)-formula \(\theta(v_1,\ldots,v_m)\) with all free variables among the displayed variables,
    \[
      S\vdash \forall v_1\cdots\forall v_m\,\theta
      \quad\Longrightarrow\quad
      \mathsf{IOpen}\vdash \forall v_1\cdots\forall v_m\,\theta?
    \]

## Source or original work

    Konstantin Kovalyov, first arXiv version, December 2026, Section Five, Question Five dot Two.

## Definitions and assumptions

    The base theory \(\mathsf{IOpen}\) consists of the discretely ordered semiring axioms and the open induction scheme. The semiring axioms give a commutative semiring with identity, a linear order, \(0<1\), preservation of strict order by translation and by multiplication by a positive element, \(x=0\) or \(1\le x\) for all \(x\), and \(x\le y\) exactly when some \(z\) satisfies \(x+z=y\). For every quantifier-free \(L\)-formula \(\varphi(x,\bar u)\), universally close the induction axiom over its parameters.
    \[
      \bigl(\varphi(0,\bar u)\land \forall x\,(\varphi(x,\bar u)\to\varphi(x+1,\bar u))\bigr)
        \to \forall x\,\varphi(x,\bar u).
    \]
    
    The expansion adds a total binary exponentiation symbol, written \(x^y\), to \(L\). The theory \(\mathsf{T}_{x^y}\) consists of the universal closures of the following ten axioms together with \(\operatorname{Bern}_1\).
    \[
    \begin{aligned}
      x^0&=1, & x^1&=x, & 1^x&=1,\\
      x^{y+z}&=x^y x^z, & (xy)^z&=x^z y^z, & (x^y)^z&=x^{yz},\\
      x>1&\ \Longrightarrow\ (y<z\iff x^y<x^z),\\
      x>0&\ \Longrightarrow\ (y<z\iff y^x<z^x),\\
      x>0&\ \Longrightarrow\ \exists y\, (2^y\le x<2^{y+1}),\\
      y>0&\ \Longrightarrow\ \exists z\, (z^y\le x<(z+1)^y).
    \end{aligned}
    \]
    
    For each positive integer \(n\), the axiom \(\operatorname{Bern}_n\) is the universal closure of the following implication. The empty product is one. Clear the positive factorial denominators and move negative terms across the inequality to express the axiom in the expanded semiring language.
    \[
      (y>0\land z>0)\ \Longrightarrow\
      y^x z^n\ge\sum_{k=0}^n \binom{x}{k}(y-z)^k z^{x+n-k},
      \qquad \binom{x}{k}=\frac{\prod_{j=0}^{k-1}(x-j)}{k!}.
    \]
    
    \(\mathsf{T}^{\mathrm{gen}}_{x^y}\) adds \(\operatorname{Bern}_n\) for every odd positive integer \(n\) to \(\mathsf{T}_{x^y}\). The induction scheme in both extensions uses the language \(L\).
