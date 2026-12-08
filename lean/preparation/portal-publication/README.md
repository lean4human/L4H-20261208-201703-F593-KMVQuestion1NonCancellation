# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tensor non-cancellation for evolution algebras (Kaygorodov–Martín González–Viruel, Question 1)

## Original statement

    Let $k$ be a field and let $A$ be a finite-dimensional non-degenerate evolution $k$-algebra. Is it true that
    $$
    \bigl(\exists B,C\ \bigl[B\not\cong C \land A\otimes_k B\cong A\otimes_k C\bigr]\bigr)
    \quad\Longleftrightarrow\quad
    \bigl(\forall D\in\mathcal{I}(A),\ \operatorname{bal}(D)>1\bigr),
    $$
    where $B$ and $C$ range over finite-dimensional non-degenerate evolution $k$-algebras, $\mathcal{I}(A)$ is the set of indecomposable direct summands of $A$, and $\operatorname{bal}$ denotes balance?
    
    Equivalently, is $[A]$ a zero-divisor in the Grothendieck ring of these algebras, in the sense that it has a nonzero annihilator, exactly when every indecomposable direct summand of $A$ has balance greater than $1$? The Lean target states the tensor-product equivalence.

## Source or original work

    Kaygorodov, Martín González and Viruel, arXiv:2610.22248v1, §2.2.1, p. 20, Question 1. The survey attributes the preceding Conjecture 1.1 to Alshatnawi, Costoya and Viruel, arXiv:2607.15154v1.

## Definitions and assumptions

    An evolution $k$-algebra has a natural basis $(e_i)$ with $e_i e_j=0$ for $i\ne j$, and it is non-degenerate when every $e_i^2$ is nonzero. The field $k$ is arbitrary. The zero algebra is included by the empty natural basis. The isomorphisms are multiplicative $k$-linear bijections.
    
    With $e_i^2=\sum_j m_{ij}e_j$, draw an arrow $i\to j$ exactly when $m_{ij}\ne0$. Its weakly connected components give the indecomposable evolution ideals. A component's balance is the gcd of the absolute signed lengths of all finite closed walks in that component. Each forward traversal contributes $+1$ and each backward traversal $-1$, with the traversal direction retained at a loop. For nonzero non-degenerate summands this is independent of the natural basis.
