# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tarski’s exponential function problem

## Original statement

    Let $\mathbb{R}_{\exp}=(\mathbb{R},0,1,+,\cdot,-,\le,\exp)$ be the ordered field of real numbers with the full real exponential function $\exp(x)=e^x$.
    
    Is the complete first-order theory of $\mathbb{R}_{\exp}$ decidable? In other words, is there one algorithm that halts on every input sentence and answers yes exactly when that sentence is true in $\mathbb{R}_{\exp}$?
    
    Equivalently, write $\ulcorner\varphi\urcorner$ for the effective natural-number code of a sentence. Is the following set computable?
    $$
    \bigl\{\ulcorner\varphi\urcorner\in\mathbb{N}:\ \varphi\text{ is a first-order sentence and }\mathbb{R}_{\exp}\models\varphi\bigr\}.
    $$

## Source or original work

    Alfred Tarski, A Decision Method for Elementary Algebra and Geometry, RAND report number 109, 1948. Section 3, page 45, the paragraph posing the decision problem after adding a fixed-base real exponential function.

## Definitions and assumptions

    Inputs are finite, closed first-order sentences with equality in the displayed signature. Variables and quantifiers range over $\mathbb{R}$. The only named constants are $0$ and $1$, and the exponential symbol can be applied to any term, including a term that already contains it. The target is unconditional.
    
    The Lean target uses variables indexed by enclosing binders and encodes the resulting finite syntax trees by prefix lists with fixed constructor arities. It asks for a total computable Boolean function on natural-number codes obtained by applying Mathlib’s list encoding to those prefix lists. Codes outside the image of the sentence encoding must be rejected.
