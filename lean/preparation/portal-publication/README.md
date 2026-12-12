# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Periodicity of Gibonacci Window GCDs for Terms and Squares at Odd Lengths

## Original statement

    Classify the integer initial pairs for which \(C_1\) and \(C_2\), respectively, are periodic as functions of the positive odd window length. For each of the two functions, periodicity means that a positive even integer \(p\) exists such that
    \[
    C_e(k+p)=C_e(k)\qquad\text{for every positive odd integer }k.
    \]
    The periods may depend on the initial pair and on the exponent. Give necessary and sufficient conditions on the initial pair for each exponent. The Lean target states the classification that every integer pair satisfies each periodicity condition.

## Source or original work

    aBa Mbirika and Jürgen Spilker, GCD of Sums of k Consecutive Squares of Generalized Fibonacci Numbers, arXiv preprint revised in 2023. Section Six, second subsection, Question Six dot Four, page fourteen.

## Definitions and assumptions

    For \(a,b\in\mathbb Z\), let \(G_0=a\), \(G_1=b\), and \(G_{n+2}=G_{n+1}+G_n\) for all \(n\ge 0\). For \(e\in\{1,2\}\) and \(k\ge 1\), set
    \[
    C_e(k)=\gcd_{t\ge 0}\left(\sum_{i=1}^{k} G_{t+i}^{\,e}\right).
    \]
    The shift \(t\) runs over all nonnegative integers. The gcd is nonnegative, with value zero for an all-zero family of sums.
