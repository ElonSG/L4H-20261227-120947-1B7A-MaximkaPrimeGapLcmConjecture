# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Two rounds of the LCM filter in prime gaps

## Original statement

    For a finite set $A$ of integers greater than $1$, put $$T(A)=\{a\in A:a\mid\operatorname{lcm}(A\setminus\{a\})\},\qquad \operatorname{lcm}(\varnothing)=1.$$ Every test in a round uses the same input set $A$. For consecutive primes $p<q$, write $G(p,q)=\{m\in\mathbb N:p<m<q\}$.
    
    Is it true for every pair of consecutive primes $p<q$ that $$T(T(G(p,q)))=\varnothing?$$

## Source or original work

    MaximkaRpeka123 asked the question on MathOverflow on December 25, 2026. In a reply the next day, jwimberley described the test in terms of the second largest exponent of each prime, counting ties. The reply leaves the two-round conjecture open.

## Definitions and assumptions

    Use the open interval between the two primes. Test each element against all the others in the current set before forming the next set.
