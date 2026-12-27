# Two rounds of the LCM filter in prime gaps

## Original statement

For a finite set $A$ of integers greater than $1$, put $$T(A)=\{a\in A:a\mid\operatorname{lcm}(A\setminus\{a\})\},\qquad \operatorname{lcm}(\varnothing)=1.$$ Every test in a round uses the same input set $A$. For consecutive primes $p<q$, write $G(p,q)=\{m\in\mathbb N:p<m<q\}$.

Is it true for every pair of consecutive primes $p<q$ that $$T(T(G(p,q)))=\varnothing?$$

## Source or original work

MaximkaRpeka123 asked the question on MathOverflow on December 25, 2026. In a reply the next day, jwimberley described the test in terms of the second largest exponent of each prime, counting ties. The reply leaves the two-round conjecture open.

## Definitions and assumptions

Use the open interval between the two primes. Test each element against all the others in the current set before forming the next set.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

A conjecture about LCM of consecutive composite integers

https://api.stackexchange.com/2.3/revisions/27936B4F-8BA0-4FFB-BE67-EF3971CC981E?site=mathoverflow&filter=%21X%2Ae7ZtwXGmYxmriqOsSXO

Paper 6b2eb957d1b735231f1fa25f / 5 / root

SHA-256: f57902e5639a2afcd2d45536c0de71800126d0343ee0b5f13bdb927a7daf4297

MaximkaRpeka123, MathOverflow 519996, first revision, December 25, 2026, Conjecture, from the operator definition through the boxed equality, asked again in the last paragraph.

Let $A$ be a finite set of integers greater than $1$. Define the operator
$$
T(A)=\{a\in A:a\mid\operatorname{lcm}(A\setminus\{a\})\},
$$
with the convention that $\operatorname{lcm}(\varnothing)=1$.
Conjecture: Let $p_n$ and $p_{n+1}$ be two consecutive primes and let
$$
A_n=\{p_n+1,p_n+2,\ldots,p_{n+1}-1\}
$$
Then
$$
\boxed{T^2(A_n)=\varnothing}
$$
