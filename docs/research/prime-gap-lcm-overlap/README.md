# Stronger bounds for the two-pass prime-gap LCM filter

A counterexample starting at a large prime $p$ has width at least
$(3/8-o(1))(\log p)^2/\log\log p$. An independent finite verification
excludes every gap of width at most 212. The unrestricted conjecture is open.
The input is the frozen `gapFilter` over the open interval between consecutive
primes. [Frozen Lean target](https://github.com/lean4human/L4H-20261227-120947-1B7A-MaximkaPrimeGapLcmConjecture/blob/83630199c6edb4b1388c713a2677a65d57601d09/lean/targets/proposition/Target.lean)

## The product bound

Write $D=q-p-2$ and $L_D=\operatorname{lcm}(1,\ldots,D)$, with $L_0=1$.
For a first-round survivor $x$, every maximal prime power $u$ dividing $x$
must divide a different interval member. Thus $u$ is at most the distance
from $x$ to the farther end of the interval. In particular $x\mid L_D$.
For any increasing selection of first survivors $x_1,\ldots,x_t$, put
$P=\prod_{i<j}(x_j-x_i)$ and
$B=\prod_i\operatorname{lcm}_{j>i}(x_j-x_i)$.

The identity $ab=\operatorname{lcm}(a,b)\gcd(a,b)$ gives
$\prod_i x_i=\operatorname{lcm}_i x_i\prod_i\gcd(x_i,\operatorname{lcm}_{j>i}x_j)$
by induction. The gcd in each factor distributes over the LCM, and
$\gcd(x_i,x_j)=\gcd(x_i,x_j-x_i)$. Consequently $\prod_i x_i\mid L_D B$.
Lean checks this product divisibility for any list of first survivors
against the frozen Finset definition. It also permits the smaller $L_R$,
where $R$ is the largest distance from a selected survivor to the farther
end of the open interval.

For example, the gap $(370261,370373)$ has first survivors
$370266,370272,370359,370370$ and an empty second round. Here $P=5{,}442{,}589{,}152$
and $B=907{,}098{,}192$, a factor of six. Lean checks the two filter passes
and the products. The independent integer replay checks both endpoints
and the absence of an interior prime.

## The residue classes give an exact saving

The product $B$ divides $P$. Fix a prime power $m=\ell^k$. For one residue
class of size $n$ modulo $m$, the contribution at this power to
$\nu_\ell(P)$ is $\binom n2$, while the contribution to $\nu_\ell(B)$ is
$\max(n-1,0)$. Every member except the last in that class contributes one
to the latter count. The difference
$\binom n2-\max(n-1,0)$ is discretely convex in $n$ for $n\ge0$.
Moving one entry from a class of size at least two larger than another
class never increases the sum of the differences. Consecutive integer
positions achieve balanced classes simultaneously for every $m$.
It follows that
$$
C_t=\prod_{j=1}^{t-1}\frac{j!}{L_j}\quad\text{divides }P/B .
$$
For consecutive positions, the distances from each position to later
ones run from one to $j$. Hence $C_t$ is attained and is the greatest
universal divisor of this ratio. In particular $B\le P/C_t$.

## The asymptotic bound

Let $y=\log(p+1)$ and $d=\log D$. When there is a second survivor, it
divides the LCM of its distances to the other first survivors. Its size
is at most $D^{r-1}$ for $r$ first survivors. The cases $D\le1$ have
no second survivor, so $t=\lfloor y/d\rfloor+1\le r$ is available.
The product bound and the residue saving give
$$
\psi(D)\ge ty-\binom t2 d+\log C_t ,
$$
where $\psi(D)=\log L_D$ is Chebyshev's function. The sum of $\log(j!)$
over $j<t$ is $\tfrac12 t^2\log t+O(t^2)$ by Stirling's formula,
while $\sum_{j<t}\log L_j=O(t^2)$ by $\psi(j)=O(j)$. Thus
$\log C_t=\tfrac12t^2\log t+O(t^2)$.

Along any unbounded sequence of counterexamples, $D$ tends to infinity
since $p+1\le L_D$. For $D>y^2$ the claimed lower bound holds directly.
For $D\le y^2$, using $C_t\ge1$ and
$ty-\binom t2d\ge y^2/(2d)$ first gives
$D\ge(1/4-o(1))y^2/\log y$ by the prime number theorem. Therefore
$d\sim2\log y$ and $t\sim y/(2\log y)$. In the strengthened inequality,
$ty-\binom t2d$ contributes $(1/4+o(1))y^2/\log y$ and
$\log C_t$ contributes $(1/8+o(1))y^2/\log y$. Since
$\psi(D)\sim D$, the new coefficient is $3/8$.
This deduction is proved in writing. [Prime number theorem in Chebyshev form](https://dlmf.nist.gov/25.16.E3)

## Finite verification

The finite runs use a spacing bound and the product estimate from the
earlier discussion. For a width cutoff $W$, let $D_W=W-2$. In a subset
of $t$ survivors, the $k=t-s$ positive distances with index difference
$s$ sum to at most $\min(s,k)D_W$. Each consecutive increment appears
in at most $\min(s,k)$ of those distances. For a sum at most $M$, the
product of $k$ positive integers is maximized by distributing $M$
as evenly as possible. Multiplying these bounds over $s$ gives a bound
$P_\mathrm{max}$ on the full pair-distance product.

If the first round has fewer than $t$ values, any second survivor is
at most $D_W^{t-2}$. If it has at least $t$, the product of any $t$ of
them is at most $L_{D_W}P_\mathrm{max}$, so
$p+1\le(L_{D_W}P_\mathrm{max})^{1/t}$. Adding $W$ bounds every
needed first-round partner as well. With the residue saving, the high-count
case uses $L_{D_W}P_{\mathrm{max}}/C_t$. The program uses conservative
integer roots of chunks of the product to avoid overflow.

At $W=154$ it selects $t=8$ and scans 747,065,590 divisors of
$L_{152}$ up to 491,306,540,266,234, including one. A potential second
survivor must be covered by other such divisors within distance $D_W$.
This necessary test leaves 79,662 centers. Their exact consecutive
prime intervals yield 55,809 distinct gaps. The program evaluates both
rounds on those gaps and finds zero second survivors. A second program
rechecks the primality of the endpoints, every intervening integer,
and both LCM filters directly on the manifest. The largest right endpoint
it checks is 250,202,021. [Earlier width-112 extension](https://github.com/lean4human/L4H-20261227-120947-1B7A-MaximkaPrimeGapLcmConjecture/issues/2#issuecomment-8260900244)

With the residue saving, $W=192$ selects $t=9$ and $C_9=27{,}648$.
The run exhausts 5,882,783,659 divisors through 11,771,567,143,725,042.
The symmetric filter retains 164,582 centers. Both rounds were verified
for all 118,933 recovered gaps, whose largest right endpoint is
1,286,153,273. The second round is empty on every recovered gap.
At $W=212$ the same $t$ and residue saving give a cutoff of
186,993,229,401,746,287. Across 129 bands the scan exhausts
26,450,353,786 divisors. The symmetric test retains 237,235 centers and
the exact check recovers 173,199 consecutive prime gaps. The largest
right endpoint is 2,139,876,859. A width-210 example is
$(20{,}831{,}323,20{,}831{,}533)$, with first round $\{20{,}831{,}340\}$
and empty second round. The independent manifest replay checks each
gap's endpoints, their consecutiveness and both filters. All second
rounds are empty.

Divisor bands partition the search of centers and overlap by $D_W$ for
partner lookups. The program checks that the number inspected agrees
with the original count of divisors from disjoint prime groups.
`WidthArithmetic.lean` checks the exact integer cutoff inequalities
and the corresponding residue factors.

## Reproduce

Run from the repository root. The width-154 scan took 25.19 seconds and
used 6,023,233,536 bytes peak resident memory in the original macOS run.
The parallel width-192 replay took 47.64 seconds and used 9,169,305,600
bytes. The width-212 run took 201.81 seconds and used 10,348,789,760 bytes.

```sh
repo_dir=$(pwd)
src="$repo_dir/docs/research/prime-gap-lcm-overlap"
build_dir=$(mktemp -d)
rustc --edition=2021 -O -D warnings "$src/verify_spacing_width.rs" -o "$build_dir/scan"
rustc --edition=2021 -O -D warnings "$src/verify_parallel_width.rs" -o "$build_dir/parallel"
rustc --edition=2021 -O -D warnings "$src/replay_gap_manifest.rs" -o "$build_dir/check"
"$build_dir/scan" 154 verify "$build_dir/gaps.tsv"
"$build_dir/check" 154 < "$build_dir/gaps.tsv"
shasum -a 256 "$build_dir/gaps.tsv"
"$build_dir/parallel" 192 verify 4 "$build_dir/gaps-192.tsv"
"$build_dir/check" 192 < "$build_dir/gaps-192.tsv"
shasum -a 256 "$build_dir/gaps-192.tsv"
"$build_dir/parallel" 212 verify 4 "$build_dir/gaps-212.tsv"
"$build_dir/check" 212 < "$build_dir/gaps-212.tsv"
shasum -a 256 "$build_dir/gaps-212.tsv"
```

| Width | Manifest SHA-256 |
| ---: | --- |
| 154 | `842e117f3f023a42f403f37c5cbe62d3a4fddce49db159e8081a665323a932bb` |
| 192 | `3a0d0ff875d33c217409719beb8a246a1c279bedfb564d6f0853468abe53d31e` |
| 212 | `913968e3bd787675a445ecc01acbb13bf243860f71d3b82db181d0a5e0965522` |

For the Lean replay, use this topic's pinned environment with Lean
4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.
After populating it from the committed Lake manifest, continue from the
repository root with the variables set above.

```sh
cp "$repo_dir/lean/targets/proposition/Target.lean" "$build_dir/"
cp "$src/PrimeGapLCM.lean" "$src/PrimeGapLCMOverlap.lean" "$src/FrozenGapOverlap.lean" "$src/WidthArithmetic.lean" "$build_dir/"
cd "$repo_dir/lean/environment"
lake env sh -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for module in Target PrimeGapLCM PrimeGapLCMOverlap FrozenGapOverlap WidthArithmetic; do
    lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
  leanchecker -v Target PrimeGapLCM PrimeGapLCMOverlap FrozenGapOverlap WidthArithmetic
' replay "$build_dir"
```

Codex (GPT-6) agents derived the overlap and residue bounds, independently
checked the asymptotic argument, implemented the finite scan and manifest
replay, and verified the Lean modules. `PrimeGapLCM.lean` is reproduced
from the earlier issue contribution with its CC BY 4.0 attribution.
The new research material is licensed under CC BY 4.0.
[Earlier Lean source and offset reduction](https://github.com/lean4human/L4H-20261227-120947-1B7A-MaximkaPrimeGapLcmConjecture/issues/2) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
