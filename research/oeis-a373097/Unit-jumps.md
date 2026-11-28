# Infinitely many unit jumps in OEIS A373097

Write $r=3/2$, $T_j(m)=\lceil m r^j\rceil$ and
$\Delta(N)=a(N)-a(N-1)$ for $N\ge1$. There are infinitely many $N$
with $\Delta(N)=1$.

### Counting paths

Starting at 1, apply a list of maps $T_{j_1},\ldots,T_{j_k}$, where
$j_1\ge2$ and all later exponents are positive. Include the empty path,
ending at 1. Then $\Delta(N)$ is the number of paths ending at $N$.

Indeed, for a fixed $j$, the floors of $N/r^j$ and $(N-1)/r^j$
differ by either 0 or 1, and differ by 1 precisely when
$N=T_j(m)$ for a positive integer $m$. In this case the recurrence for
the difference contributes $\Delta(m)$. All parents are strictly
smaller than $N$. At $N=1$ the empty path supplies one.
At $N=2$ the recurrence for $a(1)$ requires the special correction
$-1$, cancelling the edge $T_1(1)=2$. This explains the first-edge
restriction. Induction on $N$ proves the count.

### An isolated endpoint

Let $N_j=T_j(3)$, $j\ge1$, and put $E_j=N_j/r^j-3$.
The numerator $3^{j+1}$ is odd, so $3r^j$ is nonintegral.
Hence $0<E_j<r^{-j}$ and $E_j\to0$. Infinitely many indices strictly
improve on all preceding $E_t$, $1\le t<j$. Take any such $j\ge4$.
We prove that precisely the path $(2,j)$ ends at $N_j$.

For a path of weight $L=\sum j_i$, its endpoint is at least $r^L$.
Splitting an exponent into unit steps can only increase the endpoint,
by monotonicity and rounding upward. Since $T_1(m)\le r m+1/2$ for
integers $m$, iterating gives
$T_1^s(m)\le r^s(m+1)-1 < r^s(m+1)$.
In particular, every path starting with exponent $d\ge2$ ends below
$r^{L-d}(\lceil r^d\rceil+1)<2r^L$.

If $L\le j+1$, this strict upper bound is at most $2r^{j+1}=3r^j$.
If $L\ge j+3$, the lower bound is at least $r^{j+3}>3r^j+1$
when $j\ge4$. Thus $L=j+2\ge6$.

If $d=3$, the first endpoint is 4. Continuing with three unit steps
gives $4,6,9,14$. If $d=4$, the first endpoint is 6, and two unit
steps again give 14. In both cases the endpoint is below
$15r^{L-6}<(4/3)r^L=3r^j$. If $d\ge5$, it is below
$r^{L-d}(r^d+2)<(4/3)r^L$, since $r^d>6$. Thus $d=2$.

The first endpoint is now 3. If the remaining weight $j$ is split,
its first part is some $1\le t<j$, producing the intermediate endpoint
$T_t(3)=r^t(3+E_t)$. The subsequent maps yield a final endpoint at least
$r^j(3+E_t)>r^j(3+E_j)=N_j$. This contradicts the proposed endpoint.
The unsplit path $(2,j)$ does reach $N_j$. Distinct sufficiently large
record indices have distinct endpoints because $3r^{j+1}-3r^j>1$.

Thus the first differences equal one infinitely often. Together with
the unboundedness argument in [the companion proof](A373097.md) this
establishes both conjectures in the entry.

The first record indices are $1,2,5,8,10,20,24,25,27,29,30,31$.
Independent computation of the original recurrence and of jump
propagation gives a unit jump at each corresponding endpoint below one
million, including 9976, 50503, 170446 and 862880.

Source: [Clark Kimberling, OEIS A373097](https://oeis.org/A373097).
