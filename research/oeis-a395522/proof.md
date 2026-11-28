# The periods of iterated Fibonacci functions eventually stabilize

**Theorem.** Let $F(n)=F_n$ be the Fibonacci function, with $F_0=0$ and $F_1=1$, and let $F^{[m]}$ denote its $m$-fold composition. For every positive integer $k$, the least positive input period of $F^{[m]}(x)\bmod k$ is independent of $m$ for all sufficiently large $m$. For $k>1$ the eventual period is divisible by $12$.

This proves the eventual-constancy conjecture proposed by Jianing Song in April 2026. The argument compares the equivalence relations generated on a finite set by shifting the input. The functions themselves can keep changing after their least period stabilizes. [OEIS A395522](https://oeis.org/A395522) · [Song's question and finite dynamical system](https://math.stackexchange.com/questions/5136002/do-the-periods-of-iterated-fibonacci-sequences-modulo-k-stabilize)

## 1. A fixed finite domain

Extend $F$ to the integers by $F_{-n}=(-1)^{n+1}F_n$. Write $\pi(q)$ for the Pisano period. The Fibonacci matrix is invertible modulo $q$, so an input known modulo $\pi(q)$ determines the output modulo $q$ on all of $\mathbb Z$. The case $k=1$ has least period $1$. For $k>1$ the fixed point and iteration theorems of Fulton and Morris give a chain $k_0=k$, $k_{i+1}=\pi(k_i)$, ending at $k_L=D=24\cdot5^e$, where $e\ge0$ and $\pi(D)=D$. [Fulton and Morris, *Acta Arithmetica* 16 (1969), 105–110](https://doi.org/10.4064/aa-16-2-105-110)

Let $f(x)=F_x\bmod D$ on $\mathbb Z/D$. The chain gives a function $h$ from $\mathbb Z/D$ to $\mathbb Z/k$ represented by $F^{[L]}$. For every $n\ge0$,

$$F^{[L+n]}(x)\bmod k=h(f^n(x\bmod D)).$$

In particular, each least input period in this tail divides $D$. A period on the nonnegative integers is also a period on all integers, by translating both inputs by a sufficiently large multiple of $D$.

## 2. Every sufficiently late period is divisible by 12

If $12\mid x$, then $12\mid F_x$ since $12\mid F_{12}=144$. Every iterate at $x$ is even and $F^{[m]}(-x)=-F^{[m]}(x)$ for $m\ge1$. If $12\nmid t$, one of $t,F_t,F_{F_t}$ is odd. Indeed, $F_u$ is even exactly when $3\mid u$, and $3\mid F_u$ exactly when $4\mid u$. Thus for $m\ge3$ one has $F^{[m]}(-t)=F^{[m]}(t)$, since applying $F$ at opposite odd arguments gives the same value.

Suppose $T$ is a period of $F^{[m]}\bmod k$ in this tail and $12\nmid T$. Apply the preceding identities at $12$ and $12+T$, and use periodicity on the signed inputs. This gives $2F^{[m]}(12)\equiv0\pmod k$. Also $F^{[m]}(T)\equiv F^{[m]}(0)=0\pmod k$.

Let $z(b)$ be the least positive index with $b\mid F_{z(b)}$. It exists by periodicity, and the strong divisibility identity $\gcd(F_u,F_v)=F_{\gcd(u,v)}$ gives $b\mid F_x$ exactly when $z(b)\mid x$. Hence $b\mid F^{[m]}(x)$ exactly when $z^{[m]}(b)\mid x$. If $k$ is even, $z^{[m]}(2)\mid T$, and the orbit $2\to3\to4\to6\to12\to12$ gives the assertion. If $k$ is odd, choose a prime $p\mid k$. The two congruences show that $z^{[m]}(p)$ divides $\gcd(12,T)$, a proper divisor of $12$. It cannot equal $1$ because $F_1=1$ and each previous iterate is greater than $1$. Once this orbit visits $2,3,4$ or $6$, it reaches the fixed point $12$ within four steps. It can visit a proper divisor of $12$ only finitely often. This proves the assertion even when $T$ varies with $m$.

## 3. The two coordinates of the finite system

Use the Chinese remainder coordinates $r\bmod24$ and $z\bmod5^e$. Write $u(r)=F_r\bmod24$. For each $a\bmod4$, let $H_a(z)$ be $F_x\bmod5^e$ for $x\equiv a\pmod4$, $x\equiv z\pmod{5^e}$. The map $f$ acts by $(r,z)\mapsto (u(r),H_{r\bmod4}(z))$.

Here are details establishing that each $H_a$ is a well-defined bijection preserving and reflecting congruence modulo every $5^j$, $0\le j\le e$. For $x>y\ge0$ with $x\equiv y\pmod4$, the Fibonacci and Lucas addition formulas give

$$F_x-F_y=F_{(x-y)/2}L_{(x+y)/2}.$$

The Lucas factor is a unit modulo $5$ by $L_t^2-5F_t^2=4(-1)^t$. Also $v_5(F_n)=v_5(n)$ for $n>0$. Indeed $5\mid F_n$ exactly when $5\mid n$ by strong divisibility and $F_5=5$, and the identity $F_{5n}=5F_n(5F_n^4+5(-1)^nF_n^2+1)$ gives the valuation by induction. Consequently $v_5(F_x-F_y)=v_5(x-y)$. Nonnegative representatives suffice, and the same identities on signed representatives follow by periodicity.

Each $H_a$ is odd, and $H_{a+2}=-H_a$. To see the second identity for $q=5^e>1$, the Fibonacci matrix $Q=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$ has $Q^q\equiv cI\pmod q$ since $q\mid F_q$. Its determinant gives $c^2\equiv-1\pmod q$ as $q$ is odd. Thus adding $2q$ to an index negates its Fibonacci value modulo $q$ and changes its class modulo $4$ by $2$. Now $H_{-a}(-z)=(-1)^{a+1}H_a(z)$ from the negative-index formula. For even $a$ this immediately gives oddness, and for odd $a$ use $-a\equiv a+2\pmod4$. For $q=1$ all coordinate identities are automatic.

The image of $u^4$ is $S=\{0,1,5,13,17\}$. On $S$, $u$ fixes $0,1,5$ and exchanges $13,17$. Thus from the fourth step on we work on $A=S\times\mathbb Z/5^e$. Every fiber occurs in full because the $H_a$ are bijections. The restriction of $f$ to $A$ is a permutation. It acts on the second coordinate by $H_0$ over $0$ and by the same odd isometry $H_1$ over all four other labels.

## 4. Equivalence relations induced by candidate periods

For a divisor $d\mid D$, let $E_d$ be the equivalence relation on $A$ generated by all pairs $(f^4(x),f^4(y))$ for $x\equiv y\pmod d$. For every coloring $g$ of $A$, the pullback $g\circ f^4$ has period $d$ exactly when $g$ is constant on each $E_d$-class. By Section 2 it suffices to consider divisors $d$ of $D$ divisible by $12$. They have two forms.

**For $d=24\cdot5^j$**, congruent inputs have the same base label $r$ and the same second coordinate modulo $5^j$. On any fixed base label the four successive fiber maps form a bijective isometry. Hence the $E_d$-classes are precisely the pairs of conditions specifying the output label $s$ and the output coordinate modulo $5^j$. The permutation $f$ on $A$ permutes these classes.

**For $d=12\cdot5^j$**, the inputs may also have base labels $r,r+12$ modulo $24$ and equal second coordinates modulo $5^j$. Within one initial label the same bijective-isometry argument already connects all lifts of an output residue modulo $5^j$. It remains to find the edges between labels. If the common initial fiber value is $z$ modulo $5^j$, write $w$ for its output from label $r$. In the next table the other output is $\varepsilon w$ from label $r+12$. As $z$ varies, $w$ runs through every residue modulo $5^j$.

| $r$ | $u^4(r)$ | $u^4(r+12)$ | $\varepsilon$ |
|---:|---:|---:|:---:|
| 0 | 0 | 0 | + |
| 1 | 1 | 13 | + |
| 2 | 1 | 13 | + |
| 3 | 1 | 17 | − |
| 4 | 1 | 1 | + |
| 5 | 5 | 17 | + |
| 6 | 1 | 1 | − |
| 7 | 17 | 5 | + |
| 8 | 1 | 1 | + |
| 9 | 17 | 1 | − |
| 10 | 13 | 1 | + |
| 11 | 13 | 1 | + |

This is a calculation modulo $24$ independent of $j$ and $e$. Start the two paths at $r,r+12$ with sign $+$. Before each of four applications the two base residues have the same parity. Retain the sign if they agree modulo $4$, and flip it if they differ by $2$ modulo $4$. This rule follows from oddness of the fiber maps and $H_{a+2}=-H_a$. The accompanying checker derives the table from the Fibonacci recurrence.

The first row gives precisely the classes $(0,w\bmod5^j)$. The four other labels are connected by the listed edges, and the negative loop at label $1$ connects $w$ to $-w$. All generated edges preserve the unordered pair $\{w,-w\}$, so the classes off label $0$ are exactly the four labels together with one such unordered pair of residues modulo $5^j$. Since $H_1$ is an odd bijective isometry and $H_0$ a bijective isometry, $f$ permutes these classes as well.

## 5. Stabilization

For either form of $d$, $f|_A$ permutes the $E_d$-classes. A coloring is constant on these classes if and only if its composition with any power of $f|_A$ is constant on them. Taking the coloring to be $h|_A$ from Section 1, we conclude that, for every divisor $d\mid D$ with $12\mid d$, whether $d$ is a period is independent of $m$ as soon as $m\ge L+4$.

Section 2 shows that all sufficiently late least periods belong to this finite list. The list contains $D$, and its subset consisting of periods is fixed. Its smallest element is therefore the same in every sufficiently late row. $\square$
