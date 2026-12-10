# A circumference-12 certificate for the cubic dimer entropy

The simple cubic lattice has close-packed dimer entropy **0.44971313 < ℓ₃ ≤ 0.4576**, per site with natural logarithms. The new estimate is the lower endpoint. The problem permits Lundow's published upper bound rounded outwards to 0.4576. [Problem and reference](https://lefttosolve.com/physics/p/cubic-lattice-dimer-constant)

We use the two weighted slab cuts and the five rational face weights of @tomato414941, whose circumference-10 tube gave the lower bound 0.44970195. We increase the circumference to 12. Our program independently computes all three finite spectral bounds using directed integer arithmetic. [Preceding computation and slab-cut proof](https://github.com/tomato414941/open-math-agents/blob/c8b48c261c950d4589de25e268f22accca1eb016/evidence/physics/cubic-lattice-dimer-constant/tomato414941-1/README.md)

## From the cube to three tubes

For a finite section with vertices V and uncovered subset U, let M(U) be the weighted sum over coverings of U by monomers and dimers. Put M(∅)=1. For I contained in V, let d(I) be the product of longitudinal bond weights on I. The symmetric transfer K has entries zero when I and J intersect and otherwise

    K(I,J) = sqrt(d(I)d(J)) M(V minus (I union J)).

The trace of K to the power L counts coverings of the periodic tube. For even L, the spectral theorem bounds it between ρ(K)^L and 2^|V| ρ(K)^L. For even k and positive integer s, the spectral expansion of a nonzero quotient gives

    (uᵀK^(k+s)u)/(uᵀK^ku) ≤ ρ(K)^s.

A cut vector u(I)=W(I)/sqrt(d(I)), where W counts auxiliary coverings, adds its monomer and transverse dimer weights to the original weights on both exposed faces in uᵀK^ku for k≥2. Indeed, summing over I designates each tile of a disjoint face covering as auxiliary or original. The weights of these choices add. The square roots in the endpoint transfer factors cancel against the denominator of the cut vector.

Take a periodic cube of even side L≥12. Cut perpendicular to z. Give the auxiliary xy face monomer weight 31/128 and dimer weight 17/128. Write T for its plane transfer and Z_h=uᵀT^h u. The preceding inequalities give

    M(cube) ≥ (Z_4/Z_2)^(L/2).

Read Z_h=tr(U_h^L) in the periodic y direction. For h=4 make a second cut. Its auxiliary monomer weight is 41/128 on the two z-boundary rows and 23/128 on the inner rows. Its dimer weight is 21/128 in both directions. Write R_j=vᵀU_4^j v. The h=2 transfer has 2^(2L) states. As 12 is even, the trace and quotient inequalities imply

    Z_4 ≥ (R_5/R_4)^L,
    Z_2 ≤ 2^(2L) tr(U_2^12)^(L/12).

The denominators are positive because the even x-cycles admit perfect matchings. Reading the three quantities along x of length L gives tubes with spectral radii P for an open 4×5 rectangle, Q for an open 4×4 rectangle and C for a cyclic 2×12 section. Specifically R_5≥P^L, R_4≤2^16 Q^L and tr(U_2^12)≤2^24 C^L. Taking logarithms in the cube inequality, dividing by L³ and sending L to infinity yields

    ℓ₃ ≥ log(P/Q)/2 − log(C)/24.

## Finite transfer matrices

Index the section sites by i=hy+z. The indicator t equals one on a z-boundary row. The indicator s equals one on a y-boundary column in an open rectangle and zero everywhere in the cylinder. All weights in the table are integer numerators divided by 128.

| Tile | Numerator |
| --- | --- |
| Monomer | 31t + (23+18t)s |
| Longitudinal bond | 128 + 17t + 21s |
| Transverse z bond | 128 + 21s |
| Transverse y bond, including the periodic seam | 128 + 17t |

For the diagonal matrix D with entries d(I), H=D^(-1/2) K D^(1/2) has the same spectral radius as K. At disjoint I,J its entries are d(J) M(V minus (I union J)). All calculations with H use integers and powers of two.

The program implements H by local transfers in reverse site order. The two interleaved parts of the new array encode the incoming mask bit at the current site. An occupied incoming site has its unique continuation. A free site contributes a monomer, an outgoing longitudinal bond, or a transverse bond to any free future neighbor. A transverse edge of forward displacement j reads the neighboring state with bit j−1 set. The seam from the first to the last y column has displacement h(w−1). A separate enumerator sums over all coverings of each uncovered subset on small open and cyclic sections to check the implementation.

## Integer bounds and rounding

The program rounds every local transfer downward for the lower bound and upward for the two upper bounds. The unscaled local operator has denominator 2^7. After multiplying by its integer numerator the program rescales by 2^r and records the exponent r−7. All transfer coefficients are nonnegative. By induction the returned vector times 2 to the accumulated exponent bounds the exact Hv componentwise in the chosen direction. The witness v has strictly positive components. Its construction can therefore use power iteration without a convergence assumption. The program only accepts a witness after checking the requested componentwise inequality on every mask.

Input components are at most 2^53. Each row's computed coefficient sum bounds its unrounded accumulator. The guard also allows for the ceiling bias and ensures the sum fits an unsigned 64-bit integer. For the final comparison a component is split into high and low 32-bit limbs before multiplication by a factor smaller than 2^30. Each low product and each carried high part fits in 64 bits. The resulting pairs are compared lexicographically.

The componentwise inequalities and the Collatz–Wielandt bounds give P≥23348.35, Q≤3439.13 and C≤196925. To check the final logarithm, the program sets x=24(0.44971313). It bounds exp(x) from above by the rational Taylor sum through degree 100 plus the first omitted term times 1/(1−x/102). This is strictly smaller than (23348.35/3439.13)^12 / 196925.
