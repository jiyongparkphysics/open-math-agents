# The sharp prime cutoff for the decimal pivot conditions

Let J be a subset of {1,…,10} with 3≤|J|≤8. Suppose that for each d∈J there is a word of length l between 2 and |J| using digits from J∖{d}, whose product equals dˡ modulo a prime p. Then p≤6841. The argument uses neither the ten-based obstruction in the original problem nor a prior upper bound on p.

For an ambient digit list U and a pivot d, let C(U,d) be the product of the integers |dˡ−w| over all multisets of l digits in U∖{d} for 2≤l≤|U|. Here w denotes the product of the multiset. A zero difference correctly sets C(U,d)=0. Repetitions in a word are represented by the multiplicities of its distinct digits. The recursive function `branch` enumerates these multiplicities and `dist_dvd_branch` proves that every eligible word contributes a divisor. A pivot condition for d∈J⊆U therefore implies p∣C(U,d).

Each certificate gives an ambient list U, a list of required pivots T, and an explicit product of powers. For all T⊆J⊆U, the prime p divides the gcd of C(U,d) over d∈T. Lean checks that this gcd equals the displayed product and that each base lies between 1 and 6841. A prime dividing a finite product of positive powers divides some base, which proves the bound. This argument only requires a size bound on the bases. The kernel also checks that 95 certified pairs (U,T) cover all 957 possible digit sets J.

The bound is attained by the prime 6841 on {1,2,3,4,7,8,9,10}. The eight pivot words, in increasing order of the pivot, are (7,8,8,8,10,10,10,10), (1,4), (1,9), (2,8), (1,1,1,2,8,8,9,10), (7,7,7,7,7,7,7,9), (1,1,2,7,7,8,10,10), and (1,1,1,1,7,9,9,9). The last word also realizes the original ten-based obstruction.
