import NuttGlobal
import NuttPrimes

namespace A015134

/-- For every positive modulus the Fibonacci move has at least
`(n+1)/2` cycles, as conjectured by Nutt. -/
theorem nutt : OMA.S_oeis_a015134.Nutt :=
  nutt_of_prime_powers b_power_ge

end A015134
