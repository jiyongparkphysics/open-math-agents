import NuttPrimes
import NuttGlobal

theorem A015134.nutt_verified : OMA.S_oeis_a015134.Nutt :=
  A015134.nutt_of_prime_powers A015134.b_power_ge

#print axioms A015134.nutt_verified
