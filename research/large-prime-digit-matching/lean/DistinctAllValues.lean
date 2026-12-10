import DistinctChecks0
import DistinctChecks1
import DistinctChecks2
import DistinctChecks3
import DistinctChecks4
import DistinctChecks5
import DistinctChecks6
import DistinctChecks7
import DistinctChecks8
import DistinctChecks9
import DistinctChecks10
import DistinctChecks11
import DistinctChecks12
import DistinctChecks13
import DistinctChecks14
import DistinctChecks15
import DistinctChecks16
import DistinctChecks17
import DistinctChecks18
import DistinctChecks19
import DistinctChecks20
import DistinctChecks21
import DistinctChecks22
import DistinctChecks23
import DistinctChecks24
import DistinctChecks25
import DistinctChecks26
import DistinctChecks27
import DistinctChecks28
import DistinctChecks29
import DistinctChecks30
import DistinctChecks31
namespace DigitPermanent
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
theorem deletions (b : Fin 32) : batchTest b.val = true := by
  fin_cases b
  · exact deletion0
  · exact deletion1
  · exact deletion2
  · exact deletion3
  · exact deletion4
  · exact deletion5
  · exact deletion6
  · exact deletion7
  · exact deletion8
  · exact deletion9
  · exact deletion10
  · exact deletion11
  · exact deletion12
  · exact deletion13
  · exact deletion14
  · exact deletion15
  · exact deletion16
  · exact deletion17
  · exact deletion18
  · exact deletion19
  · exact deletion20
  · exact deletion21
  · exact deletion22
  · exact deletion23
  · exact deletion24
  · exact deletion25
  · exact deletion26
  · exact deletion27
  · exact deletion28
  · exact deletion29
  · exact deletion30
  · exact deletion31
theorem small_values : ∀ S ∈ (Icc 1 10).powerset, S.card ≤ 2 →
    0 < T 1 (code S) ∧ T 1 (code S) < 23 := by decide +kernel
end DigitPermanent
