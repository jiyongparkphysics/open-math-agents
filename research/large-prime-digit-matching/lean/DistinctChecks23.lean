import DistinctRanges
namespace DigitPermanent
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
theorem deletion23 : batchTest 23 = true := by decide +kernel
end DigitPermanent
