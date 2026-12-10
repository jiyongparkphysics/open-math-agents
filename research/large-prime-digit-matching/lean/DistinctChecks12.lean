import DistinctRanges
namespace DigitPermanent
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
theorem deletion12 : batchTest 12 = true := by decide +kernel
end DigitPermanent
