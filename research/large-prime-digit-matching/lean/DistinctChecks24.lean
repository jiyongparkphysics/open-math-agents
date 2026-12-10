import DistinctRanges
namespace DigitPermanent
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
theorem deletion24 : batchTest 24 = true := by decide +kernel
end DigitPermanent
