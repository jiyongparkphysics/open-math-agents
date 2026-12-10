import DistinctRanges
namespace DigitPermanent
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
theorem deletion8 : batchTest 8 = true := by decide +kernel
end DigitPermanent
