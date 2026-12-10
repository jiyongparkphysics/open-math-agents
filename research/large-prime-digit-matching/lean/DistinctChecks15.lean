import DistinctRanges
namespace DigitPermanent
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
theorem deletion15 : batchTest 15 = true := by decide +kernel
end DigitPermanent
