import LowW3
import LowW4
import LowCosTable

/-! Checking all reduced cosine coefficients. -/
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
open Sharpness.Packing.Li.Pack
namespace Sharpness.Packing.Li

theorem W3.table : tableOk 53 (2^52) W3.Q = true := by decide +kernel
theorem W4.table : tableOk 30 (2^52) W4.Q = true := by decide +kernel

#print axioms W3.table
#print axioms W4.table
end Sharpness.Packing.Li
