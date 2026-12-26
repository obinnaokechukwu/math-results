module
public import SharpSparseBases.AlgorithmMachineBinaryMultiply

/-! # Generic fixed-width multiply wrapper -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary

def mulW (w a b : ℕ) := product w b (bits w a)

theorem mulW_spec {w a b : ℕ} (ha : a<2^w) (hb : b<2^w) (hab : a*b<2^w) :
    mulW w a b=(a*b,w*(15*w)) := by
  rw [mulW,product_spec _ _ hb _ (by simpa [value_bits ha] using hab),value_bits ha,bits_length]

end SharpSparseBases.Algorithm.Binary
