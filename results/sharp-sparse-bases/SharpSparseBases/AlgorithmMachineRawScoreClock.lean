module
public import SharpSparseBases.AlgorithmMachineRawScoreTape
public import SharpSparseBases.AlgorithmMachineRawPrepClock
public import SharpSparseBases.AlgorithmMachineScoreInputSize

/-! Explicit ordinary-machine polynomial bound from actual raw caps,
compact factor input, index and denominator list sizes. The generated
key count is the source degree product; no expanded address wire or
cleared magnitude is supplied as input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScore
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
set_option synthInstance.maxSize 1000

def rawScoreBound (b w p M : ℕ) (caps : Degree) (F J : ℕ) :=
  let v:=w+p
  let D:=(degrees caps).length
  RawCompactPrep.totalBound b w M caps F+1+
    (3*(J*(2*v+2)+1)+J+5+J*(20*v^2+21*v+9)+2*v+7)+
    (D*(2*w+3)+FactorLoop.factorMajorant w D M F+2*(D*w)+3*w+12+
      (2*w+p+4)+(20*v^2+26*v+11)+1)+1
def rawInputBound (b w p M : ℕ) (caps : Degree) (F J : ℕ) :=
  RawCompactPrep.rawInputBound b w M caps F+
    (w+p)+J+(J*(2*(w+p)+2)+1)+w+p+1
def polynomialClock (b w p M : ℕ) (caps : Degree) (F J : ℕ) :=
  let T:=rawScoreBound b w p M caps F J
  let L:=rawInputBound b w p M caps F J
  T*(1+4*(2*(L+4*T)+3))

theorem price_bound (b w p M : ℕ) (caps q : Degree) (fs : List Factor) (pre post : List ℕ) (target i : ℕ)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hM : ∀ f∈fs,f.length≤M) (hq : BoundedDegree caps q)
    (hi : CoeffLoop.degreeOffset q (degrees caps)=some i) :
    RawPrice b w p caps q fs pre post target M (i*w) ≤ rawScoreBound b w p M caps fs.length
      (pre++target::post).length := by
  let J:=(pre++target::post).length
  let V:=w+p
  let D:=(degrees caps).length
  have hp:=RawCompactPrep.rawPrice_bound b w M caps fs q hc hf hM hq
  have hi' := Nat.mul_le_mul_right w (ScoreLoop.offset_lt_length q (degrees caps) i hi).le
  have hn : pre.length≤J:=by simp [J]
  have hother : (pre++post).length≤J:=by simp [J]
  have hm:=Nat.mul_le_mul_right (20*V^2+21*V+9) hother
  unfold RawPrice rawScoreBound
  change RawCompactPrep.rawPrice b w caps fs q+1+
    (3*(MultiplierProduct.wire V (pre++target::post)).length+pre.length+5+
      (pre++post).length*(20*V^2+21*V+9)+2*V+7)+
    (D*(2*w+3)+FactorLoop.factorMajorant w D M fs.length+2*(i*w)+3*w+12+
      (2*w+p+4)+(20*V^2+26*V+11)+1)+1 ≤
    RawCompactPrep.totalBound b w M caps fs.length+1+
      (3*(J*(2*V+2)+1)+J+5+J*(20*V^2+21*V+9)+2*V+7)+
      (D*(2*w+3)+FactorLoop.factorMajorant w D M fs.length+2*(D*w)+3*w+12+
      (2*w+p+4)+(20*V^2+26*V+11)+1)+1
  rw [MultiplierProduct.wire_length,show (pre++target::post).length=J from rfl]
  change i*w≤D*w at hi'
  omega

theorem inputLength_bound (b w p M : ℕ) (caps q : Degree) (fs : List Factor) (pre post : List ℕ) (target : ℕ)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hM : ∀ f∈fs,f.length≤M) (hq : BoundedDegree caps q) :
    inputLength b w p pre.length caps q fs (pre++target::post) ≤
      rawInputBound b w p M caps fs.length (pre++target::post).length := by
  have h:=RawCompactPrep.inputLen_bound b w M caps fs q hc hf hM hq
  have hp:pre.length≤(pre++target::post).length:=by simp
  unfold inputLength rawInputBound SelectedMultiplier.inputLength
  rw [MultiplierProduct.wire_length]
  omega

theorem clock_bound (b w p M : ℕ) (caps q : Degree) (fs : List Factor) (pre post : List ℕ) (target i : ℕ)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hM : ∀ f∈fs,f.length≤M) (hq : BoundedDegree caps q)
    (hi : CoeffLoop.degreeOffset q (degrees caps)=some i) :
    clock b w p caps q fs pre post target M (i*w) ≤
      polynomialClock b w p M caps fs.length (pre++target::post).length := by
  have ht:=price_bound b w p M caps q fs pre post target i hc hf hM hq hi
  have hl:=inputLength_bound b w p M caps q fs pre post target hc hf hM hq
  unfold clock polynomialClock
  exact Nat.mul_le_mul ht (by omega)

end SharpSparseBases.Algorithm.Binary.RawScore
