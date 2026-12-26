module
public import SharpSparseBases.AlgorithmMachineTwoLibrarySource

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoLibrarySource
open TwoLibraryOps TwoLibraryProgram TwoCountJobs TwoScoreSource
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
def clockBound (X V:ℕ):ℕ:=1000*(X+V+1)^2
theorem steps_bound (N R r B k t X:ℕ) (tab I M out:List Bool)
    (hR:R≤X) (hr:r≤X) (hB:B≤X) (hk:k≤X):
    steps ops (params N R r B k) (input N R r B k t tab I M out) 32+1≤clockBound X (scaleWidth N B R r):=by
  have hW:=scaleWidth_le N B R r
  have hsubB:=Nat.sub_le B 1
  have hsubK:=Nat.sub_le k 1
  simp [steps,price,ops,state,applyOp,params,input,source,dest,base,aux,z,a,bitsWord,
      tail_replicate,OnesWire.bits_zero_word,ell,capOutput,denomOutput,future,TwoFrameCoordinate.price,clockBound]
  nlinarith
end SharpSparseBases.Algorithm.Binary.TwoLibrarySource
