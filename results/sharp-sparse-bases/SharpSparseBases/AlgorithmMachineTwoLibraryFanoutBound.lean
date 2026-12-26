module
public import SharpSparseBases.AlgorithmMachineTwoLibraryTrial
public import SharpSparseBases.AlgorithmMachineTwoLibraryClock

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoLibraryFanout
open TwoFrameLibrary TwoCountJobs TwoScoreSource TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option synthInstance.maxHeartbeats 0
def wordBound (X V:ℕ) (tab I M out:List Bool):ℕ:=
  10*(X+V+1)+tab.length+I.length+M.length+out.length
theorem word_bound (N R r B k t X:ℕ) (tab I M out:List Bool)
    (hN:N≤X) (hR:R≤X) (hr:r≤X) (hB:B≤X) (hk:k≤X) (ht:t≤X) (j:Base):
    (TwoFrameLibrary.value N R r B k t tab I M out j).length≤wordBound X (scaleWidth N B R r) tab I M out:=by
  have hW:=scaleWidth_le N B R r
  have hB':B-1≤X:=(Nat.sub_le ..).trans hB
  have hk':k-1≤X:=(Nat.sub_le ..).trans hk
  cases j <;> try (rename_i b;cases b)
  all_goals simp [TwoFrameLibrary.value,wordBound,TwoFrameLibrary.deg,MultiplierProduct.wire,AddressPair.degreeSingle,OdometerInit.capsWire,OdometerInit.capRecord,
    AddressPacket.bitField_length,bits_length] <;> try omega
  all_goals rename_i b;cases b <;> simp [TwoFrameLibrary.deg,AddressPair.degreeSingle,OdometerInit.capsWire,OdometerInit.capRecord,AddressPacket.bitField_length,bits_length] <;> omega

theorem route_price_bound {S D:ℕ} (r:Fin D→Fin S) (src:Fin S→List Bool) (i:Fin D) (W:ℕ)
    (hs:∀ j,(src j).length≤W):
    LocalRouteCopy.priceFrom r i src≤(D-i.val)*(2*W+4)+1:=by
  rw [LocalRouteCopy.priceFrom]
  have h:=hs (r i)
  by_cases hi:i.val+1<D
  · rw [dite_eq_left hi]
    have h':=route_price_bound r src ⟨i.val+1,hi⟩ W hs
    change _≤(D-(i.val+1))*(2*W+4)+1 at h'
    rw [show D-i.val=(D-(i.val+1))+1 by omega,Nat.add_mul,Nat.one_mul]
    omega
  · rw [dite_eq_right hi,show D-i.val=1 by omega,Nat.one_mul]
    omega
termination_by D-i.val

theorem price_bound (lib:TwoLibraryOps.Bank→List Bool) (W:ℕ) (h:∀ j:Base,(lib (TwoLibraryOps.base j)).length≤W):
    price lib≤D*(2*W+4)+1:=by
  unfold price
  exact (route_price_bound routeIndex (sourceWords lib) ⟨0,TwoFrameFanout.pos⟩ W
    (fun i=>h (equiv.symm i))).trans (by simp)
end SharpSparseBases.Algorithm.Binary.TwoLibraryFanout
