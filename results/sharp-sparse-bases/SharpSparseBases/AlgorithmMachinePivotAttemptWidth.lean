module
public import SharpSparseBases.AlgorithmMachinePivotAttemptCycleSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
open SharpSparseBases.Algorithm WeightedGreedy
open PivotRawAttemptRoute PivotRawAttemptMachine
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
def wordLimit (P w denseSize labels reqLength weightLength tailLimit:ℕ):ℕ:=
 P+w+denseSize+labels+reqLength+weightLength+tailLimit+1
theorem restricted_wire_le {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
 (order:List (Recount.Label R N Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C)):
 (Recount.recountWire (Recount.sourceRequests order (PivotRestrictRequests.restrictIncidence incidence remaining))).length≤
 (Recount.recountWire (Recount.sourceRequests order incidence)).length:=by
 rw [←PivotRestrictRequests.restrict_source]
 have h:=PivotRestrictRequests.payload_bound (Recount.sourceRequests order incidence) (Bitmap.mask remaining) (by simp [Recount.sourceRequests,Bitmap.mask])
 simpa [Recount.recountWire,PivotRestrictRequests.payload] using h
set_option linter.unusedSectionVars false in
theorem mid_length_le (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z):
 (GreedyBox.middleMask (canonical b rz) (fun i=>{z i})).length≤(GreedyBox.canonicalOrder (R:=R) (N:=N) (canonical b rz)).length:=by
 let box:GridBox R N Z:={rows:=∅,middle:=fun i=>{z i},last:=∅}
 have h:=congrArg List.length (GreedyBox.boxMask_order (canonical b rz) box)
 simp [box,Recount.sourceRow,Bitmap.mask_length] at h
 omega
theorem raw_width {K:ℕ} (rad digits:Fin K→ℕ) (v s C w W P L:ℕ)
 (weights incidence res tail:List Bool)
 (hRad:∀i,rad i≤P) (hDig:∀i,digits i<rad i) (hv:v≤P) (hs:s≤P) (hc:C≤P)
 (hRes:res.length=C) (hL:P+w+weights.length+incidence.length+tail.length+1≤L):
 ∀j,(rawWords rad digits v s C w W weights incidence res tail j).length≤L:=by
 intro j;cases j <;> simp [rawWords,bits_length,hRes] <;> try omega
 · rename_i i;have :=hRad i;omega
 · rename_i i;have :=hRad i;omega
 · rename_i i;have h1:=hRad i;have h2:=hDig i;omega
theorem src_width {K:ℕ} (rad base:Fin K→ℕ) (p R N C w s W P L:ℕ)
 (eligible mid data inc weights tail:List Bool)
 (hRad:∀i,rad i≤P) (hBase:∀i,base i≤P) (hp:p≤P) (hR:R≤P) (hN:N≤P) (hc:C≤P) (hs:s≤P)
 (hEligible:eligible.length=R)
 (hL:P+w+mid.length+data.length+inc.length+weights.length+tail.length+1≤L):
 ∀j,(PivotDenseFrame.sourceWords rad base p R N C w s W eligible mid data inc weights tail j).length≤L:=by
 intro j;cases j <;> simp [PivotDenseFrame.sourceWords,bits_length,LocalAddressChain.tokens,LocalUnaryAddress.tokens,hEligible] <;> try omega
 · rename_i i;have :=hRad i;omega
 · rename_i i;have :=hBase i;omega
set_option linter.unusedSectionVars false in
theorem dense_length (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (F:Finset (GridCell (Fin R) (Fin N) Z)):
 (LocalDense.table (LocalGridMembership.predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F)
   (LocalGridMembership.dims d R N b)).length=(LocalGridMembership.dims d R N b).prod:=by
 simp [LocalDense.table,LocalDense.keys_length]
theorem raw_source_widths (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
 (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
 (remaining:Finset (Fin C)) (v:ℕ) (z:GridTuple Z) (p:Fin R)
 (P s D W w tailLimit:ℕ) (midWeights:Fin d→ℕ) (tail:List Bool)
 (hv:v≤P) (hs:s≤P) (hR:R≤P) (hN:N≤P) (hC:C≤P) (hNpos:0<N) (hb:∀i,b i≤P)
 (ht:tail.length≤tailLimit):
 let order:=canonical b rz
 let labelOrder:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
 let req:=Recount.sourceRequests labelOrder incidence
 let res:=Bitmap.mask remaining
 let rad:=forwardRad R N b
 let digits:=attemptDigits b rz z p
 let weights:=labelOrder.map (PivotBaseDot.axisWeight D midWeights W)
 let raw:=rawWords rad digits v s C w W (WeightScan.rawWeights w weights) (Recount.recountWire req) res tail
 let F:=dyadicClass (restrictRemaining E remaining) v
 let mid:=GreedyBox.middleMask order (fun i=>{z i})
 let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F) (LocalGridMembership.dims d R N b)
 let cs:=Recount.sourceRequests labelOrder (PivotRestrictRequests.restrictIncidence incidence remaining)
 let src:=PivotDenseFrame.sourceWords rad (PivotIntersectionScan.baseDigits b rz z) p.val R N C w s W
   (List.ofFn fun x:Fin R=>decide (x≠p)) mid data (Recount.recountWire cs) (WeightScan.rawWeights w weights) tail
 let L:=wordLimit P w (LocalGridMembership.dims d R N b).prod labelOrder.length (Recount.recountWire req).length (WeightScan.rawWeights w weights).length tailLimit
 (∀j,(raw j).length≤L)∧(∀j,(src j).length≤L)∧
 (Recount.recountWire cs).length≤L∧mid.length≤L∧data.length≤L∧(WeightScan.rawWeights w weights).length≤L:=by
 intro order labelOrder req res rad digits weights raw F mid data cs src L
 have hr:=rad_upper b P hR hN hb
 have hd:=digit_fit b rz z p hNpos
 have hbase:∀i,PivotIntersectionScan.baseDigits b rz z i≤P:=by
   intro i
   have H:=congrFun (digit_base b rz z p) i
   by_cases hi:i=0
   · simp [hi,PivotIntersectionScan.baseDigits]
   · rw [←H];simp only [hi,ite_false];exact (hd i).le.trans (hr i)
 have hmid:mid.length≤labelOrder.length:=mid_length_le (R:=R) (N:=N) b rz z
 have hdata:data.length=(LocalGridMembership.dims d R N b).prod:=dense_length b rz F
 have hreq:(Recount.recountWire cs).length≤(Recount.recountWire req).length:=restricted_wire_le labelOrder incidence remaining
 have hres:res.length=C:=Bitmap.mask_length _
 have hL1:P+w+(WeightScan.rawWeights w weights).length+(Recount.recountWire req).length+tail.length+1≤L:=by unfold L wordLimit;omega
 have hL2:P+w+mid.length+data.length+(Recount.recountWire cs).length+(WeightScan.rawWeights w weights).length+tail.length+1≤L:=by unfold L wordLimit;omega
 exact ⟨raw_width rad digits v s C w W P L _ _ res tail hr hd hv hs hC hres hL1,
    src_width rad _ p.val R N C w s W P L _ mid data _ _ tail hr hbase (p.isLt.le.trans hR) hR hN hC hs (by simp) hL2,
    by omega,by omega,by omega,by omega⟩
end SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
