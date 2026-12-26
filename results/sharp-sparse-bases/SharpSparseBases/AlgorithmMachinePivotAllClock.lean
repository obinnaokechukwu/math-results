module
public import SharpSparseBases.AlgorithmMachinePivotAllAttempts
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
open SharpSparseBases.Algorithm WeightedGreedy
open PivotRawAttemptMachine PivotRawAttemptRoute LocalOdometer
open Turing ConditionalTM2
open scoped BigOperators
def jobsP (d P:ℕ):ℕ:=(P+1)*P^d*P*P
def labelsP (d P:ℕ):ℕ:=(d+2)*P
def tailP (d P:ℕ):ℕ:=1+jobsP d P*stepSize (labelsP d P)
def paramsP (d P:ℕ):ℕ:=jobsP d P*recordBudget d P+1
def weightsP (d P w:ℕ):ℕ:=labelsP d P*(2*w+1)
def wordsP (d P w Q:ℕ):ℕ:=wordLimit P w (P^(d+2)) (labelsP d P) Q (weightsP d P w) (tailP d P)
def inputP (d P w Q:ℕ):ℕ:=wordsP d P w Q+paramsP d P
def loopP (d P w Q M:ℕ):ℕ:=jobsP d P*cycleBudget d P (wordsP d P w Q) (inputP d P w Q) (tailP d P) M+2
theorem jobs_le {d R C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ}
 (rz:∀i,Z i≃Fin (b i)) (remaining:Finset (Fin C)) (P:ℕ)
 (hR:R≤P) (hC:C≤P) (hb:∀i,b i≤P):
 (PivotParameterOrder.attempts R remaining.card (canonical b rz)).length≤jobsP d P:=by
 rw [show canonical b rz=(fun i=>List.ofFn (rz i).symm) from rfl,PivotParameterOrder.attempts_length]
 have h1:remaining.card+1≤P+1:=Nat.add_le_add_right ((by simpa using Finset.card_le_univ remaining : remaining.card≤C).trans hC) 1
 have h2:∏ i,b i≤P^d:=by
   calc
     _≤∏ _i:Fin d,P:=Finset.prod_le_prod (fun i _=>hb i)
     _=_:=by simp
 have h3:R-1≤P:=by omega
 unfold jobsP
 exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hR) h3
theorem labels_le {d R N:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ}
 (rz:∀i,Z i≃Fin (b i)) (P:ℕ) (hR:R≤P) (hN:N≤P) (hb:∀i,b i≤P):
 (GreedyBox.canonicalOrder (R:=R) (N:=N) (canonical b rz)).length≤labelsP d P:=by
 have h:=PivotRawClass.block_exact (R:=R) (N:=N) rz
 change (GreedyBox.canonicalOrder (R:=R) (N:=N) (fun i=>List.ofFn (rz i).symm)).length≤labelsP d P
 rw [←h]
 unfold ClassDense.blockOrder
 simp only [List.length_flatten,List.map_reverse,List.sum_reverse,List.map_ofFn,Function.comp_def,List.length_ofFn,List.sum_ofFn]
 have hr (i:Fin (d+2)):ClassGridDenseAxes.rad R N b i≤P:=by
   rw [←rad_rev R N b]
   exact rad_upper b P hR hN hb i.rev
 calc
  _≤∑ _i:Fin (d+2),P:=Finset.sum_le_sum (fun i _=>hr i)
  _=_:=by simp [labelsP]
theorem dense_le {d:ℕ} (R N:ℕ) (b:Fin d→ℕ) (P:ℕ)
 (hR:R≤P) (hN:N≤P) (hb:∀i,b i≤P):
 (LocalGridMembership.dims d R N b).prod≤P^(d+2):=by
 rw [←LocalGridLookup.rad_list,List.prod_ofFn]
 calc
   _≤∏ _i:Fin (d+2),P:=Finset.prod_le_prod (fun i _=>rad_upper b P hR hN hb i)
   _=_:=by simp
theorem weights_length (w:ℕ) (xs:List ℕ):(WeightScan.rawWeights w xs).length=xs.length*(2*w+1):=by
 induction xs with
 | nil=>simp [WeightScan.rawWeights]
 | cons x xs ih=>simp [WeightScan.rawWeights,FieldParse.wire,bits_length,Nat.add_mul];rw [show w+(w+1)=2*w+1 by omega];omega
theorem cycleBudget_mono (d P L L' U U' T T' M M':ℕ) (hL:L≤L') (hU:U≤U') (hT:T≤T') (hM:M≤M'):
 cycleBudget d P L U T M≤cycleBudget d P L' U' T' M':=by
 unfold cycleBudget
 dsimp only
 gcongr
theorem full_sizes {d R N C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ} [∀i,DecidableEq (Z i)]
 (rz:∀i,Z i≃Fin (b i)) (remaining:Finset (Fin C)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
 (P w Q D W:ℕ) (midWeights:Fin d→ℕ) (hR:R≤P) (hN:N≤P) (hC:C≤P) (hb:∀i,b i≤P)
 (hQ:(Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder (canonical b rz)) incidence)).length≤Q):
 let labels:=GreedyBox.canonicalOrder (R:=R) (N:=N) (canonical b rz)
 let jobs:=PivotParameterOrder.attempts R remaining.card (canonical b rz)
 let req:=Recount.sourceRequests labels incidence
 let weights:=WeightScan.rawWeights w (labels.map (PivotBaseDot.axisWeight D midWeights W))
 let tailLimit:=1+jobs.length*stepSize labels.length
 let paramLimit:=jobs.length*recordBudget d P+1
 let L:=wordLimit P w (LocalGridMembership.dims d R N b).prod labels.length (Recount.recountWire req).length weights.length tailLimit
 jobs.length≤jobsP d P∧labels.length≤labelsP d P∧tailLimit≤tailP d P∧paramLimit≤paramsP d P∧L≤wordsP d P w Q ∧ (L+paramLimit≤ inputP d P w Q):=by
 intro labels jobs req weights tailLimit paramLimit L
 have hj:jobs.length≤jobsP d P:=jobs_le rz remaining P hR hC hb
 have hl:labels.length≤labelsP d P:=labels_le rz P hR hN hb
 have hd:=dense_le R N b P hR hN hb
 have ht:tailLimit≤tailP d P:=by unfold tailLimit tailP stepSize;gcongr
 have hp:paramLimit≤paramsP d P:=by unfold paramLimit paramsP;gcongr
 have hw:weights.length≤weightsP d P w:=by
   unfold weights weightsP;rw [weights_length,List.length_map];gcongr
 have hL:L≤wordsP d P w Q:=by
   unfold L wordsP wordLimit
   change (Recount.recountWire req).length≤Q at hQ
   omega
 exact ⟨hj,hl,ht,hp,hL,by unfold inputP;omega⟩
theorem full_clock_le {d R N C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ} [∀i,DecidableEq (Z i)]
 (rz:∀i,Z i≃Fin (b i)) (remaining:Finset (Fin C)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
 (P w Q D W M:ℕ) (midWeights:Fin d→ℕ) (hR:R≤P) (hN:N≤P) (hC:C≤P) (hb:∀i,b i≤P)
 (hQ:(Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder (canonical b rz)) incidence)).length≤Q):
 let labels:=GreedyBox.canonicalOrder (R:=R) (N:=N) (canonical b rz)
 let jobs:=PivotParameterOrder.attempts R remaining.card (canonical b rz)
 let req:=Recount.sourceRequests labels incidence
 let weights:=WeightScan.rawWeights w (labels.map (PivotBaseDot.axisWeight D midWeights W))
 let tailLimit:=1+jobs.length*stepSize labels.length
 let paramLimit:=jobs.length*recordBudget d P+1
 let L:=wordLimit P w (LocalGridMembership.dims d R N b).prod labels.length (Recount.recountWire req).length weights.length tailLimit
 let rawM:=rawBudget (fun i=>(forwardRad R N b) i.rev) R N C P w L req (Bitmap.mask remaining)
 rawM≤M→jobs.length*cycleBudget d P L (L+paramLimit) tailLimit rawM+2≤ loopP d P w Q M:=by
 intro labels jobs req weights tailLimit paramLimit L rawM hM
 obtain ⟨hj,hl,ht,hp,hL,hU⟩:=full_sizes rz remaining incidence P w Q D W midWeights hR hN hC hb hQ
 have hc:=cycleBudget_mono d P L (wordsP d P w Q) (L+paramLimit) (inputP d P w Q) tailLimit (tailP d P) rawM M hL hU ht hM
 unfold loopP
 gcongr
end SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
