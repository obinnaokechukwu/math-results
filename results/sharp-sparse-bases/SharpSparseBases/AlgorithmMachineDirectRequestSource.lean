module
public import SharpSparseBases.AlgorithmMachineDirectRequestLoop
public import SharpSparseBases.AlgorithmMachinePivotDirectTwoCore
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectRequestLoop
open SharpSparseBases.Algorithm PivotAttemptCycle
open Turing ConditionalTM2
variable {R r N:ℕ}

theorem direct_sourceCell (x:Fin R) (y:Fin N):
 Recount.sourceCell (GreedyBox.canonicalOrder twoOrder) (x,emptyMiddle,y)=[x.val,R+y.val]:=by
 let left:List (Recount.Label R N TwoZ):=List.ofFn fun x:Fin R=>.inl x
 let right:List (Recount.Label R N TwoZ):=List.ofFn fun y:Fin N=>.inr (.inr y)
 have hl:left.Nodup:=List.nodup_ofFn.mpr (fun _ _ h=>Sum.inl.inj h)
 have hr:right.Nodup:=List.nodup_ofFn.mpr (fun _ _ h=>Sum.inr.inj (Sum.inr.inj h))
 have hx:x.val<left.length:=by simp [left]
 have hy:y.val<right.length:=by simp [right]
 have hxl:left[x.val]=.inl x:=by simp [left]
 have hyr:right[y.val]=.inr (.inr y):=by simp [right]
 have ix:=hl.idxOf_getElem x.val hx
 have iy:=hr.idxOf_getElem y.val hy
 rw [hxl] at ix;rw [hyr] at iy
 rw [Recount.sourceCell,two_labels]
 change (Recount.labels (x,emptyMiddle,y)).map (fun q=>(left++right).idxOf q)=[x.val,R+y.val]
 have hmem:Sum.inl x∈left:=List.mem_ofFn.mpr ⟨x,rfl⟩
 have hnot:Sum.inr (Sum.inr y)∉left:=by simp [left,List.mem_ofFn]
 simp [Recount.labels,List.idxOf_append,ix,iy,left,Nat.add_comm]

theorem rowWords_exact (T:TwoTable R r N) (a:Fin r):
 (rowWords T a).flatten++[false]=Recount.requestWire ((directIncidence T a).map (Recount.sourceCell (GreedyBox.canonicalOrder twoOrder))):=by
 unfold rowWords directIncidence Recount.requestWire
 simp only [List.map_ofFn,List.flatMap_def,Function.comp_def]
 congr 2
 congr 1
 funext x
 rw [direct_sourceCell]
 rfl

theorem targetWords_exact (T:TwoTable R r N):
 (targetWords T).flatten++[false]=Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder twoOrder) (directIncidence T)):=by
 unfold targetWords Recount.recountWire Recount.sourceRequests
 simp only [List.flatMap_def,List.map_ofFn,Function.comp_def]
 congr 2
 congr 1
 funext a
 rw [rowWords_exact]

theorem encoded_source (T:TwoTable R r N):
 let tab:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
 ∃k≤clock R r N tab.length,Ticks (TM2.step machine) k (input tab R r)
 (output tab R (Recount.recountWire (Recount.sourceRequests (GreedyBox.canonicalOrder twoOrder) (directIncidence T)))):=by
 rw [←targetWords_exact]
 exact encoded_all T
end SharpSparseBases.Algorithm.Binary.DirectRequestLoop
