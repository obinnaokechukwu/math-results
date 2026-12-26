module
public import SharpSparseBases.AlgorithmMachinePivotFilterMarks
public import SharpSparseBases.AlgorithmMachinePivotColumnMarkSource
public import SharpSparseBases.AlgorithmMachinePivotOccupancyScan
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotFilterMarks
open SharpSparseBases.Algorithm WeightedGreedy
open Turing ConditionalTM2
theorem select_map {A:Type} (xs:List A) (p:A→Bool) (f:A→List Bool):
    select (xs.map p) (xs.map f)=(xs.filter p).map f:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases h:p x <;> simp [select,ih,h]

theorem sortedFilter {N:ℕ} (S:Finset (Fin N)):
    (List.ofFn fun y:Fin N=>y).filter (fun y=>decide (y∈S))=S.sort (·≤·):=by
  let xs:=List.ofFn fun y:Fin N=>y
  let ys:=xs.filter (fun y=>decide (y∈S))
  have hN:xs.Nodup:=List.nodup_ofFn.mpr Function.injective_id
  have hys:ys.Nodup:=hN.filter _
  have hset:ys.toFinset=S:=by ext y;simp [ys,xs,List.mem_ofFn]
  have hsorted:xs.Pairwise (·≤·):=by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simp [xs]
    omega
  have hsort:ys.Pairwise (·≤·):=hsorted.sublist List.filter_sublist
  have he:ys.toFinset.sort (·≤·)=ys:=(List.toFinset_sort _ hys).mpr hsort
  rw [hset] at he
  exact he.symm

theorem encoded_source_filter {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (z:GridTuple Z) (p:Fin R) (rows:Finset (Fin R)):
    let allowed:=rawPivotColumns F p z
    let flags:=Bitmap.mask allowed
    let ws:=List.ofFn fun y:Fin N=>Bitmap.mask (pivotColumnMarks E z rows y)
    let chosen:=(allowed.sort (·≤·)).map fun y=>Bitmap.mask (pivotColumnMarks E z rows y)
    ∃n≤N*(14*C+23)+5,Ticks (TM2.step machine) n
      (cfg (some .next) none flags (TrialList.queueWire ws) [] [false] [false])
      (cfg none (some false) [] [] [] [] (TrialList.queueWire chosen)):=by
  intro allowed flags ws chosen
  have hlen:flags.length=ws.length:=by simp [flags,ws,Bitmap.mask]
  have hU:∀w∈ws,w.length≤C:=by
    intro w hw
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hw
    simp [Bitmap.mask]
  obtain ⟨n,hn,h⟩:=encoded_filter flags ws C hlen hU
  have he:select flags ws=chosen:=by
    have hF:(List.ofFn fun y:Fin N=>y).map (fun y=>decide (y∈allowed))=flags:=by simp [flags,Bitmap.mask,List.map_ofFn,Function.comp_def]
    have hW:(List.ofFn fun y:Fin N=>y).map (fun y=>Bitmap.mask (pivotColumnMarks E z rows y))=ws:=by simp [ws,List.map_ofFn,Function.comp_def]
    rw [←hF,←hW,select_map,sortedFilter]
  rw [he] at h
  exact ⟨n,by simpa [ws] using hn,h⟩
end SharpSparseBases.Algorithm.Binary.PivotFilterMarks
