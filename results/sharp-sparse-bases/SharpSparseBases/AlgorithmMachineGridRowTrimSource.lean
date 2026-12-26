module
public import SharpSparseBases.AlgorithmMachineGridRowTrimJoin
public import SharpSparseBases.AlgorithmMachineGridRetainMeaning
public import SharpSparseBases.AlgorithmMachineGridTrimMeaning
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRowTrimJoin
open Turing ConditionalTM2
universe u
variable {d R N:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type}
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

def rawRows (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (x:Fin R):List (List Bool):=
  (enumIndex b).map fun p=>List.ofFn fun y:Fin N=>decide ((x,gridValue g p,y)∈F)

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem retained_mask_source (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (x:Fin R):
    GridRetainMask.retainBlocks (GridRetainMask.tokens N) (rawRows F g x)=
      (siteOrder b N).map fun p=>decide (p∈(retainedOrdered (siteOrder b N) (siteOrder_complete b N)
        (List.ofFn id) F g).sites x) := by
  unfold rawRows
  rw [GridRetainMask.retain_actual _ _ _ (enumIndex_nodup b)]
  rfl

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem trimmed_mask_source (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (x:Fin R) (T:ℕ):
    (GridTrimMask.decode (siteOrder b N) (GridTrimMask.mask T
      (GridRetainMask.retainBlocks (GridRetainMask.tokens N) (rawRows F g x)))).toFinset =
      (trimGrid (retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g)
        (siteOrder b N) T).sites x := by
  rw [retained_mask_source,GridTrimMask.decode_exact _ _ (fun p _=>siteOrder_complete b N p) (siteOrder_nodup b N)]
  rfl

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem encoded_source_trim (F:Finset (GridCell (Fin R) (Fin N) Z)) (g:GridDraw Z b) (x:Fin R)
    (T:ℕ) (hn:0<N) (hne:enumIndex b≠[]):
    let raw:=rawRows F g x
    let retained:=GridRetainMask.retainBlocks (GridRetainMask.tokens N) raw
    let trimmed:=GridTrimMask.mask T retained
    ∃ t≤7*raw.flatten.length+(raw.length-1)*(N+2)+2*N+T+13,
      Ticks (TM2.step machine) t
        (cfg (some (.retain .scan)) none raw.flatten (GridRetainMask.tokens N) [] (GridTrimMask.tokens T) [])
        (cfg none none raw.flatten (GridRetainMask.tokens N) retained (GridTrimMask.tokens T) trimmed) ∧
      (GridTrimMask.decode (siteOrder b N) trimmed).toFinset=
        (trimGrid (retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g) (siteOrder b N) T).sites x := by
  dsimp only
  have hrow:∀r∈rawRows F g x,r.length=N:=by
    intro r hr
    obtain ⟨p,_,rfl⟩:=List.mem_map.mp hr
    simp
  have hne':rawRows F g x≠[]:=by simpa [rawRows] using hne
  obtain ⟨t,ht,hs⟩:=encoded_row_trim N T hn (rawRows F g x) hrow hne'
  exact ⟨t,ht,hs,trimmed_mask_source F g x T⟩

end SharpSparseBases.Algorithm.Binary.GridRowTrimJoin
