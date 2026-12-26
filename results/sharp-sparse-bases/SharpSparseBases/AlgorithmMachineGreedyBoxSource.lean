module
public import SharpSparseBases.AlgorithmMachineGreedyBox
public import SharpSparseBases.AlgorithmMachineRecountSource
public import SharpSparseBases.AlgorithmWeightedCandidate
import all SharpSparseBases.WeightedGreedy

/-! Canonical contiguous source label masks: selected rows and last
sample from the actual physical greedy program, middle support from
the physical grid producer. Their ordered concatenation is precisely
Recount.sourceRow of the source sample box. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GreedyBox
open WeightedGreedy
open Turing
open ConditionalTM2 (Ticks)
variable {d R C N l:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def canonicalOrder (order:∀ i,List (Z i)):List (Recount.Label R N Z):=
  (List.ofFn fun x:Fin R=>Sum.inl x)++
  ((List.ofFn fun i:Fin d=>(order i).map fun z=>Sum.inr (Sum.inl ⟨i,z⟩)).flatten)++
  (List.ofFn fun y:Fin N=>Sum.inr (Sum.inr y))
def middleMask (order:∀i,List (Z i)) (middle:∀i,Finset (Z i)):List Bool:=
  (List.ofFn fun i:Fin d=>(order i).map fun z=>decide (z∈middle i)).flatten
omit [∀i,Fintype (Z i)] in
theorem boxMask_order (order:∀i,List (Z i)) (box:GridBox R N Z):
    Recount.sourceRow (canonicalOrder (R:=R) (N:=N) order) box =
      Bitmap.mask box.rows++middleMask order box.middle++Bitmap.mask box.last := by
  unfold Recount.sourceRow canonicalOrder middleMask Bitmap.mask
  simp [Recount.labelHit,List.map_append,List.map_ofFn,List.map_flatten,List.map_map,Function.comp_def]
def sampleRanks (Y:WeightedMarked.Sample N l):List ℕ:=
  (List.ofFn Y).map Fin.val
theorem sample_ranks_mask (Y:WeightedMarked.Sample N l):
    PrefixMask.writeRanks (List.replicate N false) (sampleRanks Y)=Bitmap.mask (Finset.univ.image Y) := by
  have he:List.replicate N false=Bitmap.mask (∅:Finset (Fin N)):=by simp [Bitmap.mask,List.ofFn_const]
  rw [sampleRanks,he,PrefixMask.writeRanks_mask,Finset.empty_union]
  congr 1
  ext y;simp [List.mem_ofFn,Finset.mem_image]
theorem sampleRanks_valid (Y:WeightedMarked.Sample N l):
    ∀ j∈sampleRanks Y,j<N := by
  intro j hj
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hj
  exact a.isLt

omit [∀i,Fintype (Z i)] in
theorem encoded_source (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (Y:WeightedMarked.Sample N l) (t:ℕ) (order:∀i,List (Z i)) (mid:∀i,Finset (Z i)):
    let cover:=fun x=>rowCover (I x) (marks x) Y
    let U:=selectRows cover (t:ℚ)
    let box:GridBox R N Z:=⟨U,mid,Finset.univ.image Y⟩
    let m:=middleMask order mid
    let pre:=sampleRanks Y
    let Idata:=DenseRowRead.dense I
    let Mdata:=DenseRowRead.markedDense I marks
    ∃ n≤price R C N t pre m.length,∃ out:Cfg,
      Ticks (TM2.step machine) n (input R C N t Idata Mdata pre m) out ∧
      out.l=none ∧ out.stk .out=Recount.sourceRow (canonicalOrder (R:=R) (N:=N) order) box := by
  intro cover U box m pre Idata Mdata
  let bs:=GreedyRows.sourceBlocks I marks
  have h:=encoded N C t bs pre m (sampleRanks_valid Y) (GreedyRows.source_shape I marks)
  dsimp only at h
  have hR:bs.length=R:=by simp [bs,GreedyRows.sourceBlocks]
  have hI:GreedyRows.flatI bs=Idata:=GreedyRows.source_flatI I marks
  have hM:GreedyRows.flatM bs=Mdata:=GreedyRows.source_flatM I marks
  have hs:PrefixMask.writeRanks (List.replicate N false) pre=Bitmap.mask (Finset.univ.image Y):=sample_ranks_mask Y
  rw [hR,hI,hM,hs,GreedyRows.source_scan I marks Y t] at h
  obtain ⟨n,hn,ht⟩:=h
  refine ⟨n,hn,_,ht,rfl,?_⟩
  change Bitmap.mask U++m++Bitmap.mask (Finset.univ.image Y)=_
  exact (boxMask_order order box).symm

end SharpSparseBases.Algorithm.Binary.GreedyBox
