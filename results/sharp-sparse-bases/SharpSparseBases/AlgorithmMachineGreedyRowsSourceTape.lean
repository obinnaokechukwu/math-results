module
public import SharpSparseBases.AlgorithmMachineGreedyRowsMeaning
public import SharpSparseBases.AlgorithmMachineGreedyRowsTape
import all SharpSparseBases.WitnessGreedy

/-! Full actual ordinary source greedy-row theorem, from literal dense
I and marked source tables and selected sample membership mask, with
exact integer source threshold. No supplied row coverage values. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GreedyRows
open WeightedGreedy
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

theorem source_scan {R C N b:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (Y:WeightedMarked.Sample N b) (t:ℕ):
    let cover:=fun x=>rowCover (I x) (marks x) Y
    let U:=selectRows cover (t:ℚ)
    scan (Bitmap.mask (Finset.univ.image Y)) t (List.replicate C false) (sourceBlocks I marks)=
      (Bitmap.mask (coveredRows cover U),Bitmap.mask U):=by
  intro cover U
  let xs:List (Fin R):=List.ofFn id
  have h:=scan_source cover (Bitmap.mask (Finset.univ.image Y)) (sourceBlock I marks)
    (source_rowMask I marks Y) t xs ∅ (List.nodup_ofFn.mpr (fun _ _ h=>h)) (by simp)
  have hU:greedyRowScan cover (t:ℚ) xs ∅=U:=rfl
  change scan (Bitmap.mask (Finset.univ.image Y)) t (Bitmap.mask (coveredRows cover ∅))
    (xs.map (sourceBlock I marks))=(Bitmap.mask (coveredRows cover U),xs.map (fun x=>decide (x∈U))) at h
  have he:Bitmap.mask (coveredRows cover (∅:Finset (Fin R)))=List.replicate C false:=by
    simp [coveredRows,Bitmap.mask,List.ofFn_const]
  rw [he] at h
  simpa [sourceBlocks,xs,Bitmap.mask,List.map_ofFn] using h

theorem encoded_source_one_tape {R C N b:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (Y:WeightedMarked.Sample N b) (t:ℕ):
    let cover:=fun x=>rowCover (I x) (marks x) Y
    let U:=selectRows cover (t:ℚ)
    let sel:=Bitmap.mask (Finset.univ.image Y)
    let dataI:=DenseRowRead.dense I
    let dataM:=DenseRowRead.markedDense I marks
    ∃ z:TapeCfg Alphabet Phase Register,∃ n≤clock R C N t dataI dataM sel,
      TrCfg (output R (R*C) N C t dataI dataM sel
        (Bitmap.mask (coveredRows cover U)) (Bitmap.mask U)) z ∧
      Ticks (TM1.step (tr machine)) n (packedTape (inputLength R C N t dataI dataM sel) (input R C N t dataI dataM sel)) z := by
  intro cover U sel dataI dataM
  have h:=encoded_one_tape N C t (sourceBlocks I marks) sel (Bitmap.mask_length _) (source_shape I marks)
  dsimp only at h
  have hlen:(sourceBlocks I marks).length=R:=by simp [sourceBlocks]
  have hI:flatI (sourceBlocks I marks)=dataI:=source_flatI I marks
  have hM:flatM (sourceBlocks I marks)=dataM:=source_flatM I marks
  have he:scan sel t (List.replicate C false) (sourceBlocks I marks)=
      (Bitmap.mask (coveredRows cover U),Bitmap.mask U):=source_scan I marks Y t
  rw [hlen,hI,hM,he] at h
  exact h

end SharpSparseBases.Algorithm.Binary.GreedyRows
