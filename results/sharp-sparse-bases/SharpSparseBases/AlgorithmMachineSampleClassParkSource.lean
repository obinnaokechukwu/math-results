module
public import SharpSparseBases.AlgorithmMachineSampleClassParkHost
public import SharpSparseBases.AlgorithmMachineGridClassAlias
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleClassPark
open Turing ConditionalTM2 StackLinker CountedStackCompiler
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
variable {d R N C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_source (rz:∀i,Z i≃Fin (b i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc:∀c p,p∈incidence c↔p∈E c)
    (remaining:Finset (Fin C)) (U w v:ℕ) (hr:∀i,0<ClassGridDenseAxes.rad R N b i)
    (hU:∀i,ClassGridDenseAxes.rad R N b i≤U) (hw:0<w) (hC:C<2^w):
    let r:=ClassGridDenseAxes.rad R N b
    let req:=rawRequests rz incidence
    let res:=Bitmap.mask remaining
    let F:=dyadicClass (restrictRemaining E remaining) v
    let data:=LocalDense.table (classPredicate rz F) (List.ofFn (sizes rz (R:=R) (N:=N)))
    ∃ n≤price r U w v req res,Ticks (TM2.step (machine d)) n (input r w v req res)
      ⟨none,none,owners (parked r w v req res data) [decide F.Nonempty]⟩:=by
  intro r req res F data
  have hwidthEq:CellAddressRecount.width (by omega:0<d+2) (sizes rz (R:=R) (N:=N))=(List.ofFn r).sum:=by
    unfold CellAddressRecount.width
    rw [CellAddressWriter.totalWidth]
    simp only [List.drop_zero,Nat.zero_add]
    have he:r=(fun j=>sizes rz (R:=R) (N:=N) j.rev):=class_rad_eq rz
    rw [he,ClassGridDenseAxes.ofFn_rev,List.sum_reverse]
  have hvalid:∀q∈req,∀c∈q,∀i ∈ c,i < (List.ofFn r).sum:=by rw [←hwidthEq];exact rawRequests_valid rz incidence
  have hresEq:req.length=res.length:=by simp [req,res,rawRequests,Recount.sourceRequests,Bitmap.mask_length]
  have hfit:res.length<2^w:=by simpa [res,Bitmap.mask_length] using hC
  obtain ⟨n,hn,h⟩:=encoded r hr U w v hU req res hvalid hresEq hw hfit
  have hd:ClassDense.denseTable r res req v=data:=class_dense_word rz hr E incidence hinc remaining v
  rw [hd] at h
  have hflag:data.any id=decide F.Nonempty:=by
    change (LocalDense.table (classPredicate rz F) (List.ofFn (sizes rz (R:=R) (N:=N)))).any id=_
    rw [class_dims rz]
    exact SampleClassGuard.dense_nonempty rz F
  unfold output at h
  rw [hflag] at h
  exact ⟨n,hn,h⟩
end SharpSparseBases.Algorithm.Binary.SampleClassPark
