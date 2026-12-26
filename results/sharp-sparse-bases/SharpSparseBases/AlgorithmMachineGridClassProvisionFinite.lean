module
public import SharpSparseBases.AlgorithmMachineGridClassProvisionOwners
public import SharpSparseBases.AlgorithmMachineClassRawTape
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridClassProvisionLink
noncomputable section
deriving instance Fintype for Phase
open Turing Turing.TM2to1
private theorem stmt_support {d:ℕ} (q:Stmt d):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (machine d)) S:=by
  have h:TM2.Supports (machine d) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports (machine d) h⟩
end
end SharpSparseBases.Algorithm.Binary.GridClassProvisionLink
