module
public import SharpSparseBases.AlgorithmMachineGridRankLoopSourceList
public import SharpSparseBases.AlgorithmMachineGridRankLoopTrace
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRankLoop
open GridJobs GridOnline GridCandidateMaster GridSupportLookup GridDynamicOwners
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem current_shift (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (i:Fin d) (j:Fin (b i)) (x y:↥(S ⟨i,j⟩)) (best:Option ↥(S ⟨i,j⟩))
    (he:(alphabet i y.val).val=(alphabet i x.val).val+1):
    Function.update (sourceInput L F S alphabet base i j x best) currentRank
      (false::sourceInput L F S alphabet base i j x best currentRank)=sourceInput L F S alphabet base i j y best:=by
  funext k
  cases k with
  | inl k=>simp [sourceInput,words,currentRank]
  | inr k=>cases k with
    | choose k=>cases k with
      | inr k=>cases k with
        | current=>simp [sourceInput,currentRank,words,extras,he,RowLookup.tokens,List.replicate_succ]
        | best=>simp [sourceInput,currentRank,words,extras]
        | work=>simp [sourceInput,currentRank,words,extras]
      | inl k=>simp [sourceInput,currentRank,words]
               cases k with
               | arg k=>cases k <;> rfl
               | _=>rfl
    | write k=>
      simp [sourceInput,currentRank,words]
      cases k with
      | inl k=>cases k <;> rfl
      | inr k=>cases k <;> rfl
    | _=>simp [sourceInput,currentRank,words,extras]
theorem source_size (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (i:Fin d) (j:Fin (b i)) (x:↥(S ⟨i,j⟩)) (best:Option ↥(S ⟨i,j⟩)):
    sourceInput L F S alphabet base i j x best (GridCandidateMaster.size i)=RowLookup.tokens (sizes i):=by
  change RowLookup.tokens (LocalGridLookup.rad d R N sizes i.castSucc.succ)=_
  rw [axis_rad]
theorem source_start (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (i:Fin d) (j:Fin (b i)) (h:S ⟨i,j⟩=Finset.univ):
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let sup:=supportCodes S alphabet base
    sourceInput L F S alphabet base i j (zAt S alphabet i j h ⟨0,L.hspos i⟩) none=
      words b R N a L.w L.B L.RT rad data sup (ledgerWords L.w zero false) j.val 0 0 [] []:=by
  dsimp only [sourceInput]
  rw [zAt_rank]
  rfl
end SharpSparseBases.Algorithm.Binary.GridRankLoop
