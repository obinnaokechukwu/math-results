module
public import SharpSparseBases.AlgorithmMachineGridCandidateLimits
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridCandidateMaster
open GridJobs GridOnline GridJobIteration GridSourceMaster GridSupportLookup
def replaceP (U:ℕ):ℕ:=U*(U+3)+U*(U+2)+3*U+8
def candidateP (d a U w:ℕ):ℕ:=
  2*U+9+replaceP U+(restoredClockP d a U w+1)+(42*w+3*U+58)+
    (replaceP U+Fintype.card GridLedgerReset.Bank*(w+1)+6*w+12)
theorem replace_bound (pre:List ℕ) (old new U:ℕ) (hl:pre.length≤U) (h:∀x∈pre,x≤U) (ho:old≤U) (hn:new≤U):
    GridSupportReplace.price pre old new≤replaceP U:=by
  have ha:=(addresses_bound pre U h).trans (Nat.mul_le_mul_right (U+2) hl)
  have hs:=(skip_bound pre U h).trans (Nat.mul_le_mul_right (U+3) hl)
  unfold GridSupportReplace.price replaceP
  omega
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem source_replace_bound (L:Limits b sizes R N a) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (i:Fin d) (j:Fin (b i)) (old new:ℕ) (ho:old≤L.U) (hn:new≤L.U):
    GridSupportReplace.price ((supportCodes S alphabet base i).take j.val) old new≤replaceP L.U:=by
  apply replace_bound _ _ _ _ _ _ ho hn
  · exact (List.length_take_le _ _).trans (j.isLt.le.trans (L.hslots i))
  · intro x hx
    exact support_entry_bound S alphabet base i L.U L.hsize x (List.mem_of_mem_take hx)
theorem source_code_bound (L:Limits b sizes R N a) (i:Fin d) (r:Fin (sizes i)):
    (if sizes i=1 then 0 else r.val+1)≤L.U:=by
  split
  · omega
  · exact r.isLt.trans_le (L.hsize i)
end SharpSparseBases.Algorithm.Binary.GridCandidateMaster
