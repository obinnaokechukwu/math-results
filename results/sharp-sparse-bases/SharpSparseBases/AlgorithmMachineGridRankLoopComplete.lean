module
public import SharpSparseBases.AlgorithmMachineGridRankLoopScan
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRankLoop
open Turing ConditionalTM2 GridCandidateMaster GridJobs GridOnline GridSupportLookup GridDynamicOwners
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
def slotP (d a U w:ℕ):ℕ:=scanP d a U w+2*U+9+replaceP U+Fintype.card Clean*(U+w+1)+2
set_option maxHeartbeats 1200000 in
theorem encoded_slot (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (i:Fin d) (j:Fin (b i)) (hs:S ⟨i,j⟩=Finset.univ):
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let sup:=supportCodes S alphabet base
    ∃ k≤slotP d a L.U L.w,∃ y:↥(S ⟨i,j⟩),
      chooseCoordinate (fun s:GridSlot b=>List.ofFn (alphabet s.1).symm)
        (fun S base=>gridEvaluate F S base a L.B L.RT) S ⟨i,j⟩ base=some y ∧
      Ticks (TM2.step (machine i L.ha)) k
        (cfg (some (.prepare .take)) none
          (words b R N a L.w L.B L.RT rad data sup (ledgerWords L.w zero false) j.val 0 0 [] []) [])
        (cfg none none
          (words b R N a L.w L.B L.RT rad data
            (supportCodes (fixSupport S ⟨i,j⟩ y) alphabet (fixedBase S ⟨i,j⟩ y base))
            (ledgerWords L.w zero false) j.val 0 0 [] []) []):=by
  dsimp only
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  let sup:=supportCodes S alphabet base
  let last:Fin (sizes i):=⟨sizes i-1,by have:=L.hspos i;omega⟩
  let cur:=(alphabet i (zAt S alphabet i j hs last).val).val
  obtain ⟨n,hn,y,hy,h₀⟩:=encoded_scan L F S alphabet base h i j hs
  let s:=sourceLedger L F S base i j y
  let best:=(alphabet i y.val).val
  let sup':=supportCodes (fixSupport S ⟨i,j⟩ y) alphabet (fixedBase S ⟨i,j⟩ y base)
  obtain ⟨m,hm,h₁⟩:=source_commit L S alphabet base h i j y hs data cur (bits L.w s.pos) (bits L.w s.neg)
  have hc:cur≤L.U+L.w:=((alphabet i (zAt S alphabet i j hs last).val).isLt.le.trans (L.hsize i)).trans (Nat.le_add_right _ _)
  have hb:best≤L.U+L.w:=((alphabet i y.val).isLt.le.trans (L.hsize i)).trans (Nat.le_add_right _ _)
  obtain ⟨t,ht,h₂⟩:=clean_run_source b R N a L.w L.B L.RT rad data sup' (ledgerWords L.w zero false) j.val cur best
    (bits L.w s.pos) (bits L.w s.neg) i L.ha (L.U+L.w) hc hb (by rw [bits_length];omega) (by rw [bits_length];omega)
  refine ⟨n+m+t,?_,y,hy,ticks_join (ticks_join h₀ h₁) h₂⟩
  unfold slotP;omega
end SharpSparseBases.Algorithm.Binary.GridRankLoop
