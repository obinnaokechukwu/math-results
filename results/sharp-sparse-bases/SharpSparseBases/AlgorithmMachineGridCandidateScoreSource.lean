module
public import SharpSparseBases.AlgorithmMachineGridCandidateSupportSource
public import SharpSparseBases.AlgorithmMachineGridCandidateRetireFrame
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridCandidateMaster
open Turing ConditionalTM2 GridJobs GridOnline GridDynamicOwners GridSupportLookup GridJobIteration GridSourceMaster GridSharedScore
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem score_run_source (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i)
    (ha:0<a) (U w B RT p c:ℕ)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U)
    (hrad:∀i j,stageRadix b R N a i j≤U) (hwidth:U^(2*(a+1)*d)<2^w)
    (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hs:∀s,(S s).card≤U) (hBc:B≤2^c) (hRTc:RT≤2^c) (hp:∀s,(S s).card≤2^p)
    (hscore:scoreWidth (allJobs b R N a hr hw hc).length (p*(2*(a+1)*d)+c)≤w)
    (i:Fin d) (idx cur best:ℕ) (P N':List Bool) (first:Bool):
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let sup:=supportCodes S alphabet base
    let parity:=prefixParity (cap b R N a) (d+2)
    let s:=prefixState F S base B RT hr hw hc (d+2)
    ∃ t≤restoredClockP d a U w+1,
      Ticks (TM2.step (GridCandidateMaster.machine i ha)) t
        (cfg (some (.score first (scoreStart d a))) none
          (words b R N a w B RT rad data sup (ledgerWords w zero false) idx cur best P N'))
        (cfg (some (if first then .copy parity true (.copy .pos .take) else .choose parity (.compare (.compare (.copy .a (.read false)))))) none
          (words b R N a w B RT rad data sup (ledgerWords w s parity) idx cur best P N')):=by
  dsimp only
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  let sup:=supportCodes S alphabet base
  let parity:=prefixParity (cap b R N a) (d+2)
  let s:=prefixState F S base B RT hr hw hc (d+2)
  let L:=ledgerWords w zero false
  let M:=ledgerWords w s parity
  obtain ⟨t,ht,hc'⟩:=encoded_all_score_bounded F S alphabet base h hr hw hc ha U w B RT p c hU hsize hspos hslots hR hN hrad hwidth hB hRT h1 hs hBc hRTc hp hscore
  have hproj:=score_project b R N a w B RT rad data sup L idx cur best P N'
  rw [scoreWords_exact] at hproj
  have hrun:=score_run i ha first parity (words b R N a w B RT rad data sup L idx cur best P N') _ _ t hproj hc'
  have he:=score_after b R N a w B RT rad data sup L M idx cur best P N'
  dsimp only [M] at he
  rw [scoreWords_exact] at he
  change Ticks (TM2.step (GridCandidateMaster.machine i ha)) (t+1) _ (cfg _ none
    (stageAfter (scoreLayout d a) (words b R N a w B RT rad data sup L idx cur best P N')
      (GridSharedMaster.initial (sharedWords w B RT s rad data sup parity) (localInitial b R N a w B RT rad data sup)))) at hrun
  rw [he] at hrun
  exact ⟨t+1,by omega,hrun⟩
theorem ledger_length (w:ℕ) (s:State) (p b:Bool) (c:Component):((ledgerWords w s p) b c).length≤w:=by
  cases p <;> cases b <;> cases c <;> simp [ledgerWords,bits_length]
theorem compare_ledger_length (w:ℕ) (s:State) (p keep b:Bool) (c:Component):
    ((afterCompare (ledgerWords w s p) p keep) b c).length≤w:=by
  unfold afterCompare
  split
  · simp
  · exact ledger_length w s p b c
theorem retire_run_source (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (h:FullOrSingleton S) (i:Fin d) (j:Fin (b i)) (z:↥(S ⟨i,j⟩)) (base':SupportAssignment (fixSupport S ⟨i,j⟩ z))
    (hfull:S ⟨i,j⟩=Finset.univ) (ha:0<a) (w B RT:ℕ) (data:List Bool)
    (L:Ledger) (hL:∀p c,(L p c).length≤w) (cur best:ℕ) (P N':List Bool) (r:Reg):
    let rad:=LocalGridLookup.rad d R N sizes
    let sup:=supportCodes S alphabet base
    let sup':=supportCodes (fixSupport S ⟨i,j⟩ z) alphabet base'
    let n:=if sizes i=1 then 0 else (alphabet i z.val).val+1
    ∃ t≤GridSupportReplace.price ((sup i).take j.val) n 0+Fintype.card GridLedgerReset.Bank*(w+1)+6*w+12,
      Ticks (TM2.step (GridCandidateMaster.machine i ha)) t
        (cfg (some (.restore .skip)) r (words b R N a w B RT rad data sup' L j.val cur best P N'))
        (cfg none none (words b R N a w B RT rad data sup (ledgerWords w zero false) j.val cur best P N')):=by
  dsimp only
  let rad:=LocalGridLookup.rad d R N sizes
  let sup:=supportCodes S alphabet base
  let sup':=supportCodes (fixSupport S ⟨i,j⟩ z) alphabet base'
  let pre:=(sup i).take j.val
  let tail:=(sup i).drop (j.val+1)
  let n:=if sizes i=1 then 0 else (alphabet i z.val).val+1
  have hlen:pre.length=j.val:=by simp [pre,sup,supportCodes]
  have hsplit':sup' i=pre++n::tail:=supportCodes_fix S base h alphabet i j z base'
  have hsplit:sup i=pre++0::tail:=by
    have hj:j.val<(sup i).length:=by simp [sup,supportCodes]
    have hz:=raw_code_zero S alphabet base i j hfull
    have e:=List.take_append_drop j.val (sup i)
    rw [List.drop_eq_getElem_cons hj] at e
    rw [show (sup i)[j.val]'hj=0 from hz] at e
    exact e.symm
  have hc:=GridSupportReplace.encoded pre tail n 0 r
  rw [hlen,←hsplit',←hsplit] at hc
  have hp:=restore_project b R N a w B RT rad data sup' L j.val cur best P N' i
  have hrun:=restore_run i ha r (words b R N a w B RT rad data sup' L j.val cur best P N') _ _ _ hp hc
  rw [restore_after,support_restore S alphabet base h i j z base'] at hrun
  have hreset:∀k,(resetInput w L k).length≤w:=by
    intro k;cases k with
    | ledger p c=>exact hL p c
    | zero=>exact (bits_length w 0).le
    | one=>exact (bits_length w 1).le
    | work=>exact Nat.zero_le _
  obtain ⟨t,ht,hc⟩:=GridLedgerReset.encoded (resetInput w L) none w hreset
  have hrun₂:=reset_run i ha none (words b R N a w B RT rad data sup L j.val cur best P N') _ _ t
    (reset_project b R N a w B RT rad data sup L j.val cur best P N') hc
  rw [reset_after] at hrun₂
  refine ⟨GridSupportReplace.price pre n 0+(t+1),?_,ticks_join hrun hrun₂⟩
  change GridSupportReplace.price pre n 0+(t+1)≤GridSupportReplace.price pre n 0+Fintype.card GridLedgerReset.Bank*(w+1)+6*w+12
  omega
end SharpSparseBases.Algorithm.Binary.GridCandidateMaster
