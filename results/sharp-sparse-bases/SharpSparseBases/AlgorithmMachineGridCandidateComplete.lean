module
public import SharpSparseBases.AlgorithmMachineGridCandidatePrice
public import SharpSparseBases.AlgorithmMachineGridCandidateSelectSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridCandidateMaster
open Turing ConditionalTM2 GridJobs GridOnline GridSupportLookup GridJobIteration GridSourceMaster GridDynamicOwners
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
noncomputable def sourceLedger (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (S:GridSupports Z b) (base:SupportAssignment S) (i:Fin d) (j:Fin (b i)) (z:↥(S ⟨i,j⟩)):State:=
  L.sourceState F (fixSupport S ⟨i,j⟩ z) (fixedBase S ⟨i,j⟩ z base)
def sourceScore (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (S:GridSupports Z b) (base:SupportAssignment S) (i:Fin d) (j:Fin (b i)) (z:↥(S ⟨i,j⟩)):ℚ:=
  gridEvaluate F (fixSupport S ⟨i,j⟩ z) (fixedBase S ⟨i,j⟩ z base) a L.B L.RT
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem same_card_fix (S:GridSupports Z b) (i:Fin d) (j:Fin (b i)) (x y:↥(S ⟨i,j⟩)) (k:GridSlot b):
    (fixSupport S ⟨i,j⟩ x k).card=(fixSupport S ⟨i,j⟩ y k).card:=by
  by_cases e:k=⟨i,j⟩
  · subst k;simp [fixSupport]
  · simp [fixSupport,e]
noncomputable def sourceInput (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (i:Fin d) (j:Fin (b i)) (z:↥(S ⟨i,j⟩)) (best:Option ↥(S ⟨i,j⟩)):Bank d a→List Bool:=
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  let sup:=supportCodes S alphabet base
  let oldRank:=best.elim 0 (fun x=>(alphabet i x.val).val)
  let oldP:=best.elim [] (fun x=>bits L.w (sourceLedger L F S base i j x).pos)
  let oldN:=best.elim [] (fun x=>bits L.w (sourceLedger L F S base i j x).neg)
  words b R N a L.w L.B L.RT rad data sup (ledgerWords L.w zero false) j.val (alphabet i z.val).val oldRank oldP oldN
noncomputable def nextBest (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (S:GridSupports Z b) (base:SupportAssignment S) (i:Fin d) (j:Fin (b i)) (z:↥(S ⟨i,j⟩)) (best:Option ↥(S ⟨i,j⟩)):↥(S ⟨i,j⟩):=
  match best with | none=>z | some y=>if sourceScore L F S base i j z≤sourceScore L F S base i j y then y else z
set_option maxHeartbeats 1200000 in
theorem fix_and_score (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (i:Fin d) (j:Fin (b i)) (z:↥(S ⟨i,j⟩)) (hfull:S ⟨i,j⟩=Finset.univ) (best:ℕ) (P N':List Bool) (first:Bool):
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let cur:=(alphabet i z.val).val
    let sup:=supportCodes S alphabet base
    let sup':=supportCodes (fixSupport S ⟨i,j⟩ z) alphabet (fixedBase S ⟨i,j⟩ z base)
    let s:=sourceLedger L F S base i j z
    ∃ k≤2*L.U+9+replaceP L.U+(restoredClockP d a L.U L.w+1),
      Ticks (TM2.step (GridCandidateMaster.machine i L.ha)) k
        (cfg (some (.fix first (.code .first))) none (words b R N a L.w L.B L.RT rad data sup (ledgerWords L.w zero false) j.val cur best P N'))
        (cfg (some (if first then .copy L.parity true (.copy .pos .take) else .choose L.parity (.compare (.compare (.copy .a (.read false)))))) none
          (words b R N a L.w L.B L.RT rad data sup' (ledgerWords L.w s L.parity) j.val cur best P N')):=by
  dsimp only
  let base':=fixedBase S ⟨i,j⟩ z base
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  obtain ⟨n,hn,h₀⟩:=fix_run_source S alphabet base h i j z base' L.ha L.w L.B L.RT data best P N' first (L.hspos i)
  obtain ⟨m,hm,h₁⟩:=score_run_source F (fixSupport S ⟨i,j⟩ z) alphabet base' (fix_support_shape h _ z)
    L.hr L.hw L.hc L.ha L.U L.w L.B L.RT L.p L.c L.hU L.hsize L.hspos L.hslots L.hR L.hN L.hrad L.hwidth L.hB L.hRT L.h1
    (L.card_bound alphabet _) L.hBc L.hRTc (L.card_pow alphabet _) L.score_bound i j.val (alphabet i z.val).val best P N' first
  have hn':n≤2*(alphabet i z.val).val+9+replaceP L.U:=by
    rw [raw_code_zero S alphabet base i j hfull] at hn
    have he:=source_replace_bound L S alphabet base i j 0 (if sizes i=1 then 0 else (alphabet i z.val).val+1)
      (Nat.zero_le _) (source_code_bound L i (alphabet i z.val))
    omega
  have hc':(alphabet i z.val).val≤L.U:=(alphabet i z.val).isLt.le.trans (L.hsize i)
  exact ⟨n+m,by omega,ticks_join h₀ h₁⟩
set_option maxHeartbeats 1200000 in
theorem encoded_candidate (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (i:Fin d) (j:Fin (b i)) (z:↥(S ⟨i,j⟩)) (hfull:S ⟨i,j⟩=Finset.univ) (best:Option ↥(S ⟨i,j⟩)):
    ∃ t≤candidateP d a L.U L.w,
      Ticks (TM2.step (GridCandidateMaster.machine i L.ha)) t
        (cfg (some (.fix best.isNone (.code .first))) none (sourceInput L F S alphabet base i j z best))
        (cfg none none (sourceInput L F S alphabet base i j z (some (nextBest L F S base i j z best)))):=by
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  let cur:=(alphabet i z.val).val
  let sup:=supportCodes S alphabet base
  let base':=fixedBase S ⟨i,j⟩ z base
  let sup':=supportCodes (fixSupport S ⟨i,j⟩ z) alphabet base'
  let s:=sourceLedger L F S base i j z
  let ncode:=if sizes i=1 then 0 else cur+1
  have hcur:cur≤L.U:=(alphabet i z.val).isLt.le.trans (L.hsize i)
  have hprice:=source_replace_bound L S alphabet base i j ncode 0 (source_code_bound L i (alphabet i z.val)) (Nat.zero_le _)
  change GridSupportReplace.price ((sup i).take j.val) ncode 0≤replaceP L.U at hprice
  cases best with
  | none=>
    obtain ⟨k,hk,h₀⟩:=fix_and_score L F S alphabet base h i j z hfull 0 [] [] true
    have h₁:=first_run b R N a L.w L.B L.RT rad data sup' s L.parity j.val cur i L.ha
    obtain ⟨m,hm,h₂⟩:=retire_run_source S alphabet base h i j z base' hfull L.ha L.w L.B L.RT data (ledgerWords L.w s L.parity)
      (ledger_length L.w s L.parity) cur cur (bits L.w s.pos) (bits L.w s.neg) none
    have hm':m≤replaceP L.U+Fintype.card GridLedgerReset.Bank*(L.w+1)+6*L.w+12:=by change m≤GridSupportReplace.price ((sup i).take j.val) ncode 0+_+_+_ at hm;omega
    refine ⟨k+(4*L.w+2*cur+10)+m,?_,ticks_join (ticks_join h₀ h₁) h₂⟩
    unfold candidateP;omega
  | some y=>
    let t:=sourceLedger L F S base i j y
    let old:=(alphabet i y.val).val
    have hold:old≤L.U:=(alphabet i y.val).isLt.le.trans (L.hsize i)
    obtain ⟨k,hk,h₀⟩:=fix_and_score L F S alphabet base h i j z hfull old (bits L.w t.pos) (bits L.w t.neg) false
    have hf:=L.cross_fit F (fixSupport S ⟨i,j⟩ z) (fixSupport S ⟨i,j⟩ y) alphabet base' (fixedBase S ⟨i,j⟩ y base)
    obtain ⟨n,hn,r,h₁⟩:=select_run_source b R N a L.w L.B L.RT rad data sup' s t L.parity j.val cur old i L.ha hf.1 hf.2
    let keep:=decide (s.pos+t.neg≤t.pos+s.neg)
    let best':=if keep then old else cur
    let chosen:=if keep then t else s
    obtain ⟨m,hm,h₂⟩:=retire_run_source S alphabet base h i j z base' hfull L.ha L.w L.B L.RT data (afterCompare (ledgerWords L.w s L.parity) L.parity keep)
      (compare_ledger_length L.w s L.parity keep) cur best' (bits L.w chosen.pos) (bits L.w chosen.neg) r
    have hm':m≤replaceP L.U+Fintype.card GridLedgerReset.Bank*(L.w+1)+6*L.w+12:=by change m≤GridSupportReplace.price ((sup i).take j.val) ncode 0+_+_+_ at hm;omega
    have he:keep=decide (sourceScore L F S base i j z≤sourceScore L F S base i j y):=by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,keep]
      exact L.compare_source F (fixSupport S ⟨i,j⟩ z) (fixSupport S ⟨i,j⟩ y) base' (fixedBase S ⟨i,j⟩ y base) (same_card_fix S i j z y)
    have hend:words b R N a L.w L.B L.RT rad data sup (ledgerWords L.w zero false) j.val cur best' (bits L.w chosen.pos) (bits L.w chosen.neg)=
      sourceInput L F S alphabet base i j z (some (nextBest L F S base i j z (some y))):=by
      unfold best' chosen
      rw [he]
      unfold sourceInput nextBest
      by_cases hle:sourceScore L F S base i j z≤sourceScore L F S base i j y <;> simp [hle,old,cur,s,t,rad,data,sup]
    rw [hend] at h₂
    refine ⟨k+n+m,?_,ticks_join (ticks_join h₀ h₁) h₂⟩
    unfold candidateP
    change n≤42*L.w+2*cur+old+58 at hn
    omega
end SharpSparseBases.Algorithm.Binary.GridCandidateMaster
