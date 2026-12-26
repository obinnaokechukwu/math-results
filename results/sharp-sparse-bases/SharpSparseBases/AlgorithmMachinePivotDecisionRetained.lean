module
public import SharpSparseBases.AlgorithmMachinePivotDecisionRun
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotDecisionLayout
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
theorem encoded_decision_retained {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ)
    (hs:0<s) (h1:1<2^w) (hs':s<2^w) (hB:B<2^w) (hW:W<2^w) (hn:(M::ms).length<2^w)
    (hpow:s^(M::ms).length<2^w) (hfull:C*s^(M::ms).length<2^w)
    (ha:PivotInteger.costNum s (B+W) W ms.length<2^w)
    (hb:PivotInteger.coverageNum s (U∪M) ms<2^w)
    (hc:s*PivotInteger.costNum s B W (M::ms).length<2^w)
    (hd:PivotInteger.coverageNum s U (M::ms)<2^w)
    (had:PivotInteger.costNum s (B+W) W ms.length*PivotInteger.coverageNum s U (M::ms)<2^w)
    (hcb:s*PivotInteger.costNum s B W (M::ms).length*PivotInteger.coverageNum s (U∪M) ms<2^w):
    ∃t≤decisionPrice M ms w s,∃out:Cfg,
      Ticks (TM2.step machine) t (cfg (some (.count (.copy (.read false)))) none (rawFrame M ms U w s B W)) out ∧
      out.l=none ∧ out.stk (.branch .out)=[PivotInteger.choose s B W U M ms] ∧
      out.stk .queue=TrialList.queueWire (ms.map Bitmap.mask) ∧
      out.stk .oldU=Bitmap.mask U ∧ out.stk .newU=Bitmap.mask (U∪M) ∧
      out.stk (.cost (.inl .base))=bits w B ∧
      out.stk (.cost (.inl .weight))=bits w W ∧ out.stk .quota=bits w s ∧ out.stk .minus=bits w (s-1):=by
  let ws:=(M::ms).map Bitmap.mask
  have hw:∀x∈ws,x.length≤C:=by
    intro x hx;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx;rw [Bitmap.mask_length]
  obtain ⟨t0,ht0,h0⟩:=PivotQueueCount.encoded_count ws C w hw (by simpa [ws] using hn)
  have ht0':t0≤countPrice (M::ms) w:=by simpa [countPrice,ws,List.length_map] using ht0
  simp only [ws,List.length_map,List.length_cons] at h0
  have r0:=stage ⟨countSlot,count_inj⟩ countInv count_left Phase.count (fun _=>.resetCost) PivotQueueCount.machine
    (fun _=>rfl) h0 (count_start M ms U w s B W)
  change Ticks (TM2.step machine) t0 (cfg (some (.count (.copy (.read false)))) none (rawFrame M ms U w s B W))
    (cfg (some .resetCost) none (countEnd M ms U w s B W)) at r0
  have reset0:TM2.step machine (cfg (some .resetCost) none (countEnd M ms U w s B W))=
    some (cfg (some (.cost (.copy .base .take))) none (countEnd M ms U w s B W)):=rfl
  have ht:(ms.length+1)*W<2^w:=by
    have hh:PivotInteger.costNum s B W (M::ms).length<2^w:=lt_of_le_of_lt (by
      conv_lhs=>rw [←one_mul (PivotInteger.costNum s B W (M::ms).length)]
      exact Nat.mul_le_mul_right _ (by omega)) hc
    unfold PivotInteger.costNum at hh;simp only [List.length_cons] at hh;omega
  have hbefore:B*s+(ms.length+1)*W<2^w:=by
    have hh:PivotInteger.costNum s B W (M::ms).length≤s*PivotInteger.costNum s B W (M::ms).length:=by
      conv_lhs=>rw [←one_mul (PivotInteger.costNum s B W (M::ms).length)]
      exact Nat.mul_le_mul_right _ (by omega)
    exact lt_of_le_of_lt (by simpa [PivotInteger.costNum,Nat.mul_comm B s] using hh) hc
  obtain ⟨t1,ht1,v1,h2⟩:=PivotCostOperands.encoded_cost w s B W (ms.length+1) none hs' hB hW hn ht hbefore
    (by rw [PivotCostOperands.cost_after_exact s B W ms.length hs];exact ha)
    (by rw [PivotCostOperands.scaled_before_exact];exact hc)
  have r1:=stage ⟨costSlot,cost_inj⟩ costInv cost_left Phase.cost (fun _=>.resetCover) (PivotCostOperands.machine false)
    (fun _=>rfl) h2 (cost_start M ms U w s B W)
  change Ticks (TM2.step machine) t1 (cfg (some (.cost (.copy .base .take))) none (countEnd M ms U w s B W))
    (cfg (some .resetCover) v1 (costEnd M ms U w s B W)) at r1
  have reset1:TM2.step machine (cfg (some .resetCover) v1 (costEnd M ms U w s B W))=
    some (cfg (some (.cover false (.power (.copy (.read false))))) none (costEnd M ms U w s B W)):=rfl
  obtain ⟨t2,ht2,h3⟩:=PivotCoverageFromQueue.encoded_source_coverage (M::ms) U w s hs h1 hs' hpow hfull
  change t2≤coveragePrice (M::ms) w s at ht2
  have r2:=stage ⟨coverSlot false,cover_inj false⟩ coverInv (cover_left false) (Phase.cover false) (fun _=>coverNext false)
    PivotCoverageFromQueue.machine (fun _=>rfl) h3 (before_start M ms U w s B W)
  change Ticks (TM2.step machine) t2 (cfg (some (.cover false (.power (.copy (.read false))))) none (costEnd M ms U w s B W))
    (cfg (some (.head .next)) none (beforeEnd M ms U w s B W)) at r2
  have h4:=PivotHeadUnion.encoded_union U M ms
  have r3:=stage ⟨headSlot,head_inj⟩ headInv head_left Phase.head (fun _=>.cover true (.power (.copy (.read false))))
    PivotHeadUnion.machine (fun _=>rfl) h4 (head_start M ms U w s B W)
  change Ticks (TM2.step machine) (9*C+12) (cfg (some (.head .next)) none (beforeEnd M ms U w s B W))
    (cfg (some (.cover true (.power (.copy (.read false))))) none (headEnd M ms U w s B W)) at r3
  have hp:s^ms.length≤s^(M::ms).length:=Nat.pow_le_pow_right hs (by simp)
  obtain ⟨t3,ht3,h5⟩:=PivotCoverageFromQueue.encoded_source_coverage ms (U∪M) w s hs h1 hs'
    (lt_of_le_of_lt hp hpow) (lt_of_le_of_lt (Nat.mul_le_mul_left _ hp) hfull)
  change t3≤coveragePrice ms w s at ht3
  have r4:=stage ⟨coverSlot true,cover_inj true⟩ coverInv (cover_left true) (Phase.cover true) (fun _=>coverNext true)
    PivotCoverageFromQueue.machine (fun _=>rfl) h5 (after_start M ms U w s B W)
  change Ticks (TM2.step machine) t3 (cfg (some (.cover true (.power (.copy (.read false))))) none (headEnd M ms U w s B W))
    (cfg (some (.branch (.positive (.scan false)))) none (afterEnd M ms U w s B W)) at r4
  obtain ⟨t4,ht4,out,h6,hl,ho⟩:=PivotBranch.encoded_choose w s B W U M ms ha hb hc hd had hcb
  rcases out with ⟨q,v,z⟩
  change q=none at hl;subst q
  have r5:=stage ⟨branchSlot,branch_inj⟩ branchInv branch_left Phase.branch (fun _=>.done)
    PivotBranch.machine (fun _=>rfl) h6 (branch_start M ms U w s B W hs)
  let endStore:=patch branchSlot branchInv (afterEnd M ms U w s B W) z
  change Ticks (TM2.step machine) t4 (cfg (some (.branch (.positive (.scan false)))) none (afterEnd M ms U w s B W))
    (cfg (some .done) v endStore) at r5
  have last:TM2.step machine (cfg (some .done) v endStore)=some (cfg none v endStore):=rfl
  refine ⟨_,?_,_,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join r0 (ticks_one reset0)) r1) (ticks_one reset1)) r2) r3) r4) r5) (ticks_one last),rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · unfold decisionPrice;omega
  · change endStore (.branch .out)=_
    change z .out=_ at ho
    simpa [endStore,patch,branchSlot,branchInv] using ho
end SharpSparseBases.Algorithm.Binary.PivotDecisionLayout
