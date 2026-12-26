module
public import SharpSparseBases.AlgorithmMachinePivotDecisionLayout
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotDecisionLayout
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
abbrev Store:=Bank→List Bool
def cfg (p:Option Phase) (v:Register) (s:Store):Cfg:=⟨p,v,s⟩
def patch {K:Type} (slot:K→Bank) (inv:Bank→K) (s:Store) (f:K→List Bool):Store:=
  fun b=>if slot (inv b)=b then f (inv b) else s b
theorem patch_slot {K:Type} (slot:K→Bank) (inv:Bank→K) (hi:Function.LeftInverse inv slot)
    (s:Store) (f:K→List Bool) (k:K):patch slot inv s f (slot k)=f k:=by
  simp [patch,hi k]
theorem patch_outside {K:Type} (slot:K→Bank) (inv:Bank→K) (s:Store) (f:K→List Bool)
    (j:Bank) (h:∀k,j≠slot k):patch slot inv s f j=s j:=by
  simp [patch,Ne.symm (h (inv j))]
theorem stage {K P:Type} [DecidableEq K] (slot:K↪Bank) (inv:Bank→K)
    (hi:Function.LeftInverse inv slot) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate (layout slot) tag finish (child p))
    {n:ℕ} {p:P} {v r:Register} {a b:K→List Bool} {s:Store}
    (h:Ticks (TM2.step child) n ⟨some p,r,a⟩ ⟨none,v,b⟩)
    (hp:∀k,s (slot k)=a k):
    Ticks (TM2.step machine) n (cfg (some (tag p)) r s) (cfg (some (finish v)) v (patch slot inv s b)):=by
  have hrel:Related (layout slot) tag finish ⟨some p,r,a⟩ (cfg (some (tag p)) r s):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];exact hp k
  obtain ⟨t,ht,hp',hf⟩:=halt_to_next (layout slot) tag finish child machine code h hrel
  have he:t=patch slot inv s b:=by
    funext j
    by_cases hJ:∃k,j=slot k
    · obtain ⟨k,rfl⟩:=hJ
      rw [patch_slot slot inv hi]
      have hx:=congrFun hp' k;change List.map id _=_ at hx;rw [List.map_id] at hx;exact hx
    · have hj:∀k,j≠slot k:=fun k h=>hJ ⟨k,h⟩
      rw [patch_outside slot inv s b j hj];exact hf j hj
  rw [he] at ht;exact ht
def cView {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s:ℕ) (finish:Bool):Cover→List Bool:=
  let queue:=TrialList.queueWire (ms.map Bitmap.mask)
  let p:=PivotPowerEval.owners queue [] [] (PivotMissEval.rawWords w s) [] (if finish then [] else (bits w 1).reverse)
    (if finish then bits w (s^ms.length) else [])
  let c:=PivotCoverageLoop.owners (PivotCoverageLoop.sourceOwner ms U w s (if finish then C else 0) []
    (bits w (if finish then PivotInteger.coverageNum s U ms else 0)) []) (bits w 1).reverse (if finish then 0 else C) []
  PivotCoverageFromQueue.owners p c
def rawFrame {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):Store
  | .queue=>TrialList.queueWire ((M::ms).map Bitmap.mask)
  | .quota=>bits w s | .minus=>bits w (s-1)
  | .oldU=>Bitmap.mask U | .newU=>[]
  | .length=>bits w 0 | .cov _=>bits w 0
  | .cost b=>if costSlot b=.cost b then PivotCostOperands.owners (PivotCostOperands.inputWords w s B W (ms.length+1)) b else []
  | .cover a b=>if coverSlot a b=.cover a b then
      (if a then cView ms (U∪M) w s false else cView (M::ms) U w s false) b else []
  | _=>[]
theorem count_start {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):
    ∀k,rawFrame M ms U w s B W (countSlot k)=
      PivotQueueCount.owners (TrialList.queueWire ((M::ms).map Bitmap.mask)) [] [] (bits w 0) [] [] [] k:=by
  intro k
  cases k with
  | miss b=>cases b <;> rfl
  | target b=>cases b with | parse b=>cases b <;> rfl | flags=>rfl
  | _=>rfl
def countEnd {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):Store:=
  patch countSlot countInv (rawFrame M ms U w s B W)
    (PivotQueueCount.owners (TrialList.queueWire ((M::ms).map Bitmap.mask)) [] [] (bits w (ms.length+1)) [] [] [])
theorem cost_start {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):
    ∀k,countEnd M ms U w s B W (costSlot k)=
      PivotCostOperands.owners (PivotCostOperands.inputWords w s B W (ms.length+1)) k:=by
  intro k
  cases k with
  | inl b=>cases b <;> rfl
  | inr b=>cases b with
    | inl b=>rfl
    | inr b=>simp [countEnd,patch,countSlot,countInv,costSlot,rawFrame,PivotCostOperands.owners]
def costEnd {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):Store:=
  patch costSlot costInv (countEnd M ms U w s B W)
    (PivotCostOperands.owners (PivotCostOperands.outputWords w s B W (ms.length+1)))
theorem before_start {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):
    ∀k,costEnd M ms U w s B W (coverSlot false k)=cView (M::ms) U w s false k:=by
  intro k
  by_cases h1:k=coverQueue
  · subst k;rfl
  · by_cases h2:k=coverQuota
    · subst k;rfl
    · by_cases h3:k=coverMinus
      · subst k;rfl
      · by_cases h4:k=coverU
        · subst k;rfl
        · by_cases h5:k=coverValue
          · subst k;rfl
          · simp [coverSlot,h1,h2,h3,h4,h5,costEnd,countEnd,patch,costInv,costSlot,countInv,countSlot,rawFrame]
def beforeEnd {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):Store:=
  patch (coverSlot false) coverInv (costEnd M ms U w s B W) (cView (M::ms) U w s true)
theorem head_start {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):
    ∀k,beforeEnd M ms U w s B W (headSlot k)=
      PivotHeadUnion.owners (TrialList.queueWire ((M::ms).map Bitmap.mask)) (Bitmap.mask U) [] [] [] k:=by
  intro k
  cases k with
  | parse b=>cases b <;> rfl
  | bitmap b=>cases b <;> rfl
  | _=>rfl
def headEnd {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):Store:=
  patch headSlot headInv (beforeEnd M ms U w s B W)
    (PivotHeadUnion.owners (TrialList.queueWire (ms.map Bitmap.mask)) (Bitmap.mask U) [] [] (Bitmap.mask (U∪M)))
theorem after_start {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):
    ∀k,headEnd M ms U w s B W (coverSlot true k)=cView ms (U∪M) w s false k:=by
  intro k
  by_cases h1:k=coverQueue
  · subst k;rfl
  · by_cases h2:k=coverQuota
    · subst k;rfl
    · by_cases h3:k=coverMinus
      · subst k;rfl
      · by_cases h4:k=coverU
        · subst k;rfl
        · by_cases h5:k=coverValue
          · subst k;rfl
          · simp [coverSlot,h1,h2,h3,h4,h5,headEnd,beforeEnd,costEnd,countEnd,patch,headInv,headSlot,coverInv,costInv,costSlot,countInv,countSlot,rawFrame]
def afterEnd {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ):Store:=
  patch (coverSlot true) coverInv (headEnd M ms U w s B W) (cView ms (U∪M) w s true)
theorem branch_start {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ) (hs:0<s):
    ∀k,afterEnd M ms U w s B W (branchSlot k)=
      PivotBranch.owners (RatioPreserve.input w
        (PivotInteger.costNum s (B+W) W ms.length)
        (PivotInteger.coverageNum s (U∪M) ms)
        (s*PivotInteger.costNum s B W (M::ms).length)
        (PivotInteger.coverageNum s U (M::ms))).stk [] k:=by
  intro k
  cases k with
  | ratio b=>cases b with
    | arg x=>
      cases x with
      | a=>
        change bits w ((s-1)*W+(B*s+(ms.length+1)*W))=_
        rw [PivotCostOperands.cost_after_exact s B W ms.length hs];rfl
      | b=>rfl
      | c=>
        change bits w ((B*s+(ms.length+1)*W)*s)=_
        rw [PivotCostOperands.scaled_before_exact];rfl
      | d=>rfl
    | ratio b=>cases b <;> rfl
    | _=>rfl
  | _=>rfl
theorem count_left:Function.LeftInverse countInv countSlot:=by
  intro k;cases k with | miss b=>cases b <;> rfl | _=>rfl
theorem cost_left:Function.LeftInverse costInv costSlot:=by
  intro k;cases k with | inl b=>cases b <;> rfl | _=>rfl
theorem head_left:Function.LeftInverse headInv headSlot:=by
  intro k;cases k with | parse b=>cases b <;> rfl | bitmap b=>cases b <;> rfl | _=>rfl
theorem cover_left (a:Bool):Function.LeftInverse coverInv (coverSlot a):=by
  intro b
  by_cases h1:b=coverQueue
  · subst b;rfl
  · by_cases h2:b=coverQuota
    · subst b;rfl
    · by_cases h3:b=coverMinus
      · subst b;rfl
      · by_cases h4:b=coverU
        · subst b;cases a <;> rfl
        · by_cases h5:b=coverValue
          · subst b;rfl
          · simp [coverSlot,h1,h2,h3,h4,h5,coverInv]
theorem branch_left:Function.LeftInverse branchInv branchSlot:=by
  intro k;cases k with
  | ratio b=>cases b with
    | arg x=>cases x <;> rfl
    | _=>rfl
  | _=>rfl
def countPrice {C:ℕ} (ms:List (Finset (Fin C))) (w:ℕ):ℕ:=
  3*(TrialList.queueWire (ms.map Bitmap.mask)).length+4+ms.length*(5*C+7)+2+ms.length*(2*w+3)+3
def coveragePrice {C:ℕ} (ms:List (Finset (Fin C))) (w s:ℕ):ℕ:=
  let queue:=TrialList.queueWire (ms.map Bitmap.mask)
  let flags:=List.replicate ms.length false
  3*queue.length+4+ms.length*(5*C+7)+2+
      (flags.length*(2*w+4)+1+(PivotFactorWire.records (PivotMissEval.rawWords w s) flags).length+3+
      flags.length*(20*w^2+21*w+9)+w+4)+1+
      (C*PivotCoverageLoop.stagePrice C ms.length queue.length w+2)+1
def decisionPrice {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (w s:ℕ):ℕ:=
  countPrice (M::ms) w+1+(80*w^2+118*w+76)+1+coveragePrice (M::ms) w s+
    (9*C+12)+coveragePrice ms w s+(40*w^2+54*w+38)+1
theorem encoded_decision {C:ℕ} (M:Finset (Fin C)) (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s B W:ℕ)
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
      out.stk (.cost (.inl .base))=bits w B:=by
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
  refine ⟨_,?_,_,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join r0 (ticks_one reset0)) r1) (ticks_one reset1)) r2) r3) r4) r5) (ticks_one last),rfl,?_,rfl,rfl,rfl,rfl⟩
  · unfold decisionPrice;omega
  · change endStore (.branch .out)=_
    change z .out=_ at ho
    simpa [endStore,patch,branchSlot,branchInv] using ho
end SharpSparseBases.Algorithm.Binary.PivotDecisionLayout
