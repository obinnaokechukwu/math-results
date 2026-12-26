module
public import SharpSparseBases.AlgorithmMachineTwoDirectRoundHostState

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRoundHost
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource TwoDirectFeedback
local instance fEq3:DecidableEq F:=TwoDirectRoundHost.fEq
local instance cEq3:DecidableEq C:=TwoDirectRoundHost.cEq
local instance lEq3:DecidableEq L:=TwoDirectRoundHost.lEq
local instance bankEq3:DecidableEq Bank:=TwoDirectRoundHost.bankEq
variable {N r:ℕ}
theorem feedback_frame (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (cur:TwoBox N N)
    (a b:List Bool) (j:F) (h:j≠queueKey):feedbackWords side T S cur a j=feedbackWords side T S cur b j:=by
  cases side <;> cases j with
  | inner j=>cases j with
    | list j=>cases j with
      | queue=>exact (h rfl).elim
      | child b=>cases b with
        | static f=>cases f <;> rfl
        | _=>rfl
      | _=>rfl
    | round b=>cases b <;> rfl
    | _=>rfl
  | _=>rfl
theorem gen_isSome (s:Bool) (j:C):(genRoute (!s) j).isSome=(genRoute s j).isSome:=by
  cases j with
  | inl j=>cases j with
    | matrix j=>cases j <;> rfl
    | _=>rfl
  | inr j=>cases j with
    | inr j=>cases j with
      | rev j=>cases j <;> rfl
      | _=>rfl
    | _=>rfl
theorem ledger_isSome (s:Bool) (j:L):(ledgerRoute (!s) j).isSome=(ledgerRoute s j).isSome:=by
  cases j with
  | now j=>cases j <;> rfl
  | _=>rfl
theorem gen_stage (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w n:ℕ) (cur old:TwoBox N N) (valid:Bool)
    (h:Ticks (TM2.step TwoResidualCandidates.machine) n (TwoResidualCandidates.input T S x w) (TwoResidualCandidates.output T S x w)):
    Ticks (TM2.step machine) n (input side T S x w cur old valid) (afterGen side T S x w cur old valid):=by
  have hr:Related (genLayout side) (Phase.gen side) (fun _=>.ledger side (.now (.copy 0 .take)))
      (TwoResidualCandidates.input T S x w) (input side T S x w cur old valid):=
    ⟨rfl,rfl,gen_projection side T S x w cur old valid false⟩
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (genLayout side) (Phase.gen side) (fun _=>.ledger side (.now (.copy 0 .take)))
    TwoResidualCandidates.machine machine (fun _=>rfl) h hr
  have e:u=(afterGen side T S x w cur old valid).stk:=by
    funext j
    by_cases hj:∃ k,j=genSlot side k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun (gen_projection side T S x w cur old valid true) k
      change (u (genSlot side k)).map id= _ at h1
      change ((afterGen side T S x w cur old valid).stk (genSlot side k)).map id= _ at h2
      simp only [List.map_id] at h1 h2
      exact h1.trans h2.symm
    · rw [hf j (fun k e=>hj ⟨k,e⟩)]
      cases j with
      | inl j=>
        have h:j≠queueKey:=fun e=>hj ⟨.inr TwoResidualCandidates.queueOwner,by rw [e];rfl⟩
        exact feedback_frame side T S cur _ _ j h
      | inr j=>
        cases j with
        | inl j=>
          cases h:genRoute side j with
          | none=>exact (hj ⟨j,by simp [genSlot,h]⟩).elim
          | some k=>simp [input,afterGen,cfg,owners,h]
        | inr j=>rfl
  subst u;exact hu
theorem ledger_stage (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ) (cur old:TwoBox N N) (valid:Bool):
    ∃ n≤TwoCompletionLedger.price (2*N) N N (2*N),
      Ticks (TM2.step machine) n (afterGen side T S x w cur old valid) (afterLedger side T S x w cur old valid):=by
  let row:=Bitmap.mask (directFinish T x S).rows
  let col:=Bitmap.mask (directFinish T x S).last
  let c:=Recount.sourceRow (order N) cur
  let b:=Recount.sourceRow (order N) old
  have hc:c.length=2*N:=by simp [c,Recount.sourceRow,order_length]
  have hb:b.length=2*N:=by simp [b,Recount.sourceRow,order_length]
  have hr:row.length=N:=Bitmap.mask_length _
  have hl:col.length=N:=Bitmap.mask_length _
  obtain ⟨n,hn,h⟩:=TwoCompletionLedger.encoded true valid c row col b (by simp [hc,hr,hl];omega)
  rw [hc,hr,hl,hb] at hn
  have hr':Related (ledgerLayout side) (Phase.ledger side) (fun _=>.feedback side (.seed side))
      (TwoCompletionLedger.input true valid c row col b) (afterGen side T S x w cur old valid):=
    ⟨rfl,rfl,ledger_projection side T S x w cur old valid false⟩
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (ledgerLayout side) (Phase.ledger side) (fun _=>.feedback side (.seed side))
    TwoCompletionLedger.machine machine (fun _=>rfl) h hr'
  have e:u=(afterLedger side T S x w cur old valid).stk:=by
    funext j
    by_cases hj:∃ k,j=ledgerSlot side k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun (ledger_projection side T S x w cur old valid true) k
      change (u (ledgerSlot side k)).map id= _ at h1
      change ((afterLedger side T S x w cur old valid).stk (ledgerSlot side k)).map id= _ at h2
      simp only [List.map_id] at h1 h2
      exact h1.trans h2.symm
    · rw [hf j (fun k e=>hj ⟨k,e⟩)]
      cases j with
      | inl j=>rfl
      | inr j=>
        cases j with
        | inl j=>rfl
        | inr j=>
          cases h:ledgerRoute side j with
          | none=>exact (hj ⟨j,by simp [ledgerSlot,h]⟩).elim
          | some k=>simp [afterGen,afterLedger,cfg,owners,h]
  subst u;exact ⟨n,hn,hu⟩
theorem feedback_stage (side:Bool) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w n:ℕ) (cur old:TwoBox N N) (valid:Bool) (best:TwoTrial N r N)
    (h:Ticks (TM2.step RoundFeedbackKernel.machine) n
      (RoundFeedbackKernel.cfg (some (.seed side)) none (feedbackWords side T S cur (trialQueue T x S)))
      (RoundFeedbackKernel.cfg none none (feedbackWords (!side) T (S\best.marks) (unionGridBox cur best.box) []))):
    Ticks (TM2.step machine) (n+1) (afterLedger side T S x w cur old valid) (output side T S x w cur old valid best):=by
  have hr:Related feedbackLayout (Phase.feedback side) (fun _=>.done)
      (RoundFeedbackKernel.cfg (some (.seed side)) none (feedbackWords side T S cur (trialQueue T x S)))
      (afterLedger side T S x w cur old valid):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change (feedbackWords side T S cur (trialQueue T x S) j).map id=_
    rw [List.map_id];rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next feedbackLayout (Phase.feedback side) (fun _=>.done)
    RoundFeedbackKernel.machine machine (fun _=>rfl) h hr
  have e:u=(output side T S x w cur old valid best).stk:=by
    funext j;cases j with
    | inl j=>have h:=congrFun hp j
             change (u (.inl j)).map id=(output side T S x w cur old valid best).stk (.inl j) at h
             simpa using h
    | inr j=>
      rw [hf _ (by intro k e;cases e)]
      cases j with
      | inl j=>simp [output,afterLedger,cfg,owners,gen_isSome]
      | inr j=>simp [output,afterLedger,cfg,owners,ledger_isSome]
  subst u;exact ticks_join hu (ticks_one rfl)
end SharpSparseBases.Algorithm.Binary.TwoDirectRoundHost
