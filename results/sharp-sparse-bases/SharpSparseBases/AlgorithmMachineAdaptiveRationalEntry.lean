module
public import SharpSparseBases.AlgorithmMachineAdaptiveRationalContract
import Mathlib.Tactic
/-! Literal raw source through actual adaptive sourceProgram, with
explicit physical generator contract and exact original raw snapshot
initialization. The source costs, class state, candidate scores and
residual feedback are not prefilled. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource
open Turing StackLinker ConditionalTM2
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] {X G:Type} [DecidableEq X]
def rawSnapshot (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (fr:Fin (d+2)→Fraction) (w:ℕ) (s:RawRationalGlobal.Bank d→List Bool):Prop:=
  let sizes:=axisSizes R N order
  let qs:=reqs order inc
  let ret:=reqs order (ThinScan.sourceRetained inc)
  s (RawRationalGlobal.AKey d)=UnaryCeilDiv.tok (actualA (sourceVolume (R:=R) (Z:=Z)) (orderedThin inc)) ∧
  s (RawRationalGlobal.minKey d)=UnaryMin.tokens (representativeMin (orderedThin inc)) ∧
  (∀i,s (RawRationalGlobal.radixKey i)=List.replicate (GlobalA.radices R Z i-1) false) ∧
  (∀k,s (.ready (.raw (RawRationalInput.maskSlot k)))=(InitialMasks.output sizes C).stk k) ∧
  (∀f,s (RawRationalGlobal.trialSlot true f)=TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values sizes fr) ret (List.replicate C true) f) ∧
  (∀f,s (RawRationalGlobal.trialSlot false f)=TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values sizes fr) qs (List.replicate C true) f) ∧
  (∀k,s (.ready (RawRationalReady.costSlot k))=(RawRationalCosts.output sizes fr w N).stk k)
omit [∀i,Fintype (Z i)] in
theorem empty_row (order:List (Recount.Label R N Z)):
    Recount.sourceRow order (emptyGridBox:Box (R:=R) (N:=N) (Z:=Z))=List.replicate order.length false:=by
  induction order with
  | nil=>rfl
  | cons q qs ih=>
    simp only [Recount.sourceRow,List.map_cons,List.length_cons,List.replicate_succ]
    simp only [Recount.sourceRow] at ih
    rw [ih]
    cases q with
    | inl q=>simp [Recount.labelHit,emptyGridBox]
    | inr q=>cases q <;> simp [Recount.labelHit,emptyGridBox]
omit [DecidableEq X] in
theorem initial_ready (save:X) (I:(Bank d X→List Bool)→Prop) (order:∀i,List (Z i))
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction) (u:ℕ)
    (s:RawRationalGlobal.Bank d→List Bool) (hI:I (rawOwners s)) (hs:rawSnapshot order inc fr (2*u+1) s):
    ready save I (GreedyBox.canonicalOrder (R:=R) (N:=N) order) u (common fr)
      (RawRationalCosts.values (axisSizes R N order) fr) (reqs order (ThinScan.sourceRetained inc)) false
      (emptyGridBox:Box (R:=R) (N:=N) (Z:=Z)) (Finset.univ:Finset (Fin C)) (rawOwners s):=by
  have hcurrent:s (RoundRawHandoff.maskKey d)=
      Recount.sourceRow (GreedyBox.canonicalOrder order) (emptyGridBox:Box (R:=R) (N:=N) (Z:=Z)):=by
    rw [empty_row,canonical_length]
    exact hs.2.2.2.1 .mask
  have hres:Bitmap.mask (Finset.univ:Finset (Fin C))=List.replicate C true:=by simp [Bitmap.mask,List.ofFn_const]
  refine ⟨hI,rfl,?_⟩
  rw [hres]
  exact initial_clean_project s _ _ hcurrent hs.2.2.2.2.1
omit [∀i,Fintype (Z i)] [DecidableEq X] in
theorem output_masks (save:X) (I:(Bank d X→List Bool)→Prop) (O:List (Recount.Label R N Z)) (u D:ℕ)
    (weights:List ℕ) (req:List Recount.Request) (side:Bool) (out:Box (R:=R) (N:=N) (Z:=Z)) (z:Bank d X→List Bool)
    (h:ready save I O u D weights req side out (∅:Finset (Fin C)) z):
    z (roundSlot (.inner (DynamicLoop.swap side .current)))=Recount.sourceRow O out ∧
    z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin C)):=by
  constructor
  · have H:=congrFun h.2.2 (.inner (DynamicLoop.swap side .current))
    change List.map id _=DynamicRound.base _ _ _ _ (DynamicLoop.swap side (DynamicLoop.swap side .current)) at H
    rw [List.map_id,DynamicLoop.swap_inv] at H
    exact H
  · have H:=congrFun h.2.2 (.inner (DynamicLoop.swap side DynamicRound.residualBank))
    change List.map id _=DynamicRound.base _ _ _ _ (DynamicLoop.swap side (DynamicLoop.swap side DynamicRound.residualBank)) at H
    rw [List.map_id,DynamicLoop.swap_inv] at H
    exact H

theorem encoded_original_source (save:X) (gen:Bool→G→TM2.Stmt (Alphabet d X) G Register) (start:Bool→G)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hCN:C≤N) (hsmall:N≤C^(2*(d+2))) (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hndInc:∀c,(inc c).Nodup) (hE:∀c,inc c≠[])
    (fr:Fin (d+2)→Fraction) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hn:∀i,0≤(fr i).numerator) (hrow:(fr 0).value=1) (hmid:∀i,(fr i.castSucc.succ).value=costMid i)
    (hlast:(fr (Fin.last (d+1))).value=costLast)
    (I:(Bank d X→List Bool)→Prop) (Gtime:ℕ)
    (hI:∀s z,I s→(∀j,(∀k,j≠roundSlot k)→z j=s j)→I z)
    (generate:Finset (Fin C)→List (Trial (Fin C) (Box (R:=R) (N:=N) (Z:=Z))))
    (hGenerate:generate=sourceGenerator order ho seed inc N hN costMid costLast):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S0:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let w:=2*u+1
    let raw:=SparseExpand.encodeBinary w qs
    let bound:=(4*(RawArithmeticBudget.P_common (d+2) S0+(2*(d+2)+4)*S0+(d+2)+3)+5)*S0
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let req:=reqs order (ThinScan.sourceRetained inc)
    let weights:=RawRationalCosts.values sizes fr
    let Ready:=ready save I O u (common fr) weights req
    let Generated:=generated save I O u (common fr) weights req generate
    let Ftime:=RoundFeedbackKernel.sourceRoundBound (C:=C) (R:=R) (N:=N) u order weights req O.length
    (∀s,rawSnapshot order inc fr w s→I (rawOwners s)) →
    (∀side current r s,r.Nonempty→Ready side current r s→
      ∃ n≤Gtime,∃ z,Ticks (TM2.step (gen side)) n ⟨some (start side),none,s⟩ ⟨none,none,z⟩ ∧ Generated side current r z) →
    ∃ out,sourceProgram order ho seed inc N hN costMid costLast=some out ∧
      ∃ n≤RawRationalGlobal.polyPrice d bound+AdaptiveScheduler.loopClock C C Gtime Ftime+1,∃ side z,
        Ticks (TM2.step (machine save gen start)) n
          (cfg (some (.raw (.ready (.raw (.guard (.header (RawHeader.phaseAt (3*(d+2)+2) 0))))))) none
            (rawOwners (RawRationalGlobal.input w N C sizes fr raw).stk))
          (cfg none none z) ∧
        Ready side out ∅ z ∧
        z (roundSlot (.inner (DynamicLoop.swap side .current)))=Recount.sourceRow O out ∧
        z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin C)):=by
  intro sizes qs S0 u w raw bound O req weights Ready Generated Ftime hInit hGen
  obtain ⟨nr,hnr,s,hRaw,hA,hM,hRad,hMasks,hStat,hOrig,hCosts⟩:=
    RawRationalGlobal.encoded_source_round_width_full order ho hnd hR hZ hC hCN hsmall inc hndInc hE fr hn
  have hSnap:rawSnapshot order inc fr w s:=⟨hA,hM,hRad,hMasks,hStat,hOrig,hCosts⟩
  have hStart:Ready false emptyGridBox Finset.univ (rawOwners s):=initial_ready save I order inc fr u s (hInit s hSnap) hSnap
  have he:∀c,(inc c).toFinset.Nonempty:=by
    intro c
    obtain ⟨x,xs,hx⟩:=List.exists_cons_of_ne_nil (hE c)
    exact ⟨x,List.mem_toFinset.mpr (hx ▸ List.mem_cons.mpr (Or.inl rfl))⟩
  obtain ⟨out,hout,n,hn',side,z,hLoop,hReady⟩:=encoded_actual_loop save gen start order ho hnd seed hR hZ hCN hsmall hN inc he
    fr costMid costLast hn hrow hmid hlast I Gtime hI generate hGenerate (rawOwners s) hGen hStart
  have hr:=raw_lift save gen start (RawRationalGlobal.input w N C sizes fr raw) ⟨none,none,s⟩ nr _ rfl rfl rfl hRaw
  have hl:=loop_lift save gen start false (rawOwners s) z n hLoop
  have H:=ticks_join hr hl
  have hOut:=output_masks save I O u (common fr) weights req side out z hReady
  change nr≤RawRationalGlobal.polyPrice d bound at hnr
  change n≤AdaptiveScheduler.loopClock C C Gtime Ftime at hn'
  exact ⟨out,hout,nr+(n+1),by omega,side,z,H,hReady,hOut.1,hOut.2⟩
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
