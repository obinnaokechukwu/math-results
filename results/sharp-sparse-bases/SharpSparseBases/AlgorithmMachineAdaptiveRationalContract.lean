module
public import SharpSparseBases.AlgorithmMachineAdaptiveRationalHost
public import SharpSparseBases.AlgorithmMachineAdaptiveRoundClock
import Mathlib.Tactic
/-! Source generator contract for the actual rational raw host.
The only solver-dependent input is a physical generator machine and
its checked trace/clock/owner invariant on the current residual. The
source best trial, actual positive-record stream, feedback, termination
and final union are consequences of the existing actual machinery. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource ClearedRound
open Turing StackLinker ConditionalTM2
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] {X G:Type} [DecidableEq X]
abbrev Box:=GridBox R N Z
def ready (save:X) (I:(Bank d X→List Bool)→Prop) (O:List (Recount.Label R N Z)) (u D:ℕ)
    (weights:List ℕ) (req:List Recount.Request) (side:Bool) (current:Box (R:=R) (N:=N) (Z:=Z))
    (r:Finset (Fin C)) (s:Bank d X→List Bool):Prop:=
  I s ∧ s (.inr (.inr save))=[] ∧ project (roundLayout d X) s=
    DynamicLoop.owners side (DynamicRound.base (Recount.sourceRow O current) [] []
      (TrialEvaluate.staticWords (2*u+1) D weights req (Bitmap.mask r))) []
def generated (save:X) (I:(Bank d X→List Bool)→Prop) (O:List (Recount.Label R N Z)) (u D:ℕ)
    (weights:List ℕ) (req:List Recount.Request)
    (generate:Finset (Fin C)→List (Trial (Fin C) (Box (R:=R) (N:=N) (Z:=Z))))
    (side:Bool) (current:Box (R:=R) (N:=N) (Z:=Z)) (r:Finset (Fin C)) (s:Bank d X→List Bool):Prop:=
  I s ∧ s (.inr (.inr save))=[] ∧ project (roundLayout d X) s=
    DynamicLoop.owners side (DynamicRound.base (Recount.sourceRow O current) []
      (TrialList.queueWire (TrialList.sourceBoxes O (generate r)))
      (TrialEvaluate.staticWords (2*u+1) D weights req (Bitmap.mask r))) []
omit [∀i,Fintype (Z i)] [DecidableEq X] in
theorem check_ready (save:X) (I:(Bank d X→List Bool)→Prop) (O:List (Recount.Label R N Z)) (u D:ℕ)
    (weights:List ℕ) (req:List Recount.Request) (side:Bool) (current:Box (R:=R) (N:=N) (Z:=Z))
    (r:Finset (Fin C)) (s:Bank d X→List Bool) (h:ready save I O u D weights req side current r s):
    project (checkLayout d side save) s=(ResidualCheck.cfg (some (.scan false)) none (Bitmap.mask r) []).stk:=by
  funext k;change List.map id _=_;rw [List.map_id]
  cases k with
  | saved=>exact h.2.1
  | word=>
    have H:=congrFun h.2.2 (.inner (DynamicLoop.swap side DynamicRound.residualBank))
    change List.map id (s (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank))))=
      DynamicRound.base _ _ _ _ (DynamicLoop.swap side (DynamicLoop.swap side DynamicRound.residualBank)) at H
    rw [List.map_id,DynamicLoop.swap_inv] at H
    exact H
omit [∀i,Fintype (Z i)] [DecidableEq X] in
theorem ready_feedback (save:X) (I:(Bank d X→List Bool)→Prop) (O:List (Recount.Label R N Z)) (u D:ℕ)
    (weights:List ℕ) (req:List Recount.Request)
    (generate:Finset (Fin C)→List (Trial (Fin C) (Box (R:=R) (N:=N) (Z:=Z))))
    (hI:∀s z,I s→(∀j,(∀k,j≠roundSlot k)→z j=s j)→I z)
    (side:Bool) (current:Box (R:=R) (N:=N) (Z:=Z)) (r:Finset (Fin C)) (s z:Bank d X→List Bool)
    (best:Trial (Fin C) (Box (R:=R) (N:=N) (Z:=Z))) (h:generated save I O u D weights req generate side current r s)
    (hP:project (roundLayout d X) z=DynamicLoop.owners (!side) (DynamicRound.base
      (Recount.sourceRow O (unionGridBox current best.box)) [] []
      (TrialEvaluate.staticWords (2*u+1) D weights req (Bitmap.mask (r\best.marks)))) [])
    (hF:∀j,(∀k,j≠roundSlot k)→z j=s j):
    ready save I O u D weights req (!side) (unionGridBox current best.box) (r\best.marks) z:=by
  exact ⟨hI s z h.1 hF,(hF _ (fun k=> (residual_distinct k save).symm)).trans h.2.1,hP⟩

set_option maxHeartbeats 600000 in
theorem encoded_actual_loop (save:X) (gen:Bool→G→TM2.Stmt (Alphabet d X) G Register) (start:Bool→G)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hCN:C≤N) (hsmall:N≤C^(2*(d+2))) (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hE:∀c,(inc c).toFinset.Nonempty)
    (fr:Fin (d+2)→Fraction) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hn:∀i,0≤(fr i).numerator) (hrow:(fr 0).value=1) (hmid:∀i,(fr i.castSucc.succ).value=costMid i)
    (hlast:(fr (Fin.last (d+1))).value=costLast)
    (I:(Bank d X→List Bool)→Prop) (Gtime:ℕ)
    (hI:∀s z,I s→(∀j,(∀k,j≠roundSlot k)→z j=s j)→I z)
    (generate:Finset (Fin C)→List (Trial (Fin C) (Box (R:=R) (N:=N) (Z:=Z))))
    (hGenerate:generate=sourceGenerator order ho seed inc N hN costMid costLast)
    (s:Bank d X→List Bool):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let req:=Recount.sourceRequests O (ThinScan.sourceRetained inc)
    let weights:=RawRationalCosts.values sizes fr
    let Ready:=ready save I O u (common fr) weights req
    let Generated:=generated save I O u (common fr) weights req generate
    let Ftime:=RoundFeedbackKernel.sourceRoundBound (C:=C) (R:=R) (N:=N) u order weights req O.length
    (∀side current r s,r.Nonempty→Ready side current r s→
      ∃ n≤Gtime,∃ z,Ticks (TM2.step (gen side)) n ⟨some (start side),none,s⟩ ⟨none,none,z⟩ ∧ Generated side current r z) →
    Ready false emptyGridBox Finset.univ s →
    ∃ out,sourceProgram order ho seed inc N hN costMid costLast=some out ∧
      ∃ n≤AdaptiveScheduler.loopClock C C Gtime Ftime,∃ side z,
        Ticks (TM2.step (scheduler save gen start)) n ⟨some (.check false (.scan false)),none,s⟩ ⟨none,none,z⟩ ∧
        Ready side out ∅ z:=by
  intro sizes qs u O req weights Ready Generated Ftime hgen hReady
  have hON:=RoundFeedbackKernel.canonical_nodup (R:=R) (N:=N) order ho hnd
  obtain ⟨hDpos,hW⟩:=AxisClearedWeights.exact_table (R:=R) (N:=N) (Z:=Z) fr costMid costLast hn hrow hmid hlast
  have hInc:=RoundFeedbackKernel.retained_incidence_exact inc
  have hSound (r:Finset (Fin C)):=RoundFeedbackKernel.actual_source_facts order ho seed hN inc hE costMid costLast r
  have hg:∀r:Finset (Fin C),r.Nonempty→∃t∈generate r,0<(newlyServed r t).card:=by
    intro r hr;rw [hGenerate];exact (hSound r).2 hr
  have hmark:∀r t,t∈generate r→∀c,c∈t.marks↔c∈r ∧ boxCovers (orderedThin inc) t.box c:=by
    intro r t ht
    rw [hGenerate] at ht
    exact ((hSound r).1 t ht).2
  have hcost:∀r t,t∈generate r→t.cost=gridBoxCost costMid costLast t.box:=by
    intro r t ht
    rw [hGenerate] at ht
    exact ((hSound r).1 t ht).1
  have hFit (r:Finset (Fin C)) (t:Trial (Fin C) (Box (R:=R) (N:=N) (Z:=Z))):=
    ClearedRound.actual_record_fits order ho hnd hR hZ hCN hsmall inc fr r t
  have hCfit:C<2^u:=(hFit ∅ ⟨emptyGridBox,∅,0⟩).2.2.1
  have hDfit:common fr<2^u:=(hFit ∅ ⟨emptyGridBox,∅,0⟩).2.2.2
  have he:weights=O.map (axisWeight fr):=RawRationalGlobal.values_source order fr
  have hFtime:∀r:Finset (Fin C),1+DynamicRound.clock u (2*O.length+2*C+2) (common fr) O.length C (TrialList.sourceBoxes O (generate r)).length
    ((sourceRecords O (axisWeight fr) (common fr) r (generate r)).length-1) (Bitmap.mask r) (O.map (axisWeight fr)) req+(2*(2*u+1)+3)+1≤Ftime:=by
    intro r
    rw [hGenerate]
    change _≤RoundFeedbackKernel.sourceRoundBound (C:=C) (R:=R) (N:=N) u order weights req O.length
    rw [he]
    exact RoundFeedbackKernel.actual_feedback_bound u (common fr) order ho seed hN inc (axisWeight fr) costMid costLast r
  have hProject:∀side current r s,Generated side current r s→project (roundLayout d X) s=
      DynamicLoop.owners side (DynamicRound.base (Recount.sourceRow O current) []
        (TrialList.queueWire (TrialList.sourceBoxes O (generate r)))
        (TrialEvaluate.staticWords (2*u+1) (common fr) (O.map (axisWeight fr)) req (Bitmap.mask r))) []:=by
    intro side current r s h
    rw [←he]
    exact h.2.2
  have hNext:∀side current r s best z,Generated side current r s→bestTrial r (generate r)=some best→
      project (roundLayout d X) z=DynamicLoop.owners (!side) (DynamicRound.base (Recount.sourceRow O (unionGridBox current best.box)) [] []
        (TrialEvaluate.staticWords (2*u+1) (common fr) (O.map (axisWeight fr)) req (Bitmap.mask (r\best.marks)))) [] →
      (∀j,(∀k,j≠(roundLayout d X).slot k)→z j=s j)→Ready (!side) (unionGridBox current best.box) (r\best.marks) z:=by
    intro side current r s best z hG _ hP hframe
    rw [←he] at hP
    exact ready_feedback save I O u (common fr) weights req generate hI side current r s z best hG hP hframe
  obtain ⟨ts,hts,n,hn',side,z,hT,hOut⟩:=AdaptiveScheduler.encoded_geometry_loop
    (fun side=>checkLayout d side save) (roundLayout d X) gen start u (common fr) O (canonical_complete order ho) hON
    (axisWeight fr) costMid costLast hDpos hW (orderedThin inc) (ThinScan.sourceRetained inc) hInc generate hg hmark hcost
    (fun r t _=>(hFit r t).1) hCfit hDfit (fun r t _=>(hFit r t).2.1)
    Ready Generated Gtime Ftime hFtime (check_ready save I O u (common fr) weights req) hgen hProject hNext false s hReady
  have hsource:sourceProgram order ho seed inc N hN costMid costLast=some (unionTrialBoxes ts):=by
    unfold sourceProgram
    rw [←hGenerate,hts];rfl
  exact ⟨unionTrialBoxes ts,hsource,n,hn',side,z,hT,hOut⟩
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
