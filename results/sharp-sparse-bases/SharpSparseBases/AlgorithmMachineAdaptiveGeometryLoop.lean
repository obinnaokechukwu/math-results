module
public import SharpSparseBases.AlgorithmMachineAdaptiveSourceLoop
public import SharpSparseBases.AlgorithmMachineRoundFeedbackSource
import Mathlib.Tactic
/-! Feedback is now the actual cleared source round kernel, so the
physical adaptive composition needs only the exact generation and
frame obligations, plus source arithmetic/cardinality bounds. No
feedback callback, selected marks, record stream or future queue is
supplied by the caller. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveScheduler
open SharpSparseBases.Algorithm
open Turing StackLinker ConditionalTM2 ClearedRound
variable {B G:Type} [DecidableEq B] {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
abbrev Box := GridBox R N Z
omit [∀i,Fintype (Z i)] in
theorem union_assoc (a b c:Box (R:=R) (N:=N) (Z:=Z)):
    unionGridBox (unionGridBox a b) c=unionGridBox a (unionGridBox b c):=by
  cases a;cases b;cases c
  simp [unionGridBox,Finset.union_assoc]
omit [∀i,Fintype (Z i)] in
theorem foldl_union (current:Box (R:=R) (N:=N) (Z:=Z)) (ts:List (Trial (Fin C) (Box (R:=R) (N:=N) (Z:=Z)))):
    ts.foldl (fun cur t=>unionGridBox cur t.box) current=unionGridBox current (unionTrialBoxes ts):=by
  induction ts generalizing current with
  | nil=>cases current;simp [unionTrialBoxes,emptyGridBox,unionGridBox]
  | cons t ts ih=>simp only [List.foldl_cons,unionTrialBoxes,ih,union_assoc]
omit [∀i,Fintype (Z i)] in
theorem foldl_empty (ts:List (Trial (Fin C) (Box (R:=R) (N:=N) (Z:=Z)))):
    ts.foldl (fun cur t=>unionGridBox cur t.box) emptyGridBox=unionTrialBoxes ts:=by
  rw [foldl_union]
  cases unionTrialBoxes ts
  simp [unionGridBox,emptyGridBox]

variable (cl:Bool→Layout ResidualCheck.Alphabet (@Alphabet B)) (rl:Layout RoundFeedbackKernel.Alphabet (@Alphabet B))
variable (gen:Bool→G→TM2.Stmt (@Alphabet B) G Register) (start:Bool→G)
theorem encoded_geometry_loop
    (u D:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order) (hnd:order.Nodup)
    (weight:Recount.Label R N Z→ℕ) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hDpos:0<D) (hWeight:∀q,(weight q:ℚ)/D=WeightScan.labelCost costMid costLast q)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (generate:Finset (Fin C)→List (Trial (Fin C) (Box (R:=R) (N:=N) (Z:=Z))))
    (hg:∀r:Finset (Fin C),r.Nonempty→∃t∈generate r,0<(newlyServed r t).card)
    (hmark:∀r t,t∈generate r→∀c,c∈t.marks↔c∈r ∧ boxCovers E t.box c)
    (hcost:∀r t,t∈generate r→t.cost=gridBoxCost costMid costLast t.box)
    (hnum:∀r t,t∈generate r→(sourceRecord order weight D r t).num<2^u)
    (hC:C<2^u) (hD:D<2^u)
    (hden:∀r t,t∈generate r→(sourceRecord order weight D r t).den<2^u)
    (Ready Generated:Bool→Box (R:=R) (N:=N) (Z:=Z)→Finset (Fin C)→(B→List Bool)→Prop)
    (Gtime Ftime:ℕ)
    (hFtime:∀r:Finset (Fin C),
      1+DynamicRound.clock u (2*order.length+2*C+2) D order.length C (TrialList.sourceBoxes order (generate r)).length
        ((sourceRecords order weight D r (generate r)).length-1) (Bitmap.mask r) (order.map weight) (Recount.sourceRequests order incidence)
        +(2*(2*u+1)+3)+1≤Ftime)
    (hcheck:∀side current r s,Ready side current r s→project (cl side) s=(ResidualCheck.cfg (some (.scan false)) none (Bitmap.mask r) []).stk)
    (hgen:∀side current r s,r.Nonempty→Ready side current r s→
      ∃ n≤Gtime,∃ z,Ticks (TM2.step (gen side)) n ⟨some (start side),none,s⟩ ⟨none,none,z⟩ ∧ Generated side current r z)
    (hProject:∀side current r s,Generated side current r s→project rl s=
      DynamicLoop.owners side (DynamicRound.base (Recount.sourceRow order current) []
        (TrialList.queueWire (TrialList.sourceBoxes order (generate r)))
        (TrialEvaluate.staticWords (2*u+1) D (order.map weight) (Recount.sourceRequests order incidence) (Bitmap.mask r))) [])
    (hNext:∀side current r s best z,Generated side current r s→bestTrial r (generate r)=some best→
      project rl z=DynamicLoop.owners (!side) (DynamicRound.base
        (Recount.sourceRow order (unionGridBox current best.box)) [] []
        (TrialEvaluate.staticWords (2*u+1) D (order.map weight) (Recount.sourceRequests order incidence)
          (Bitmap.mask (r\best.marks)))) [] →
      (∀j,(∀k,j≠rl.slot k)→z j=s j)→Ready (!side) (unionGridBox current best.box) (r\best.marks) z)
    (side:Bool) (s:B→List Bool) (hs:Ready side emptyGridBox Finset.univ s):
    ∃ ts,trialLoop generate C Finset.univ=some ts ∧
      ∃ n≤loopClock C C Gtime Ftime,∃ side' z,
        Ticks (TM2.step (machine cl rl gen start)) n (cfg (some (.check side (.scan false))) none s) (cfg none none z) ∧
        Ready side' (unionTrialBoxes ts) ∅ z:=by
  have hF:∀side current r s,r.Nonempty→Generated side current r s→
      ∃ best,bestTrial r (generate r)=some best ∧
      ∃ n≤Ftime,∃ a b:RoundFeedbackKernel.Bank→List Bool,
        project rl s=a ∧
        Ticks (TM2.step RoundFeedbackKernel.machine) n (RoundFeedbackKernel.cfg (some (.seed side)) none a)
          (RoundFeedbackKernel.cfg none none b) ∧
        ∀z,project rl z=b→(∀ j,(∀k,j≠rl.slot k)→z j=s j)→
          Ready (!side) (unionGridBox current best.box) (r\best.marks) z:=by
    intro side current r s hr hG
    obtain ⟨best,hbest,n,hn,hT⟩:=RoundFeedbackKernel.encoded_source_kernel side u order ho hnd weight D costMid costLast hDpos hWeight
      E incidence hinc current r (generate r) (fun t ht=>hmark r t ht) (fun t ht=>hcost r t ht)
      (fun t ht=>hnum r t ht) hC hD (fun t ht=>hden r t ht) (hg r hr)
    refine ⟨best,hbest,n,hn.trans (hFtime r),_,_,hProject side current r s hG,hT,?_⟩
    intro z hz hf
    exact hNext side current r s best z hG hbest hz hf
  obtain ⟨ts,hts,n,hn,side',z,hT,hReady⟩:=encoded_adaptive_loop cl rl gen start generate unionGridBox Ready Generated Gtime Ftime hg hcheck hgen hF
    C side emptyGridBox Finset.univ s (by simp) hs
  rw [foldl_empty] at hReady
  exact ⟨ts,hts,n,hn,side',z,hT,hReady⟩
end SharpSparseBases.Algorithm.Binary.AdaptiveScheduler
