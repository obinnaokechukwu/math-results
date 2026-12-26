module
public import SharpSparseBases.AlgorithmMachineAdaptiveRationalTape
public import SharpSparseBases.AlgorithmMachineAdaptiveFamilySource
import Mathlib.Tactic
/-! End-to-end original compact rational source entry and ordinary
polynomial feedback execution, with the single remaining physical
source-generator trace/clock contract. Literal immutable frame
initialization and preservation are discharged by actual raw outputs
and relocation frame, not provided as hypotheses. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open SharpSparseBases.Algorithm RawSmallSource RawAuxiliarySource AxisClearedWeights
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] {X G:Type} [DecidableEq X]
/-! Stronger additive invariant: all auxiliary generator banks are truly
blank at entry and after each parked round. No arbitrary off-contract
scratch contents are assumed affordable to clear. -/
def cleanInvariant (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (fr:Fin (d+2)→Fraction) (w:ℕ) (s:Bank d X→List Bool):Prop:=
  literalInvariant order inc fr w s ∧ ∀x:X,s (.inr (.inr x))=[]
omit [DecidableEq X] in
theorem clean_init (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (w:ℕ) (s:RawRationalGlobal.Bank d→List Bool) (h:rawSnapshot order inc fr w s):
    cleanInvariant (X:=X) order inc fr w (rawOwners s):=by
  exact ⟨literal_init order inc fr w s h,fun _=>rfl⟩
omit [DecidableEq X] in
theorem clean_preserved (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (w:ℕ) (s z:Bank d X→List Bool) (h:cleanInvariant order inc fr w s)
    (hf:∀j,(∀k,j≠roundSlot k)→z j=s j):
    cleanInvariant order inc fr w z:=by
  exact ⟨literal_preserved order inc fr w s z h.1 hf,fun x=>(hf _ (fun k=>(residual_distinct k x).symm)).trans (h.2 x)⟩
theorem encoded_clean_literal_source_one_tape (save:X) (gen:Bool→G→TM2.Stmt (Alphabet d X) G Register) (start:Bool→G)
    (calls:ℕ) (hCalls:∀side q,stackCalls (gen side q)≤calls)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hCN:C≤N) (hsmall:N≤C^(2*(d+2))) (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hndInc:∀c,(inc c).Nodup) (hE:∀c,inc c≠[])
    (fr:Fin (d+2)→Fraction) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hn:∀i,0≤(fr i).numerator) (hrow:(fr 0).value=1) (hmid:∀i,(fr i.castSucc.succ).value=costMid i)
    (hlast:(fr (Fin.last (d+1))).value=costLast)
    (Gtime:ℕ)
    (generate:Finset (Fin C)→List (Trial (Fin C) (Box (R:=R) (N:=N) (Z:=Z))))
    (hGenerate:generate=sourceGenerator order ho seed inc N hN costMid costLast):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S0:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let w:=2*u+1
    let raw:=SparseExpand.encodeBinary w qs
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let req:=reqs order (ThinScan.sourceRetained inc)
    let weights:=RawRationalCosts.values sizes fr
    let I:=cleanInvariant (X:=X) order inc fr w
    let Ready:=ready save I O u (common fr) weights req
    let Generated:=generated save I O u (common fr) weights req generate
    (∀side current r s,r.Nonempty→Ready side current r s→
      ∃ n≤Gtime,∃ z,Ticks (TM2.step (gen side)) n ⟨some (start side),none,s⟩ ⟨none,none,z⟩ ∧ Generated side current r z) →
    ∃ out,sourceProgram order ho seed inc N hN costMid costLast=some out ∧
      ∃ t≤ordinaryClock d S0 Gtime calls,∃ side z,∃ tape:TapeCfg (Alphabet d X) (Phase d G) Register,
        TrCfg (cfg none none z) tape ∧
        Ticks (TM1.step (tr (machine save gen start))) t
          (packedTape (paddedBound d S0)
          (cfg (some (.raw (.ready (.raw (.guard (.header (RawHeader.phaseAt (3*(d+2)+2) 0))))))) none
            (rawOwners (RawRationalGlobal.input w N C sizes fr raw).stk))) tape ∧
        Ready side out ∅ z ∧
        z (roundSlot (.inner (DynamicLoop.swap side .current)))=Recount.sourceRow O out ∧
        z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin C)) :=by
  intro sizes qs S0 u w raw O req weights I Ready Generated hGen
  exact encoded_original_source_one_tape save gen start calls hCalls order ho hnd seed hR hZ hC hCN hsmall hN inc hndInc hE
    fr costMid costLast hn hrow hmid hlast I Gtime (clean_preserved order inc fr w)
    generate hGenerate (clean_init order inc fr w) hGen
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
