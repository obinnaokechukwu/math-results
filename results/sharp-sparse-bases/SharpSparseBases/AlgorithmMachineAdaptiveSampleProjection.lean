module
public import SharpSparseBases.AlgorithmMachineAdaptiveSampleAlias
public import SharpSparseBases.AlgorithmMachineSampleGroupAttemptClass
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm RawSmallSource RawAuxiliarySource AxisClearedWeights
variable {d:ℕ} {X:Type} {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def sampleStatic (rad:Fin (d+2)→ℕ) (w N A C:ℕ) (req:List Recount.Request):SampleOuterLoop.GBank d→List Bool
 | .source (.axis i)=>List.replicate (rad i) true
 | .source (.radix i)=>List.replicate (rad i-1) false
 | .source .C=>List.replicate C true
 | .source .A=>List.replicate A true
 | .source .Nbits=>bits w N
 | .source .unit=>bits w 1
 | .source .zero | .source .zeroCount=>bits w 0
 | .source .incidence=>Recount.recountWire req
 | _=>[]
theorem sample_static_blank (rad:Fin (d+2)→ℕ) (w N A C:ℕ) (req:List Recount.Request):
    ∀k:SampleOuterLoop.GBank d,SampleGroupAttempt.keep k=false→sampleStatic rad w N A C req k=[]:=by
 intro k h;cases k <;> simp_all [SampleGroupAttempt.keep,sampleStatic]
theorem sample_group_source {N C:ℕ} (rad:Fin (d+2)→ℕ) (w A:ℕ) (req:List Recount.Request)
    (res:List Bool) (r v:ℕ) (b:Fin d→ℕ) (base:SampleBank d→List Bool)
    (hRes:base (.params .res)=res) (hR:base (.params .unary)=List.replicate r false)
    (hStatic:∀x,x≠SampleGroupAttempt.Bank.queue→base (.group x)=sampleStatic rad w N A C req x):
    SampleOuterLoop.groupSource base v b=SampleGroupAttempt.rawWords rad b w N A v C r req res:=by
 funext k;cases k <;> simp [SampleOuterLoop.groupSource,SampleGroupAttempt.rawWords,hRes,hR,hStatic,sampleStatic]
theorem sample_seed_outside:
    outside (X:=X) (.ready (RawRationalReady.costSlot (.seedWord:RawRationalCosts.Bank (d+2)))):=by
  intro j e
  cases j with
  | inner k=>cases k with
    | list k=>cases k with
      | child k=>cases k with | static f=>cases f <;> cases e | _=>cases e
      | _=>cases e
    | _=>cases e
  | _=>cases e

theorem sample_projection_ready (j:SampleBank d↪X) (side:Bool)
    (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (u:ℕ) (current:GridBox R N Z) (r:Finset (Fin C)) (s:Bank d X→List Bool)
    (hI:literalInvariant order inc fr (2*u+1) s)
    (hRound:project (roundLayout d X) s=DynamicLoop.owners side
      (DynamicRound.base (Recount.sourceRow (GreedyBox.canonicalOrder order) current) [] []
        (TrialEvaluate.staticWords (2*u+1) (common fr) (RawRationalCosts.values (axisSizes R N order) fr)
          (reqs order (ThinScan.sourceRetained inc)) (Bitmap.mask r))) [])
    (hScratch:∀k,s (.inr (.inr (j k)))=[]):
    let rad:=axisSizes R N order
    let w:=2*u+1
    let A:=actualA (sourceVolume (R:=R) (Z:=Z)) (orderedThin inc)
    let req:=reqs order (ThinScan.sourceRetained inc)
    project (sampleLayout j side) s=SampleOuterLoop.initialOwners (Bitmap.mask r) (sampleStatic rad w N A C req):=by
  intro rad w A req
  rcases hI with ⟨hA,hMin,hOrig,hAxis,hCap,hUnit,hMasks,hCosts⟩
  have hStat (f:TrialEvaluate.Field):
      s (roundSlot (.inner (DynamicLoop.swap side (.list (.child (.static f))))))=
        TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values rad fr) req (Bitmap.mask r) f:=by
    have H:=congrFun hRound (.inner (DynamicLoop.swap side (.list (.child (.static f)))))
    change List.map id _=_ at H
    rw [List.map_id] at H
    cases side <;> cases f <;> exact H
  have hCount:s (.inl (.ready (.raw (RawRationalInput.maskSlot .targets))))=List.replicate C true:=by
    apply hMasks .targets
    intro k e
    cases k with
    | inner k=>cases k with
      | list k=>cases k with
        | child k=>cases k with | static f=>cases f <;> cases e | _=>cases e
        | _=>cases e
      | _=>cases e
    | _=>cases e
  have hNword:s (.inl (.ready (RawRationalReady.costSlot .seedWord)))=bits w N:=hCosts .seedWord sample_seed_outside
  have hQueue:s (AdaptiveFamilyCompose.candidateKey d X)=[]:=by
    have H:=congrFun hRound (.inner (.list .queue))
    change List.map id _=_ at H
    rw [List.map_id] at H
    cases side <;> exact H
  funext k;change List.map id _=_;rw [List.map_id]
  cases k with
  | params k=>cases k with
    | res=>exact hStat .residual
    | _=>exact hScratch _
  | decode k=>exact hScratch _
  | group k=>cases k with
    | source k=>cases k with
      | axis i=>exact hAxis i
      | radix i=>exact hCap i
      | C=>exact hCount
      | A=>exact hA
      | Nbits=>exact hNword
      | unit=>exact hUnit
      | zero=>cases side <;> exact hStat .zeroNum
      | zeroCount=>cases side <;> exact hStat .zeroCount
      | incidence=>cases side <;> exact hStat .incidence
      | _=>exact hScratch _
    | queue=>exact hQueue
    | _=>exact hScratch _
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
