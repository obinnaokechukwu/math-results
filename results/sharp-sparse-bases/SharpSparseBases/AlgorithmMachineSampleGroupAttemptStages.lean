module
public import SharpSparseBases.AlgorithmMachineSampleGroupAttemptClass
public import SharpSparseBases.AlgorithmMachineGridNumericAllDimensions
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionUniform
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
noncomputable section
variable {d:ℕ}
def multState (s:Bank d→List Bool) (z:SampleMultiplicity.Bank→List Bool):Bank d→List Bool:=
  patch multSlot multBack s z
theorem mult_stage (s:Bank d→List Bool) (v P:ℕ) (hP:2^v≤P)
    (hReady:∀k,s (multSlot k)=(SampleMultiplicity.input v).stk k):
    ∃ n≤3*v+4+1+v*(P+2)+2+1+P+3,∃ z,
      Ticks (TM2.step (machine d)) n ⟨some (.mult (.copy (.read false))),none,s⟩
        ⟨some (.shape (SampleShapeWords.atCount d 0)),none,multState s z⟩ ∧
      z .level=List.replicate v true ∧ z .out=List.replicate (2^v) true:=by
  obtain ⟨n,hn,z,h,hl,ho⟩:=SampleMultiplicity.encoded v P hP
  exact ⟨n,hn,z,patched_run multSlot multBack mult_left Phase.mult (fun _=>.shape (SampleShapeWords.atCount d 0))
    SampleMultiplicity.machine (machine d) (fun _=>rfl) _ _ _ _ _ _ n hReady h,hl,ho⟩

def shapeState (s:Bank d→List Bool) (src:SampleShapeWords.Field d→List Bool):Bank d→List Bool:=
  patch shapeSlot shapeBack s (SampleShapeWords.owners src (Fintype.card (SampleShapeWords.Field d)))
theorem shape_stage (s:Bank d→List Bool) (src:SampleShapeWords.Field d→List Bool) (L:ℕ)
    (hL:∀j,(src j).length≤L) (hReady:∀k,s (shapeSlot k)=(SampleShapeWords.input src).stk k):
    ∃ n≤Fintype.card (SampleShapeWords.Field d)*(2*L+3)+1,
      Ticks (TM2.step (machine d)) n ⟨some (.shape (SampleShapeWords.atCount d 0)),none,s⟩
        ⟨some (.restricted (.copy false (.read false))),none,shapeState s src⟩ ∧
      ∀j,shapeState s src (.shape (.out j))=List.replicate (src j).length (SampleShapeWords.bit j):=by
  obtain ⟨n,hn,h,hOut⟩:=SampleShapeWords.encoded src L hL
  refine ⟨n,hn,patched_run shapeSlot shapeBack shape_left Phase.shape (fun _=>.restricted (.copy false (.read false)))
    SampleShapeWords.machine (machine d) (fun _=>rfl) _ _ _ _ _ _ n hReady h,?_⟩
  intro j
  exact (patch_at shapeSlot shapeBack shape_left s _ (.out j)).trans (hOut j)

def resState (s:Bank d→List Bool) (inc res out:List Bool):Bank d→List Bool:=
  patch resSlot resBack s (SampleRestrictedIncidence.owners inc res [] [] out)
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
theorem restricted_stage (s:Bank d→List Bool) (order:List (Recount.Label R N Z)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
    (hReady:∀k,s (resSlot k)=(SampleRestrictedIncidence.input (Recount.recountWire (Recount.sourceRequests order inc)) (Bitmap.mask remaining)).stk k):
    let src:=Recount.recountWire (Recount.sourceRequests order inc)
    let res:=Bitmap.mask remaining
    let out:=Recount.recountWire (Recount.sourceRequests order (PivotRestrictRequests.restrictIncidence inc remaining))
    ∃ n≤5*src.length+4*C+12,
      Ticks (TM2.step (machine d)) n ⟨some (.restricted (.copy false (.read false))),none,s⟩
        ⟨some (.numeric (.caps (.seed 0))),none,resState s src res out⟩:=by
  intro src res out
  obtain ⟨n,hn,h⟩:=SampleRestrictedIncidence.encoded_source order inc remaining
  exact ⟨n,hn,patched_run resSlot resBack res_left Phase.restricted (fun _=>.numeric (.caps (.seed 0)))
    SampleRestrictedIncidence.machine (machine d) (fun _=>rfl) _ _ _ _ _ _ n hReady h⟩
def numState (s:Bank d→List Bool) (z:SampleT0Caps.Bank d→List Bool) (w globalN R T Q:ℕ):Bank d→List Bool:=
  patch numSlot numBack s (GridNumericGuard.output z w globalN R T Q).stk
theorem numeric_stage (s:Bank d→List Bool) (w globalN R r A v:ℕ) (b:Fin d→ℕ) (U L m S:ℕ)
    (hr:0<r) (hA:0<A) (hb:∀i,0<b i)
    (hU:∀i,ParameterFloorProduct.sourceNumerator r b i≤U) (hV:∀i,ParameterFloorProduct.sourceDenominator A v i≤U)
    (hL:∀j,(SampleT0Caps.wordAt (SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b)) j).length≤L)
    (hg0:0<globalN) (hm:m≤S) (hrm:r≤m) (hbr:∀i,b i≤r) (hg:globalN≤m^(2*(d+2))) (hRg:R≤globalN)
    (hw:GridJobs.gridRawWord d (GridPrep.sampleA d) S≤w)
    (hReady:∀k,s (numSlot k)=(GridNumericGuard.initial w globalN R r A v b).stk k):
    let T:=GridPrep.sampleT b r
    let Q:=WeightedGroup.quota b r A v
    ∃ n≤GridNumericGuard.price w globalN R r A v b U L,∃ z,
      Ticks (TM2.step (machine d)) n ⟨some (.numeric (.caps (.seed 0))),none,s⟩
        ⟨some .quotaGuard,none,numState s z w globalN R T Q⟩ ∧
      z (.child .T)=List.replicate T true ∧ z (.child (SampleT0.quotaKey d))=List.replicate Q true ∧
      ∀j,z (.src j)=SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b) j:=by
  intro T Q
  obtain ⟨hn0,h1,hPow,hTot,hB,hR,hRT⟩:=GridNumericGuard.source_fits_all b R r globalN m S w hg0 hm hrm hbr hg hRg hw
  obtain ⟨n,hn,z,h,hT,hQ,hSrc⟩:=GridNumericGuard.encoded_guarded w globalN R r A v b U L hr hA hb hU hV hL hg0 hn0 h1 hPow hTot hB hR hRT
  exact ⟨n,hn,z,patched_run numSlot numBack num_left Phase.numeric (fun _=>.quotaGuard)
    GridNumericGuard.machine (machine d) (fun _=>rfl) _ _ _ _ _ _ n hReady h,hT,hQ,hSrc⟩
theorem quota_guard_true (s:Bank d→List Bool) (Q:ℕ) (hQ:0<Q) (hq:s (.numeric (GridNumericGuard.quota d))=List.replicate Q true):
    Ticks (TM2.step (machine d)) 1 ⟨some .quotaGuard,none,s⟩ ⟨some (.group (WeightedGroupProvision.initialPhase d (a d))),none,s⟩:=by
  apply ticks_one
  cases Q <;> simp_all [machine,TM2.step,TM2.stepAux]
theorem quota_guard_false (s:Bank d→List Bool) (hq:s (.numeric (GridNumericGuard.quota d))=[]):
    Ticks (TM2.step (machine d)) 1 ⟨some .quotaGuard,none,s⟩ ⟨some (clearStart d),none,s⟩:=by
  apply ticks_one
  simp [machine,TM2.step,TM2.stepAux,hq]
theorem group_stage (s:Bank d→List Bool) (src:WeightedGroupProvision.Source d→List Bool) (out new:List Bool) (n:ℕ)
    (hReady:∀k,s (groupSlot k)=(WeightedGroupProvision.input (a:=a d) src out).stk k)
    (h:Ticks (TM2.step (WeightedGroupProvision.machine d (a d) (by unfold a GridPrep.sampleA;omega))) n
      (WeightedGroupProvision.input src out) ⟨none,none,WeightedGroupProvision.owners src (WeightedGroupProvision.parked new)⟩):
    Ticks (TM2.step (machine d)) n ⟨some (.group (WeightedGroupProvision.initialPhase d (a d))),none,s⟩
      ⟨some (clearStart d),none,patch groupSlot groupBack s (WeightedGroupProvision.owners src (WeightedGroupProvision.parked new))⟩:=by
  exact patched_run groupSlot groupBack group_left Phase.group (fun _=>clearStart d)
    (WeightedGroupProvision.machine d (a d) (by unfold a GridPrep.sampleA;omega)) (machine d) (fun _=>rfl) _ _ _ _ _ _ n hReady h
end
end SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
