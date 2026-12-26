module
public import WindowTexActualGuidedDepositWholeRecordMaterial
public import WindowTexActualCompletedDepositReturnEightMaterial
public import WindowTexActualMeasuredPhaseAppendMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine original physical deposit (2 modes) and read-only return
(8 modes). The actual authored record-left chart is consumed by the
same paid return, retaining every record column and every exterior
word from the actual deposit result. -/
theorem texActualPreparedDepositReturnTenMaterial {p h b r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (Aj C Bc : Int) (a0 : c.headA=Aj) (b0 : c.headB=C)
    (m e : Nat) (pos : 0<e) (anchor : C-Int.ofNat e=Bc)
    (slotLow firstExp lastExp : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (lowChart : ∀ i≤4*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (endChart : ∀ i≤4*m,stationarySlotPayload (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i))=
      (if i=4*m then (1:Fin 2) else 0))
    (expChart : ∀ i<e,let w:=c.tapeA (Aj+Int.ofNat i)
      firstExp w=decide (i=0) ∧ lastExp w=decide (i+1=e))
    (ownsA ownsB writeRecord : Int→Prop)
    (aLease : ∀ i≤4*m,ownsA (Aj+Int.ofNat i))
    (bLease : ∀ i≤4*m,ownsB (C+Int.ofNat i) ∧ writeRecord (C+Int.ofNat i))
    (aExpLease : ∀ i<e,ownsA (Aj+Int.ofNat i))
    (bReturnLease : ∀ i≤e,ownsB (C-Int.ofNat i)) :
    let gr:=texEpochRecordGuidePos hg
    let view:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let copy:=texOriginalDirectEndpointDepositTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr
    let body:=texOriginalDirectAViewTable view copy
    let put:=fun (w : Fin (TexEpochRecordGuideSize r)) (f : Bool)=>
      stationarySlotWord (if f then (1:Fin 2) else 0) (stationarySlotOld (by decide : 0<2) w)
    let deposit:=texOriginalDirectDepositLeftPlane gr body slotLow put
    let back:=texActualCompletedDepositReturnEightMaterial slotLow (texEpochRecordLeftRead hg) firstExp lastExp
    let seed8 : Fin 8:=phaseSpliceOldMode 4 (phaseSpliceOldMode 2 (0:Fin 2))
    let T:=phaseSpliceTable deposit back (1:Fin 2) seed8
    let R:=run T (phaseSpliceOldCfg 8 c)
    let n:=4*m+1
    let paid:=n+(n+n+(e+e))
    let out:=R paid
    (∀ t<paid,(R t).state≠9) ∧ out.state=9 ∧ out.headA=Aj ∧ out.headB=Bc ∧ out.tapeA=c.tapeA ∧
    (∀ i≤4*m,stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr (out.tapeB (C+Int.ofNat i)))))=
      texActualGuidedDepositDataMaterial hp (c.tapeA (Aj+Int.ofNat i))) ∧
    (∀ w,(∀ i≤4*m,w≠C+Int.ofNat i) → out.tapeB w=c.tapeB w) ∧
    ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro gr view copy body put deposit back seed8 T R n paid out
  obtain ⟨depFirst,depMode,depA,depB,depVisits,depLeft,_,_,depOutside,depColumns,_⟩ :=
    texActualGuidedDepositWholeRecordMaterial hp hd hh hr hg c Aj C m entry a0 b0 endChart
      ownsA ownsB writeRecord aLease bLease slotLow lowChart
  let d:=run deposit c n
  let seed:=phaseSpliceView (0:Fin 2) d
  have keptA : seed.tapeA=c.tapeA := (depVisits n le_rfl).1
  have low1 (i : Nat) (hi : i≤4*m) : slotLow (seed.tapeA (Aj+Int.ofNat i))=decide (i=0) := by
    rw [keptA]; exact lowChart i hi
  have left1 (i : Nat) (hi : i≤4*m) : texEpochRecordLeftRead hg (seed.tapeB (C+Int.ofNat i))=decide (i=0) :=
    depLeft i hi
  have exp1 (i : Nat) (hi : i<e) : let w:=seed.tapeA (Aj+Int.ofNat i)
      firstExp w=decide (i=0) ∧ lastExp w=decide (i+1=e) := by
    rw [keptA]
    exact expChart i hi
  have returnRun := texActualCompletedDepositReturnEightMeasuredMaterial slotLow (texEpochRecordLeftRead hg)
    firstExp lastExp seed Aj C m e pos rfl depA depB low1 left1 exp1
    ownsA ownsB aLease (fun i hi=>(bLease i hi).1) aExpLease bReturnLease
  let U:=run back (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 seed))
  let tail:=n+n+(e+e)
  have retFirst : ∀ t<tail,(U t).state≠7 := returnRun.1
  have retDone : U tail=⟨7,seed.tapeA,seed.tapeB,Aj,C-Int.ofNat e⟩ := returnRun.2.1
  have retHit : (U tail).state=7 := congrArg Configuration.state retDone
  have visits0 (t : Nat) (ht : t≤n) : ownsA (run deposit c t).headA ∧ ownsB (run deposit c t).headB :=
    (depVisits t ht).2
  have tailPos : 0<tail := by dsimp [tail,n]; omega
  obtain ⟨first,finish,mode,visits⟩ :=
    texActualMeasuredPhaseAppendMaterial deposit back c n tail tailPos 1 seed8 7
      depMode depFirst ownsA ownsB visits0 retFirst retHit returnRun.2.2
  have final : out=phaseSpliceNewCfg 2 (U tail) := finish
  refine ⟨first,mode,?_,?_,?_,?_,?_,visits⟩
  · rw [final,retDone]
    rfl
  · rw [final,retDone]; exact anchor
  · rw [final,retDone]; exact keptA
  · intro i hi
    rw [final,retDone]
    exact depColumns i hi
  · intro w off
    rw [final,retDone]
    exact depOutside w off

end TwoTapes.Physical.Preparation
