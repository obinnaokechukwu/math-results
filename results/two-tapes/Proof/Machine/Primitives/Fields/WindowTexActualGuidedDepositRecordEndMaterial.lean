module
public import WindowTexActualGuidedDepositWholeRecordMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The literal original record-left-authoring physical deposit, now
retaining all real scan positions and whole B exterior, and reporting
the actual observed record data. Actual endpoint measurements, actual
A-view projection and actual prefix chart discharge the guide author
premises. No assumed completed segment or invented old field alias. -/
theorem texActualGuidedDepositRecordEndMaterial {p h b r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r) (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (Aj C : Int) (m : Nat) (entry : c.state=0) (atA : c.headA=Aj) (atB : c.headB=C)
    (endChart : ∀ i≤4*m,stationarySlotPayload (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i))=
      (if i=4*m then (1 : Fin 2) else 0))
    (ownsA ownsB writeB : Int → Prop) (grantA : ∀ i≤4*m,ownsA (Aj+Int.ofNat i))
    (grantB : ∀ i≤4*m,ownsB (C+Int.ofNat i) ∧ writeB (C+Int.ofNat i))
    (slotLow : Fin (2*TexOriginalDirectDonorA p h) → Bool)
    (_lowChart : ∀ i≤4*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0)) :
    let gv := texEpochRecordGuidePos hg
    let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let copy := texOriginalDirectEndpointDepositTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr
    let body := texOriginalDirectAViewTable view copy
    let put := fun (w : Fin (TexEpochRecordGuideSize r)) (f : Bool) =>
      stationarySlotWord (if f then (1 : Fin 2) else 0) (stationarySlotOld (by decide : 0<2) w)
    let T := texOriginalDirectDepositLeftPlane gv body slotLow put
    let R := run T c
    let n := 4*m+1
    let x := R n
    let raw := fun w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) =>
      unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gv w)))
    ∀ i≤4*m,stationaryTaggedSlotLast (raw (x.tapeB (C+Int.ofNat i)))=
      (if i=4*m then (1:Fin 2) else 0) := by
  intro gv view copy body put T R n x raw
  let rawCfg := texOriginalFixedGuidePlaneOldProject gv c
  let input := texOriginalDirectAViewConfiguration view rawCfg
  let Q := run copy input
  let plain := run body rawCfg
  have ends (i : Nat) (cap : i≤4*m) :
      texOriginalDirectEndpointBit (input.tapeA (Aj+Int.ofNat i))=(if i=4*m then (1 : Fin 2) else 0) :=
    (texOriginalDirectActualAFieldOrderEndpoint hp (c.tapeA (Aj+Int.ofNat i))).trans (endChart i cap)
  obtain ⟨_,_,_,_,_,words,_,_⟩ :=
    texOriginalDirectEndpointDepositMeasured hp hd hh hr input Aj C m entry atA atB ends
      ownsA ownsB writeB grantA grantB
  have plainEq (t : Nat) : texOriginalDirectAViewConfiguration view (plain t)=Q t :=
    texOriginalDirectAViewRun view copy rawCfg t
  have current (t : Nat) : texOriginalFixedGuidePlaneOldProject gv (R t)=plain t :=
    texOriginalDirectDepositLeftPlaneRun gv body slotLow put c t
  have both (t : Nat) : texOriginalDirectAViewConfiguration view
      (texOriginalFixedGuidePlaneOldProject gv (R t))=Q t :=
    (congrArg (texOriginalDirectAViewConfiguration view) (current t)).trans (plainEq t)
  intro i cap
  let addr := C+Int.ofNat i
  have old : stationarySlotOld gv ((R n).tapeB addr)=(Q n).tapeB addr :=
    congrArg (fun cfg=>cfg.tapeB addr) (both n)
  have eq : raw ((R n).tapeB addr)=
      unitRulerOld hd (unitRulerOld hh (unitRulerOld hr ((Q n).tapeB addr))) :=
    congrArg (fun w=>unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))) old
  change stationaryTaggedSlotLast (raw ((R n).tapeB addr))=_
  rw [eq]
  exact (words i cap).2

end TwoTapes.Physical.Preparation
