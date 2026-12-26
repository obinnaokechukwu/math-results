module
public import WindowTexActualFailedDirectWholeWriterExteriorMaterial
public import WindowTexOriginalLateDirectWritebackPhysicalAView
public import WindowTexOriginalDirectActualAViewRun
public import WindowTexOriginalFixedGuidePlaneOldRun
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualCarrierFailedDirectWriterExteriorMaterial {p b h k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (kPos : 0<k)
    (gr : 0<r) (c : Configuration 6 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (Bp : Int) (s m L : Nat) (sPos : 0<s) (mPos : 0<m)
    (entry : c.state=5) (pose : c.headB=Bp+Int.ofNat s)
    (center : Fin k → Nat)
    (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (shortLo shortHi slotLo : Fin (2*(2*TexChildHeaderAlphabet h)) → Bool)
    (oldHome : Fin (UnitRulerB b) → Bool) (headerLast : Fin (TexOriginalSharedFrameB p b) → Bool)
    (loChart : ∀ i<m,shortLo (stationaryTaggedSlotOld hp (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp (c.tapeA (c.headA+Int.ofNat i))))=decide (i=0))
    (hiChart : ∀ i<m,shortHi (stationaryTaggedSlotOld hp (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp (c.tapeA (c.headA+Int.ofNat i))))=decide (i+1=m))
    (slotGuide : ∀ i<4*m+1,slotLo (stationaryTaggedSlotOld hp (texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp (c.tapeA (c.headA+Int.ofNat i))))=
      decide (i=0))
    (endpoint : ∀ i<4*m+1,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i+1=4*m+1 then (1 : Fin 2) else 0))
    (marked : ∀ j i,i≤4*L→(texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld gr (c.tapeB (c.headB+Int.ofNat i))) j).2=
      decide (i=center j))
    (protectedHome : ∀ i≤s+4*L,oldHome (stationaryTaggedSlotOld hp (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))))))=decide (i=0))
    (realHeader : ∀ i<s,headerLast (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))=decide (i+1=s))
    (ownsA ownsB writeA : Int → Prop)
    (aLease : ∀ i<4*m+1,ownsA (c.headA+Int.ofNat i) ∧ writeA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i))
    (writeStationary : ∀ j i,i<4*m+1 → writeA (c.headB+Int.ofNat (center j-2*m+i))) :
    let view := texOriginalLateDirectWritebackAView (h:=TexChildHeaderAlphabet h) hp
    let n := 4*m+1
    let home := fun w : Fin (TexOriginalSharedFrameB p b)=>oldHome (stationaryTaggedSlotOld hp
      (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))))
    let bill := fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let lane := fun j : Fin k=>texActualDirectSuffixThreePredicateLaneCycleTable
      (fun w=>(texSharedWindowLaneWord hp hd hh hr E w j).2)
      (fun x=>shortLo (stationaryTaggedSlotOld hp x)) (fun x=>shortHi (stationaryTaggedSlotOld hp x))
      (fun x=>slotLo (stationaryTaggedSlotOld hp x))
      (texOriginalSharedRetainedWriteTable (h:=2*(2*TexChildHeaderAlphabet h)) hp hd hh hr E j .right) home headerLast
    let seed := texOriginalFailedDirectSerialCfg (⟨0,kPos⟩ : Fin k) (texOriginalDirectSuffixSourceCfg c)
    let bank := texOriginalFixedGuidePlaneOldTable gr
      (texOriginalDirectAViewTable view (texOriginalFailedDirectSerialTable lane))
    let R := run bank seed
    let total := (List.ofFn bill).sum
    let out := R total
    let addr := fun (j : Fin k) i=>c.headB+Int.ofNat (center j-2*m+i)
    (∀ z,(∀ j i,i<n → z≠addr j i) → out.tapeB z=c.tapeB z) ∧
    ∀ z,home (stationarySlotOld gr (out.tapeB z))=home (stationarySlotOld gr (c.tapeB z)) := by
  intro view n home bill lane seed bank R total out addr
  let rawCfg := texOriginalFixedGuidePlaneOldProject gr c
  let x := texOriginalDirectAViewConfiguration view rawCfg
  let rawSeed := texOriginalFailedDirectSerialCfg (⟨0,kPos⟩ : Fin k) (texOriginalDirectSuffixSourceCfg x)
  let Q := run (texOriginalFailedDirectSerialTable lane) rawSeed
  have endChart (i : Nat) (hi : i<n) :
      stationaryTaggedSlotLast (x.tapeA (x.headA+Int.ofNat i))=
      (if i+1=n then (1:Fin 2) else 0) :=
    (texOriginalLateDirectWritebackAViewFields hp (c.tapeA (c.headA+Int.ofNat i))).1.trans (endpoint i hi)
  obtain ⟨outside,homeHeld⟩ :=
    texActualFailedDirectWholeWriterExteriorMaterial hp hd hh hr E kPos x Bp s m L sPos mPos entry pose center
      left right shortLo shortHi slotLo oldHome headerLast loChart hiChart slotGuide endChart marked protectedHome
      realHeader ownsA ownsB writeA aLease bLease writeStationary
  have same (t : Nat) :
      texOriginalDirectAViewConfiguration view (texOriginalFixedGuidePlaneOldProject gr (R t))=Q t :=
    (congrArg (texOriginalDirectAViewConfiguration view)
      (texOriginalFixedGuidePlaneOldRun gr (texOriginalDirectAViewTable view (texOriginalFailedDirectSerialTable lane)) seed t).1).trans
      (texOriginalDirectAViewRun view (texOriginalFailedDirectSerialTable lane)
        (texOriginalFixedGuidePlaneOldProject gr seed) t)
  have bWord (z : Int) : stationarySlotOld gr (out.tapeB z)=(Q total).tapeB z :=
    congrArg (fun w=>w.tapeB z) (same total)
  have guide (t : Nat) (z : Int) : stationarySlotPayload gr ((R t).tapeB z)=stationarySlotPayload gr (c.tapeB z) :=
    (texOriginalFixedGuidePlaneOldRun gr (texOriginalDirectAViewTable view (texOriginalFailedDirectSerialTable lane)) seed t).2 z
  refine ⟨?_,?_⟩
  · intro z away
    apply (texEpochActualSlotSplit gr).injective
    apply Prod.ext
    · exact (bWord z).trans (outside z away)
    · exact guide total z
  · intro z
    rw [bWord]
    exact homeHeld z

end TwoTapes.Physical.Preparation
