module
public import WindowTexOriginalLaterDirectCounterLowActuallyReachesShortHigh
public import WindowTexOriginalDirectActuallyClearsAndAuthorsRecordHigh
public import WindowTexOriginalDirectRecordHighActuallyRewindsToStationaryLeft
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalActualCarrierDirectEndpointWholeSlotStages
public import WindowTexOriginalActualEndpointViewOldFactors

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real successor starts at its painted slot low and the
counter's actual arithmetic low (not short high). Pay the original
counter-high seek, the fresh 4m+2 endpoint author, and measured A
rewind/parent header return. Thus the new direct child starts from
the actual same-frame stationary record source with a freshly
authored endpoint, not the previous child's endpoint. -/
theorem texOriginalLateDirectNextEntryToStationarySource {a b raw ar : Nat}
    (F : TexSlotCounterLens b ar) (low : Fin a → Bool)
    (clear mark : Fin a → Fin a) (read : Fin a → Bool) (old : Fin a → Fin raw)
    (clearRead : ∀ x,read (clear x)=false) (markRead : ∀ x,read (mark x)=true)
    (clearKeep : ∀ x,old (clear x)=old x) (markKeep : ∀ x,old (mark x)=old x)
    (oldLow : Fin raw → Bool) (lowFactors : ∀ w, low w=oldLow (old w))
    (bHome bLast : Fin b → Bool) (shortLo shortHi : Fin ar → Bool)
    (c : Configuration 2 a b) (entry : c.state=0)
    (Aj Bp Bc ALo B0 : Int) (u m s : Nat)
    (up : 0<u) (mp : 0<m) (sp : 0<s)
    (atA : c.headA=Aj) (atB : c.headB=ALo)
    (arithHigh : ALo+Int.ofNat (u-1)=Bc-2)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (arithChart : ∀ i<u,F.hi (c.tapeB (ALo+Int.ofNat i))=decide (i+1=u))
    (shortChart : ∀ i<m,let w:=F.oldWord (c.tapeB (B0+Int.ofNat i))
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m))
    (lowChart : ∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → low (c.tapeA z)=decide (z=Aj))
    (bSpan : Bp≤Bc-2)
    (homeChart : ∀ z,Bp≤z → z≤Bc-2 → bHome (c.tapeB z)=decide (z=Bp))
    (header : ∀ i<s,bLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB grant : Int → Prop)
    (slot : ∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ grant (Aj+Int.ofNat i))
    (arithLease : ∀ i<u,ownsB (ALo+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i))
    (homeLease : ∀ z,Bp≤z → z≤Bc-2 → ownsB z)
    (readLease : ∀ i≤s,ownsB (Bp+Int.ofNat i)) :
    let seek := texOriginalSiblingCounterHighSeek (a:=a) F.hi
    let nav := texSlotKNavTable 4 (fun x _ _=>clear x) (fun w=>shortLo (F.oldWord w)) (fun w=>shortHi (F.oldWord w))
    let finish := texOriginalDirectFinishFreshRecordHigh (b:=b) mark
    let author := phaseSpliceTable nav finish (4:Fin 5) (0:Fin 3)
    let T := phaseSpliceTable seek author (1:Fin 2) (phaseSpliceOldMode 3 (0:Fin 5))
    let R := run T (phaseSpliceOldCfg 8 c)
    let cut := u+(4*m+2)
    let _y := R cut
    let prepared := phaseSpliceNewMode 2 (phaseSpliceNewMode 5 (2:Fin 3))
    let rewind := texOriginalWritebackParkedALeftTable (b:=b) low
    let parent := texDirectSuffixStationaryInletTable (a:=a) bHome bLast
    let inlet := phaseSpliceTable rewind parent (1:Fin 2) (0:Fin 3)
    let startInlet := phaseSpliceOldMode 3 (0:Fin 2)
    let S := phaseSpliceTable T inlet prepared startInlet
    let Q := run S (phaseSpliceOldCfg 5 (phaseSpliceOldCfg 8 c))
    let walk := (4*m+1)+((Bc-2-Bp).toNat+1+s)
    let out := Q (cut+walk)
    let done := phaseSpliceNewMode 10 (phaseSpliceNewMode 2 (2:Fin 3))
    (∀ t<cut+walk,(Q t).state≠done) ∧ out.state=done ∧ out.headA=Aj ∧ out.headB=Bp+Int.ofNat s ∧
    out.tapeB=c.tapeB ∧
    (∀ i≤4*m,read (out.tapeA (Aj+Int.ofNat i))=decide (i=4*m)) ∧
    (∀ z,old (out.tapeA z)=old (c.tapeA z)) ∧
    ∀ t≤cut+walk,ownsA (Q t).headA ∧ ownsB (Q t).headB := by
  intro seek nav finish author T R cut y prepared rewind parent inlet startInlet S Q walk out done
  have parked : ownsA c.headA := by
    rw [atA]
    have held : ownsA (Aj+Int.ofNat 0) := (slot 0 (Nat.zero_le _)).1
    rw [show Aj+Int.ofNat 0=Aj from Int.add_zero _] at held
    exact held
  have high : c.headB+Int.ofNat (u-1)=Bc-2 := atB.symm ▸ arithHigh
  have arChart (i : Nat) (hi : i<u) : F.hi (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=u) := by rw [atB]; exact arithChart i hi
  have arLease (i : Nat) (hi : i<u) : ownsB (c.headB+Int.ofNat i) := by rw [atB]; exact arithLease i hi
  have first := texOriginalLaterDirectCounterLowActuallyReachesShortHigh F c entry u up (Bc-2)
    high arChart ownsA ownsB parked arLease
  let x : Configuration 5 a b := ⟨0,c.tapeA,c.tapeB,Aj,Bc-2⟩
  have shortStart : x.headB=texSlotKNavAnchor B0 m 0 := shortHigh.symm
  obtain ⟨localFirst,localMode,localA,localB,localBHold,localMarks,kept,_,localVisits⟩ :=
    texOriginalDirectActuallyClearsAndAuthorsRecordHigh clear mark read old clearRead markRead clearKeep markKeep
      (fun w=>shortLo (F.oldWord w)) (fun w=>shortHi (F.oldWord w)) x B0 m mp rfl shortStart shortChart
      ownsA ownsB grant slot shortLease
  have firstStop : run seek c u=⟨1,c.tapeA,c.tapeB,c.headA,Bc-2⟩ := first.2.1
  have hit : (run seek c u).state=1 := congrArg Configuration.state firstStop
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst seek author (1:Fin 2) (phaseSpliceOldMode 3 (0:Fin 5)) c u hit first.1
  have init : phaseSpliceView (phaseSpliceOldMode 3 (0:Fin 5)) (run seek c u)=phaseSpliceOldCfg 3 x := by
    rw [firstStop,atA]
    rfl
  have after (i : Nat) (hi : 0<i) : R (u+i)=phaseSpliceNewCfg 2 (run author (phaseSpliceOldCfg 3 x) i) := by
    have z := post (i-1)
    rw [show i-1+1=i by omega,init] at z
    exact z
  have preR (t : Nat) (cap : t≤u) : R t=phaseSpliceOldCfg 8 (run seek c t) := pre t cap
  have yEq : y=phaseSpliceNewCfg 2 (run author (phaseSpliceOldCfg 3 x) (4*m+2)) :=
    after (4*m+2) (by omega)
  have yFirst (t : Nat) (cap : t<cut) : (R t).state≠prepared := by
    intro eq
    by_cases oldTime : t≤u
    · rw [preR t oldTime] at eq
      have val := congrArg Fin.val eq
      have bound := (run seek c t).state.isLt
      change (run seek c t).state.val=2+7 at val
      omega
    · let i := t-u
      have time : u+i=t := by dsimp [i]; omega
      have z := after i (by dsimp [i]; omega)
      rw [time] at z
      rw [z] at eq
      exact localFirst i (by dsimp [i,cut] at *; omega)
        (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  have yState : y.state=prepared := by
    have localMode' : (run author (phaseSpliceOldCfg 3 x) (4*m+2)).state=phaseSpliceNewMode 5 (2:Fin 3) := localMode
    rw [yEq]
    exact congrArg (phaseSpliceNewMode 2) localMode'
  have yA : y.headA=Aj+Int.ofNat (4*m) := by rw [yEq]; exact localA
  have yB : y.headB=Bc-2 := by rw [yEq]; exact localB.trans shortHigh
  have yTapeB : y.tapeB=c.tapeB := by rw [yEq]; exact localBHold
  have yOld (z : Int) : old (y.tapeA z)=old (c.tapeA z) := by rw [yEq]; exact kept z
  have yMarks (i : Nat) (cap : i≤4*m) : read (y.tapeA (Aj+Int.ofNat i))=decide (i=4*m) := by rw [yEq]; exact localMarks i cap
  let localSeed := phaseSpliceView (0:Fin 2) y
  have aChart (z : Int) (lo : Aj≤z) (hi : z≤Aj+Int.ofNat (4*m)) : low (localSeed.tapeA z)=decide (z=Aj) := by
    change low (y.tapeA z)=_
    rw [lowFactors,yOld,←lowFactors]
    exact lowChart z lo hi
  have aLease (z : Int) (lo : Aj≤z) (hi : z≤Aj+Int.ofNat (4*m)) : ownsA z := by
    let i := (z-Aj).toNat
    have cast : Int.ofNat i=z-Aj := Int.toNat_of_nonneg (by omega)
    have cap : Int.ofNat i≤Int.ofNat (4*m) := by rw [cast]; omega
    have eq : z=Aj+Int.ofNat i := by rw [cast]; omega
    rw [eq]; exact (slot i (Int.ofNat_le.mp cap)).1
  have bChart (z : Int) (lo : Bp≤z) (hi : z≤Bc-2) : bHome (localSeed.tapeB z)=decide (z=Bp) := by
    change bHome (y.tapeB z)=_
    rw [yTapeB]
    exact homeChart z lo hi
  have hChart (i : Nat) (cap : i<s) : bLast (localSeed.tapeB (Bp+Int.ofNat i))=decide (i+1=s) := by
    change bLast (y.tapeB (Bp+Int.ofNat i))=_
    rw [yTapeB]
    exact header i cap
  have returned := texOriginalDirectRecordHighActuallyRewindsToStationaryLeft low bHome bLast localSeed
    rfl Aj Bp (Bc-2) m s sp yA yB bSpan aChart bChart hChart ownsA ownsB aLease homeLease readLease
  have returnedStop : run inlet (phaseSpliceOldCfg 3 localSeed) walk=
      ⟨phaseSpliceNewMode 2 (2:Fin 3),localSeed.tapeA,localSeed.tapeB,Aj,Bp+Int.ofNat s⟩ := returned.2.1
  obtain ⟨pre2,post2⟩ := runPhaseSpliceAtFirst T inlet prepared startInlet (phaseSpliceOldCfg 8 c)
    cut yState yFirst
  have preQ (t : Nat) (cap : t≤cut) : Q t=phaseSpliceOldCfg 5 (R t) := pre2 t cap
  have init2 : phaseSpliceView startInlet y=phaseSpliceOldCfg 3 localSeed := rfl
  have later (i : Nat) (hi : 0<i) : Q (cut+i)=phaseSpliceNewCfg 10 (run inlet (phaseSpliceOldCfg 3 localSeed) i) := by
    have q := post2 (i-1)
    rw [show i-1+1=i by omega,init2] at q
    exact q
  have outEq : out=⟨done,y.tapeA,c.tapeB,Aj,Bp+Int.ofNat s⟩ := by
    have eq := later walk (by dsimp [walk]; omega)
    rw [returnedStop] at eq
    change out=⟨done,y.tapeA,y.tapeB,Aj,Bp+Int.ofNat s⟩ at eq
    rw [yTapeB] at eq
    exact eq
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t cap eq
    by_cases h : t≤cut
    · rw [preQ t h] at eq
      have val := congrArg Fin.val eq
      have bound := (R t).state.isLt
      change (R t).state.val=10+4 at val
      omega
    · let i := t-cut
      have time : cut+i=t := by dsimp [i]; omega
      have q := later i (by dsimp [i]; omega)
      rw [time] at q
      rw [q] at eq
      exact returned.1 i (by dsimp [i]; omega) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  · rw [outEq]
  · rw [outEq]
  · rw [outEq]
  · rw [outEq]
  · intro i cap
    rw [outEq]; exact yMarks i cap
  · intro z
    rw [outEq]; exact yOld z
  · intro t cap
    by_cases h : t≤cut
    · rw [preQ t h]
      change ownsA (R t).headA ∧ ownsB (R t).headB
      by_cases h' : t≤u
      · rw [preR t h']
        exact first.2.2 t h'
      · let i := t-u
        have time : u+i=t := by dsimp [i]; omega
        have q := after i (by dsimp [i]; omega)
        rw [time] at q
        rw [q]
        exact localVisits i (by dsimp [i,cut] at *; omega)
    · let i := t-cut
      have time : cut+i=t := by dsimp [i]; omega
      have q := later i (by dsimp [i]; omega)
      rw [time] at q
      rw [q]
      exact returned.2.2 i (by dsimp [i]; omega)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One actual next-sibling physical segment. Begin where the real
increment/nonlast branch leaves the two heads: the next painted A
slot low and the arithmetic low. The paid counter-high seek and fresh
endpoint author run before the selected record staging, on the same
physical words. The old slot and short ruler survive the author by
their literal field projections. -/
theorem texOriginalActualLateDirectNextEntryStages {p h b k g r ar : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p ≃ TexOriginalLogicalRecord k g) (kp : 0<k) (gr : 0<r)
    (F : TexSlotCounterLens (r*TexOriginalSharedFrameB p b) ar)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (entry : c.state=0)
    (Aj Bp Bc ALo B0 : Int) (u m s L : Nat)
    (up : 0<u) (mp : 0<m) (sp : 0<s)
    (atA : c.headA=Aj) (atB : c.headB=ALo)
    (arithHigh : ALo+Int.ofNat (u-1)=Bc-2)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (arithChart : ∀ i<u,F.hi (c.tapeB (ALo+Int.ofNat i))=decide (i+1=u))
    (shortLoB shortHiB : Fin ar → Bool)
    (shortChart : ∀ i<m,let w:=F.oldWord (c.tapeB (B0+Int.ofNat i))
      shortLoB w=decide (i=0) ∧ shortHiB w=decide (i+1=m))
    (center : Fin k → Nat) (left : ∀ j,2*m≤center j) (right : ∀ j,center j+2*m≤4*L)
    (shortLo shortHi slotLo : Fin (2*TexChildHeaderAlphabet h) → Bool)
    (home headerLast : Fin (TexOriginalSharedFrameB p b) → Bool)
    (bSpan : Bp≤Bc-2)
    (homeCorridor : ∀ z,Bp≤z → z≤Bc-2 → home (stationarySlotOld gr (c.tapeB z))=decide (z=Bp))
    (homeChart : ∀ i≤s+4*L,home (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))=decide (i=0))
    (header : ∀ i<s,headerLast (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat i)))=decide (i+1=s))
    (loChart : ∀ i<m,shortLo (stationaryTaggedSlotOld hp
      (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2)
        (c.tapeA (Aj+Int.ofNat i)))))=decide (i=0))
    (hiChart : ∀ i<m,shortHi (stationaryTaggedSlotOld hp
      (texOriginalDirectOldAFieldOrder hp (stationarySlotOld (by decide : 0<2)
        (c.tapeA (Aj+Int.ofNat i)))))=decide (i+1=m))
    (slotGuide : ∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → slotLo
      (stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp
        (stationarySlotOld (by decide : 0<2) (c.tapeA z))))=decide (z=Aj))
    (marked : ∀ j i,i≤4*L → (texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld gr (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j))
    (ownsA ownsB writeA : Int → Prop)
    (slot : ∀ i≤4*m,ownsA (Aj+Int.ofNat i) ∧ writeA (Aj+Int.ofNat i))
    (arithLease : ∀ i<u,ownsB (ALo+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i))
    (homeLease : ∀ z,Bp≤z → z≤Bc-2 → ownsB z)
    (readLease : ∀ i≤s,ownsB (Bp+Int.ofNat i))
    (bLease : ∀ i≤s+4*L,ownsB (Bp+Int.ofNat i)) :
    let old := stationarySlotOld (h:=TexOriginalDirectDonorA p h) (by decide : 0<2)
    let clear := fun w=>stationarySlotWord (0:Fin 2) (old w)
    let mark := fun w=>stationarySlotWord (1:Fin 2) (old w)
    let _read := fun (w : Fin (2*TexOriginalDirectDonorA p h))=>decide (stationarySlotPayload (by decide : 0<2) w=(1:Fin 2))
    let oldLow := fun w=>slotLo (stationaryTaggedSlotOld hp (texOriginalDirectOldAFieldOrder hp w))
    let low := fun w=>oldLow (old w)
    let bHome := fun w=>home (stationarySlotOld gr w)
    let bLast := fun w=>headerLast (stationarySlotOld gr w)
    let seek := texOriginalSiblingCounterHighSeek (a:=2*TexOriginalDirectDonorA p h) F.hi
    let nav := texSlotKNavTable 4 (fun x _ _=>clear x) (fun w=>shortLoB (F.oldWord w)) (fun w=>shortHiB (F.oldWord w))
    let finish := texOriginalDirectFinishFreshRecordHigh (b:=r*TexOriginalSharedFrameB p b) mark
    let author := phaseSpliceTable nav finish (4:Fin 5) (0:Fin 3)
    let T := phaseSpliceTable seek author (1:Fin 2) (phaseSpliceOldMode 3 (0:Fin 5))
    let prepared := phaseSpliceNewMode 2 (phaseSpliceNewMode 5 (2:Fin 3))
    let rewind := texOriginalWritebackParkedALeftTable (b:=r*TexOriginalSharedFrameB p b) low
    let parent := texDirectSuffixStationaryInletTable (a:=2*TexOriginalDirectDonorA p h) bHome bLast
    let inlet := phaseSpliceTable rewind parent (1:Fin 2) (0:Fin 3)
    let S := phaseSpliceTable T inlet prepared (phaseSpliceOldMode 3 (0:Fin 2))
    let seed := phaseSpliceOldCfg 5 (phaseSpliceOldCfg 8 c)
    let cut := (u+(4*m+2))+((4*m+1)+((Bc-2-Bp).toNat+1+s))
    let done := phaseSpliceNewMode 10 (phaseSpliceNewMode 2 (2:Fin 3))
    let y := run S seed cut
    let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let lane := fun j : Fin k=>texActualDirectSuffixThreePredicateLaneCycleTable
      (fun w=>(texSharedWindowLaneWord hp hd hh hr E w j).2)
      (fun x=>shortLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (fun x=>shortHi (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (fun x=>slotLo (stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld x)))
      (texOriginalDirectEndpointSelectedStageTable hp hd hh hr E j) home headerLast
    let bank := texOriginalFixedGuidePlaneOldTable gr (texOriginalDirectAViewTable view (texOriginalFailedDirectSerialTable lane))
    let z0 : Configuration 6 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b) :=
      phaseSpliceView (5:Fin 6) y
    let localSeed := texOriginalFailedDirectSerialCfg (⟨0,kp⟩:Fin k) (texOriginalDirectSuffixSourceCfg z0)
    let stageStart := localSeed.state
    let V := phaseSpliceTable S bank done stageStart
    let R := run V (phaseSpliceOldCfg (11*k+1) seed)
    let n := 4*m+1
    let bill := fun j : Fin k=>center j+1+4*m+n+n+(s+center j+2*m+1+s)
    let total := (List.ofFn bill).sum
    let out := R (cut+total)
    let exit := phaseSpliceNewMode 15 (Fin.last (11*k))
    (∀ t<cut+total,(R t).state≠exit) ∧
    out.state=exit ∧ out.headA=Aj ∧ out.headB=Bp+Int.ofNat s ∧ out.tapeB=c.tapeB ∧
    (∀ j i,i<n → E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld (view (out.tapeA (Aj+Int.ofNat i))))) j=
      texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld gr (c.tapeB ((Bp+Int.ofNat s)+Int.ofNat (center j-2*m+i)))) j) ∧
    (∀ z,stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (view (out.tapeA z)))=
      stationaryTaggedSlotOld hp (texOriginalDirectEndpointOld (view (c.tapeA z)))) ∧
    (∀ i<n,stationarySlotPayload (by decide : 0<2) (out.tapeA (Aj+Int.ofNat i))=(if i+1=n then 1 else 0)) ∧
    ∀ t≤cut+total,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro old clear mark read oldLow low bHome bLast seek nav finish author T prepared rewind parent inlet S seed cut done y
    view lane bank z0 localSeed stageStart V R n bill total out exit
  have clearRead (w) : read (clear w)=false := by
    dsimp [read,clear]
    rw [stationarySlotPayload_word]
    decide
  have markRead (w) : read (mark w)=true := by
    dsimp [read,mark]
    rw [stationarySlotPayload_word]
    decide
  have clearKeep (w) : old (clear w)=old w := stationarySlotOld_word (by decide : 0<2) _ _
  have markKeep (w) : old (mark w)=old w := stationarySlotOld_word (by decide : 0<2) _ _
  obtain ⟨first,st,ha,hb,B,ends,kept,visits⟩ :=
    texOriginalLateDirectNextEntryToStationarySource F low clear mark read old clearRead markRead clearKeep markKeep
      oldLow (fun _=>rfl) bHome bLast shortLoB shortHiB c entry Aj Bp Bc ALo B0 u m s up mp sp atA atB
      arithHigh shortHigh arithChart shortChart slotGuide bSpan homeCorridor header ownsA ownsB writeA slot
      arithLease shortLease homeLease readLease
  have za : z0.headA=Aj := ha
  have zb : z0.headB=Bp+Int.ofNat s := hb
  have zB : z0.tapeB=c.tapeB := B
  have preserved (z : Int) : texOriginalDirectEndpointOld (view (z0.tapeA z))=
      texOriginalDirectEndpointOld (view (c.tapeA z)) := by
    rw [texOriginalActualEndpointViewOldFactors,texOriginalActualEndpointViewOldFactors]
    exact congrArg (texOriginalDirectOldAFieldOrder hp) (kept z)
  have lowZ (i : Nat) (hi : i<m) : shortLo (stationaryTaggedSlotOld hp
      (texOriginalDirectEndpointOld (view (z0.tapeA (z0.headA+Int.ofNat i)))))=decide (i=0) := by
    rw [za,preserved,texOriginalActualEndpointViewOldFactors]
    exact loChart i hi
  have highZ (i : Nat) (hi : i<m) : shortHi (stationaryTaggedSlotOld hp
      (texOriginalDirectEndpointOld (view (z0.tapeA (z0.headA+Int.ofNat i)))))=decide (i+1=m) := by
    rw [za,preserved,texOriginalActualEndpointViewOldFactors]
    exact hiChart i hi
  have slotZ (i : Nat) (hi : i<4*m+1) : slotLo (stationaryTaggedSlotOld hp
      (texOriginalDirectEndpointOld (view (z0.tapeA (z0.headA+Int.ofNat i)))))=decide (i=0) := by
    rw [za,preserved,texOriginalActualEndpointViewOldFactors]
    have lo : Aj≤Aj+Int.ofNat i := by
      have nn : (0:Int)≤(i:Int) := Int.natCast_nonneg i
      change Aj≤Aj+(i:Int)
      omega
    have hi' : Aj+Int.ofNat i≤Aj+Int.ofNat (4*m) := by
      have cast : (i:Int)≤((4*m:Nat):Int) := Int.ofNat_le.mpr (by omega : i≤4*m)
      change Aj+(i:Int)≤Aj+((4*m:Nat):Int)
      omega
    have same : (Aj+Int.ofNat i=Aj) ↔ i=0 := by
      change (Aj+(i:Int)=Aj) ↔ i=0
      omega
    simpa only [same] using slotGuide (Aj+Int.ofNat i) lo hi'
  have endZ (i : Nat) (hi : i<4*m+1) : stationarySlotPayload (by decide : 0<2)
      (z0.tapeA (z0.headA+Int.ofNat i))=(if i+1=4*m+1 then (1:Fin 2) else 0) := by
    rw [za]
    have q := ends i (by omega)
    change decide (stationarySlotPayload (by decide : 0<2) (z0.tapeA (Aj+Int.ofNat i))=(1:Fin 2))=decide (i=4*m) at q
    by_cases h : i=4*m
    · have yes := of_decide_eq_true (q.trans (decide_eq_true h))
      simpa [h] using yes
    · have no := of_decide_eq_false (q.trans (decide_eq_false h))
      apply Fin.ext
      have bound := (stationarySlotPayload (by decide : 0<2) (z0.tapeA (Aj+Int.ofNat i))).isLt
      have neq : (stationarySlotPayload (by decide : 0<2) (z0.tapeA (Aj+Int.ofNat i))).val≠1 :=
        fun e=>no (Fin.ext e)
      simp only [ite_eq_right (show ¬ i+1=4*m+1 by omega)]
      omega
  have markZ (j : Fin k) (i : Nat) (hi : i≤4*L) :
      (texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld gr (z0.tapeB (z0.headB+Int.ofNat i))) j).2=decide (i=center j) := by
    rw [zb,zB]
    exact marked j i hi
  have homeZ (i : Nat) (hi : i≤s+4*L) : home (stationarySlotOld gr (z0.tapeB (Bp+Int.ofNat i)))=decide (i=0) := by
    rw [zB]
    exact homeChart i hi
  have headerZ (i : Nat) (hi : i<s) : headerLast (stationarySlotOld gr (z0.tapeB (Bp+Int.ofNat i)))=decide (i+1=s) := by
    rw [zB]
    exact header i hi
  have slotLease (i : Nat) (hi : i<4*m+1) : ownsA (z0.headA+Int.ofNat i) ∧ writeA (z0.headA+Int.ofNat i) := by
    rw [za]
    exact slot i (by omega)
  obtain ⟨proper,seen,allB,endMode,endA,endB,Bheld,copied,oldHeld,_,endHeld⟩ :=
    texOriginalActualCarrierDirectEndpointWholeSlotStages hp hd hh hr E kp gr z0 Bp s m L sp mp
      rfl zb center left right shortLo shortHi slotLo home headerLast lowZ highZ slotZ endZ
      markZ homeZ headerZ ownsA ownsB writeA slotLease bLease
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst S bank done stageStart seed cut st first
  have atStart : phaseSpliceView stageStart (run S seed cut)=localSeed := rfl
  have before (t : Nat) (ht : t≤cut) : R t=phaseSpliceOldCfg (11*k+1) (run S seed t) := pre t ht
  have localFirst : ∀ t<total,(run bank localSeed t).state.val<11*k := proper
  have localSeen : ∀ t≤total,ownsA (run bank localSeed t).headA ∧ ownsB (run bank localSeed t).headB := seen
  have later (i : Nat) (hi : 0<i) : R (cut+i)=phaseSpliceNewCfg 15 (run bank localSeed i) := by
    have q := post (i-1)
    rw [show i-1+1=i by omega,atStart] at q
    exact q
  have totalPos : 0<total := by
    by_contra h
    have zero : total=0 := by omega
    have s0 : (run bank localSeed total).state.val=5 := by rw [zero]; rfl
    rw [endMode] at s0
    omega
  have outEq : out=phaseSpliceNewCfg 15 (run bank localSeed total) := later total totalPos
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht eq
    by_cases h : t≤cut
    · rw [before t h] at eq
      have v := congrArg Fin.val eq
      have bound := (run S seed t).state.isLt
      change (run S seed t).state.val=15+11*k at v
      omega
    · let i:=t-cut
      have time : cut+i=t := by dsimp [i]; omega
      have q := later i (by dsimp [i]; omega)
      rw [time] at q
      rw [q] at eq
      have v := congrArg Fin.val eq
      change 15+(run bank localSeed i).state.val=15+11*k at v
      have iCap : i<total := by dsimp [i]; omega
      have bound := localFirst i iCap
      omega
  · rw [outEq]
    apply Fin.ext
    change 15+(run bank localSeed total).state.val=15+11*k
    rw [endMode]
  · rw [outEq]
    exact endA.trans za
  · rw [outEq]
    exact endB.trans zb
  · rw [outEq]
    exact Bheld.trans zB
  · intro j i hi
    rw [outEq]
    have q := copied j i hi
    change E (stationaryTaggedSlotData hp (texOriginalDirectEndpointOld
      (view ((run bank localSeed total).tapeA (z0.headA+Int.ofNat i))))) j=
      texSharedWindowLaneWord hp hd hh hr E
        (stationarySlotOld gr (z0.tapeB (z0.headB+Int.ofNat (center j-2*m+i)))) j at q
    rw [za,zb,zB] at q
    exact q
  · intro z
    rw [outEq]
    exact (oldHeld z).trans (congrArg (stationaryTaggedSlotOld hp) (preserved z))
  · intro i hi
    rw [outEq]
    have q:=endHeld i hi
    change stationarySlotPayload (by decide : 0<2)
      ((run bank localSeed total).tapeA (z0.headA+Int.ofNat i))=(if i+1=n then 1 else 0) at q
    rw [za] at q
    exact q
  · intro t ht
    by_cases h : t≤cut
    · rw [before t h]
      exact visits t h
    · let i:=t-cut
      have time : cut+i=t := by dsimp [i]; omega
      have q := later i (by dsimp [i]; omega)
      rw [time] at q
      rw [q]
      exact localSeen i (by dsimp [i]; omega)

end TwoTapes.Physical.Preparation
