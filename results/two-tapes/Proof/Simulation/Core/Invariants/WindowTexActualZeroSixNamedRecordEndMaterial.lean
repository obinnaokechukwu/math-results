module
public import WindowTexActualZeroSixBankDefinitionMaterial
public import WindowTexActualZeroDepositRewindClearWholeRecordMaterial
public import WindowTexActualGuidedDepositRecordEndMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualZeroSixNamedRecordEndMaterial {p h b r : Nat}
    (hp : 0<p) (_h0 : 0<h) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (Aj Bc : Int) (a0 : c.headA=Aj) (b0 : c.headB=Bc)
    (slotLow : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (lowChart : ∀ i≤4,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (endChart : ∀ i≤4,stationarySlotPayload (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i))=
      (if i=4 then (1:Fin 2) else 0))
    (ownsA ownsB writeRecord writeHeader : Int→Prop)
    (aLease : ∀ i≤4,ownsA (Aj+Int.ofNat i))
    (bLease : ∀ i≤4,ownsB (Bc+Int.ofNat i) ∧ writeRecord (Bc+Int.ofNat i))
    (zeroGrant : writeHeader Bc) :
    let gr:=texEpochRecordGuidePos hg
    let T:=texActualZeroSixBankMaterial (h:=h) hp hd hh hr hg slotLow
    let R:=run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    let z := R 11
    ∀ i≤4,stationaryTaggedSlotLast (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr (z.tapeB (Bc+Int.ofNat i)))))=
        (if i=4 then (1:Fin 2) else 0) := by
  intro gr T R z
  let view:=texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
  let copy:=texOriginalDirectEndpointDepositTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr
  let body:=texOriginalDirectAViewTable view copy
  let put:=fun (w : Fin (TexEpochRecordGuideSize r)) (f : Bool)=>
    stationarySlotWord (if f then (1:Fin 2) else 0) (stationarySlotOld (by decide : 0<2) w)
  let deposit:=texOriginalDirectDepositLeftPlane gr body slotLow put
  let back:=texActualCoupledRecordRewindMaterial (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) slotLow
  let copyBack:=phaseSpliceTable deposit back (1:Fin 2) (0:Fin 2)
  let clear:=texOriginalLateDirectZeroHeaderTable (a:=2*TexOriginalDirectDonorA p h) hd hr gr
  have park : ownsA Aj := by
    have h := aLease 0 (by decide)
    change ownsA (Aj+0) at h
    rw [Int.add_zero] at h
    exact h
  have atBc : ownsB Bc := by
    have h := (bLease 0 (by decide)).1
    change ownsB (Bc+0) at h
    rw [Int.add_zero] at h
    exact h
  obtain ⟨depFirst,depMode,depA,depB,depVisits,_,_,_,_,_,_⟩ :=
    texActualGuidedDepositWholeRecordMaterial hp hd hh hr hg c Aj Bc 1 entry a0 b0 endChart
      ownsA ownsB writeRecord aLease bLease slotLow lowChart
  let d := run deposit c 5
  let c1 := phaseSpliceView (0:Fin 2) d
  have c1A : c1.tapeA=c.tapeA := (depVisits 5 le_rfl).1
  have low1 (i : Nat) (hi : i≤4) : slotLow (c1.tapeA (Aj+Int.ofNat i))=decide (i=0) := by
    rw [c1A]; exact lowChart i hi
  have retreat := texActualCoupledRecordRewindMeasuredMaterial slotLow c1 rfl Aj Bc 4 depA depB low1
      ownsA ownsB aLease (fun i hi=>(bLease i hi).1)
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst deposit back (1:Fin 2) (0:Fin 2) c 5 depMode depFirst
  let U := run copyBack (phaseSpliceOldCfg 2 c)
  have later (i : Nat) (hi : 0<i) : U (5+i)=phaseSpliceNewCfg 2 (run back c1 i) := by
    have q := post (i-1)
    rw [show i-1+1=i by omega] at q
    exact q
  obtain ⟨rMode,rA,rB,rTapeA,rTapeB,_,_⟩ := retreat 5 le_rfl
  have rs : (run back c1 5).state=1 := rMode.trans (ite_eq_left rfl)
  have ah : (run back c1 5).headA=Aj := by
    change (run back c1 5).headA=Aj+0 at rA
    rw [Int.add_zero] at rA
    exact rA
  have bh : (run back c1 5).headB=Bc := by
    change (run back c1 5).headB=Bc+0 at rB
    rw [Int.add_zero] at rB
    exact rB
  have uEnd : U (5+5)=phaseSpliceNewCfg 2 (run back c1 5) := later 5 (by decide)
  have uFirst (t : Nat) (ht : t<5+5) : (U t).state≠phaseSpliceNewMode 2 (1:Fin 2) := by
    intro eq
    by_cases h : t≤5
    · have before : U t=phaseSpliceOldCfg 2 (run deposit c t) := pre t h
      rw [before] at eq
      have v := congrArg Fin.val eq
      have bound := (run deposit c t).state.isLt
      change (run deposit c t).state.val=3 at v
      omega
    · let i:=t-5
      have q:=later i (by dsimp [i]; omega)
      rw [show 5+i=t by dsimp [i]; omega] at q
      rw [q] at eq
      have state : (run back c1 i).state=1 := Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
      have zero := (retreat i (by dsimp [i]; omega)).1.trans (ite_eq_right (by dsimp [i]; omega))
      rw [zero] at state
      cases state
  have uState : (U (5+5)).state=phaseSpliceNewMode 2 (1:Fin 2) := by
    rw [uEnd]
    change phaseSpliceNewMode 2 (run back c1 5).state=phaseSpliceNewMode 2 (1:Fin 2)
    rw [rs]
  let c2 := phaseSpliceView (0:Fin 2) (U (5+5))
  have c2A : c2.headA=Aj := by change (U (5+5)).headA=_; rw [uEnd]; exact ah
  have c2B : c2.headB=Bc := by change (U (5+5)).headB=_; rw [uEnd]; exact bh
  have c2TapeA : c2.tapeA=c.tapeA := by change (U (5+5)).tapeA=_; rw [uEnd]; exact rTapeA.trans c1A
  have c2TapeB : c2.tapeB=d.tapeB := by change (U (5+5)).tapeB=_; rw [uEnd]; exact rTapeB
  obtain ⟨zeroAt,_,_,_⟩ := texOriginalLateDirectActuallyClearsZeroHeader hd hr gr c2
    rfl ownsA ownsB writeHeader (c2A.symm ▸ park) (c2B.symm ▸ atBc) (c2B.symm ▸ zeroGrant)
  obtain ⟨pre2,post2⟩ := runPhaseSpliceAtFirst copyBack clear (phaseSpliceNewMode 2 (1:Fin 2))
    (0:Fin 2) (phaseSpliceOldCfg 2 c) (5+5) uState uFirst
  have tableEq : phaseSpliceTable copyBack clear (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)=T := rfl
  rw [tableEq] at pre2 post2
  have final : z=phaseSpliceNewCfg 4 (run clear c2 1) := post2 0
  have recordEnd := texActualGuidedDepositRecordEndMaterial hp hd hh hr hg c Aj Bc 1 entry a0 b0 endChart
    ownsA ownsB writeRecord aLease bLease slotLow lowChart
  intro i hi
  rw [final,zeroAt]
  change stationaryTaggedSlotLast (texHeaderBody hd
    (unitRulerOld hr (stationarySlotOld gr (overwrite c2.tapeB c2.headB _ (Bc+Int.ofNat i)))))=_
  by_cases hzero : i=0
  · subst i
    have addrZero : Bc+Int.ofNat 0=c2.headB := by
      change Bc+0=c2.headB
      rw [Int.add_zero,c2B]
    rw [overwrite,ite_eq_left addrZero]
    have field := (texOriginalLateDirectZeroHeaderPutFields hd hr gr (c2.tapeB c2.headB)).2.2.2.1
    change texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr
      (texOriginalLateDirectZeroHeaderPut hd hr gr (c2.tapeB c2.headB))))=
      texHeaderBody hd (unitRulerOld hr (stationarySlotOld gr (c2.tapeB c2.headB))) at field
    rw [field,←addrZero,c2TapeB]
    exact recordEnd 0 (by decide)
  · have different : Bc+Int.ofNat i≠c2.headB := by
      rw [c2B]
      change Bc+(i:Int)≠Bc
      omega
    rw [overwrite,ite_eq_right different,c2TapeB]
    exact recordEnd i hi

end TwoTapes.Physical.Preparation
