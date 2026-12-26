module
public import WindowPhysicalConservativePhaseSplice
public import WindowTexActualGuidedDepositWholeRecordMaterial
public import WindowTexActualCoupledRecordRewindMaterial
public import WindowTexOriginalLateDirectActuallyClearsZeroHeader
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- At the actually reached zero-child Bc there is no unary shelf.
Deposit the five real columns with a fresh record-left guide, rewind
both heads to the real A low and Bc, then pay one physical token clear.
The child is genuinely prepared for the unit launch. The parent return
instruction is outside every producing record/header write. -/
theorem texActualZeroDepositRewindClearWholeRecordMaterial {p h b r : Nat}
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
    let gr := texEpochRecordGuidePos hg
    let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let copy := texOriginalDirectEndpointDepositTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr
    let body := texOriginalDirectAViewTable view copy
    let put := fun (w : Fin (TexEpochRecordGuideSize r)) (f : Bool) =>
      stationarySlotWord (if f then (1:Fin 2) else 0) (stationarySlotOld (by decide : 0<2) w)
    let deposit := texOriginalDirectDepositLeftPlane gr body slotLow put
    let back := texActualCoupledRecordRewindMaterial slotLow
    let copyBack := phaseSpliceTable deposit back (1:Fin 2) (0:Fin 2)
    let clear := texOriginalLateDirectZeroHeaderTable (a:=2*TexOriginalDirectDonorA p h) hd hr gr
    let T := phaseSpliceTable copyBack clear (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 2)
    let R := run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    let z := R 11
    let done := phaseSpliceNewMode 4 (1:Fin 2)
    (∀ t<11,(R t).state≠done) ∧ z.state=done ∧ z.headA=Aj ∧ z.headB=Bc ∧ z.tapeA=c.tapeA ∧
    texPositiveChildStartInReservedB hd hr (stationarySlotOld gr (z.tapeB Bc))=false ∧
    z.tapeB (Bc-1)=c.tapeB (Bc-1) ∧
    (∀ i≤4,stationaryTaggedSlotData hp (texHeaderBody hd
      (unitRulerOld hr (stationarySlotOld gr (z.tapeB (Bc+Int.ofNat i)))))=
      texActualGuidedDepositDataMaterial hp (c.tapeA (Aj+Int.ofNat i))) ∧
    (∀ t≤11,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    ∀ w,(∀ i≤4,w≠Bc+Int.ofNat i)→z.tapeB w=c.tapeB w := by
  intro gr view copy body put deposit back copyBack clear T R z done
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
  obtain ⟨depFirst,depMode,depA,depB,depVisits,_,_,_,outside,cols,_⟩ :=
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
  obtain ⟨zeroAt,zeroCheck,zeroVisits,_⟩ := texOriginalLateDirectActuallyClearsZeroHeader hd hr gr c2
    rfl ownsA ownsB writeHeader (c2A.symm ▸ park) (c2B.symm ▸ atBc) (c2B.symm ▸ zeroGrant)
  obtain ⟨pre2,post2⟩ := runPhaseSpliceAtFirst copyBack clear (phaseSpliceNewMode 2 (1:Fin 2))
    (0:Fin 2) (phaseSpliceOldCfg 2 c) (5+5) uState uFirst
  have final : z=phaseSpliceNewCfg 4 (run clear c2 1) := post2 0
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht eq
    have h : t≤5+5 := by omega
    have before : R t=phaseSpliceOldCfg 2 (U t) := pre2 t h
    rw [before] at eq
    have val := congrArg Fin.val eq
    have bound := (U t).state.isLt
    change (U t).state.val=5 at val
    omega
  · rw [final,zeroAt]
    rfl
  · rw [final,zeroAt]; exact c2A
  · rw [final,zeroAt]; exact c2B
  · rw [final,zeroAt]; exact c2TapeA
  · rw [final,←c2B]; exact zeroCheck
  · rw [final,zeroAt]
    change overwrite c2.tapeB c2.headB _ (Bc-1)=_
    rw [overwrite,ite_eq_right (by omega),c2TapeB]
    exact outside _ (by intro i hi; change Bc-1≠Bc+(i:Int); omega)
  · intro i hi
    rw [final,zeroAt]
    change stationaryTaggedSlotData hp (texHeaderBody hd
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
      exact cols 0 (by decide)
    · have different : Bc+Int.ofNat i≠c2.headB := by
        rw [c2B]
        change Bc+(i:Int)≠Bc
        omega
      rw [overwrite,ite_eq_right different,c2TapeB]
      exact cols i hi
  · intro t ht
    by_cases a : t≤5+5
    · have before : R t=phaseSpliceOldCfg 2 (U t) := pre2 t a
      rw [before]
      by_cases b : t≤5
      · have beforeCopy : U t=phaseSpliceOldCfg 2 (run deposit c t) := pre t b
        rw [beforeCopy]; exact (depVisits t b).2
      · let j:=t-5
        have v:=later j (by dsimp [j]; omega)
        rw [show 5+j=t by dsimp [j]; omega] at v
        rw [v]
        exact (retreat j (by dsimp [j]; omega)).2.2.2.2.2
    · have endTime : t=11 := by omega
      rw [endTime]
      change ownsA z.headA ∧ ownsB z.headB
      rw [final]
      exact zeroVisits 1 le_rfl
  · intro w exterior
    rw [final,zeroAt]
    change overwrite c2.tapeB c2.headB _ w=c.tapeB w
    have different:w≠c2.headB := by
      intro eq
      apply exterior 0 (by decide)
      change w=Bc+0
      rw [Int.add_zero,←c2B]
      exact eq
    rw [overwrite,ite_eq_right different,c2TapeB]
    exact outside w exterior

end TwoTapes.Physical.Preparation
