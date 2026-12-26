module
public import WindowTexOriginalActualShiftPrefixStep
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Complete actual fixed all-lane physical shift, after the
real all-fit pass. The previous physical output is the sole
input to the next lane. All fields in the final shifted chart
come from actual selected deposits. -/
theorem texOriginalActualAllSuccessfulShiftMeasured {p a b k g r : Nat} (hk : 0<k)
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow shortHigh : Fin (TexActualSuccessShiftA p a)→Bool)
    (parentRight highB lowB : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)→Bool)
    (lowOld : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→slotLow x=slotLow y)
    (highOld : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→shortHigh x=shortHigh y)
    (lowRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→slotLow x=slotLow y)
    (highRaw : ∀ x y,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) x)=texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) y)→shortHigh x=shortHigh y)
    (rightControl : ∀ x y,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) x)=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) y)→parentRight x=parentRight y)
    (base : Configuration 73 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (Aj W Bc : Int) (m n K : Nat) (used : Fin k→Nat) (mp : 0<m) (fit : ∀ lane,used lane≤m)
    (np : 10≤n) (Kp : 8≤K) (layout : Bc=W+Int.ofNat ((n+2)*m))
    (entry : base.state=0) (atA : base.headA=Aj) (atB : base.headB=W+Int.ofNat (6*m))
    (prefixChart : ∀ lane : Fin k,∀ i<m,let w:=base.tapeA (Aj+Int.ofNat i); (texEpochIncomingSlotDatum hp E w lane).2=decide (i<used lane) ∧ shortHigh w=decide (i+1=m))
    (lowChart : ∀ i≤7*m,slotLow (base.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (bChart : ∀ i<m,let y:=base.tapeB (signedRulerAddress (Bc-2) .left i); highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (zeroOutside : ∀ lane : Fin k,∀ z,W+Int.ofNat (6*m)<z→z≤Bc-2 →texEpochLaneGuideRead D hg (base.tapeB z) lane.castSucc=false)
    (rightChart : ∀ z,W≤z→z≤Bc-1 →parentRight (base.tapeB z)=decide (z=Bc-1))
    (wallChart : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (base.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (leftChart : ∀ z,W≤z→z≤W+Int.ofNat (6*m)→texEpochRecordLeftRead hg (base.tapeB z)=decide (z=W))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (base.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (ownsA ownsB writesA writesB : Int→Prop)
    (wholeLease : ∀ i<K*m,ownsA (Aj+Int.ofNat i))
    (emitGrant : ∀ i<m,writesA (Aj+Int.ofNat i))
    (stageGrant : ∀ i≤6*m,writesA (Aj+Int.ofNat (m+i)))
    (bLease : ∀ z,W≤z→z≤Bc-1 → ownsB z)
    (wGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let T:=texOriginalActualAllSuccessfulShiftTable hk hp hd hh hr hg D E slotLow shortHigh parentRight highB lowB
    let cost:=fun j : Fin k=>texOriginalActualSuccessfulShiftLanePaid W Bc m (used j)
    let paid:=texActualLaneClockMaterial cost k
    let R:=run T (texActualFixedLanePrefixSeedMaterial base (k-1))
    let y:=R paid
    (∀ t<paid,(R t).state≠texOriginalActualAllSuccessfulShiftStop k) ∧
    y.state=texOriginalActualAllSuccessfulShiftStop k ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) ∧ paid≤k*((2*n+82)*m) ∧
    TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used base k (phaseSpliceView (0:Fin 73) y) := by
  intro T cost paid R y
  let banks:=fun j : Fin k=>texOriginalActualSuccessfulShiftLaneTable hp hd hh hr hg D E j slotLow shortHigh parentRight highB lowB
  let start:=texActualLaneStartMaterial banks (0:Fin 73) cost base
  have causal : ∀ j≤k,TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used base j (start j) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact texOriginalActualShiftPrefixInitial hp hd hh hr hg hA D E Aj W m used base entry atA atB
    | succ j ih =>
      intro hj
      have lt:j<k:=by omega
      let lane : Fin k:=⟨j,lt⟩
      obtain ⟨_,_,_,next⟩:=texOriginalActualShiftPrefixStep hp hd hh hr hg hA D E lane slotLow shortHigh parentRight highB lowB
        lowOld highOld lowRaw highRaw rightControl base (start j) Aj W Bc m n K used mp (fit lane) np Kp layout (ih (by omega))
        (prefixChart lane) lowChart bChart (zeroOutside lane) rightChart wallChart leftChart savedLeft
        ownsA ownsB writesA writesB wholeLease emitGrant stageGrant bLease wGrant
      change TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used base (j+1) (texActualLaneStartMaterial banks 0 cost base (j+1))
      rw [texActualLaneStartMaterial,dite_eq_left lt]
      exact next
  have each := fun j : Fin k=>texOriginalActualShiftPrefixStep hp hd hh hr hg hA D E j slotLow shortHigh parentRight highB lowB
      lowOld highOld lowRaw highRaw rightControl base (start j.val) Aj W Bc m n K used mp (fit j) np Kp layout (causal j.val j.isLt.le)
      (prefixChart j) lowChart bChart (zeroOutside j) rightChart wallChart leftChart savedLeft
      ownsA ownsB writesA writesB wholeLease emitGrant stageGrant bLease wGrant
  have positive : ∀ j,0<cost j:=by intro j; dsimp [cost,texOriginalActualSuccessfulShiftLanePaid]; omega
  have measured : ∀ j : Fin k,
      let Q:=run (banks j) (start j.val)
      ((Q (cost j)).state=texOriginalActualSuccessfulShiftLaneStop∨(Q (cost j)).state=texOriginalActualSuccessfulShiftLaneStop) ∧
      (∀ t<cost j,(Q t).state≠texOriginalActualSuccessfulShiftLaneStop∧(Q t).state≠texOriginalActualSuccessfulShiftLaneStop) ∧
      (∀ t≤cost j,ownsA (Q t).headA∧ownsB (Q t).headB) := by
    intro j Q
    obtain ⟨bank,mode,_,_⟩:=each j
    refine ⟨Or.inl mode,?_,bank.visits⟩
    intro t ht
    have early:=bank.first t ht
    rw [mode] at early
    exact ⟨early,early⟩
  have lastLt:k-1<k:=by omega
  have nEq:k-1+1=k:=by omega
  let j : Fin k:=⟨k-1,lastLt⟩
  obtain ⟨pose,term,early,visits⟩:=texActualFixedLanePrefixMeasuredMaterial banks texOriginalActualSuccessfulShiftLaneStop
    texOriginalActualSuccessfulShiftLaneStop (0:Fin 73) cost positive base ownsA ownsB measured (k-1) lastLt
  let out:=run (banks j) (start j.val) (cost j)
  have clockEq : texActualLaneClockMaterial cost k=texActualLaneClockMaterial cost (k-1+1) :=
    congrArg (texActualLaneClockMaterial cost) nEq.symm
  have endExact : y=phaseSpliceNewCfg (73*(k-1)) out := by
    change run T (texActualFixedLanePrefixSeedMaterial base (k-1)) (texActualLaneClockMaterial cost k)=_
    rw [clockEq]
    exact pose
  have endChart : TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used base (k-1+1)
      (phaseSpliceView (0:Fin 73) out) := (each j).2.2.2
  have finalChart : TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used base k
      (phaseSpliceView (0:Fin 73) out) :=
    (congrArg (fun d : Nat=>TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used base d
      (phaseSpliceView (0:Fin 73) out)) nEq).mp endChart
  have bound : ∀ u≤k,texActualLaneClockMaterial cost u≤u*((2*n+82)*m) := by
    intro u
    induction u with
    | zero => intro _; simp [texActualLaneClockMaterial]
    | succ u ih =>
      intro ul
      have lt:u<k:=by omega
      have h:cost ⟨u,lt⟩≤(2*n+82)*m:=(each ⟨u,lt⟩).2.2.1
      have old:=ih (by omega)
      rw [texActualLaneClockMaterial,dite_eq_left lt,Nat.succ_mul]
      omega
  refine ⟨?_,?_,?_,bound k le_rfl,?_⟩
  · intro t ht
    exact (early t (by rw [nEq]; exact ht)).1
  · rw [endExact]
    exact congrArg (phaseSpliceNewMode (73*(k-1))) (each j).2.1
  · intro t ht; exact visits t (by rw [nEq]; exact ht)
  · rw [endExact]
    change TexOriginalActualShiftPrefixChart hp hd hh hr hg hA D E Aj W m used base k (phaseSpliceView (0:Fin 73) out)
    exact finalChart

end TwoTapes.Physical.Preparation
