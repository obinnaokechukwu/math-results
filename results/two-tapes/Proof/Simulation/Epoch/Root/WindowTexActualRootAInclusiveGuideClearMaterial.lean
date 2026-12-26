module
public import WindowTexActualRootAWriteSweepFoldMaterial
public import WindowTexActualRootAStationaryWriterMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Three actual B-metered pairs clear 6N consecutive cells,
followed by the paid stationary terminal write at the right
endpoint. The additional stroke is necessary for inclusivity. -/
theorem texActualRootAInclusiveGuideClearMaterial {a b : Nat}
    (low high : Fin b→Bool) (put : Fin a→Fin a) (c : Configuration 2 a b)
    (N : Nat) (positive : 0<N) (entry : c.state=0)
    (chart : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ i≤6*N,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i)) :
    let F:=texActualRootAWriteFoldBankMaterial low high put 3
    let V:=texActualRootAStationaryWriterTableMaterial (b:=b) put
    let T:=phaseSpliceTable F.table V F.stop 0
    let seed:=phaseSpliceOldCfg 2 (F.enter c)
    let paid:=6*N+1
    let out:=run T seed paid
    TexEpochMeasuredBankCut T seed paid (phaseSpliceNewMode F.count 1) ownsA ownsB ∧
    out.headA=c.headA+Int.ofNat (6*N) ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    out.tapeA=texActualRootAWritePrefixMaterial put c.tapeA c.headA paid :=by
  intro F V T seed paid out
  let p:=3*(N+N)
  have pEq : p=6*N:=by change 3*(N+N)=6*N; omega
  have paidEq : paid=p+1:=by change 6*N+1=p+1; omega
  let x:=run F.table (F.enter c) p
  let d:=phaseSpliceView (0:Fin 2) x
  obtain ⟨first,xA,xB,xFields⟩:=texActualRootAWriteSweepFoldMaterial low high put c N 3 positive entry chart
    ownsA ownsB writesA (fun i hi=>(grantA i (by omega)).1) grantB (fun i hi=>(grantA i (by omega)).2)
  have dA : d.headA=c.headA+Int.ofNat p:=xA
  have dB : d.headB=c.headB:=xB
  have dTapeB : d.tapeB=c.tapeB:=(xFields p (Nat.le_refl _)).1
  have dTapeA : d.tapeA=texActualRootAWritePrefixMaterial put c.tapeA c.headA p:=(xFields p (Nat.le_refl _)).2
  have atA : ownsA d.headA:=by
    rw [dA,pEq]
    exact (grantA (6*N) (Nat.le_refl _)).1
  have putA : writesA d.headA:=by
    rw [dA,pEq]
    exact (grantA (6*N) (Nat.le_refl _)).2
  have atB : ownsB d.headB:=by
    rw [dB]
    have h:=grantB 0 positive
    change ownsB (c.headB+0) at h
    simpa only [Int.add_zero] using h
  obtain ⟨second,yA,yB,yTapeB,yTapeA,_⟩:=
    texActualRootAStationaryWriterMaterial put d rfl ownsA ownsB writesA atA atB putA
  obtain ⟨cut,last⟩:=texEpochMeasuredBankAppend F.table V (F.enter c) p 1 F.stop 0 1 ownsA ownsB first second (by decide)
  have final : out=phaseSpliceNewCfg F.count (run V d 1):=by
    change run T seed paid=_
    rw [paidEq]
    exact last
  have cutFinal : TexEpochMeasuredBankCut T seed paid (phaseSpliceNewMode F.count 1) ownsA ownsB:=by
    rw [paidEq]
    exact cut
  refine ⟨cutFinal,?_,(congrArg (fun q=>q.headB) final).trans (yB.trans dB),
    (congrArg (fun q=>q.tapeB) final).trans (yTapeB.trans dTapeB),?_⟩
  · rw [final]
    change (run V d 1).headA=_
    rw [yA,dA,pEq]
  · rw [final]
    change (run V d 1).tapeA=_
    rw [yTapeA,dTapeA,dA,texActualRootAWritePrefixAtMaterial,paidEq]
    exact texActualRootAWritePrefixNextMaterial put c.tapeA c.headA p

end TwoTapes.Physical.Preparation
