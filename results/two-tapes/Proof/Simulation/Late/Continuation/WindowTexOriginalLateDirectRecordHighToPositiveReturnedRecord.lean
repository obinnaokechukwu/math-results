module
public import WindowTexOriginalWritebackActualBothHomes
public import WindowPhysicalReadOnlyBankAppend
public import WindowTexParentBIngressTwoControls
public import WindowUnaryBHeaderExit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual positive late-return record inlet. A reanchors to the
physically preserved selected-slot low; two genuine B echo rows
return to Bc and the regionally retained child e-header determines
the paid C boundary. The parent A donor is not read. -/
theorem texOriginalLateDirectRecordHighToPositiveReturnedRecord {a b : Nat}
    (slotLow : Fin a → Bool)
    (lastB : Fin b → Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (Aj Bc : Int)
    (m e : Nat) (positive : 0<e)
    (atA : c.headA=Aj+Int.ofNat (4*m)) (atB : c.headB=Bc-2)
    (lowChart : ∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → slotLow (c.tapeA z)=decide (z=Aj))
    (header : ∀ i<e,lastB (c.tapeB (Bc+Int.ofNat i))=decide (i+1=e))
    (ownsA ownsB : Int → Prop)
    (aLease : ∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → ownsA z)
    (bLease : ∀ i≤2,ownsB (Bc-2+Int.ofNat i))
    (headerLease : ∀ i≤e,ownsB (Bc+Int.ofNat i)) :
    let rewind := texOriginalWritebackParkedALeftTable (b:=b) slotLow
    let ingress := texParentTwoStepBIngress (a:=a) (b:=b)
    let toBc := phaseSpliceTable rewind ingress (1 : Fin 2) (0 : Fin 3)
    let T := phaseSpliceTable toBc (unaryBHeaderExitTable (a:=a) lastB)
      (phaseSpliceNewMode 2 (2 : Fin 3)) (0 : Fin 2)
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 3 c)) (((4*m+1)+2)+e)
      (phaseSpliceNewMode 5 (1 : Fin 2)) Aj (Bc+Int.ofNat e) ownsA ownsB := by
  intro rewind ingress toBc T
  have nonneg : 0≤Int.ofNat (4*m) := Int.natCast_nonneg _
  have aOwn : ownsA Aj := aLease Aj (le_refl _) (by omega)
  have bOwn : ownsB c.headB := by
    rw [atB]
    have h:=bLease 0 (Nat.zero_le _)
    change ownsB (Bc-2+0) at h
    rw [Int.add_zero] at h
    exact h
  have first : ReadOnlyBankRun rewind c (4*m+1) 1 Aj (Bc-2) ownsA ownsB := by
    have h := texOriginalWritebackActualParkedAHome slotLow c entry Aj (Aj+Int.ofNat (4*m))
      (by omega) (le_of_eq atA) lowChart ownsA ownsB bOwn aLease
    have len : (c.headA-Aj).toNat+1=4*m+1 := by
      have z : c.headA-Aj=Int.ofNat (4*m) := by omega
      rw [z,show (Int.ofNat (4*m)).toNat=4*m from Int.toNat_natCast _]
    rw [len,atB] at h
    exact h
  let x : Configuration 3 a b := ⟨0,c.tapeA,c.tapeB,Aj,Bc-2⟩
  obtain ⟨frames,early,_,_⟩ := texParentTwoStepBIngressMeasured x Bc rfl rfl ownsA ownsB aOwn bLease
  have second : ReadOnlyBankRun ingress x 2 2 Aj Bc ownsA ownsB := by
    refine ⟨early,?_,?_⟩
    · have q := (frames 2 (by decide)).1
      have eq : Bc-2+Int.ofNat 2=Bc := by
        change Bc-2+2=Bc
        omega
      rw [eq] at q
      exact q
    · intro i cap
      exact (frames i cap).2
  have both : ReadOnlyBankRun toBc (phaseSpliceOldCfg 3 c) ((4*m+1)+2)
      (phaseSpliceNewMode 2 (2 : Fin 3)) Aj Bc ownsA ownsB :=
    readOnlyBankAppend rewind ingress c (4*m+1) 2 1 0 2 Aj (Bc-2) Aj Bc ownsA ownsB first second (by decide)
  let y : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,Aj,Bc⟩
  obtain ⟨f,proper,last⟩ := unaryBHeaderExitMeasured lastB y e positive rfl header ownsA ownsB aOwn headerLease
  have third : ReadOnlyBankRun (unaryBHeaderExitTable lastB) y e 1 Aj (Bc+Int.ofNat e) ownsA ownsB := by
    refine ⟨?_,?_,?_⟩
    · intro t cap
      rw [proper t cap]
      exact (by decide : (0 : Fin 2)≠1)
    · obtain ⟨_,ha,hb,ta,tb,_,_⟩ := f e (Nat.le_refl _)
      let z := run (unaryBHeaderExitTable lastB) y e
      have eta : z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ := by cases z; rfl
      change z=_
      calc
        z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩ := eta
        _=⟨1,c.tapeA,c.tapeB,Aj,Bc+Int.ofNat e⟩ := by rw [last,ha,hb,ta,tb]
    · intro t cap
      exact (f t cap).2.2.2.2.2
  exact readOnlyBankAppend toBc (unaryBHeaderExitTable lastB) (phaseSpliceOldCfg 3 c)
    ((4*m+1)+2) e (phaseSpliceNewMode 2 (2 : Fin 3)) 0 1 Aj Bc Aj (Bc+Int.ofNat e)
    ownsA ownsB both third positive

end TwoTapes.Physical.Preparation
