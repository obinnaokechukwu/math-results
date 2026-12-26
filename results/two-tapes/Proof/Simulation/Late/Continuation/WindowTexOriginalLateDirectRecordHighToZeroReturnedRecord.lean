module
public import WindowTexOriginalWritebackActualBothHomes
public import WindowPhysicalReadOnlyBankAppend
public import WindowTexParentBIngressTwoControls
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual e=0 branch: C=Bc. The physical A rewind and two B ingress rows
reach the actual record base. No positive child header row is executed. -/
theorem texOriginalLateDirectRecordHighToZeroReturnedRecord {a b : Nat}
    (slotLow : Fin a → Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (Aj Bc : Int)
    (m : Nat)
    (atA : c.headA=Aj+Int.ofNat (4*m)) (atB : c.headB=Bc-2)
    (lowChart : ∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → slotLow (c.tapeA z)=decide (z=Aj))
    (ownsA ownsB : Int → Prop)
    (aLease : ∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → ownsA z)
    (bLease : ∀ i≤2,ownsB (Bc-2+Int.ofNat i)) :
    let rewind := texOriginalWritebackParkedALeftTable (b:=b) slotLow
    let ingress := texParentTwoStepBIngress (a:=a) (b:=b)
    let toBc := phaseSpliceTable rewind ingress (1 : Fin 2) (0 : Fin 3)
    ReadOnlyBankRun toBc (phaseSpliceOldCfg 3 c) ((4*m+1)+2)
      (phaseSpliceNewMode 2 (2 : Fin 3)) Aj Bc ownsA ownsB := by
  intro rewind ingress toBc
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
  exact both

end TwoTapes.Physical.Preparation
