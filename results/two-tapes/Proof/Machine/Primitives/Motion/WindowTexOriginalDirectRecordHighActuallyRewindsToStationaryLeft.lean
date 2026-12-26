module
public import WindowTexOriginalWritebackActualBothHomes
public import WindowTexDirectSuffixActuallyReachesStationaryRecordLeft
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- After the actual 4m record-high write, rewind A to the preserved
selected-slot low. Then leave B high for Bp along the parent home
corridor and execute the parent's real positive unary header words
to D. This reads the parent shelf, not the active child shelf. -/
theorem texOriginalDirectRecordHighActuallyRewindsToStationaryLeft {a b : Nat}
    (aLow : Fin a → Bool) (bHome bLast : Fin b → Bool)
    (c : Configuration 2 a b) (start : c.state=0)
    (Aj Bp H : Int) (m s : Nat) (sPos : 0<s)
    (atA : c.headA=Aj+Int.ofNat (4*m)) (atB : c.headB=H) (bSpan : Bp≤H)
    (aChart : ∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → aLow (c.tapeA z)=decide (z=Aj))
    (bChart : ∀ z,Bp≤z → z≤H → bHome (c.tapeB z)=decide (z=Bp))
    (header : ∀ i<s,bLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB : Int → Prop)
    (aLease : ∀ z,Aj≤z → z≤Aj+Int.ofNat (4*m) → ownsA z)
    (bLease : ∀ z,Bp≤z → z≤H → ownsB z)
    (readLease : ∀ i≤s,ownsB (Bp+Int.ofNat i)) :
    let rewind := texOriginalWritebackParkedALeftTable (b:=b) aLow
    let inlet := texDirectSuffixStationaryInletTable (a:=a) bHome bLast
    let T := phaseSpliceTable rewind inlet (1 : Fin 2) (0 : Fin 3)
    let paid := (4*m+1)+((H-Bp).toNat+1+s)
    ReadOnlyBankRun T (phaseSpliceOldCfg 3 c) paid (phaseSpliceNewMode 2 (2 : Fin 3))
      Aj (Bp+Int.ofNat s) ownsA ownsB := by
  intro rewind inlet T paid
  have parked : ownsB c.headB := by rw [atB]; exact bLease H bSpan (le_refl H)
  have order : Aj≤c.headA := by
    have nn : 0≤Int.ofNat (4*m) := Int.natCast_nonneg _
    omega
  have aPaid := texOriginalWritebackActualParkedAHome aLow c start Aj (Aj+Int.ofNat (4*m))
    order (le_of_eq atA) aChart ownsA ownsB parked aLease
  have aClock : (c.headA-Aj).toNat+1=4*m+1 := by
    have z : c.headA-Aj=Int.ofNat (4*m) := by omega
    rw [z,show (Int.ofNat (4*m)).toNat=4*m from Int.toNat_natCast (4*m)]
  rw [aClock,atB] at aPaid
  let x : Configuration 3 a b := ⟨0,c.tapeA,c.tapeB,Aj,H⟩
  let bTime := (H-Bp).toNat+1
  have bTimePos : 0<bTime := Nat.succ_pos _
  have cast : Int.ofNat (H-Bp).toNat=H-Bp := Int.toNat_of_nonneg (by omega)
  have route (i : Nat) : signedRulerAddress x.headB .left i=H-Int.ofNat i := by
    change H+(-1)*Int.ofNat i=_
    omega
  have target : signedRulerAddress x.headB .left (bTime-1)=Bp := by
    have steps : bTime-1=(H-Bp).toNat := by rfl
    rw [route,steps,cast]
    omega
  have inRange (i : Nat) (cap : i<bTime) :
      Bp≤signedRulerAddress x.headB .left i ∧ signedRulerAddress x.headB .left i≤H := by
    have lift : Int.ofNat i≤Int.ofNat (H-Bp).toNat := Int.ofNat_le.mpr (by dsimp [bTime] at cap; omega)
    have nonneg : (0:Int)≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le i)
    rw [route,cast] at *
    omega
  have chart (i : Nat) (cap : i<bTime) :
      bHome (x.tapeB (signedRulerAddress x.headB .left i))=decide (i+1=bTime) := by
    obtain ⟨under,over⟩ := inRange i cap
    have eq : (signedRulerAddress x.headB .left i=Bp)=(i+1=bTime) := by
      apply propext
      rw [route]
      dsimp [bTime]
      omega
    exact (bChart _ under over).trans (decide_eq_decide.mpr (by rw [eq]))
  have seekLease (i : Nat) (cap : i<bTime) : ownsB (signedRulerAddress x.headB .left i) :=
    bLease _ (inRange i cap).1 (inRange i cap).2
  obtain ⟨before,hit,visit⟩ := texDirectSuffixActuallyReachesStationaryRecordLeft bHome bLast x
    Bp bTime s bTimePos sPos rfl target chart header ownsA ownsB
      (aLease Aj (le_refl Aj) (by have h : 0≤Int.ofNat (4*m) := Int.natCast_nonneg _; omega))
      seekLease readLease
  have bPaid : ReadOnlyBankRun inlet x (bTime+s) 2 Aj (Bp+Int.ofNat s) ownsA ownsB :=
    ⟨before,hit,visit⟩
  exact readOnlyBankAppend rewind inlet c (4*m+1) (bTime+s) 1 0 2 Aj H Aj
    (Bp+Int.ofNat s) ownsA ownsB aPaid bPaid (by omega)

end TwoTapes.Physical.Preparation
