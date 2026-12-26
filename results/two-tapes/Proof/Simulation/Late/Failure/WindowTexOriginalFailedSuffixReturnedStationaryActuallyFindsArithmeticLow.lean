module
public import WindowTexOriginalRetainedActuallyFindsSignedWStart
public import WindowTexOriginalRetainedRightGuideMaterial
public import WindowTexParentBIngressTwoControls
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual after later direct stationary output at Aj/D to the old
arithmetic low. The parked B uses the genuine
separate Bc-1 navigation guide, departs that word once to the true
arithmetic high, and reads the original low delimiter. -/
theorem texOriginalFailedSuffixReturnedStationaryActuallyFindsArithmeticLow {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (guide : Fin b → Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (A1 D Bc ALo : Int)
    (atA : c.headA=A1) (atB : c.headB=D) (span : D≤Bc-1)
    (u : Nat) (positive : 0<u) (high : ALo+Int.ofNat (u-1)=Bc-2)
    (rightChart : ∀ z,D≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w := c.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (ownsA ownsB : Int → Prop) (ownA : ownsA A1)
    (corridor : ∀ z,D≤z → z≤Bc-1 → ownsB z)
    (arith : ∀ i<u,ownsB (ALo+Int.ofNat i)) :
    let near := texOriginalRetainedSeekParentRight (a:=a) guide
    let goLow := phaseSpliceTable (texOriginalRetainedLeaveRightGuide (a:=a) (b:=b))
      (texOriginalWritebackParkedBLeftTable F.lo) (1 : Fin 2) (0 : Fin 2)
    let atRight : Fin 2 := 1
    let startLow : Fin 4 := phaseSpliceOldMode 2 (0 : Fin 2)
    let T := phaseSpliceTable near goLow atRight startLow
    let rightTime := ((Bc-1)-D).toNat+1
    let lowTime := 1+((Bc-1)-1-ALo).toNat+1
    ReadOnlyBankRun T (phaseSpliceOldCfg 4 c) (rightTime+lowTime)
      (phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1 : Fin 2))) A1 ALo ownsA ownsB := by
  intro near goLow atRight startLow T rightTime lowTime
  let rSeed : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,A1,D⟩
  have seed : rSeed=c := by
    cases c
    simp_all [rSeed]
  have rMeasured := texOriginalRetainedActualParentRight guide rSeed rfl (Bc-1) span
    rightChart ownsA ownsB ownA corridor
  have reach : ReadOnlyBankRun near c rightTime atRight A1 (Bc-1) ownsA ownsB := by
    rw [←seed]
    exact rMeasured
  have nonneg : 0≤Int.ofNat (u-1) := Int.natCast_nonneg _
  have ord : ALo≤Bc-2 := by omega
  have coordinate (z : Int) (lo : ALo≤z) (hi : z≤Bc-2) :
      ∃ i<u,z=ALo+Int.ofNat i := by
    let i := (z-ALo).toNat
    have cast : Int.ofNat i=z-ALo := Int.toNat_of_nonneg (by omega)
    have le : Int.ofNat i≤Int.ofNat (u-1) := by rw [cast]; omega
    exact ⟨i,(Int.ofNat_le.mp le).trans_lt (Nat.sub_lt positive (by decide)),by rw [cast]; omega⟩
  have charLow (z : Int) (lo : ALo≤z) (hi : z≤Bc-2) :
      F.lo (c.tapeB z)=decide (z=ALo) := by
    obtain ⟨i,small,rfl⟩ := coordinate z lo hi
    have eq : ALo+Int.ofNat i=ALo ↔ i=0 := by
      constructor
      · intro h
        have rawEq : ALo+Int.ofNat i=ALo+0 := h.trans (Int.add_zero ALo).symm
        exact Int.ofNat_eq_zero.mp (Int.add_left_cancel rawEq)
      · intro h
        subst i
        simp
    exact (ruler i small).1.trans (decide_eq_decide.mpr eq.symm)
  have charHigh (z : Int) (lo : ALo≤z) (hi : z≤Bc-2) :
      F.hi (c.tapeB z)=decide (z=Bc-2) := by
    obtain ⟨i,small,rfl⟩ := coordinate z lo hi
    have eq : ALo+Int.ofNat i=Bc-2 ↔ i+1=u := by
      constructor
      · intro h
        have cast : Int.ofNat i=Int.ofNat (u-1) := by omega
        have same : i=u-1 := Int.ofNat_inj.mp cast
        omega
      · intro h
        have same : i=u-1 := by omega
        rw [same,high]
    exact (ruler i small).2.trans (decide_eq_decide.mpr eq.symm)
  have readLocal (z : Int) (low : ALo≤z) (right : z<Bc-1) : ownsB z := by
    obtain ⟨i,h,rfl⟩ := coordinate z low (by omega)
    exact arith i h
  let lowSeed : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,A1,Bc-1⟩
  have found := texOriginalRetainedActuallyFindsSignedWStart F.lo F.hi false lowSeed rfl
    (Bc-1) ALo (Bc-2) rfl ord (by omega) charLow charHigh
    (fun z l h=>(by omega : False).elim) ownsA ownsB ownA (corridor _ span (Int.le_refl _)) readLocal
  have lowClock : lowTime=1+(((Bc-1)-1-ALo).toNat+1) := by dsimp [lowTime]; omega
  have atLow : ReadOnlyBankRun goLow (phaseSpliceOldCfg 2 lowSeed) lowTime
      (phaseSpliceNewMode 2 (1 : Fin 2)) A1 ALo ownsA ownsB := by
    rw [lowClock]
    exact found
  exact readOnlyBankAppend near goLow c rightTime lowTime atRight startLow
    (phaseSpliceNewMode 2 (1 : Fin 2)) A1 (Bc-1) A1 ALo ownsA ownsB reach atLow (by dsimp [lowTime]; omega)

end TwoTapes.Physical.Preparation
