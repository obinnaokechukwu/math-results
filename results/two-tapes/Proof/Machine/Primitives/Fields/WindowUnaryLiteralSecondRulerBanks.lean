module
public import WindowUnaryConsumedPackedCodec
public import WindowUnaryConsumedScheduleCore
public import WindowUnaryRulerDouble
public import WindowUnaryRulerAlternation

@[expose] public section
namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def literalPackedRulerView (a b : Nat) (ha : 0<a) (hb : 0<b)
    (token first last : Fin b → Bool) :
    UnaryCountRulerView (packedUnaryCount a b ha hb token first last) where
  lowA y := rulerLowBit (unitRulerBits y)
  highA y := rulerHighBit (unitRulerBits y)
  lowB y := rulerLowBit (unitRulerBits y)
  highB y := rulerHighBit (unitRulerBits y)
  seedA y := by
    change rulerLowBit (unitRulerBits (unitRulerPack ha (unitRulerOld ha y) (rulerTwoBits true true)))=true ∧
      rulerHighBit (unitRulerBits (unitRulerPack ha (unitRulerOld ha y) (rulerTwoBits true true)))=true
    rw [(unitRulerPackFields ha _ _).2]
    exact rulerTwoBitsRead true true
  seedB y := by
    change rulerLowBit (unitRulerBits (consumedPackedSeedB hb y))=true ∧
      rulerHighBit (unitRulerBits (consumedPackedSeedB hb y))=true
    unfold consumedPackedSeedB
    rw [(unitRulerPackFields (consumedInnerPositive b hb) _ _).2]
    exact rulerTwoBitsRead true true

theorem literalPackedCountKeepsRuler (a b : Nat) (ha : 0<a) (hb : 0<b)
    (token first last : Fin b → Bool) :
    let W := packedUnaryCount a b ha hb token first last
    let V := literalPackedRulerView a b ha hb token first last
    ∀ y v, V.lowB (W.putCount y v)=V.lowB y ∧ V.highB (W.putCount y v)=V.highB y := by
  intro W V y v
  exact ⟨congrArg rulerLowBit (consumedPackedMarkOuter hb y v),
    congrArg rulerHighBit (consumedPackedMarkOuter hb y v)⟩

private theorem offsetBound (z a : Int) (h : Nat) (lo : a≤z) (hi : z≤a+Int.ofNat (h-1))
    (pos : 0<h) : ∃ i<h, z=unaryCountAddress a i := by
  let i := (z-a).toNat
  have e : (i : Int)=z-a := Int.toNat_of_nonneg (by omega)
  refine ⟨i,?_,?_⟩
  · have bound : (i : Int)≤Int.ofNat (h-1) := by
      rw [e]
      omega
    exact Nat.lt_of_le_of_lt (Int.ofNat_le.mp bound) (by omega)
  · change z=a+(i : Int)
    rw [e]
    omega

/-- Real physical left/right bank laws from the already verified
measured Double routine and its exact swap conjugacy. No caller
supplies a table-run premise or promises a clean destination. -/
theorem literalPackedPhysicalBanks (a b : Nat) (ha : 0<a) (hb : 0<b)
    (token first last : Fin b → Bool) :
    let V := literalPackedRulerView a b ha hb token first last
    unaryCountLocalBankLaw V (rulerDoubleTable (consumedPackedAB a b ha hb))
      (rulerSwapTable (rulerDoubleTable (consumedPackedBA a b ha hb))) := by
  intro V
  unfold unaryCountLocalBankLaw
  intro onA h c positive entry src ownsA ownsB scratchA scratchB frameA frameB paint r n z
  cases onA with
  | true =>
    let D := consumedPackedAB a b ha hb
    have hasSource : rulerSourceCertified D h c := by
      refine ⟨?_,?_⟩
      · intro i hi; exact (src i hi).1
      · intro i hi; exact (src i hi).2
    obtain ⟨trace,early,outMode,outA,outB,_,guide⟩ :=
      actualRulerDouble D h c positive entry hasSource ownsA ownsB scratchB frameA frameB paint
    refine ⟨early,?_,outMode,outA,outB,guide⟩
    intro t ht
    obtain ⟨aLo,aHi,bLo,bHi,_,_,rawA,keeps,writes⟩ := trace t ht
    refine ⟨offsetBound _ _ h aLo aHi positive,offsetBound _ _ (2*h) bLo bHi (by omega),?_,?_,?_,?_,?_⟩
    · intro i
      exact congrArg (fun u : Int → Fin (ConsumedPackedA a) => (packedUnaryCount a b ha hb token first last).keepA (u i)) rawA
    · intro i
      exact (consumedPackedABFactors ha hb _ _ (keeps i)).1
    · intro i
      exact (consumedPackedABFactors ha hb _ _ (keeps i)).2
    · intro i bad
      exact (bad (congrFun rawA i)).elim
    · intro i bad
      exact ⟨rfl,writes i bad⟩
  | false =>
    let D := consumedPackedBA a b ha hb
    let base := rulerSwapCfg c
    let T := rulerDoubleTable D
    let u := run T base
    have hasSource : rulerSourceCertified D h base := by
      refine ⟨?_,?_⟩
      · intro i hi; exact (src i hi).1
      · intro i hi; exact (src i hi).2
    obtain ⟨trace,early,outMode,outB,outA,_,guide⟩ :=
      actualRulerDouble D h base positive entry hasSource ownsB ownsA scratchA frameB frameA paint
    have same (t : Nat) : r t=rulerSwapCfg (u t) := rulerSwapRun T base t
    have liftedDone : z=rulerSwapCfg (u n) := same n
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro t ht
      rw [same]
      exact early t ht
    · intro t ht
      obtain ⟨bLo,bHi,aLo,aHi,_,_,rawB,keeps,writes⟩ := trace t ht
      rw [same]
      refine ⟨offsetBound _ _ (2*h) aLo aHi (by omega),offsetBound _ _ h bLo bHi positive,?_,?_,?_,?_,?_⟩
      · intro i
        exact keeps i
      · intro i
        exact congrArg (fun u : Int → Fin (ConsumedPackedB b) => (packedUnaryCount a b ha hb token first last).keepB (u i)) rawB
      · intro i
        exact congrArg (fun u : Int → Fin (ConsumedPackedB b) => (packedUnaryCount a b ha hb token first last).consumed (u i)) rawB
      · intro i bad
        exact ⟨rfl,writes i bad⟩
      · intro i bad
        exact (bad (congrFun rawB i)).elim
    · rw [liftedDone]; exact outMode
    · rw [liftedDone]; exact outA
    · rw [liftedDone]; exact outB
    · rw [liftedDone]; exact guide

end TwoTapes.Physical.Preparation
