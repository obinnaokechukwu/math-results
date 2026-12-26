module
public import WindowTexOriginalParentActuallyRepaintsSlotAndBothHome
public import WindowTexActualMovingNextSlotShortDatumMaterial
public import WindowTexOriginalLaterDirectCounterLowActuallyReachesShortHigh
public import WindowTexOriginalWritebackActualBothHomes
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual next-slot arithmetic-low pose owns a real parent B
short stripe, but the old allocator's nav author did not seed every
A short ruler. Pay the actual high seek, one physical short stamp and
measured homes, and the arithmetic-low rewind. No raw A short chart
is assumed on the next UNUSED slot. -/
theorem texActualMovingNextSlotAuthorsShortGuideWithIncomingMaterial {p a b ar k g : Nat}
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA : 0<TexActualDetectorDeepRawA a)
    (hp : 0<p) (E : Fin p≃TexOriginalLogicalRecord k g)
    (F : TexSlotCounterLens b ar) (loB hiB : Fin b → Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) b) (entry : c.state=0)
    (ALo B0 Bc : Int) (u m : Nat) (up : 0<u) (mp : 0<m) (fit : u≤2*m)
    (atB : c.headB=ALo) (arithHigh : ALo+Int.ofNat (u-1)=Bc-2)
    (shortHigh : B0+Int.ofNat (m-1)=Bc-2)
    (arithChart : ∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (shortChart : ∀ i<m,let w:=c.tapeB (B0+Int.ofNat i)
      loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (ownsA ownsB grant : Int → Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (arithLease : ∀ i<u,ownsB (ALo+Int.ofNat i))
    (shortLease : ∀ i<m,ownsB (B0+Int.ofNat i)) :
    let short := texActualMovingNextSlotShortPutMaterial hw ha hA hp
    let nav := texActualMovingStageNavReadMaterial hN hw ha hA hp
    let shortRead := texActualDetectorFixedShortRead hp ha hA
    let low := fun w=>rulerLowBit (shortRead w)
    let high := fun w=>rulerHighBit (shortRead w)
    let seek := texOriginalSiblingCounterHighSeek (a:=TexActualSuccessShiftA p a) F.hi
    let author := phaseSpliceTable (texSlotKNavTable 1 short loB hiB)
      (phaseSpliceTable (texOriginalWritebackParkedALeftTable (b:=b) low)
        (texOriginalRetainedSeekParentRight (a:=TexActualSuccessShiftA p a) hiB) (1:Fin 2) (0:Fin 2))
      (1:Fin 2) (phaseSpliceOldMode 2 (0:Fin 2))
    let doneAuthor := phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))
    let inlet := phaseSpliceTable seek author (1:Fin 2) (phaseSpliceOldMode 4 (0:Fin 2))
    let doneInlet := phaseSpliceNewMode 2 doneAuthor
    let back := texOriginalWritebackParkedBLeftTable (a:=TexActualSuccessShiftA p a) F.lo
    let T := phaseSpliceTable inlet back doneInlet (0:Fin 2)
    let R := run T (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 6 c))
    let paid := u+(m+(m+m))+u
    let y := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 8 (1:Fin 2)) ∧
    y.state=phaseSpliceNewMode 8 (1:Fin 2) ∧ y.headA=c.headA ∧ y.headB=ALo ∧ y.tapeB=c.tapeB ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<m,let w:=y.tapeA (c.headA+Int.ofNat i)
      low w=decide (i=0) ∧ high w=decide (i+1=m)) ∧
    (∀ z,nav (y.tapeA z)=nav (c.tapeA z)) ∧
    (∀ z,(∀ i<m,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧
    (∀ z,∀ j,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧ paid≤7*m := by
  intro short nav shortRead low high seek author doneAuthor inlet doneInlet back T R paid y
  have park : ownsA c.headA := by
    have h := (leaseA 0 mp).1
    change ownsA (c.headA+0) at h
    simpa only [Int.add_zero] using h
  have atHigh : c.headB+Int.ofNat (u-1)=Bc-2 := atB.symm ▸ arithHigh
  have aChart (i : Nat) (hi : i<u) : F.hi (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=u) := by
    rw [atB]
    exact (arithChart i hi).2
  have aLease (i : Nat) (hi : i<u) : ownsB (c.headB+Int.ofNat i) := by rw [atB]; exact arithLease i hi
  have first := texOriginalLaterDirectCounterLowActuallyReachesShortHigh F c entry u up (Bc-2)
    atHigh aChart ownsA ownsB park aLease
  let firstEnd := run seek c u
  let x := phaseSpliceView (0:Fin 2) firstEnd
  have firstExact : firstEnd=⟨1,c.tapeA,c.tapeB,c.headA,Bc-2⟩ := first.2.1
  have xExact : x=⟨0,c.tapeA,c.tapeB,c.headA,Bc-2⟩ := by
    change phaseSpliceView (0:Fin 2) firstEnd=_
    rw [firstExact] ; rfl
  have xA : x.headA=c.headA := by rw [xExact]
  have xB : x.headB=B0+Int.ofNat (m-1) := by rw [xExact]; exact shortHigh.symm
  have xTapeA : x.tapeA=c.tapeA := by rw [xExact]
  have xTapeB : x.tapeB=c.tapeB := by rw [xExact]
  have shortKeep (w l h) : nav (short w l h)=nav w :=
    (texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp w l h).1
  have shortLo (w l h) : low (short w l h)=l := by
    change rulerLowBit (shortRead (short w l h))=_
    rw [show shortRead (short w l h)=rulerTwoBits l h from (texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp w l h).2.1]
    exact (rulerTwoBitsRead _ _).1
  have shortHi (w l h) : high (short w l h)=h := by
    change rulerHighBit (shortRead (short w l h))=_
    rw [show shortRead (short w l h)=rulerTwoBits l h from (texActualMovingNextSlotShortPutFieldsMaterial hN hw ha hA hp w l h).2.1]
    exact (rulerTwoBitsRead _ _).2
  have chartX (i : Nat) (hi : i<m) : let w:=x.tapeB (B0+Int.ofNat i)
      loB w=decide (i=0) ∧ hiB w=decide (i+1=m) := by dsimp only; rw [xTapeB]; exact shortChart i hi
  have leaseX (i : Nat) (hi : i<1*m) : ownsA (x.headA+Int.ofNat i) ∧ grant (x.headA+Int.ofNat i) := by
    rw [xA]
    exact leaseA i (by simpa using hi)
  obtain ⟨shortFirst,shortEnd,shortVisits,paint,newShort,newNav,rawExterior,_⟩ :=
    texOriginalParentActuallyRepaintsSlotAndBothHome short nav low high shortKeep shortLo shortHi loB hiB x B0 m
      (by decide : 0<1) mp rfl xB chartX ownsA ownsB grant leaseX shortLease
  let tShort := m+(m+m)
  have tick : 1*m+(1*m+(if (1:Nat)%2=0 then 1 else m))=tShort := by simp [tShort]
  rw [tick] at shortFirst shortEnd shortVisits paint newShort newNav rawExterior
  let z := run author (phaseSpliceOldCfg 4 x) tShort
  have firstDone : firstEnd.state=1 := congrArg Configuration.state first.2.1
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst seek author (1:Fin 2) (phaseSpliceOldMode 4 (0:Fin 2)) c u firstDone first.1
  have init : phaseSpliceView (phaseSpliceOldMode 4 (0:Fin 2)) firstEnd=phaseSpliceOldCfg 4 x := rfl
  let R₀ := run inlet (phaseSpliceOldCfg 6 c)
  have preExact (t : Nat) (hi:t≤u) : R₀ t=phaseSpliceOldCfg 6 (run seek c t) := pre t hi
  have atAuthor (i : Nat) (hi : 0<i) : R₀ (u+i)=phaseSpliceNewCfg 2 (run author (phaseSpliceOldCfg 4 x) i) := by
    have h:=post (i-1)
    rw [show i-1+1=i by omega,init] at h
    exact h
  have firstInlet (t : Nat) (hi : t<u+tShort) : (R₀ t).state≠doneInlet := by
    intro eq
    by_cases early : t≤u
    · rw [preExact t early] at eq
      have h := congrArg Fin.val eq
      have cap := (run seek c t).state.isLt
      change (run seek c t).state.val=7 at h
      omega
    · let i:=t-u
      rw [←show u+i=t by dsimp [i]; omega,atAuthor i (by dsimp [i]; omega)] at eq
      exact shortFirst i (by dsimp [i]; omega) (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  let attained := R₀ (u+tShort)
  have exactAt : attained=phaseSpliceNewCfg 2 z := atAuthor tShort (by dsimp [tShort]; omega)
  have state : attained.state=doneInlet := by rw [exactAt]; exact congrArg (phaseSpliceNewMode 2) (congrArg Configuration.state shortEnd)
  let beforeBack := phaseSpliceView (0:Fin 2) attained
  have beforeA : beforeBack.headA=c.headA := by change attained.headA=_; rw [exactAt]; exact (congrArg Configuration.headA shortEnd).trans xA
  have beforeB : beforeBack.headB=Bc-2 := by change attained.headB=_; rw [exactAt]; exact (congrArg Configuration.headB shortEnd).trans shortHigh
  have beforeTapeB : beforeBack.tapeB=c.tapeB := by
    change attained.tapeB=_
    rw [exactAt]
    exact (congrArg Configuration.tapeB shortEnd).trans xTapeB
  have loc (w : Int) (lo : ALo≤w) (hi : w≤Bc-2) : ∃ i<u,w=ALo+Int.ofNat i := by
    let i := (w-ALo).toNat
    have cast : Int.ofNat i=w-ALo := Int.toNat_of_nonneg (by omega)
    have bound : Int.ofNat i≤Int.ofNat (u-1) := by rw [cast]; omega
    exact ⟨i,by have h:=Int.ofNat_le.mp bound; omega,by omega⟩
  have lowChart (w : Int) (lo : ALo≤w) (hi : w≤Bc-2) : F.lo (beforeBack.tapeB w)=decide (w=ALo) := by
    obtain ⟨i,inside,eq⟩ := loc w lo hi
    rw [eq,beforeTapeB,(arithChart i inside).1]
    apply decide_eq_decide.mpr
    constructor
    · intro h
      subst i
      simp
    · intro h
      have eq : Int.ofNat i=0 := Int.add_left_cancel (h.trans (Int.add_zero ALo).symm)
      exact Int.ofNat_eq_zero.mp eq
  have backLease (w : Int) (lo : ALo≤w) (hi : w≤Bc-2) : ownsB w := by
    obtain ⟨i,inside,eq⟩ := loc w lo hi
    rw [eq]
    exact arithLease i inside
  have bound : ALo≤beforeBack.headB := by
    have nonneg : 0≤Int.ofNat (u-1) := Int.ofNat_le.mpr (Nat.zero_le _)
    rw [beforeB,←arithHigh]
    omega
  have measured := texOriginalWritebackActualParkedBHome F.lo beforeBack rfl ALo (Bc-2)
    bound (le_of_eq beforeB) lowChart ownsA ownsB (beforeA.symm ▸ park) backLease
  have timeBack : (beforeBack.headB-ALo).toNat+1=u := by
    rw [beforeB,←arithHigh]
    have eq : ALo+Int.ofNat (u-1)-ALo=Int.ofNat (u-1) := by omega
    rw [eq]
    change u-1+1=u
    omega
  rw [timeBack] at measured
  obtain ⟨pre₂,post₂⟩ := runPhaseSpliceAtFirst inlet back doneInlet (0:Fin 2)
    (phaseSpliceOldCfg 6 c) (u+tShort) state firstInlet
  have pre₂Exact (t : Nat) (hi:t≤u+tShort) : R t=phaseSpliceOldCfg 2 (R₀ t) := pre₂ t hi
  have afterBack (i : Nat) (hi : 0<i) : R (u+tShort+i)=phaseSpliceNewCfg 8 (run back beforeBack i) := by
    have h := post₂ (i-1)
    rw [show i-1+1=i by omega] at h
    exact h
  have final : y=⟨phaseSpliceNewMode 8 (1:Fin 2),beforeBack.tapeA,c.tapeB,c.headA,ALo⟩ := by
    have h := afterBack u up
    rw [measured.2.1,beforeA,beforeTapeB] at h
    exact h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht eq
    by_cases early : t≤u+tShort
    · rw [pre₂Exact t early] at eq
      have h:=congrArg Fin.val eq
      have cap:=(R₀ t).state.isLt
      change (R₀ t).state.val=9 at h
      omega
    · let i:=t-(u+tShort)
      rw [←show u+tShort+i=t by dsimp [i]; omega,afterBack i (by dsimp [i]; omega)] at eq
      apply measured.1 i (by dsimp [i,tShort,paid] at *; omega)
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  · rw [final]
  · rw [final]
  · rw [final]
  · rw [final]
  · intro t ht
    by_cases early : t≤u+tShort
    · rw [pre₂Exact t early]
      by_cases firstPart : t≤u
      · rw [preExact t firstPart]
        exact first.2.2 t firstPart
      · let i:=t-u
        rw [←show u+i=t by dsimp [i]; omega,atAuthor i (by dsimp [i]; omega)]
        exact (shortVisits i (by dsimp [i]; omega)).2
    · let i:=t-(u+tShort)
      rw [←show u+tShort+i=t by dsimp [i]; omega,afterBack i (by dsimp [i]; omega)]
      exact measured.2.2 i (by dsimp [paid,tShort,i] at *; omega)
  · intro i hi
    rw [final]
    change low (attained.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧ high (attained.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)
    rw [exactAt,←xA]
    change low (z.tapeA (x.headA+Int.ofNat i))=decide (i=0) ∧ high (z.tapeA (x.headA+Int.ofNat i))=decide (i+1=m)
    have new := newShort i (by simpa using hi)
    change low (z.tapeA (x.headA+Int.ofNat i))=decide (i=0) ∧ high (z.tapeA (x.headA+Int.ofNat i))=decide (i+1=1*m) at new
    simpa only [Nat.one_mul] using new
  · intro w
    rw [final]
    change nav (attained.tapeA w)=nav (c.tapeA w)
    rw [exactAt]
    exact (newNav w).trans (congrArg nav (congrFun xTapeA w))
  · intro w away
    rw [final]
    change attained.tapeA w=c.tapeA w
    rw [exactAt]
    exact (rawExterior w (by simpa only [xA,Nat.one_mul] using away)).trans (congrFun xTapeA w)
  · intro v j
    rw [final]
    change texEpochIncomingSlotDatum hp E (attained.tapeA v) j=_
    rw [exactAt]
    change texEpochIncomingSlotDatum hp E (z.tapeA v) j=_
    by_cases inside : ∃ i<m,v=c.headA+Int.ofNat i
    · obtain ⟨i,hi,rfl⟩:=inside
      rw [←xA]
      have painted := paint i (by simpa using hi)
      change z.tapeA (x.headA+Int.ofNat i)=short (x.tapeA (x.headA+Int.ofNat i)) (decide (i=0)) (decide (i+1=1*m)) at painted
      rw [painted]
      exact (texActualMovingNextSlotShortPutDatumMaterial hw ha hA hp E _ _ _ j).trans
        (congrArg (fun w=>texEpochIncomingSlotDatum hp E w j) (congrFun xTapeA _))
    · have held : z.tapeA v=x.tapeA v := rawExterior v (fun i hi eq=>inside ⟨i,by simpa using hi,by rw [←xA]; exact eq⟩)
      rw [held,xTapeA]
  · dsimp [paid]
    omega

end TwoTapes.Physical.Preparation
