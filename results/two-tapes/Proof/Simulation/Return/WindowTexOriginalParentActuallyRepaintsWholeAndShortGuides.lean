module
public import WindowTexOriginalParentActuallyRepaintsSlotAndBothHome
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Once-fixed static repaint bank at the actual parent short-high.
The original whole-slot writer is followed by a genuine one-stripe
short-ruler author. Both return to Aj/Bc−2 on measured rows. No
ancestor A guide is assumed to survive the overlapping child scratch. -/
theorem texOriginalParentActuallyRepaintsWholeAndShortGuides {K a b raw rawShort : Nat}
    (whole short : Fin a → Bool → Bool → Fin a)
    (permanent : Fin a → Fin raw) (shortOld : Fin a → Fin rawShort)
    (slotLo slotHi shortLo shortHi origin : Fin a → Bool) (firstSlot : Bool)
    (keepWhole : ∀ w l h,permanent (whole w l h)=permanent w)
    (keepShort : ∀ w l h,shortOld (short w l h)=shortOld w)
    (readLo : ∀ w l h,slotLo (whole w l h)=l) (readHi : ∀ w l h,slotHi (whole w l h)=h)
    (originRead : ∀ w l h,origin (whole w l h)=(firstSlot && l))
    (clearLo : ∀ w l h,shortLo (whole w l h)=false)
    (clearHi : ∀ w l h,shortHi (whole w l h)=false)
    (readShortLo : ∀ w l h,shortLo (short w l h)=l)
    (readShortHi : ∀ w l h,shortHi (short w l h)=h)
    (permFactor : Fin rawShort → Fin raw)
    (slotLoFactor slotHiFactor originFactor : Fin rawShort → Bool)
    (permLaw : ∀ w,permanent w=permFactor (shortOld w))
    (loLaw : ∀ w,slotLo w=slotLoFactor (shortOld w))
    (hiLaw : ∀ w,slotHi w=slotHiFactor (shortOld w))
    (originLaw : ∀ w,origin w=originFactor (shortOld w))
    (loB hiB : Fin b → Bool)
    (c : Configuration (K+1) a b) (B0 : Int) (m : Nat)
    (kp : 0<K) (mp : 0<m) (entry : c.state=0)
    (atB : c.headB=B0+Int.ofNat (m-1))
    (chart : ∀ i<m,let w := c.tapeB (B0+Int.ofNat i);
      loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (ownsA ownsB grant : Int → Prop)
    (leaseA : ∀ i<K*m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i)) :
    let width := K*m
    let H := B0+Int.ofNat (m-1)
    let build := fun (N : Nat) (put : Fin a → Bool → Bool → Fin a) (low : Fin a → Bool)=>
      phaseSpliceTable (texSlotKNavTable N put loB hiB)
        (phaseSpliceTable (texOriginalWritebackParkedALeftTable (b:=b) low)
          (texOriginalRetainedSeekParentRight (a:=a) hiB) (1:Fin 2) (0:Fin 2))
        (Fin.last N) (phaseSpliceOldMode 2 (0:Fin 2))
    let A := build K whole slotLo
    let B := build 1 short shortLo
    let wholeTime := width+(width+(if K%2=0 then 1 else m))
    let x := run A (phaseSpliceOldCfg 4 c) wholeTime
    let _shortSeed := phaseSpliceView (0:Fin 2) x
    let doneA := phaseSpliceNewMode (K+1) (phaseSpliceNewMode 2 (1:Fin 2))
    let doneB := phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))
    let T := phaseSpliceTable A B doneA (phaseSpliceOldMode 4 (0:Fin 2))
    let R := run T (phaseSpliceOldCfg 6 (phaseSpliceOldCfg 4 c))
    let shortTime := m+(m+m)
    let paid := wholeTime+shortTime
    let y := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode (K+5) doneB) ∧
    y.state=phaseSpliceNewMode (K+5) doneB ∧ y.headA=c.headA ∧ y.headB=H ∧
    (∀ t≤paid,(R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<width,let w:=y.tapeA (c.headA+Int.ofNat i)
      slotLo w=decide (i=0) ∧ slotHi w=decide (i+1=width) ∧ origin w=(firstSlot && decide (i=0)) ∧
      shortLo w=(decide (i=0)) ∧ shortHi w=decide (i+1=m)) ∧
    (∀ z,permanent (y.tapeA z)=permanent (c.tapeA z)) ∧
    (∀ z,(∀ i<width,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧
    paid≤(2*K+4)*m := by
  intro width H build A B wholeTime x shortSeed doneA doneB T R shortTime paid y
  obtain ⟨firstA,atA,visA,stampA,guidesA,keptA,outA,billA⟩ :=
    texOriginalParentActuallyRepaintsSlotAndBothHome whole permanent slotLo slotHi keepWhole readLo readHi loB hiB
      c B0 m kp mp entry atB chart ownsA ownsB grant leaseA leaseB
  have xa : x.headA=c.headA := congrArg Configuration.headA atA
  have xb : x.headB=H := congrArg Configuration.headB atA
  have xt : x.tapeB=c.tapeB := congrArg Configuration.tapeB atA
  have modeA : x.state=doneA := congrArg Configuration.state atA
  have localA : shortSeed.headA=c.headA := xa
  have localB : shortSeed.headB=H := xb
  have localTape : shortSeed.tapeB=c.tapeB := xt
  have chartB (i : Nat) (hi : i<m) : let w := shortSeed.tapeB (B0+Int.ofNat i);
      loB w=decide (i=0) ∧ hiB w=decide (i+1=m) := by
    dsimp only
    rw [localTape]
    exact chart i hi
  have fits : m≤width := by
    have h : 1*m≤K*m := Nat.mul_le_mul_right m kp
    simpa [width] using h
  have aLease (i : Nat) (hi : i<1*m) : ownsA (shortSeed.headA+Int.ofNat i) ∧ grant (shortSeed.headA+Int.ofNat i) := by
    rw [localA]
    exact leaseA i (by rw [Nat.one_mul] at hi; exact hi.trans_le fits)
  obtain ⟨firstB,atB',visB,stampB,guidesB,keptB,outB,billB⟩ :=
    texOriginalParentActuallyRepaintsSlotAndBothHome short shortOld shortLo shortHi keepShort readShortLo readShortHi loB hiB
      shortSeed B0 m (by decide : 0<1) mp rfl localB chartB ownsA ownsB grant aLease leaseB
  let yB := run B (phaseSpliceOldCfg 4 shortSeed) shortTime
  have tEq : 1*m+(1*m+(if (1:Nat)%2=0 then 1 else m))=shortTime := by simp [shortTime]
  rw [tEq] at firstB atB' visB stampB guidesB keptB outB billB
  have yBmode : yB.state=doneB := congrArg Configuration.state atB'
  have yBa : yB.headA=c.headA := (congrArg Configuration.headA atB').trans localA
  have yBb : yB.headB=H := congrArg Configuration.headB atB'
  have yBt : yB.tapeB=c.tapeB := (congrArg Configuration.tapeB atB').trans localTape
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst A B doneA (phaseSpliceOldMode 4 (0:Fin 2))
    (phaseSpliceOldCfg 4 c) wholeTime modeA firstA
  have init : phaseSpliceView (phaseSpliceOldMode 4 (0:Fin 2)) x=phaseSpliceOldCfg 4 shortSeed := rfl
  have after (i : Nat) (hi : 0<i) : R (wholeTime+i)=phaseSpliceNewCfg (K+5)
      (run B (phaseSpliceOldCfg 4 shortSeed) i) := by
    have v := post (i-1)
    rw [show i-1+1=i by omega,init] at v
    exact v
  have final : y=phaseSpliceNewCfg (K+5) yB := after shortTime (by dsimp [shortTime]; omega)
  have shortHeld (z : Int) : shortOld (yB.tapeA z)=shortOld (x.tapeA z) := keptB z
  have slotLoHeld (z : Int) : slotLo (yB.tapeA z)=slotLo (x.tapeA z) := by
    rw [loLaw,loLaw,shortHeld]
  have slotHiHeld (z : Int) : slotHi (yB.tapeA z)=slotHi (x.tapeA z) := by
    rw [hiLaw,hiLaw,shortHeld]
  have originHeld (z : Int) : origin (yB.tapeA z)=origin (x.tapeA z) := by
    rw [originLaw,originLaw,shortHeld]
  have permHeld (z : Int) : permanent (yB.tapeA z)=permanent (x.tapeA z) := by
    rw [permLaw,permLaw,shortHeld]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht eq
    by_cases early : t≤wholeTime
    · have beforeEq:R t=phaseSpliceOldCfg 6 (run A (phaseSpliceOldCfg 4 c) t):=pre t early
      rw [beforeEq] at eq
      have h := congrArg Fin.val eq
      have bound := (run A (phaseSpliceOldCfg 4 c) t).state.isLt
      change (run A (phaseSpliceOldCfg 4 c) t).state.val=K+5+5 at h
      omega
    · let i:=t-wholeTime
      have time : wholeTime+i=t := by dsimp [i]; omega
      have h := after i (by dsimp [i]; omega)
      rw [time] at h
      rw [h] at eq
      apply firstB i (by dsimp [paid,i] at *; omega)
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  · rw [final]
    exact congrArg (phaseSpliceNewMode (K+5)) yBmode
  · rw [final]
    exact yBa
  · rw [final]
    exact yBb
  · intro t ht
    by_cases early : t≤wholeTime
    · have beforeEq:R t=phaseSpliceOldCfg 6 (run A (phaseSpliceOldCfg 4 c) t):=pre t early
      rw [beforeEq]
      exact visA t early
    · let i:=t-wholeTime
      have time : wholeTime+i=t := by dsimp [i]; omega
      have h := after i (by dsimp [i]; omega)
      rw [time] at h
      rw [h]
      have v := visB i (by dsimp [paid,i] at *; omega)
      exact ⟨v.1.trans localTape,v.2.1,v.2.2⟩
  · intro i hi
    rw [final]
    change slotLo (yB.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      slotHi (yB.tapeA (c.headA+Int.ofNat i))=decide (i+1=width) ∧
      origin (yB.tapeA (c.headA+Int.ofNat i))=(firstSlot && decide (i=0)) ∧
      shortLo (yB.tapeA (c.headA+Int.ofNat i))=_ ∧ shortHi (yB.tapeA (c.headA+Int.ofNat i))=_
    rw [slotLoHeld,slotHiHeld,originHeld,stampA i hi,readLo,readHi,originRead]
    refine ⟨rfl,rfl,rfl,?_,?_⟩
    · by_cases inside : i<m
      · have h := (guidesB i (by simpa using inside)).1
        simpa only [localA] using h
      · have h : ∀ j<1*m,c.headA+Int.ofNat i≠shortSeed.headA+Int.ofNat j := by
          intro j cap eq
          rw [localA] at eq
          rw [Nat.one_mul] at cap
          have same : i=j := Int.ofNat_inj.mp (Int.add_left_cancel eq)
          omega
        have out := outB (c.headA+Int.ofNat i) h
        rw [out]
        change shortLo (x.tapeA (c.headA+Int.ofNat i))=_
        rw [stampA i hi,clearLo]
        exact (decide_eq_false (by omega)).symm
    · by_cases inside : i<m
      · have h := (guidesB i (by simpa using inside)).2
        simpa only [localA,Nat.one_mul] using h
      · have h : ∀ j<1*m,c.headA+Int.ofNat i≠shortSeed.headA+Int.ofNat j := by
          intro j cap eq
          rw [localA] at eq
          rw [Nat.one_mul] at cap
          have same : i=j := Int.ofNat_inj.mp (Int.add_left_cancel eq)
          omega
        have out := outB (c.headA+Int.ofNat i) h
        rw [out]
        change shortHi (x.tapeA (c.headA+Int.ofNat i))=_
        rw [stampA i hi,clearHi]
        exact (decide_eq_false (by omega)).symm
  · intro z
    rw [final]
    exact (permHeld z).trans (keptA z)
  · intro z away
    rw [final]
    have h : ∀ i<1*m,z≠shortSeed.headA+Int.ofNat i := by
      intro i cap
      rw [localA]
      rw [Nat.one_mul] at cap
      exact away i (cap.trans_le fits)
    exact (outB z h).trans (outA z away)
  · have eq : (2*K+4)*m=(2*K+1)*m+3*m := by
      rw [show 2*K+4=2*K+1+3 by omega,Nat.add_mul]
    rw [eq]
    dsimp [paid,shortTime]
    rw [show 3*m=m+(m+m) by omega]
    omega

end TwoTapes.Physical.Preparation
