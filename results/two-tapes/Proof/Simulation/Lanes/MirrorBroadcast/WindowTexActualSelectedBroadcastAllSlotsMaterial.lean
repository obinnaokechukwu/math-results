module
public import WindowTexActualSelectedBroadcastCohortOneSlotMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual fixed six-mode safe template broadcast over every
ordinary slot and the genuinely authored final sentinel.
The reflected B mirror remains at its same high and unchanged
through the whole run. Every slot gets its selected prefix and
true current short ruler. Earlier original nav fields and all
future raw slot words are retained on the same actual trace. -/
theorem texActualSelectedBroadcastAllSlotsMaterial {a p k g b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (prefB highB lowB : Fin b → Bool)
    (c : Configuration 6 (TexActualSuccessShiftA p a) b)
    (m used width N : Nat) (mp : 0<m) (room : m≤width) (entry : c.state=0)
    (sentinel : ∀ j≤N,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat (j*width)))=
      (if j=N then (1:Fin 2) else 0))
    (mirror : ∀ i<m,let y:=c.tapeB (signedRulerAddress c.headB .left i)
      prefB y=decide (i<used) ∧ highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (whole : ∀ j<N,∀ i<width,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA (c.headA+Int.ofNat (j*width+i)))))=decide (i+1=width))
    (ownsA ownsB writeA : Int → Prop)
    (leaseA : ∀ i≤N*width,ownsA (c.headA+Int.ofNat i))
    (scratch : ∀ j<N,∀ i<m,writeA (c.headA+Int.ofNat (j*width+i)))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress c.headB .left i)) :
    let T := texActualSelectedBroadcastCohortTableMaterial hN hw ha hA hp E lane prefB highB lowB
    let paid := N*(width+m+3)+1
    let y := run T c paid
    (∀ t<paid,(run T c t).state≠(5:Fin 6)) ∧ y.state=5 ∧
    y.headA=c.headA+Int.ofNat (N*width) ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
    (∀ j<N,∀ i<m,let w:=y.tapeA (c.headA+Int.ofNat (j*width+i))
      texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E w lane=
        ((texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E (c.tapeA (c.headA+Int.ofNat (j*width+i))) lane).1,decide (i<used)) ∧
      texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
      stationarySlotPayload (by decide : 0<2) w=0) ∧
    (∀ j≤N,stationarySlotPayload (by decide : 0<2) (y.tapeA (c.headA+Int.ofNat (j*width)))=
      (if j=N then (1:Fin 2) else 0)) ∧
    (∀ z,texActualMovingStageNavReadMaterial hN hw ha hA hp (y.tapeA z)=
      texActualMovingStageNavReadMaterial hN hw ha hA hp (c.tapeA z) ∧
      texActualSelectedBroadcastOlderBitsMaterial (y.tapeA z)=texActualSelectedBroadcastOlderBitsMaterial (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E (y.tapeA z) j=
      texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E (c.tapeA z) j) ∧
    (∀ z,(∀ j<N,∀ i<m,z≠c.headA+Int.ofNat (j*width+i)) → y.tapeA z=c.tapeA z) ∧
    (∀ t≤paid,ownsA (run T c t).headA ∧ ownsB (run T c t).headB) := by
  intro T paid y
  let per := width+m+3
  let A := fun j : Nat => c.headA+Int.ofNat (j*width)
  have offsetAddr (j i : Nat) : A j+Int.ofNat i=c.headA+Int.ofNat (j*width+i) := by
    dsimp [A]
    omega
  have stepAddr (j : Nat) : A (j+1)=A j+Int.ofNat width := by
    rw [offsetAddr]
    change c.headA+Int.ofNat ((j+1)*width)=c.headA+Int.ofNat (j*width+width)
    rw [Nat.succ_mul]
  have nonnegative (i : Nat) : (0:Int)≤Int.ofNat i := Int.ofNat_le.mpr (Nat.zero_le _)
  let nav := texActualMovingStageNavReadMaterial hN hw ha hA hp
  let datum := texEpochIncomingSlotDatum
    (h:=TexActualDetectorDeepRawA a) hp E
  let inv (j : Nat) : Prop :=
    let x:=run T c (j*per)
    x.state=0 ∧ x.headA=A j ∧ x.headB=c.headB ∧ x.tapeB=c.tapeB ∧
    (∀ z,A j≤z → x.tapeA z=c.tapeA z) ∧
    (∀ l<j,∀ i<m,let w:=x.tapeA (A l+Int.ofNat i)
      datum w lane=((datum (c.tapeA (A l+Int.ofNat i)) lane).1,decide (i<used)) ∧
      texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
      stationarySlotPayload (by decide : 0<2) w=0) ∧
    (∀ z,nav (x.tapeA z)=nav (c.tapeA z) ∧ texActualSelectedBroadcastOlderBitsMaterial (x.tapeA z)=texActualSelectedBroadcastOlderBitsMaterial (c.tapeA z)) ∧
    (∀ l≠lane,∀ z,datum (x.tapeA z) l=datum (c.tapeA z) l) ∧
    (∀ z,(∀ l<j,∀ i<m,z≠A l+Int.ofNat i) → x.tapeA z=c.tapeA z) ∧
    (∀ t≤j*per,(run T c t).state≠(5:Fin 6) ∧ ownsA (run T c t).headA ∧ ownsB (run T c t).headB)
  have zeroInv : inv 0 := by
    unfold inv
    rw [Nat.zero_mul]
    refine ⟨entry,?_,rfl,rfl,fun _ _=>rfl,?_,(fun _=>⟨rfl,rfl⟩),(fun _ _ _=>rfl),(fun _ _=>rfl),?_⟩
    · change c.headA=A 0
      simp [A]
    · intro l impossible; exact (Nat.not_lt_zero _ impossible).elim
    · intro t ht
      have eq : t=0 := by omega
      subst t
      change c.state≠(5:Fin 6) ∧ ownsA c.headA ∧ ownsB c.headB
      exact ⟨by rw [entry]; decide,by simpa using leaseA 0 (Nat.zero_le _),
        by simpa [signedRulerAddress] using leaseB 0 mp⟩
  have extend (j : Nat) (hj : j<N) (prev : inv j) : inv (j+1) := by
    let x:=run T c (j*per)
    obtain ⟨mode,atA,atB,heldB,future,painted,navHeld,otherHeld,exteriorHeld,oldVisits⟩ := prev
    have addr (i : Nat) : x.headA+Int.ofNat i=c.headA+Int.ofNat (j*width+i) := by
      rw [atA]
      exact offsetAddr j i
    have ordinary : stationarySlotPayload (by decide : 0<2) (x.tapeA x.headA)≠1 := by
      rw [future x.headA (by rw [atA]),atA,sentinel j hj.le,ite_eq_right (Nat.ne_of_lt hj)]
      decide
    have currentMirror (i : Nat) (hi : i<m) : let y:=x.tapeB (signedRulerAddress x.headB .left i)
        prefB y=decide (i<used) ∧ highB y=decide (i=0) ∧ lowB y=decide (i+1=m) := by
      change prefB (x.tapeB (signedRulerAddress x.headB .left i))=_ ∧ _ ∧ _
      rw [atB,heldB]; exact mirror i hi
    have currentWhole (i : Nat) (hi : i<width) :
        rulerHighBit (unitRulerBits (nav (x.tapeA (x.headA+Int.ofNat i))))=decide (i+1=width) := by
      have bound : A j≤x.headA+Int.ofNat i := by
        rw [atA]
        have nn:=nonnegative i
        omega
      rw [future _ bound,addr i]
      exact whole j hj i hi
    have aLease (i : Nat) (hi : i≤width) : ownsA (x.headA+Int.ofNat i) := by
      rw [addr]
      apply leaseA
      have bound := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul j width] at bound
      omega
    have aScratch (i : Nat) (hi : i<m) : writeA (x.headA+Int.ofNat i) := by
      rw [addr]; exact scratch j hj i hi
    have bLease (i : Nat) (hi : i<m) : ownsB (signedRulerAddress x.headB .left i) := by
      rw [atB]; exact leaseB i hi
    obtain ⟨early,nMode,nA,nB,nTape,visits,ink,nNav,nOther,outside⟩ :=
      texActualSelectedBroadcastCohortOneSlotMaterial h0 hN hw ha hA hp E lane prefB highB lowB
        x m used width mp room mode ordinary currentMirror currentWhole ownsA ownsB writeA aLease aScratch bLease
    let next := run T x per
    have actual : run T c ((j+1)*per)=next := by
      rw [Nat.succ_mul j per]
      exact (texActualBroadcastRunAppendMaterial T c (j*per) per).symm
    have nextA : next.headA=A (j+1) := by
      change (run T x per).headA=_
      rw [nA,atA,←stepAddr]
    have nextFuture (z : Int) (hz : A (j+1)≤z) : next.tapeA z=c.tapeA z := by
      have off (i : Nat) (hi : i<m) : z≠x.headA+Int.ofNat i := by
        rw [atA]
        intro eq
        have lt : Int.ofNat i<Int.ofNat width := Int.ofNat_lt.mpr (hi.trans_le room)
        rw [stepAddr,eq] at hz
        omega
      have prior : A j≤z := by
        rw [stepAddr] at hz
        have nn:=nonnegative width
        omega
      exact (outside z off).trans (future z prior)
    have nextPaint (l : Nat) (hl : l<j+1) (i : Nat) (hi : i<m) :
        let w:=next.tapeA (A l+Int.ofNat i)
        datum w lane=((datum (c.tapeA (A l+Int.ofNat i)) lane).1,decide (i<used)) ∧
        texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
        stationarySlotPayload (by decide : 0<2) w=0 := by
      by_cases earlier : l<j
      · have bound := Nat.mul_le_mul_right width (Nat.succ_le_of_lt earlier)
        rw [Nat.succ_mul l width] at bound
        have off (k : Nat) (hk : k<m) : A l+Int.ofNat i≠x.headA+Int.ofNat k := by
          rw [addr,offsetAddr]
          intro eq
          have castEq : l*width+i=j*width+k := Int.ofNat_inj.mp (Int.add_left_cancel eq)
          omega
        have kept : next.tapeA (A l+Int.ofNat i)=x.tapeA (A l+Int.ofNat i) := outside _ off
        rw [kept]
        exact painted l earlier i hi
      · have eq : l=j := by omega
        subst l
        have h:=ink i hi
        rw [atA] at h
        have oldWord : x.tapeA (A j+Int.ofNat i)=c.tapeA (A j+Int.ofNat i) := future _ (by have nn:=nonnegative i; omega)
        rw [oldWord] at h
        exact h
    have nextVisits (t : Nat) (ht : t≤(j+1)*per) :
        (run T c t).state≠(5:Fin 6) ∧ ownsA (run T c t).headA ∧ ownsB (run T c t).headB := by
      by_cases before : t≤j*per
      · exact oldVisits t before
      · let i:=t-j*per
        have eq : j*per+i=t := by dsimp [i]; omega
        have inside : i≤per := by rw [Nat.succ_mul j per] at ht; dsimp [i]; omega
        rw [←eq,←texActualBroadcastRunAppendMaterial T c (j*per) i]
        refine ⟨?_,(visits i inside).1,(visits i inside).2⟩
        by_cases last : i=per
        · change (run T x i).state≠5
          rw [last]
          exact (by rw [show (run T x per).state=0 from nMode]; decide)
        · exact early i (by omega)
    unfold inv
    dsimp only
    rw [actual]
    refine ⟨nMode,nextA,nB.trans atB,nTape.trans heldB,nextFuture,nextPaint,
      (fun z=>⟨(nNav z).1.trans (navHeld z).1,(nNav z).2.trans (navHeld z).2⟩),
      (fun l hl z=>(nOther l hl z).trans (otherHeld l hl z)),?_,nextVisits⟩
    intro z off
    exact (outside z (fun i hi=>by rw [atA]; exact off j (Nat.lt_succ_self j) i hi)).trans
      (exteriorHeld z (fun l hl i hi=>off l (Nat.lt_trans hl (Nat.lt_succ_self j)) i hi))
  have allSlots (j : Nat) (hj : j≤N) : inv j := by
    induction j with
    | zero=>exact zeroInv
    | succ j ih=>exact extend j (by omega) (ih (by omega))
  let x:=run T c (N*per)
  obtain ⟨mode,atA,atB,heldB,future,painted,navHeld,otherHeld,exteriorHeld,visits⟩ := allSlots N (Nat.le_refl _)
  have stop : stationarySlotPayload (by decide : 0<2) (x.tapeA x.headA)=1 := by
    rw [future x.headA (by rw [atA]),atA,sentinel N (Nat.le_refl _),ite_eq_left rfl]
  have echo {q : Nat} (w : Int → Fin q) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z
    · simp [overwrite,eq]
    · simp [overwrite,eq]
  have final : y=⟨5,x.tapeA,c.tapeB,A N,c.headB⟩ := by
    change step T x=_
    have row : T 0 (x.tapeA x.headA) (x.tapeB x.headB)=⟨5,x.tapeA x.headA,x.tapeB x.headB,.stay,.stay⟩ := by
      change (⟨if decide (stationarySlotPayload (by decide : 0<2) (x.tapeA x.headA)=(1:Fin 2)) then 5 else 1,
        x.tapeA x.headA,x.tapeB x.headB,.stay,.stay⟩ : Instruction 6 (TexActualSuccessShiftA p a) b)=_
      simp [stop]
    unfold step
    rw [mode,row]
    simp [echo,Motion.delta]
    exact ⟨heldB,atA,atB⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact (visits t (by change t<N*(width+m+3)+1 at ht; change t≤N*(width+m+3); omega)).1
  · rw [final]
  · rw [final]
  · rw [final]
  · rw [final]
  · intro j hj i hi
    rw [final]
    have h:=painted j hj i hi
    rw [offsetAddr j i] at h
    exact h
  · intro j hj
    rw [final]
    by_cases last : j=N
    · subst j
      rw [future _ (by rfl)]
      exact sentinel N (Nat.le_refl _)
    · have earlier : j<N := Nat.lt_of_le_of_ne hj last
      have h:=(painted j earlier 0 mp).2.2
      have z : A j+Int.ofNat 0=A j := Int.add_zero _
      rw [z] at h
      rw [ite_eq_right last]
      exact h
  · rw [final]; exact navHeld
  · rw [final]; exact otherHeld
  · intro z off
    rw [final]
    apply exteriorHeld z
    intro l hl i hi
    rw [offsetAddr l i]
    exact off l hl i hi
  · intro t ht
    by_cases before : t≤N*per
    · exact ⟨(visits t before).2.1,(visits t before).2.2⟩
    · have eq : t=paid := by dsimp [paid,per] at *; omega
      rw [eq]
      change ownsA y.headA ∧ ownsB y.headB
      rw [final]
      exact ⟨leaseA (N*width) (Nat.le_refl _),by simpa [signedRulerAddress] using leaseB 0 mp⟩

end TwoTapes.Physical.Preparation
