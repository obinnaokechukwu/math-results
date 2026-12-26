module
public import WindowTexActualFirstReturnShortCapProtectedMaterial
public import WindowTexActualFirstReturnResetJoinMaterial
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fresh physical m-cap rebuild on the same actual B short ruler.
The existing K=1 painter starts at B high, paints one short A strip,
then genuinely returns both heads to Aj,Bc. The controller has
exactly 12 states and its static row law does not read exponent m. -/
theorem texActualFirstReturnShortCapMeasuredMaterial {a p b : Nat}
    (hp : 0<p) (ha0 : 0<a)
    (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (loB hiB : Fin b→Bool)
    (c : Configuration 3 (2*TexSelectedAllocatorFullA p a) b) (entry : c.state=0)
    (B0 : Int) (m : Nat) (mp : 0<m) (pose : c.headB=B0+Int.ofNat (m+1))
    (ownsA ownsB writesA : Int→Prop)
    (approach : ∀ i≤2,ownsB (c.headB-Int.ofNat i))
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i))
    (caller : ∀ i≤2,ownsB (B0+Int.ofNat (m-1)+Int.ofNat i))
    (ruler : ∀ i<m,loB (c.tapeB (B0+Int.ofNat i))=decide (i=0) ∧ hiB (c.tapeB (B0+Int.ofNat i))=decide (i+1=m)) :
    let put:=texActualFirstReturnShortCapPutMaterial hp hw ha hA
    let bits:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>unitRulerBits (texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) w))
    let low:=fun w=>rulerLowBit (bits w)
    let high:=fun w=>rulerHighBit (bits w)
    let keep:=texActualFirstReturnShortCapProtectedMaterial hp hw ha hA
    let deep:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) w)
    let T:=texActualFirstReturnResetBankMaterial 1 put loB hiB low
    let seed:=phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 c)
    let paid:=2+m+(m+m+2)
    let R:=run T seed
    let out:=R paid
    TexOriginalMeasuredWriteBank T seed paid out ownsA ownsB ∧
    out.state=phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3)) ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧
    (∀ t≤paid,(R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ writesA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid,∀ z,keep ((R t).tapeA z)=keep (c.tapeA z) ∧ deep ((R t).tapeA z)=deep (c.tapeA z)) ∧
    (∀ i<m,low (out.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧ high (out.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)) ∧
    (∀ z,(out.tapeA z≠c.tapeA z) → writesA z) ∧ paid≤7*m := by
  intro put bits low high keep deep T seed paid R out
  let ownA:=fun z=>ownsA z ∧ writesA z
  let edge:=fun w=>if high w then (1:Fin 2) else 0
  have keepLaw (w : Fin (2*TexSelectedAllocatorFullA p a)) (l h : Bool) : keep (put w l h)=keep w :=
    texActualFirstReturnShortCapProtectedPutMaterial hp ha0 hN hw ha hA w l h
  have deepLaw (w : Fin (2*TexSelectedAllocatorFullA p a)) (l h : Bool) : deep (put w l h)=deep w :=
    (texActualFirstReturnShortCapPutFieldsMaterial hp ha0 hN hw ha hA w l h).2.2.2.1
  have fields (w : Fin (2*TexSelectedAllocatorFullA p a)) (l h : Bool) :
      low (put w l h)=l ∧ high (put w l h)=h ∧ low (put w l h)=l ∧ edge (put w l h)=(if h then 1 else 0) := by
    have hfields:=texActualFirstReturnShortCapPutFieldsMaterial hp ha0 hN hw ha hA w l h
    have lo : low (put w l h)=l := hfields.1
    have hi : high (put w l h)=h := hfields.2.1
    refine ⟨lo,hi,lo,?_⟩
    unfold edge
    rw [hi]
  have actualLease (i : Nat) (hi : i<1*m) : ownA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i) := by
    rw [Nat.one_mul] at hi
    exact ⟨leaseA i hi,(leaseA i hi).2⟩
  obtain ⟨early,hit,aHead,bHead,visits,holds,chart,outside⟩:=
    texActualFirstReturnPaintMeasuredGenericMaterial put loB hiB keep deep low high low edge
      keepLaw deepLaw fields c entry 1 m (by decide) mp B0 pose ownA ownsB writesA approach actualLease leaseB ruler
  obtain ⟨first,done,atA,atB,pre,allVisits,afterA,cap⟩:=
    texActualFirstReturnResetJoinMaterial 1 m mp (by decide) put loB hiB low c B0 pose ownA ownsB
      (fun i hi=>(actualLease i hi).1) leaseB caller early hit aHead bHead visits
      (fun i hi=>(chart i hi).1) (fun i hi=>(ruler i hi).2)
  let paint:=texActualFirstReturnPaintBankMaterial 1 put loB hiB
  let paintRun:=run paint (phaseSpliceOldCfg 2 c)
  let paintPaid:=2+m
  have totalEq : 2+1*m+(1*m+(m-(if 1%2=0 then m-1 else 0))+2)=paid := by
    change 2+1*m+(1*m+(m-0)+2)=paid
    simp only [Nat.one_mul,Nat.sub_zero,paid]
  have first' : ∀ t<paid,(R t).state≠phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3)) := by
    intro t ht
    exact first t (by rw [totalEq]; exact ht)
  have visits' (t : Nat) (ht : t≤paid) :
      (R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ writesA (R t).headA ∧ ownsB (R t).headB := by
    have v:=allVisits t (by rw [totalEq]; exact ht)
    exact ⟨v.1,v.2.1.1,v.2.1.2,v.2.2⟩
  have done' : out.state=phaseSpliceNewMode (3+2) (phaseSpliceNewMode (2+2) (2:Fin 3)) := by
    rw [totalEq] at done
    exact done
  have endA : out.headA=c.headA := by rw [totalEq] at atA; exact atA
  have endB : out.headB=c.headB := by rw [totalEq] at atB; exact atB
  have tapeEq : out.tapeA=(paintRun paintPaid).tapeA := by
    have h:=afterA paid (by dsimp [paid]; omega) (by rw [totalEq])
    change (R paid).tapeA=(paintRun (2+1*m)).tapeA at h
    rw [Nat.one_mul] at h
    exact h
  refine ⟨⟨?_,rfl,?_⟩,done',endA,endB,visits',?_,?_,?_,?_⟩
  · intro t ht
    rw [done']
    exact first' t ht
  · intro t ht
    have v:=visits' t ht
    exact ⟨v.2.1,v.2.2.2⟩
  · intro t ht z
    by_cases prior : t≤paintPaid
    · have h : R t=phaseSpliceOldCfg 7 (paintRun t) := pre t (by simpa only [Nat.one_mul,paintPaid] using prior)
      rw [h]
      exact holds t (by simpa only [Nat.one_mul,paintPaid] using prior) z
    · have h:=afterA t (by simpa only [Nat.one_mul,paintPaid] using (Nat.le_of_lt (Nat.lt_of_not_ge prior))) (by rw [totalEq]; exact ht)
      change (R t).tapeA=(paintRun (2+1*m)).tapeA at h
      rw [h]
      exact holds (2+1*m) le_rfl z
  · intro i hi
    rw [tapeEq]
    have h:=chart i (by simpa only [Nat.one_mul] using hi)
    simpa only [Nat.one_mul] using And.intro h.1 h.2.1
  · intro z diff
    by_contra no
    apply diff
    rw [tapeEq]
    have h:=outside z (fun i hi eq=>no (by rw [eq]; exact (leaseA i (by simpa only [Nat.one_mul] using hi)).2))
    simpa only [Nat.one_mul] using h
  · rw [totalEq] at cap
    exact cap

end TwoTapes.Physical.Preparation
