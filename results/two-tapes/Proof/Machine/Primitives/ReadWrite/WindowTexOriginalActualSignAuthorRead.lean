module
public import WindowTexOriginalActualSignReserveSeparation
public import WindowTexActualEpochLaneGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The local sign author has two genuine incoming control modes:
mode0 for nonnegative first displacement, mode1 for negative.
Only a current parent-local route transports that mode to the
actual sign cell; before any recursive call the sign is stored
in the actual parent-owned B word. -/
def texOriginalActualSignPutRows {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hr : 0<r) :
    Table 3 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>if q=2 then ⟨q,x,y,.stay,.stay⟩ else
    ⟨2,x,texEpochLaneGuidePut D hr y (Fin.last k) (decide (q=1)),.stay,.stay⟩

def texOriginalActualSignReadRows {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hr : 0<r) :
    Table 3 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>if q=0 then
    ⟨if texEpochLaneGuideRead D hr y (Fin.last k) then 2 else 1,x,y,.stay,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

/-- One actual sign-author tick from the reached physical parent
sign cell. The sign is derived from the actual incoming mode,
not a Nat-index calculation or an arbitrary supplied bool.
All logical lane guides, original raw and recordLeft are held. -/
theorem texOriginalActualSignPutPaid {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hr : 0<r)
    (c : Configuration 3 a (TexEpochRecordGuideSize r*b)) (live : c.state=0∨c.state=1)
    (W : Int) (m j : Nat) (atSign : c.headB=W+Int.ofNat (8*m+1+j))
    (ownsA ownsB writesB : Int→Prop) (oa : ownsA c.headA) (ob : ownsB c.headB) (grant : writesB c.headB) :
    let T := texOriginalActualSignPutRows D hr
    let R := run T c
    let y := R 1
    y.state=2 ∧ y.headA=c.headA ∧ y.headB=W+Int.ofNat (8*m+1+j) ∧ y.tapeA=c.tapeA ∧
    texEpochLaneGuideRead D hr (y.tapeB (W+Int.ofNat (8*m+1+j))) (Fin.last k)=decide (c.state=1) ∧
    (∀ z,z≠W+Int.ofNat (8*m+1+j)→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ i,i≠Fin.last k→texEpochLaneGuideRead D hr (y.tapeB z) i=texEpochLaneGuideRead D hr (c.tapeB z) i) ∧
    (∀ z,texEpochRecordLeftRead hr (y.tapeB z)=texEpochRecordLeftRead hr (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hr) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hr) (c.tapeB z)) ∧
    (∀ t≤1,ownsA (R t).headA ∧ ownsB (R t).headB) ∧ writesB (W+Int.ofNat (8*m+1+j)) := by
  intro T R y
  let v := texEpochLaneGuidePut D hr (c.tapeB c.headB) (Fin.last k) (decide (c.state=1))
  have notStop : c.state≠2 := by rcases live with h|h <;> rw [h] <;> decide
  have echo : overwrite c.tapeA c.headA (c.tapeA c.headA)=c.tapeA := by
    funext i
    by_cases eq : i=c.headA <;> simp [overwrite,eq]
  have stepExact : y=⟨2,c.tapeA,overwrite c.tapeB c.headB v,c.headA,c.headB⟩ := by
    change step T c=_
    unfold step
    dsimp only [T,texOriginalActualSignPutRows]
    rw [ite_eq_right notStop,echo]
    simp only [Motion.delta,Int.add_zero]
    rfl
  have fields := texEpochLaneGuidePutFields D hr (c.tapeB c.headB) (Fin.last k) (decide (c.state=1))
  have body : y.tapeB c.headB=v := by rw [stepExact]; simp [overwrite]
  have outside (z : Int) (hz : z≠c.headB) : y.tapeB z=c.tapeB z := by rw [stepExact]; simp [overwrite,hz]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,atSign ▸ grant⟩
  · rw [stepExact]
  · rw [stepExact]
  · rw [stepExact]; exact atSign
  · rw [stepExact]
  · rw [←atSign,body]; exact fields.1
  · intro z hz
    exact outside z (by rw [atSign]; exact hz)
  · intro z i hi
    by_cases eq : z=c.headB
    · rw [eq,body]; exact fields.2.1 i hi
    · rw [outside z eq]
  · intro z
    by_cases eq : z=c.headB
    · rw [eq,body]; exact fields.2.2.1
    · rw [outside z eq]
  · intro z
    by_cases eq : z=c.headB
    · rw [eq,body]; exact fields.2.2.2
    · rw [outside z eq]
  · intro t ht
    rcases (show t=0∨t=1 by omega) with rfl|rfl
    · exact ⟨oa,ob⟩
    · rw [show R 1=y from rfl,stepExact]
      exact ⟨oa,ob⟩

/-- Each later actual read branches on the stored raw sign bit at
the true reached sign cell; not on any caller input or stale
finite control left over across descending recursion. -/
theorem texOriginalActualSignReadPaid {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hr : 0<r)
    (c : Configuration 3 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W : Int) (m j : Nat) (atSign : c.headB=W+Int.ofNat (8*m+1+j)) :
    let sign := texEpochLaneGuideRead D hr (c.tapeB (W+Int.ofNat (8*m+1+j))) (Fin.last k)
    run (texOriginalActualSignReadRows D hr) c 1=⟨if sign then 2 else 1,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
  intro sign
  change step (texOriginalActualSignReadRows D hr) c=_
  have echo {d : Nat} (tape : Int→Fin d) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  unfold step texOriginalActualSignReadRows
  dsimp only
  rw [entry,ite_eq_left rfl,echo,echo]
  change _=_
  rw [atSign]
  simp only [Motion.delta,Int.add_zero]
  rfl

end TwoTapes.Physical.Preparation
