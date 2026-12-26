module
public import WindowTexActualFirstReturnHomesMeasuredMaterial
public import WindowTexActualFirstReturnPaintMeasuredGenericMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real reset bank has exactly the fixed two-left, K-pass paint,
and seven read-only home modes, i.e. K+11 finite modes. -/
def texActualFirstReturnResetBankMaterial {a b : Nat} (K : Nat)
    (put : Fin a→Bool→Bool→Fin a) (loB hiB : Fin b→Bool) (lowA : Fin a→Bool) :
    Table ((3+(K+1))+((2+2)+3)) a b :=
  phaseSpliceTable (texActualFirstReturnPaintBankMaterial K put loB hiB)
    (texActualFirstReturnHomesBankMaterial lowA hiB)
    (phaseSpliceNewMode 3 (Fin.last K)) 0

/-- From the actually reached painter on the literal fixed reset
table, perform the real home bank, preserving the complete freshly
painted A tape and whole B. No new marker or future configuration
is supplied. The localSeed painter's already measured visit and first-hit
facts are the direct prerequisite. -/
theorem texActualFirstReturnResetJoinMaterial {a b : Nat}
    (K m : Nat) (mPos : 0<m) (kPos : 0<K)
    (put : Fin a→Bool→Bool→Fin a) (loB hiB : Fin b→Bool) (lowA : Fin a→Bool)
    (c : Configuration 3 a b) (B0 : Int) (poseB : c.headB=B0+Int.ofNat (m+1))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<K*m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i))
    (caller : ∀ i≤2,ownsB (B0+Int.ofNat (m-1)+Int.ofNat i)) :
    let paint:=texActualFirstReturnPaintBankMaterial K put loB hiB
    let seed:=phaseSpliceOldCfg (K+1) c
    let R:=run paint seed
    let paid:=2+K*m
    let out:=R paid
    let stop:=phaseSpliceNewMode 3 (Fin.last K)
    (∀ t<paid,(R t).state≠stop) → out.state=stop →
    out.headA=c.headA+Int.ofNat (K*m-1) →
    out.headB=texSlotKNavAnchor B0 m K →
    (∀ t≤paid,(R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB) →
    (∀ i<K*m,lowA (out.tapeA (c.headA+Int.ofNat i))=decide (i=0)) →
    (∀ i<m,hiB (c.tapeB (B0+Int.ofNat i))=decide (i+1=m)) →
    let bank:=texActualFirstReturnResetBankMaterial K put loB hiB lowA
    let Q:=run bank (phaseSpliceOldCfg 7 seed)
    let offset:=if K%2=0 then m-1 else 0
    let tailPaid:=K*m+(m-offset)+2
    let total:=paid+tailPaid
    let ret:=phaseSpliceNewMode (3+(K+1)) (phaseSpliceNewMode (2+2) (2:Fin 3))
    (∀ t<total,(Q t).state≠ret) ∧ (Q total).state=ret ∧
    (Q total).headA=c.headA ∧ (Q total).headB=c.headB ∧
    (∀ t≤paid,Q t=phaseSpliceOldCfg 7 (R t)) ∧
    (∀ t≤total,(Q t).tapeB=c.tapeB ∧ ownsA (Q t).headA ∧ ownsB (Q t).headB) ∧
    (∀ t,paid≤t → t≤total → (Q t).tapeA=out.tapeA) ∧
    total≤(2*K+5)*m := by
  intro paint seed R paid out stop early hit atA atB visits aChart bChart bank Q offset tailPaid total ret
  let localSeed : Configuration 2 a b:=phaseSpliceView 0 out
  let homeBank:=texActualFirstReturnHomesBankMaterial lowA hiB
  have mOffset : offset<m := by
    dsimp [offset]
    split <;> omega
  have tipB : localSeed.headB=B0+Int.ofNat offset := by
    change out.headB=B0+Int.ofNat offset
    rw [atB]
    unfold texSlotKNavAnchor
    by_cases even : K%2=0
    · simp only [offset,ite_eq_left even]
    · simp only [offset,ite_eq_right even,Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero]
  have chartB (i : Nat) (hi : i<m) : hiB (localSeed.tapeB (B0+Int.ofNat i))=decide (i+1=m) := by
    change hiB (out.tapeB (B0+Int.ofNat i))=_
    rw [(visits paid (Nat.le_refl _)).1]
    exact bChart i hi
  obtain ⟨tail,echo⟩:=texActualFirstReturnHomesMeasuredMaterial lowA hiB localSeed rfl c.headA B0
    (K*m) m offset (Nat.mul_pos kPos mPos) mOffset atA tipB aChart chartB ownsA ownsB leaseA leaseB caller
  have tailPos : 0<tailPaid := by dsimp [tailPaid]; omega
  have phase:=runPhaseSpliceAtFirst paint homeBank stop (0:Fin 7) seed paid hit early
  have pre (t : Nat) (ht : t≤paid) : Q t=phaseSpliceOldCfg 7 (R t) := phase.1 t ht
  let childSeed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 localSeed)
  have sameSeed : phaseSpliceView (0:Fin 7) out=childSeed := rfl
  let H:=run homeBank childSeed
  have post (i : Nat) (hi : 0<i) : Q (paid+i)=phaseSpliceNewCfg (3+(K+1)) (H i) := by
    have h:=phase.2 (i-1)
    rw [show i-1+1=i by omega,sameSeed] at h
    exact h
  have endpoint : Q total=phaseSpliceNewCfg (3+(K+1)) (H tailPaid) := post tailPaid tailPos
  have tailEnd : H tailPaid=⟨phaseSpliceNewMode (2+2) (2:Fin 3),out.tapeA,out.tapeB,
      c.headA,B0+Int.ofNat (m-1)+2⟩ := tail.2.1
  have callerEq : B0+Int.ofNat (m-1)+2=c.headB := by
    rw [poseB]
    simp only [Int.ofNat_eq_natCast,Int.natCast_sub (by omega : 1≤m),Int.natCast_add,Int.natCast_one]
    omega
  refine ⟨?_,?_,?_,?_,pre,?_,?_,?_⟩
  · intro t ht bad
    by_cases before : t≤paid
    · rw [pre t before] at bad
      have eq:=congrArg Fin.val bad
      change (R t).state.val=(3+(K+1))+6 at eq
      have within:=(R t).state.isLt
      omega
    · let i:=t-paid
      have date : paid+i=t := by dsimp [i]; omega
      have same:=post i (by dsimp [i]; omega)
      rw [date] at same
      rw [same] at bad
      have eq:=congrArg Fin.val bad
      change (3+(K+1))+(H i).state.val=(3+(K+1))+6 at eq
      exact tail.1 i (by dsimp [i,total] at *; omega) (Fin.ext (Nat.add_left_cancel eq))
  · rw [endpoint,tailEnd]
    rfl
  · rw [endpoint,tailEnd]
    rfl
  · rw [endpoint,tailEnd]
    exact callerEq
  · intro t ht
    by_cases before : t≤paid
    · rw [pre t before]
      exact visits t before
    · let i:=t-paid
      have date : paid+i=t := by dsimp [i]; omega
      have same:=post i (by dsimp [i]; omega)
      rw [date] at same
      rw [same]
      exact ⟨(echo i).2.trans (visits paid (Nat.le_refl _)).1,
        tail.2.2 i (by dsimp [i,total] at *; omega)⟩
  · intro t lower upper
    by_cases equal : t=paid
    · rw [equal,pre paid (Nat.le_refl _)]
      rfl
    · let i:=t-paid
      have date : paid+i=t := by dsimp [i]; omega
      have same:=post i (by dsimp [i]; omega)
      rw [date] at same
      rw [same]
      exact (echo i).1
  · have rest : m-offset≤m := Nat.sub_le _ _
    have expand : (2*K+5)*m=2*(K*m)+5*m := by rw [Nat.add_mul,Nat.mul_assoc]
    rw [expand]
    dsimp [total,paid,tailPaid]
    omega

end TwoTapes.Physical.Preparation
