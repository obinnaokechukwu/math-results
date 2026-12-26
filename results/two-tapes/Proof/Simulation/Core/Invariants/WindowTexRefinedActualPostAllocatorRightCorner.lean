module
public import WindowTexCyclicMeasuredParkedBSeek
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Fixed physical right seek on the already authored short high,
then one paid step to the actual corner. No B guide is guessed. -/
def texRefinedActualPostAllocatorRightCornerTable {a b : Nat}
    (high : Fin b→Bool) : Table 3 a b :=
  fun q x y =>
    if q=0 then ⟨if high y then 1 else 0,x,y,.stay,if high y then .stay else .right⟩
    else if q=1 then ⟨2,x,y,.stay,.right⟩
    else ⟨2,x,y,.stay,.stay⟩

private theorem texRefinedActualCornerEcho {d : Nat} (t : Int→Fin d) (z : Int) :
    overwrite t z (t z)=t := by
  funext y
  by_cases h : y=z <;> simp [overwrite,h]

/-- Actual parked A, true parity anchor, and genuine short ruler
give a paid scan (one tick even, m odd) plus one paid right move.
All raw words and outer guides are held; the corner is first reached
in the selected terminal mode. Uses original native parity semantics. -/
theorem texRefinedActualPostAllocatorRightCorner {a b : Nat}
    (high : Fin b→Bool) (c : Configuration 3 a b) (entry : c.state=0)
    (m K : Nat) (mp : 0<m) (B0 Bc : Int)
    (atB : c.headB=texSlotKNavAnchor B0 m K)
    (align : B0+Int.ofNat (m-1)=Bc-2)
    (chart : ∀ i<m,high (c.tapeB (B0+Int.ofNat i))=decide (i+1=m))
    (ownsA ownsB : Int→Prop) (parked : ownsA c.headA)
    (grant : ∀ z,B0≤z→z≤Bc-1→ ownsB z) :
    let T := texRefinedActualPostAllocatorRightCornerTable (a:=a) high
    let R := run T c
    let width := (if K%2=0 then 1 else m)
    let paid := width+1
    paid≤m+1 ∧ (∀ t<paid,(R t).state≠2) ∧ (R paid).state=2 ∧
    (R paid).headA=c.headA ∧ (R paid).headB=Bc-1 ∧
    (R paid).tapeA=c.tapeA ∧ (R paid).tapeB=c.tapeB ∧
    ∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro T R width paid
  have wp : 0<width := by dsimp [width]; split <;> omega
  have cap : width≤m := by dsimp [width]; split <;> omega
  have hrow : ∀ x y,T 0 x y=⟨if high y then 1 else 0,x,y,.stay,if high y then .stay else .right⟩ := by
    intro x y
    unfold T texRefinedActualPostAllocatorRightCornerTable
    rw [ite_eq_left rfl]
  have atIndex : c.headB=B0+Int.ofNat (m-width) := by
    rw [atB]
    unfold texSlotKNavAnchor
    dsimp [width]
    by_cases even : K%2=0
    · rw [ite_eq_left even,ite_eq_left even]
    · rw [ite_eq_right even,ite_eq_right even,Nat.sub_self]
      exact (Int.add_zero _).symm
  have addr (i : Nat) :
      signedRulerAddress c.headB .right i=B0+Int.ofNat (m-width+i) := by
    rw [atIndex]
    change B0+Int.ofNat (m-width)+1*Int.ofNat i=B0+Int.ofNat (m-width+i)
    have cast : Int.ofNat (m-width+i)=Int.ofNat (m-width)+Int.ofNat i :=
      Int.natCast_add _ _
    rw [cast,Int.one_mul]
    omega
  have seen (i : Nat) (hi : i<width) :
      high (c.tapeB (signedRulerAddress c.headB .right i))=decide (i+1=width) := by
    rw [addr,chart _ (by omega)]
    have eq : m-width+i+1=m ↔ i+1=width := by omega
    simp only [eq]
  have path (i : Nat) (hi : i<width) : ownsB (signedRulerAddress c.headB .right i) := by
    rw [addr]
    apply grant
    · have h : 0≤Int.ofNat (m-width+i) := Int.natCast_nonneg _
      omega
    · have h : m-width+i≤m-1 := by omega
      have le : Int.ofNat (m-width+i)≤Int.ofNat (m-1) := Int.ofNat_le.mpr h
      omega
  obtain ⟨early,done,head,fields⟩ :=
    texMeasuredParkedBSeek T (0:Fin 3) (1:Fin 3) high .right hrow c width wp entry seen ownsA ownsB parked path
  have headHi : (R width).headB=Bc-2 := by
    rw [head,addr]
    have eq : m-width+(width-1)=m-1 := by omega
    rw [eq,align]
  obtain ⟨aHeld,aWords,bWords,_,_⟩ := fields width le_rfl
  have exit : R paid=⟨2,c.tapeA,c.tapeB,c.headA,Bc-1⟩ := by
    change step T (R width)=_
    unfold step
    have row : T (R width).state ((R width).tapeA (R width).headA) ((R width).tapeB (R width).headB)=
      ⟨2,(R width).tapeA (R width).headA,(R width).tapeB (R width).headB,.stay,.right⟩ := by
      rw [done]
      rfl
    rw [row]
    dsimp only
    rw [texRefinedActualCornerEcho,texRefinedActualCornerEcho,aHeld,aWords,bWords,headHi]
    change (⟨2,c.tapeA,c.tapeB,c.headA+0,Bc-2+1⟩ : Configuration 3 a b) = _
    rw [Int.add_zero,show Bc-2+1=Bc-1 by omega]
  refine ⟨by dsimp [paid]; omega,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases ep : t<width
    · rw [early t ep]
      decide
    · have eq : t=width := by dsimp [paid] at ht; omega
      rw [eq,done]
      decide
  · rw [exit]
  · rw [exit]
  · rw [exit]
  · rw [exit]
  · rw [exit]
  · intro t ht
    by_cases ep : t≤width
    · exact ⟨(fields t ep).2.2.2.1,(fields t ep).2.2.2.2⟩
    · have eq : t=paid := by dsimp [paid] at *; omega
      rw [eq,exit]
      change ownsA c.headA ∧ ownsB (Bc-1)
      have nn : 0≤Int.ofNat (m-1) := Int.natCast_nonneg _
      have lo : B0≤Bc-1 := by omega
      exact ⟨parked,grant _ lo le_rfl⟩

end TwoTapes.Physical.Preparation
