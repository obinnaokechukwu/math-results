module
public import WindowTexActualReversePhysicalBVisitMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual paid physical B corridor. Real visited range and endpoint
are supplied by the measured bank, not a prescribed path. -/
theorem texActualReverseBpPhysicalCorridorMaterial {q a b : Nat}
    (T : Table q a b) (seed : Configuration q a b) (paid width : Nat)
    (ownsA ownsB writeGuide : Int→Prop)
    (endB : (run T seed paid).headB=seed.headB-Int.ofNat width)
    (bound : ∀ t≤paid,ownsA (run T seed t).headA ∧
      ∃ i≤width,(run T seed t).headB=seed.headB-Int.ofNat i)
    (leaseB : ∀ i≤width,ownsB (seed.headB-Int.ofNat i))
    (writes : ∀ i≤width,writeGuide (seed.headB-Int.ofNat i)) :
    let R:=run T seed
    (∀ i<width,∃ t<paid,(R t).headB=seed.headB-Int.ofNat i ∧ writeGuide (R t).headB) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t<paid,writeGuide (R t).headB) ∧
    ∀ z,z<seed.headB-Int.ofNat width ∨ seed.headB<z → (R paid).tapeB z=seed.tapeB z := by
  intro R
  have negStep (t : Nat) : -(R (t+1)).headB≤-(R t).headB+1 := by
    have h : (R t).headB-1≤(R (t+1)).headB := texRefinedPhysicalRunBMinusOne T seed t
    omega
  have final : (R paid).headB=seed.headB-(width:Int) := endB
  have visited (i : Nat) (inside : i<width) : ∃ t<paid,(R t).headB=seed.headB-Int.ofNat i := by
    obtain ⟨t,ht,atI⟩ :=
      texRefinedPhysicalWalkVisitsBelowFinal (fun t=> -(R t).headB) negStep paid (-(seed.headB-Int.ofNat i))
        (by change -seed.headB≤-(seed.headB-(i:Int)); omega)
        (by
          change -(seed.headB-(i:Int))< -(R paid).headB
          rw [final]
          have castLt : (i:Int)<(width:Int) := by omega
          omega)
    exact ⟨t,ht,by omega⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i inside
    obtain ⟨t,ht,atI⟩ := visited i inside
    exact ⟨t,ht,atI,atI.symm ▸ writes i inside.le⟩
  · intro t ht
    obtain ⟨a,i,hi,eq⟩ := bound t ht
    exact ⟨a,eq.symm ▸ leaseB i hi⟩
  · intro t ht
    obtain ⟨_,i,hi,eq⟩ := bound t ht.le
    exact eq.symm ▸ writes i hi
  · intro z off
    apply texRefinedUnscannedBExteriorMaterial T seed paid z
    intro t ht eq
    obtain ⟨_,i,hi,head⟩ := bound t ht.le
    change (R t).headB=seed.headB-Int.ofNat i at head
    change z=(R t).headB at eq
    rw [head] at eq
    change z=seed.headB-(i:Int) at eq
    change z<seed.headB-(width:Int) ∨ seed.headB<z at off
    have castBound : (i:Int)≤(width:Int) := by omega
    have castNonneg : 0≤(i:Int) := by omega
    rcases off with low|high <;> omega

end TwoTapes.Physical.Preparation
