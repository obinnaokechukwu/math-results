module
public import WindowTexActualEpochUnitRootCloseRawTwelveMaterial
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The genuine actual raw 12-mode close transfers the selected
A/B observers using its per-word lawful writer. This small-type
lemma isolates the interval and guide proof from the deeply nested
fixed physical carrier. The concrete final site supplies the true
native selected writer and all equalities, not an assumed run. -/
theorem texActualEpochUnitRootCloseObservedRawTwelveMeasuredMaterial {a b k g : Nat}
    (put : Fin a → Fin b → Fin a)
    (readA : Fin a → Fin k → Fin g×Bool) (guideA : Fin a → Fin k → Bool)
    (readB : Fin b → Fin k → Fin g×Bool)
    (fields : ∀ x y,(∀ j,readA (put x y) j=readB y j) ∧ guideA (put x y)=guideA x)
    (c : Configuration 12 a b) (entry : c.state=0) (ownsA ownsB writesA : Int → Prop)
    (leaseA : ∀ z,c.headA-2≤z → z≤c.headA+2 → ownsA z∧writesA z)
    (leaseB : ∀ i≤4,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualEpochUnitRootCloseRawTwelveTableMaterial put
    let R:=run T c
    let out:=R 11
    TexEpochMeasuredBankCut T c 11 (11:Fin 12) ownsA ownsB ∧ out.headA=c.headA ∧ out.headB=c.headB ∧
    (∀ i<5,∀ j,readA (out.tapeA (c.headA-2+Int.ofNat i)) j=readB (c.tapeB (c.headB+Int.ofNat i)) j) ∧
    (∀ t≤11,(R t).tapeB=c.tapeB) ∧ (∀ z,guideA (out.tapeA z)=guideA (c.tapeA z)) ∧
    (∀ z,z<c.headA-2 ∨ c.headA+2<z → out.tapeA z=c.tapeA z) ∧
    ∀ z,¬writesA z → out.tapeA z=c.tapeA z :=by
  intro T R out
  obtain ⟨visits,hit,homeA,homeB,words,allB,away,held⟩:=
    texActualEpochUnitRootCloseRawTwelveMeasuredMaterial put c entry ownsA ownsB writesA leaseA leaseB
  have first : ∀ t<11,(R t).state≠11 :=by
    intro t ht eq
    have stateVal : (R t).state.val=t :=(visits t ht.le).1
    have bad : (R t).state.val=11 :=congrArg Fin.val eq
    exact (Nat.ne_of_lt ht) (stateVal.symm.trans bad)
  refine ⟨⟨first,hit,fun t ht=>(visits t ht).2⟩,homeA,homeB,?_,allB,?_,away,held⟩
  · intro i hi j
    have actual : out.tapeA (c.headA-2+Int.ofNat i)=put (c.tapeA (c.headA-2+Int.ofNat i)) (c.tapeB (c.headB+Int.ofNat i)) :=words i hi
    rw [actual]
    exact (fields (c.tapeA (c.headA-2+Int.ofNat i)) (c.tapeB (c.headB+Int.ofNat i))).1 j
  · intro z
    by_cases exterior:z<c.headA-2 ∨ c.headA+2<z
    · have actual : out.tapeA z=c.tapeA z :=away z exterior
      rw [actual]
    · let i:=(z-(c.headA-2)).toNat
      have lo : c.headA-2≤z :=by omega
      have hi : z≤c.headA+2 :=by omega
      have cast : Int.ofNat i=z-(c.headA-2) :=Int.toNat_of_nonneg (by omega)
      have cap : i<5 :=Int.ofNat_lt.mp (by
        change Int.ofNat i<(5:Int)
        rw [cast]
        omega)
      have addr : c.headA-2+Int.ofNat i=z :=by rw [cast]; omega
      have actual : out.tapeA (c.headA-2+Int.ofNat i)=put (c.tapeA (c.headA-2+Int.ofNat i)) (c.tapeB (c.headB+Int.ofNat i)) :=words i cap
      rw [←addr,actual]
      exact (fields (c.tapeA (c.headA-2+Int.ofNat i)) (c.tapeB (c.headB+Int.ofNat i))).2

end TwoTapes.Physical.Preparation
