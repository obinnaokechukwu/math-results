module

public import WindowTexActualRootFreshGuideCoreMaterial

@[expose] public section

namespace TwoTapes.Physical.Preparation

variable {b rawCount dataCount : Nat} (G : TexActualRootFreshGuideCodecMaterial b rawCount dataCount)

/-- Finalized high/low tags are independent of every initial tag. -/
theorem texActualRootFreshGuideCompletedTagMaterial
    (tape : Int → Fin b) (P : Int) (N i : Nat) (hi : i≤4*N) :
    texActualRootFreshGuideRawTagMaterial G (id
      (texActualRootFreshGuideCompletedTapeMaterial G tape P N (P+Int.ofNat i))) =
      (if i=4*N then 2 else if i=0 then 1 else 0) := by
  let z := P+Int.ofNat i
  have pos : 0≤Int.ofNat i := Int.natCast_nonneg i
  unfold texActualRootFreshGuideCompletedTapeMaterial
  by_cases e : i=4*N
  · subst i
    have field := (texActualRootFreshGuideStoreFieldsMaterial G
      (tape (P+Int.ofNat (4*N))) 2).2.1
    change texActualRootFreshGuideRawTagMaterial G (id
      (if P+Int.ofNat (4*N) = P+Int.ofNat (4*N) then _ else _)) = _
    simpa only [ite_true,id] using field
  · have low : i<4*N := Nat.lt_of_le_of_ne hi e
    have cast : Int.ofNat i < Int.ofNat (4*N) := Int.ofNat_lt.mpr low
    have ne : z ≠ P+Int.ofNat (4*N) := by dsimp only [z]; omega
    have inside : P≤z ∧ z<P+Int.ofNat (4*N) := by dsimp only [z]; omega
    have zero : z=P ↔ i=0 := by
      constructor
      · intro hz
        apply Int.ofNat_inj.mp
        apply Int.add_left_cancel (a := P)
        calc
          P+Int.ofNat i = P := hz
          _ = P+Int.ofNat 0 := by simp
      · intro h
        change P + Int.ofNat i = P
        rw [h]
        change P + (0 : Int) = P
        exact Int.add_zero P
    change texActualRootFreshGuideRawTagMaterial G (id
      (if z=P+Int.ofNat (4*N) then _ else
        texActualRootFreshGuideClearedPrefixMaterial G tape P (4*N) z)) = _
    rw [ite_eq_right ne, ite_eq_right e]
    have w : texActualRootFreshGuideClearedPrefixMaterial G tape P (4*N) z =
        texActualRootFreshGuideStoreMaterial G (tape z) (if z=P then 1 else 0) :=
      ite_eq_left inside
    rw [w]
    exact ((texActualRootFreshGuideStoreFieldsMaterial G (tape z)
      (if z=P then 1 else 0)).2.1).trans (if_congr zero rfl rfl)

theorem texActualRootFreshGuideCompletedFieldsMaterial
    (tape : Int → Fin b) (P : Int) (N : Nat) (positive : 0<N) :
    let ready := texActualRootFreshGuideCompletedTapeMaterial G tape P N
    (∀ i ≤ 4*N, texActualRootFreshGuideRawHighMaterial G (id
      (ready (P+Int.ofNat i))) = decide (i=4*N)) ∧
    (∀ i ≤ 4*N, texActualRootFreshGuideLowMaterial G (ready (P+Int.ofNat i)) = decide (i=0)) ∧
    (∀ z, texActualRootFreshGuideRawDataMaterial G (id (ready z)) =
      texActualRootFreshGuideRawDataMaterial G (id (tape z)) ∧
      texActualRootFreshGuideRecordTupleMaterial G (ready z) =
        texActualRootFreshGuideRecordTupleMaterial G (tape z)) ∧
    (∀ z, (z < P ∨ P+Int.ofNat (4*N) < z) → ready z = tape z) := by
  intro ready
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold texActualRootFreshGuideRawHighMaterial
    change decide (texActualRootFreshGuideRawTagMaterial G (id (ready (P+Int.ofNat i)))=2)=decide (i=4*N)
    rw [show texActualRootFreshGuideRawTagMaterial G (id
      (ready (P+Int.ofNat i))) = (if i=4*N then 2 else if i=0 then 1 else 0) from
        texActualRootFreshGuideCompletedTagMaterial G tape P N i hi]
    by_cases e : i=4*N <;> by_cases z : i=0 <;> simp [e,z]
  · intro i hi
    unfold texActualRootFreshGuideLowMaterial
    rw [show texActualRootFreshGuideRawTagMaterial G (id
      (ready (P+Int.ofNat i))) = (if i=4*N then 2 else if i=0 then 1 else 0) from
        texActualRootFreshGuideCompletedTagMaterial G tape P N i hi]
    have n0 : N≠0 := Nat.ne_of_gt positive
    by_cases e : i=4*N
    · simp [e,n0]
    · by_cases z : i=0
      · simp [z,n0]
      · simp [e,z]
  · intro z
    change (let y := if z=P+Int.ofNat (4*N) then
        texActualRootFreshGuideStoreMaterial G (tape (P+Int.ofNat (4*N))) 2
      else texActualRootFreshGuideClearedPrefixMaterial G tape P (4*N) z
      ; texActualRootFreshGuideRawDataMaterial G (id y) =
        texActualRootFreshGuideRawDataMaterial G (id (tape z)) ∧
        texActualRootFreshGuideRecordTupleMaterial G y =
          texActualRootFreshGuideRecordTupleMaterial G (tape z))
    by_cases e : z=P+Int.ofNat (4*N)
    · subst z
      have f := texActualRootFreshGuideStoreFieldsMaterial G (tape (P+Int.ofNat (4*N))) 2
      simpa only [ite_true,id] using And.intro f.1 f.2.2
    · simp only [ite_eq_right e]
      unfold texActualRootFreshGuideClearedPrefixMaterial
      by_cases h : P≤z ∧ z<P+Int.ofNat (4*N)
      · rw [ite_eq_left h]
        have f := texActualRootFreshGuideStoreFieldsMaterial G (tape z) (if z=P then 1 else 0)
        exact ⟨f.1,f.2.2⟩
      · rw [ite_eq_right h]
        exact ⟨rfl,rfl⟩
  · intro z exterior
    have pos : 0 ≤ Int.ofNat (4*N) := Int.natCast_nonneg _
    have ne : z≠P+Int.ofNat (4*N) := by omega
    have outside : ¬(P≤z ∧ z<P+Int.ofNat (4*N)) := by omega
    change (if z=P+Int.ofNat (4*N) then _ else
      texActualRootFreshGuideClearedPrefixMaterial G tape P (4*N) z) = _
    rw [ite_eq_right ne]
    exact ite_eq_right outside

end TwoTapes.Physical.Preparation
