module

public import WindowTexActualRootFreshGuideGeometryMaterial
public import WindowTexActualRootFreshGuideRowsMaterial

@[expose] public section

namespace TwoTapes.Physical.Preparation

variable {b rawCount dataCount : Nat} (G : TexActualRootFreshGuideCodecMaterial b rawCount dataCount)

def texActualRootFreshGuideStampPoseMaterial {u : Nat} (c : Configuration 10 u b)
    (N : Nat) : Configuration 10 u b :=
  ⟨7, c.tapeA, texActualRootFreshGuideClearedPrefixMaterial G c.tapeB c.headB (4*N),
    c.headA+Int.ofNat (N-1), c.headB+Int.ofNat (4*N)⟩

def texActualRootFreshGuideRewindPoseMaterial {u : Nat} (c : Configuration 10 u b)
    (N r : Nat) : Configuration 10 u b :=
  ⟨8, c.tapeA, texActualRootFreshGuideCompletedTapeMaterial G c.tapeB c.headB N,
    c.headA+Int.ofNat (N-1-r), c.headB+Int.ofNat (4*N-r)⟩

def texActualRootFreshGuideDonePoseMaterial {u : Nat} (c : Configuration 10 u b)
    (N : Nat) : Configuration 10 u b :=
  ⟨9, c.tapeA, texActualRootFreshGuideCompletedTapeMaterial G c.tapeB c.headB N,
    c.headA, c.headB⟩

private theorem texActualRootFreshGuideTerminalRestoreMaterial {q : Nat} (tape : Int → Fin q) (z : Int) :
    overwrite tape z (tape z) = tape := by
  funext i
  by_cases h : i=z
  · subst i
    simp [overwrite]
  · simp [overwrite,h]

theorem texActualRootFreshGuideActualStampMaterial {u : Nat} (lowA highA : Fin u → Bool)
    (c : Configuration 10 u b) (N : Nat) :
    step (texActualRootFreshGuideAuthorTableMaterial G lowA highA)
      (texActualRootFreshGuideStampPoseMaterial G c N) = texActualRootFreshGuideRewindPoseMaterial G c N 0 := by
  let x := texActualRootFreshGuideStampPoseMaterial G c N
  let T := texActualRootFreshGuideAuthorTableMaterial G lowA highA
  have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB) =
      ⟨8, x.tapeA x.headA,
        texActualRootFreshGuideStoreMaterial G (x.tapeB x.headB) 2, .stay, .stay⟩ := rfl
  change step T x = _
  unfold step
  rw [row]
  have word : x.tapeB x.headB = c.tapeB (c.headB+Int.ofNat (4*N)) :=
    texActualRootFreshGuideClearAtMaterial G c.tapeB c.headB (4*N)
  change (⟨8, overwrite x.tapeA x.headA (x.tapeA x.headA),
    overwrite x.tapeB x.headB (texActualRootFreshGuideStoreMaterial G (x.tapeB x.headB) 2),
    x.headA+0, x.headB+0⟩ : Configuration 10 u b) = _
  rw [texActualRootFreshGuideTerminalRestoreMaterial, word, Int.add_zero, Int.add_zero]
  simp only [x, texActualRootFreshGuideStampPoseMaterial, texActualRootFreshGuideRewindPoseMaterial, Nat.sub_zero, texActualRootFreshGuideCompletedTapeMaterial]

theorem texActualRootFreshGuideActualRewindStepMaterial {u : Nat} (lowA highA : Fin u → Bool)
    (c : Configuration 10 u b) (atRewind : c.state=8) :
    let amin := lowA (c.tapeA c.headA)
    let bmin := texActualRootFreshGuideLowMaterial G (c.tapeB c.headB)
    step (texActualRootFreshGuideAuthorTableMaterial G lowA highA) c =
      ⟨if amin && bmin then 9 else 8, c.tapeA, c.tapeB,
        (if amin then c.headA else c.headA-1), (if bmin then c.headB else c.headB-1)⟩ := by
  intro amin bmin
  let T := texActualRootFreshGuideAuthorTableMaterial G lowA highA
  have row : T c.state (c.tapeA c.headA) (c.tapeB c.headB) =
      ⟨if amin && bmin then 9 else 8, c.tapeA c.headA, c.tapeB c.headB,
        (if amin then .stay else .left), (if bmin then .stay else .left)⟩ := by
    rw [atRewind]
    rfl
  change step T c = _
  unfold step
  rw [row]
  cases ha : amin <;> cases hb : bmin <;>
    simp [Motion.delta,texActualRootFreshGuideTerminalRestoreMaterial,sub_eq_add_neg]

theorem texActualRootFreshGuideRewindLegMaterial {u : Nat} (lowA highA : Fin u → Bool)
    (c : Configuration 10 u b) (N : Nat) (positive : 0<N)
    (lowChart : ∀ i < N, lowA (c.tapeA (c.headA+Int.ofNat i)) = decide (i=0)) :
    let S := run (texActualRootFreshGuideAuthorTableMaterial G lowA highA)
      (texActualRootFreshGuideRewindPoseMaterial G c N 0)
    (∀ r≤4*N, S r = texActualRootFreshGuideRewindPoseMaterial G c N r) ∧ S (4*N+1) = texActualRootFreshGuideDonePoseMaterial G c N := by
  intro S
  let T := texActualRootFreshGuideAuthorTableMaterial G lowA highA
  have lowB := (texActualRootFreshGuideCompletedFieldsMaterial G
    c.tapeB c.headB N positive).2.1
  have rewindAt (r : Nat) (hr : r≤4*N) :
      step T (texActualRootFreshGuideRewindPoseMaterial G c N r) =
        if r=4*N then texActualRootFreshGuideDonePoseMaterial G c N else texActualRootFreshGuideRewindPoseMaterial G c N (r+1) := by
    let C := texActualRootFreshGuideRewindPoseMaterial G c N r
    let i := N-1-r
    let d := 4*N-r
    have hi : i<N := by dsimp only [i]; omega
    have hd : d≤4*N := Nat.sub_le _ _
    have loA : lowA (C.tapeA C.headA) = decide (i=0) := lowChart i hi
    have loB : texActualRootFreshGuideLowMaterial G (C.tapeB C.headB) = decide (d=0) := lowB d hd
    have row := texActualRootFreshGuideActualRewindStepMaterial G lowA highA C (by rfl)
    rw [loA, loB] at row
    change step T C = _
    by_cases terminal : r=4*N
    · have i0 : i=0 := by dsimp only [i]; omega
      have d0 : d=0 := by dsimp only [d]; omega
      rw [ite_eq_left terminal]
      simp only [i0,d0] at row
      simpa [C, texActualRootFreshGuideRewindPoseMaterial, texActualRootFreshGuideDonePoseMaterial, show N-1-r=0 from i0,
        show 4*N-r=0 from d0] using row
    · have dPos : 0<d := by dsimp only [d]; omega
      have targetB : C.headB-1 = c.headB+Int.ofNat (4*N-(r+1)) := by
        have e : d = (4*N-(r+1))+1 := by dsimp only [d] at *; omega
        change c.headB+Int.ofNat d-1 = _
        rw [e]
        change c.headB+(Int.ofNat (4*N-(r+1))+1)-1 = _
        omega
      rw [ite_eq_right terminal]
      by_cases i0 : i=0
      · have next0 : N-1-(r+1)=0 := by dsimp only [i] at i0; omega
        have sameA : C.headA = c.headA := by
          change c.headA+Int.ofNat i = _
          rw [i0]
          exact Int.add_zero _
        simp only [i0, Nat.ne_of_gt dPos] at row
        change step T C = ⟨8, C.tapeA, C.tapeB, C.headA, C.headB-1⟩ at row
        rw [targetB, sameA] at row
        change step T C = ⟨8, C.tapeA, C.tapeB,
          c.headA+Int.ofNat (N-1-(r+1)), c.headB+Int.ofNat (4*N-(r+1))⟩
        rw [next0]
        change step T C = ⟨8, C.tapeA, C.tapeB, c.headA+0,
          c.headB+Int.ofNat (4*N-(r+1))⟩
        rw [Int.add_zero]
        exact row
      · have targetA : C.headA-1 = c.headA+Int.ofNat (N-1-(r+1)) := by
          have e : i = (N-1-(r+1))+1 := by dsimp only [i] at *; omega
          change c.headA+Int.ofNat i-1 = _
          rw [e]
          change c.headA+(Int.ofNat (N-1-(r+1))+1)-1 = _
          omega
        simp only [i0, Nat.ne_of_gt dPos] at row
        change step T C = ⟨8, C.tapeA, C.tapeB, C.headA-1, C.headB-1⟩ at row
        rw [targetA, targetB] at row
        exact row
  have before (r : Nat) (hr : r≤4*N) : S r = texActualRootFreshGuideRewindPoseMaterial G c N r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have low : r<4*N := by omega
      change step T (S r) = _
      rw [ih low.le, rewindAt r low.le, ite_eq_right (Nat.ne_of_lt low)]
  refine ⟨before, ?_⟩
  change step T (S (4*N)) = _
  rw [before (4*N) (Nat.le_refl _), rewindAt (4*N) (Nat.le_refl _),
    ite_eq_left (rfl : 4*N=4*N)]

end TwoTapes.Physical.Preparation
