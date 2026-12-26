module

public import WindowTexActualRootFreshGuideRowsMaterial

@[expose] public section

namespace TwoTapes.Physical.Preparation

variable {b rawCount dataCount : Nat} (G : TexActualRootFreshGuideCodecMaterial b rawCount dataCount)

def texActualRootFreshGuidePaintPoseMaterial {u : Nat} (c : Configuration 10 u b)
    (N : Nat) (p : Fin 4) (i : Nat) : Configuration 10 u b :=
  ⟨texActualRootFreshGuidePaintModeMaterial p, c.tapeA,
    texActualRootFreshGuideClearedPrefixMaterial G c.tapeB c.headB (p.val*N+i),
    c.headA+Int.ofNat i, c.headB+Int.ofNat (p.val*N+i)⟩

def texActualRootFreshGuidePaintFinishMaterial {u : Nat} (c : Configuration 10 u b)
    (N : Nat) (p : Fin 4) : Configuration 10 u b :=
  ⟨texActualRootFreshGuideAfterPaintModeMaterial p, c.tapeA,
    texActualRootFreshGuideClearedPrefixMaterial G c.tapeB c.headB ((p.val+1)*N),
    c.headA+Int.ofNat (N-1), c.headB+Int.ofNat ((p.val+1)*N)⟩

def texActualRootFreshGuideBackAPoseMaterial {u : Nat} (c : Configuration 10 u b)
    (N : Nat) (p : Fin 3) (r : Nat) : Configuration 10 u b :=
  ⟨texActualRootFreshGuideBackAModeMaterial p, c.tapeA,
    texActualRootFreshGuideClearedPrefixMaterial G c.tapeB c.headB ((p.val+1)*N),
    c.headA+Int.ofNat (N-1-r), c.headB+Int.ofNat ((p.val+1)*N)⟩

def texActualRootFreshGuideNextPaintMaterial (p : Fin 3) : Fin 4 :=
  ⟨p.val+1, by have h := p.isLt; omega⟩

/-- One actual paint leg. The start is a typed proof-side configuration;
the full author must identify it with the preceding paid phase endpoint. -/
theorem texActualRootFreshGuidePaintLegMaterial {u : Nat} (c : Configuration 10 u b)
    (N : Nat) (positive : 0<N) (p : Fin 4) (lowA highA : Fin u → Bool)
    (lowChart : ∀ i<N, lowA (c.tapeA (c.headA+Int.ofNat i)) = decide (i=0))
    (highChart : ∀ i<N, highA (c.tapeA (c.headA+Int.ofNat i)) = decide (i+1=N)) :
    let S := run (texActualRootFreshGuideAuthorTableMaterial G lowA highA)
      (texActualRootFreshGuidePaintPoseMaterial G c N p 0)
    (∀ i < N, S i = texActualRootFreshGuidePaintPoseMaterial G c N p i) ∧ S N = texActualRootFreshGuidePaintFinishMaterial G c N p := by
  intro S
  let T := texActualRootFreshGuideAuthorTableMaterial G lowA highA
  have stepAt (i : Nat) (hi : i<N) :
      step T (texActualRootFreshGuidePaintPoseMaterial G c N p i) =
      if i+1=N then texActualRootFreshGuidePaintFinishMaterial G c N p else texActualRootFreshGuidePaintPoseMaterial G c N p (i+1) := by
    let d := p.val*N+i
    let C := texActualRootFreshGuidePaintPoseMaterial G c N p i
    have curWord : C.tapeB (c.headB+Int.ofNat d) = c.tapeB (c.headB+Int.ofNat d) :=
      texActualRootFreshGuideClearAtMaterial G c.tapeB c.headB d
    have hL : lowA (C.tapeA C.headA) = decide (i=0) := lowChart i hi
    have hH : highA (C.tapeA C.headA) = decide (i+1=N) := highChart i hi
    have dZero : d=0 ↔ p.val=0 ∧ i=0 := by
      change p.val*N+i=0 ↔ _
      constructor
      · intro h
        have parts := Nat.add_eq_zero_iff.mp h
        exact ⟨(Nat.mul_eq_zero.mp parts.1).resolve_right (Nat.ne_of_gt positive),parts.2⟩
      · rintro ⟨h,z⟩
        simp [h,z]
    have bit : (decide (p.val=0) && lowA (C.tapeA C.headA)) = decide (d=0) := by
      rw [hL]
      by_cases both : p.val=0 ∧ i=0
      · have hd : d=0 := dZero.mpr both
        rw [decide_eq_true both.1, decide_eq_true both.2, decide_eq_true hd]
        rfl
      · have hd : d≠0 := fun h => both (dZero.mp h)
        rw [decide_eq_false hd]
        by_cases hp : p.val=0
        · have hz : i≠0 := fun h => both ⟨hp,h⟩
          rw [decide_eq_true hp, decide_eq_false hz]
          rfl
        · rw [decide_eq_false hp]
          rfl
    have row := texActualRootFreshGuideActualPaintStepMaterial G lowA highA p C (by rfl)
    have typed : step T C =
      ⟨if highA (C.tapeA C.headA) then texActualRootFreshGuideAfterPaintModeMaterial p else texActualRootFreshGuidePaintModeMaterial p,
        c.tapeA, overwrite (texActualRootFreshGuideClearedPrefixMaterial G c.tapeB c.headB d)
          (c.headB+Int.ofNat d)
          (texActualRootFreshGuideStoreMaterial G (C.tapeB (c.headB+Int.ofNat d))
            (if decide (p.val=0) && lowA (C.tapeA C.headA) then 1 else 0)),
        (if highA (C.tapeA C.headA) then c.headA+Int.ofNat i else c.headA+Int.ofNat i+1),
        c.headB+Int.ofNat d+1⟩ := row
    rw [curWord, bit, hH] at typed
    have tag : (if decide (d=0) then (1 : Fin 4) else 0) = (if d=0 then 1 else 0) := by
      by_cases h : d=0 <;> simp [h]
    rw [tag, texActualRootFreshGuideClearNextMaterial G] at typed
    have addStep (Q : Int) (r : Nat) : Q+Int.ofNat r+1 = Q+Int.ofNat (r+1) := by
      change Q+Int.ofNat r+1 = Q+(Int.ofNat r+1)
      exact Int.add_assoc _ _ _
    rw [addStep c.headB d] at typed
    by_cases last : i+1=N
    · have endA : i=N-1 := by omega
      have endB : d+1=(p.val+1)*N := by
        dsimp only [d]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, last]
      rw [ite_eq_left last]
      have flag : decide (i+1=N) = true := decide_eq_true last
      simp only [flag] at typed
      rw [endB, endA] at typed
      exact typed
    · have next : d+1 = p.val*N+(i+1) := Nat.add_assoc _ _ _
      rw [ite_eq_right last]
      have flag : decide (i+1=N) = false := decide_eq_false last
      simp only [flag, ite_eq_right (by decide : (false : Bool)≠true)] at typed
      rw [addStep c.headA i, next] at typed
      exact typed
  have before (i : Nat) (hi : i<N) : S i = texActualRootFreshGuidePaintPoseMaterial G c N p i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have pre : i<N := by omega
      have ne : i+1≠N := by omega
      change step T (S i) = _
      rw [ih pre, stepAt i pre, ite_eq_right ne]
  refine ⟨before, ?_⟩
  have last : N-1+1=N := by omega
  have pre : N-1<N := by omega
  have atEnd : S N = step T (S (N-1)) := by
    calc
      S N = S (N-1+1) := congrArg S last.symm
      _ = step T (S (N-1)) := rfl
  rw [atEnd, before (N-1) pre, stepAt (N-1) pre, ite_eq_left last]

/-- Rewind the same A ruler while B does not move or change. -/
theorem texActualRootFreshGuideBackALegMaterial {u : Nat} (c : Configuration 10 u b)
    (N : Nat) (positive : 0<N) (p : Fin 3) (lowA highA : Fin u → Bool)
    (lowChart : ∀ i<N, lowA (c.tapeA (c.headA+Int.ofNat i)) = decide (i=0)) :
    let S := run (texActualRootFreshGuideAuthorTableMaterial G lowA highA)
      (texActualRootFreshGuideBackAPoseMaterial G c N p 0)
    (∀ r<N, S r = texActualRootFreshGuideBackAPoseMaterial G c N p r) ∧
      S N = texActualRootFreshGuidePaintPoseMaterial G c N (texActualRootFreshGuideNextPaintMaterial p) 0 := by
  intro S
  let T := texActualRootFreshGuideAuthorTableMaterial G lowA highA
  have stepAt (r : Nat) (hr : r<N) :
      step T (texActualRootFreshGuideBackAPoseMaterial G c N p r) =
      if r+1=N then texActualRootFreshGuidePaintPoseMaterial G c N (texActualRootFreshGuideNextPaintMaterial p) 0
      else texActualRootFreshGuideBackAPoseMaterial G c N p (r+1) := by
    let C := texActualRootFreshGuideBackAPoseMaterial G c N p r
    let i := N-1-r
    have hi : i<N := by dsimp only [i]; omega
    have hL : lowA (C.tapeA C.headA) = decide (i=0) := lowChart i hi
    have nextMode : texActualRootFreshGuideAfterBackAModeMaterial p = texActualRootFreshGuidePaintModeMaterial (texActualRootFreshGuideNextPaintMaterial p) := by
      apply Fin.ext
      change 2*p.val+2 = 2*(p.val+1)
      omega
    have row := texActualRootFreshGuideActualBackAStepMaterial G lowA highA p C (by rfl)
    have typed : step T C =
        ⟨if lowA (C.tapeA C.headA) then texActualRootFreshGuideAfterBackAModeMaterial p else texActualRootFreshGuideBackAModeMaterial p,
          C.tapeA, C.tapeB, (if lowA (C.tapeA C.headA) then C.headA else C.headA-1), C.headB⟩ := row
    rw [hL, nextMode] at typed
    by_cases last : r+1=N
    · have atZero : i=0 := by dsimp only [i]; omega
      rw [ite_eq_left last]
      have flag : decide (i=0) = true := decide_eq_true atZero
      simp only [flag] at typed
      have atOrigin : C.headA = c.headA := by
        change c.headA+Int.ofNat i = c.headA
        rw [atZero]
        exact Int.add_zero _
      rw [atOrigin] at typed
      change step T C = ⟨texActualRootFreshGuidePaintModeMaterial (texActualRootFreshGuideNextPaintMaterial p),
        C.tapeA, C.tapeB, c.headA+0, C.headB⟩
      rw [Int.add_zero]
      exact typed
    · have notZero : i≠0 := by dsimp only [i]; omega
      have loc : c.headA+Int.ofNat i-1 = c.headA+Int.ofNat (N-1-(r+1)) := by
        have pos : 0<i := by omega
        have diff : i = (N-1-(r+1))+1 := by dsimp only [i] at *; omega
        have cast : Int.ofNat i = Int.ofNat (N-1-(r+1))+1 := by
          rw [diff]
          rfl
        rw [cast]
        omega
      rw [ite_eq_right last]
      change step T C = _
      have moved : C.headA-1 = c.headA+Int.ofNat (N-1-(r+1)) := loc
      have flag : decide (i=0) = false := decide_eq_false notZero
      simp only [flag, ite_eq_right (by decide : (false : Bool)≠true)] at typed
      rw [moved] at typed
      exact typed
  have before (r : Nat) (hr : r<N) : S r = texActualRootFreshGuideBackAPoseMaterial G c N p r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have pre : r<N := by omega
      have ne : r+1≠N := by omega
      change step T (S r) = _
      rw [ih pre, stepAt r pre, ite_eq_right ne]
  refine ⟨before, ?_⟩
  have last : N-1+1=N := by omega
  have pre : N-1<N := by omega
  have atEnd : S N = step T (S (N-1)) := by
    calc
      S N = S (N-1+1) := congrArg S last.symm
      _ = step T (S (N-1)) := rfl
  rw [atEnd, before (N-1) pre, stepAt (N-1) pre, ite_eq_left last]

end TwoTapes.Physical.Preparation
