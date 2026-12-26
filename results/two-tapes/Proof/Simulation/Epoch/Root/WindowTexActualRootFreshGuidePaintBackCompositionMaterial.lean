module

public import WindowTexActualRootFreshGuideLegsMaterial
public import WindowTexActualRootFreshGuideTerminalMaterial

@[expose] public section

namespace TwoTapes.Physical.Preparation

variable {b rawCount dataCount : Nat} (G : TexActualRootFreshGuideCodecMaterial b rawCount dataCount)

theorem texActualRootFreshGuideRunAddMaterial {n a b : Nat} (T : Table n a b) (c : Configuration n a b)
    (m d : Nat) : run T c (m+d) = run T (run T c m) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change step T (run T c (m+d)) = step T (run T (run T c m) d)
    rw [ih]

/-- Tie all seven preparation legs to one and the same actual run,
through arrival in mode 7. -/
theorem texActualRootFreshGuideActualPaintAndBackRunsMaterial {u : Nat}
    (N : Nat) (positive : 0<N) (lowA highA : Fin u → Bool)
    (c : Configuration 10 u b) (entry : c.state=0)
    (lowChart : ∀ i<N, lowA (c.tapeA (c.headA+Int.ofNat i)) = decide (i=0))
    (highChart : ∀ i<N, highA (c.tapeA (c.headA+Int.ofNat i)) = decide (i+1=N)) :
    let R := run (texActualRootFreshGuideAuthorTableMaterial G lowA highA) c
    (∀ (p : Fin 4) (i : Nat), i<N → R (2*p.val*N+i) = texActualRootFreshGuidePaintPoseMaterial G c N p i) ∧
    (∀ (p : Fin 3) (r : Nat), r<N → R ((2*p.val+1)*N+r) = texActualRootFreshGuideBackAPoseMaterial G c N p r) ∧
    R (7*N) = texActualRootFreshGuideStampPoseMaterial G c N := by
  intro R
  let T := texActualRootFreshGuideAuthorTableMaterial G lowA highA
  have paintFrom (p : Fin 4) (start : R (2*p.val*N)=texActualRootFreshGuidePaintPoseMaterial G c N p 0) :
      (∀ i<N, R (2*p.val*N+i) = texActualRootFreshGuidePaintPoseMaterial G c N p i) ∧
        R (2*p.val*N+N) = texActualRootFreshGuidePaintFinishMaterial G c N p := by
    obtain ⟨pre,done⟩ := texActualRootFreshGuidePaintLegMaterial G c N positive p lowA highA lowChart highChart
    refine ⟨?_,?_⟩
    · intro i hi
      have eq : R (2*p.val*N+i) = run T (R (2*p.val*N)) i := texActualRootFreshGuideRunAddMaterial T c _ _
      rw [eq,start]
      exact pre i hi
    · have eq : R (2*p.val*N+N) = run T (R (2*p.val*N)) N := texActualRootFreshGuideRunAddMaterial T c _ _
      rw [eq,start]
      exact done
  have backFrom (p : Fin 3) (start : R ((2*p.val+1)*N)=texActualRootFreshGuideBackAPoseMaterial G c N p 0) :
      (∀ r<N, R ((2*p.val+1)*N+r) = texActualRootFreshGuideBackAPoseMaterial G c N p r) ∧
        R ((2*p.val+1)*N+N) = texActualRootFreshGuidePaintPoseMaterial G c N (texActualRootFreshGuideNextPaintMaterial p) 0 := by
    obtain ⟨pre,done⟩ := texActualRootFreshGuideBackALegMaterial G c N positive p lowA highA lowChart
    refine ⟨?_,?_⟩
    · intro r hr
      have eq : R ((2*p.val+1)*N+r) = run T (R ((2*p.val+1)*N)) r := texActualRootFreshGuideRunAddMaterial T c _ _
      rw [eq,start]
      exact pre r hr
    · have eq : R ((2*p.val+1)*N+N) = run T (R ((2*p.val+1)*N)) N := texActualRootFreshGuideRunAddMaterial T c _ _
      rw [eq,start]
      exact done
  have start : R (2*(0 : Fin 4).val*N) = texActualRootFreshGuidePaintPoseMaterial G c N 0 0 := by
    have clock : 2*(0 : Fin 4).val*N=0 := by
      change 2*0*N=0
      omega
    rw [clock]
    have empty : texActualRootFreshGuideClearedPrefixMaterial G c.tapeB c.headB 0 = c.tapeB := by
      funext z
      unfold texActualRootFreshGuideClearedPrefixMaterial
      apply ite_eq_right
      change ¬ (c.headB ≤ z ∧ z < c.headB + (0 : Int))
      rw [Int.add_zero]
      exact fun h => (not_lt_of_ge h.1) h.2
    change c = texActualRootFreshGuidePaintPoseMaterial G c N 0 0
    cases c
    simp_all [texActualRootFreshGuidePaintPoseMaterial, texActualRootFreshGuidePaintModeMaterial]
  have p0 := paintFrom 0 start
  have b0 := backFrom 0 (by
    have clock : (2*(0 : Fin 3).val+1)*N = 2*(0 : Fin 4).val*N+N := by
      change (2*0+1)*N=2*0*N+N
      omega
    rw [clock]
    exact p0.2)
  have p1 := paintFrom 1 (by
    have clock : 2*(1 : Fin 4).val*N=(2*(0 : Fin 3).val+1)*N+N := by
      change 2*1*N=(2*0+1)*N+N
      omega
    rw [clock]
    exact b0.2)
  have b1 := backFrom 1 (by
    have clock : (2*(1 : Fin 3).val+1)*N = 2*(1 : Fin 4).val*N+N := by
      change (2*1+1)*N=2*1*N+N
      omega
    rw [clock]
    exact p1.2)
  have p2 := paintFrom 2 (by
    have clock : 2*(2 : Fin 4).val*N=(2*(1 : Fin 3).val+1)*N+N := by
      change 2*2*N=(2*1+1)*N+N
      omega
    rw [clock]
    exact b1.2)
  have b2 := backFrom 2 (by
    have clock : (2*(2 : Fin 3).val+1)*N = 2*(2 : Fin 4).val*N+N := by
      change (2*2+1)*N=2*2*N+N
      omega
    rw [clock]
    exact p2.2)
  have p3 := paintFrom 3 (by
    have clock : 2*(3 : Fin 4).val*N=(2*(2 : Fin 3).val+1)*N+N := by
      change 2*3*N=(2*2+1)*N+N
      omega
    rw [clock]
    exact b2.2)
  refine ⟨?_, ?_, ?_⟩
  · intro p i hi
    have h : p.val=0 ∨ p.val=1 ∨ p.val=2 ∨ p.val=3 := by
      have hp := p.isLt
      omega
    rcases h with h | h | h | h
    · have e : p=(0 : Fin 4) := Fin.ext h
      subst p
      exact p0.1 i hi
    · have e : p=(1 : Fin 4) := Fin.ext h
      subst p
      exact p1.1 i hi
    · have e : p=(2 : Fin 4) := Fin.ext h
      subst p
      exact p2.1 i hi
    · have e : p=(3 : Fin 4) := Fin.ext h
      subst p
      exact p3.1 i hi
  · intro p r hr
    have h : p.val=0 ∨ p.val=1 ∨ p.val=2 := by
      have hp := p.isLt
      omega
    rcases h with h | h | h
    · have e : p=(0 : Fin 3) := Fin.ext h
      subst p
      exact b0.1 r hr
    · have e : p=(1 : Fin 3) := Fin.ext h
      subst p
      exact b1.1 r hr
    · have e : p=(2 : Fin 3) := Fin.ext h
      subst p
      exact b2.1 r hr
  · have clock : 7*N = 2*(3 : Fin 4).val*N+N := by
      change 7*N=2*3*N+N
      omega
    rw [clock]
    exact p3.2

end TwoTapes.Physical.Preparation
