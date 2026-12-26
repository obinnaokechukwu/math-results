module

public import WindowTexActualRootFreshGuidePaintBackCompositionMaterial
public import WindowTexActualRootFreshGuideClockCoverMaterial

@[expose] public section

namespace TwoTapes.Physical.Preparation

variable {b rawCount dataCount : Nat} (G : TexActualRootFreshGuideCodecMaterial b rawCount dataCount)

/-- Genuine four measured sweeps and fresh endpoint, starting from a
positive, owned, already-authenticated A ruler and arbitrary B guides. -/
theorem texActualRootFreshGuideAuthorRunMaterial {u : Nat}
    (N : Nat) (positive : 0<N) (lowA highA : Fin u → Bool)
    (c : Configuration 10 u b) (entry : c.state = 0)
    (lowChart : ∀ i < N, lowA (c.tapeA (c.headA+Int.ofNat i)) = decide (i=0))
    (highChart : ∀ i < N, highA (c.tapeA (c.headA+Int.ofNat i)) = decide (i+1=N))
    (ownsA ownsB guideLease : Int → Prop)
    (readA : ∀ i < N, ownsA (c.headA+Int.ofNat i))
    (readB : ∀ i ≤ 4*N, ownsB (c.headB+Int.ofNat i))
    (writeGuide : ∀ i ≤ 4*N, guideLease (c.headB+Int.ofNat i)) :
    let R := run (texActualRootFreshGuideAuthorTableMaterial G lowA highA) c
    let P := c.headB
    let A := c.headA
    let clear := texActualRootFreshGuideClearedPrefixMaterial G c.tapeB P
    let ready := texActualRootFreshGuideCompletedTapeMaterial G c.tapeB P N
    (∀ (p : Fin 4) (i : Nat), i < N → R (2*p.val*N+i) =
      ⟨texActualRootFreshGuidePaintModeMaterial p, c.tapeA, clear (p.val*N+i),
        A+Int.ofNat i, P+Int.ofNat (p.val*N+i)⟩) ∧
    (∀ (p : Fin 3) (r : Nat), r < N → R ((2*p.val+1)*N+r) =
      ⟨texActualRootFreshGuideBackAModeMaterial p, c.tapeA, clear ((p.val+1)*N),
        A+Int.ofNat (N-1-r), P+Int.ofNat ((p.val+1)*N)⟩) ∧
    R (7*N) = ⟨7, c.tapeA, clear (4*N), A+Int.ofNat (N-1), P+Int.ofNat (4*N)⟩ ∧
    (∀ r ≤ 4*N, R (7*N+1+r) =
      ⟨8, c.tapeA, ready, A+Int.ofNat (N-1-r), P+Int.ofNat (4*N-r)⟩) ∧
    (∀ t < 11*N+2, (R t).state ≠ 9) ∧
    R (11*N+2) = ⟨9, c.tapeA, ready, A, P⟩ ∧
    (∀ t < 11*N+2, ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ (p : Fin 4) (i : Nat), i < N → guideLease (R (2*p.val*N+i)).headB) ∧
    guideLease (R (7*N)).headB ∧
    (∀ i ≤ 4*N, texActualRootFreshGuideRawHighMaterial G (id
      (ready (P+Int.ofNat i))) = decide (i=4*N)) ∧
    (∀ i ≤ 4*N, texActualRootFreshGuideLowMaterial G (ready (P+Int.ofNat i)) = decide (i=0)) ∧
    (∀ z, texActualRootFreshGuideRawDataMaterial G (id (ready z)) =
      texActualRootFreshGuideRawDataMaterial G (id (c.tapeB z)) ∧
      texActualRootFreshGuideRecordTupleMaterial G (ready z) =
        texActualRootFreshGuideRecordTupleMaterial G (c.tapeB z)) ∧
    (∀ z, (z < P ∨ P+Int.ofNat (4*N) < z) → ready z = c.tapeB z) := by
  intro R P A clear ready
  let T := texActualRootFreshGuideAuthorTableMaterial G lowA highA
  have phases : (∀ (p : Fin 4) (i : Nat), i<N →
      R (2*p.val*N+i) = texActualRootFreshGuidePaintPoseMaterial G c N p i) ∧
      (∀ (p : Fin 3) (r : Nat), r<N →
        R ((2*p.val+1)*N+r) = texActualRootFreshGuideBackAPoseMaterial G c N p r) ∧
      R (7*N) = texActualRootFreshGuideStampPoseMaterial G c N :=
    texActualRootFreshGuideActualPaintAndBackRunsMaterial G N positive lowA highA c entry lowChart highChart
  obtain ⟨paint,back,stamp⟩ := phases
  have moved : R (7*N+1) = texActualRootFreshGuideRewindPoseMaterial G c N 0 := by
    change step T (R (7*N)) = _
    rw [stamp]
    exact texActualRootFreshGuideActualStampMaterial G lowA highA c N
  obtain ⟨rewindLocal,doneLocal⟩ := texActualRootFreshGuideRewindLegMaterial G lowA highA c N positive lowChart
  have rewind (r : Nat) (hr : r≤4*N) : R (7*N+1+r) = texActualRootFreshGuideRewindPoseMaterial G c N r := by
    have eq : R (7*N+1+r) = run T (R (7*N+1)) r := texActualRootFreshGuideRunAddMaterial T c _ _
    rw [eq,moved]
    exact rewindLocal r hr
  have done : R (11*N+2) = texActualRootFreshGuideDonePoseMaterial G c N := by
    have clock : 11*N+2 = (7*N+1)+(4*N+1) := by omega
    rw [clock]
    have eq : R (7*N+1+(4*N+1)) = run T (R (7*N+1)) (4*N+1) := texActualRootFreshGuideRunAddMaterial T c _ _
    rw [eq,moved]
    exact doneLocal
  have first (t : Nat) (ht : t<11*N+2) : (R t).state≠9 := by
    cases texActualRootFreshGuideClockCoverMaterial N t ht with
    | paint p i hi clock =>
      rw [clock,paint p i hi]
      intro bad
      have v := congrArg (fun q : Fin 10 => q.val) bad
      change 2*p.val=9 at v
      have h := p.isLt
      omega
    | back p r hr clock =>
      rw [clock,back p r hr]
      intro bad
      have v := congrArg (fun q : Fin 10 => q.val) bad
      change 2*p.val+1=9 at v
      have h := p.isLt
      omega
    | stamp clock =>
      rw [clock,stamp]
      change (7 : Fin 10)≠9
      decide
    | rewind r hr clock =>
      rw [clock,rewind r hr]
      change (8 : Fin 10)≠9
      decide
  have owns (t : Nat) (ht : t<11*N+2) : ownsA (R t).headA ∧ ownsB (R t).headB := by
    cases texActualRootFreshGuideClockCoverMaterial N t ht with
    | paint p i hi clock =>
      have h : p.val≤3 := by have h := p.isLt; omega
      have mul : p.val*N≤3*N := Nat.mul_le_mul_right N h
      rw [clock,paint p i hi]
      exact ⟨readA i hi, readB _ (by omega)⟩
    | back p r hr clock =>
      have h : p.val+1≤4 := by have h := p.isLt; omega
      have mul : (p.val+1)*N≤4*N := Nat.mul_le_mul_right N h
      rw [clock,back p r hr]
      exact ⟨readA (N-1-r) (by omega), readB _ mul⟩
    | stamp clock =>
      rw [clock,stamp]
      exact ⟨readA (N-1) (by omega), readB (4*N) (Nat.le_refl _)⟩
    | rewind r hr clock =>
      rw [clock,rewind r hr]
      exact ⟨readA (N-1-r) (by omega), readB (4*N-r) (Nat.sub_le _ _)⟩
  have lease (p : Fin 4) (i : Nat) (hi : i<N) : guideLease (R (2*p.val*N+i)).headB := by
    have h : p.val≤3 := by have h := p.isLt; omega
    have mul : p.val*N≤3*N := Nat.mul_le_mul_right N h
    rw [paint p i hi]
    exact writeGuide _ (by omega)
  have leaseLast : guideLease (R (7*N)).headB := by
    rw [stamp]
    exact writeGuide (4*N) (Nat.le_refl _)
  obtain ⟨high,low,payload,exterior⟩ := texActualRootFreshGuideCompletedFieldsMaterial G
    c.tapeB P N positive
  exact ⟨paint,back,stamp,rewind,first,done,owns,lease,leaseLast,high,low,payload,exterior⟩

end TwoTapes.Physical.Preparation
