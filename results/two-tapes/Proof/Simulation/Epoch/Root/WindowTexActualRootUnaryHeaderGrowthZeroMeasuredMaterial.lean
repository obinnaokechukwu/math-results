module
public import WindowTexActualRootUnaryHeaderGrowthRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The unit-to-positive epoch update is the exact same
five-state header table. Its real absent token at D0−1
selects the two-tick singleton author and return. -/
theorem texActualRootUnaryHeaderGrowthZeroMeasuredMaterial {a b : Nat} {β : Type}
    (C : TexActualRootHeaderWriterMaterial b β) (c : Configuration 5 a b) (entry : c.state=0)
    (empty : C.token (c.tapeB (c.headB-1))=false)
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤(1:Nat),ownsB (c.headB-Int.ofNat i))
    (writeNew : writesB (c.headB-1)) :
    let T:=texActualRootUnaryHeaderGrowthTableMaterial C
    let out:=run T c 2
    TexEpochMeasuredBankCut T c 2 4 ownsA ownsB ∧ out.headA=c.headA ∧ out.headB=c.headB ∧ out.tapeA=c.tapeA ∧
    (∀ i,0<i → i≤1 → let w:=out.tapeB (c.headB-Int.ofNat i);
      C.token w=true ∧ C.first w=decide (i=1) ∧ C.last w=decide (i=1)) ∧
    (∀ z,C.keep (out.tapeB z)=C.keep (c.tapeB z)) ∧
    (∀ z,¬writesB z → out.tapeB z=c.tapeB z) :=by
  intro T out
  let fresh:=c.headB-1
  have start : c=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩:=by
    cases c
    simp_all
  have first : run T c 1=⟨1,c.tapeA,c.tapeB,c.headA,fresh⟩:=by
    change step T c=_
    rw [start]
    exact texActualRootUnaryHeaderGrowthStartRowMaterial C c.tapeA c.tapeB c.headA c.headB
  have finish : out=⟨4,c.tapeA,overwrite c.tapeB fresh (C.put (c.tapeB fresh) true true),c.headA,c.headB⟩:=by
    change step T (run T c 1)=_
    rw [first,texActualRootUnaryHeaderGrowthEmptyRowMaterial C _ _ _ _ empty]
    have eq : fresh+1=c.headB:=by dsimp only [fresh]; omega
    rw [eq]
  have at0 : ownsB c.headB:=by
    have h:=lease 0 (by decide)
    change ownsB (c.headB-0) at h
    simpa only [Int.sub_zero] using h
  have at1 : ownsB fresh:=lease 1 (by decide)
  refine ⟨⟨?_,congrArg (fun q=>q.state) finish,?_⟩,congrArg (fun q=>q.headA) finish,
    congrArg (fun q=>q.headB) finish,congrArg (fun q=>q.tapeA) finish,?_,?_,?_⟩
  · intro t ht
    have eq : t=0 ∨ t=1:=by omega
    rcases eq with rfl | rfl
    · change c.state≠4
      rw [entry]
      decide
    · rw [first]
      change (1:Fin 5)≠4
      decide
  · intro t ht
    have eq : t=0 ∨ t=1 ∨ t=2:=by omega
    rcases eq with rfl | rfl | rfl
    · exact ⟨park,at0⟩
    · rw [first]
      exact ⟨park,at1⟩
    · change ownsA out.headA ∧ ownsB out.headB
      rw [finish]
      exact ⟨park,at0⟩
  · intro i hi cap
    have eq : i=1:=by omega
    subst i
    rw [finish]
    change C.token (overwrite c.tapeB fresh (C.put (c.tapeB fresh) true true) fresh)=true ∧
      C.first (overwrite c.tapeB fresh (C.put (c.tapeB fresh) true true) fresh)=true ∧
      C.last (overwrite c.tapeB fresh (C.put (c.tapeB fresh) true true) fresh)=true
    rw [overwrite,ite_eq_left rfl]
    have h:=C.exact (c.tapeB fresh) true true
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro z
    rw [finish]
    change C.keep (overwrite c.tapeB fresh (C.put (c.tapeB fresh) true true) z)=_
    by_cases same : z=fresh
    · subst z
      rw [overwrite,ite_eq_left rfl]
      exact (C.exact _ _ _).2.2.2
    · rw [overwrite,ite_eq_right same]
  · intro z no
    rw [finish]
    have ne : z≠fresh:=by intro eq; apply no; rw [eq]; exact writeNew
    exact ite_eq_right ne

end TwoTapes.Physical.Preparation
