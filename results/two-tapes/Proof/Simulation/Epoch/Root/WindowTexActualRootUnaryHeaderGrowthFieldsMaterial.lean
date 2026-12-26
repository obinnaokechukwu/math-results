module
public import WindowTexActualRootUnaryHeaderGrowthRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The two actual paid writes modify only the old first and
new physical first cell. They preserve the true held body
and independent outer fields at every coordinate. -/
theorem texActualRootUnaryHeaderGrowthFieldsMaterial {b : Nat} {β : Type}
    (C : TexActualRootHeaderWriterMaterial b β) (B : Int→Fin b) (D0 : Int) (s : Nat) (positive : 0<s)
    (oldChart : ∀ i,0<i → i≤s → let w:=B (D0-Int.ofNat i);
      C.token w=true ∧ C.first w=decide (i=s) ∧ C.last w=decide (i=1)) :
    let old:=D0-Int.ofNat s
    let fresh:=D0-Int.ofNat (s+1)
    let B1:=overwrite B old (C.put (B old) false (C.last (B old)))
    let B2:=overwrite B1 fresh (C.put (B1 fresh) true false)
    (∀ i,0<i → i≤s+1 → let w:=B2 (D0-Int.ofNat i);
      C.token w=true ∧ C.first w=decide (i=s+1) ∧ C.last w=decide (i=1)) ∧
    (∀ z,C.keep (B2 z)=C.keep (B z)) ∧
    (∀ z,z≠old → z≠fresh → B2 z=B z) :=by
  intro old fresh B1 B2
  have noOldFresh : old≠fresh:=by
    change D0-Int.ofNat s≠D0-Int.ofNat (s+1)
    rw [show Int.ofNat (s+1)=Int.ofNat s+Int.ofNat 1 from Int.natCast_add _ _,show Int.ofNat 1=(1:Int) from rfl]
    omega
  have B1old : B1 old=C.put (B old) false (C.last (B old)):=ite_eq_left rfl
  have B2fresh : B2 fresh=C.put (B1 fresh) true false:=ite_eq_left rfl
  have B2old : B2 old=B1 old:=ite_eq_right noOldFresh
  have sameOutside (z : Int) (ho : z≠old) (hf : z≠fresh) : B2 z=B z:=
    (show B2 z=B1 z from ite_eq_right hf).trans (show B1 z=B z from ite_eq_right ho)
  have firstHeld (z : Int) : C.keep (B1 z)=C.keep (B z):=by
    by_cases same : z=old
    · subst z
      rw [B1old]
      exact (C.exact _ _ _).2.2.2
    · rw [show B1 z=B z from ite_eq_right same]
  refine ⟨?_,?_,sameOutside⟩
  · intro i pos cap
    let z:=D0-Int.ofNat i
    change C.token (B2 z)=true ∧ C.first (B2 z)=decide (i=s+1) ∧ C.last (B2 z)=decide (i=1)
    by_cases atNew : i=s+1
    · subst i
      change C.token (B2 fresh)=true ∧ C.first (B2 fresh)=decide (s+1=s+1) ∧ C.last (B2 fresh)=decide (s+1=1)
      have yes : decide (s+1=s+1)=true:=decide_eq_true_eq.mpr rfl
      have no : decide (s+1=1)=false:=decide_eq_false_iff_not.mpr (by omega)
      rw [B2fresh,yes,no]
      exact ⟨(C.exact _ _ _).1,(C.exact _ _ _).2.1,(C.exact _ _ _).2.2.1⟩
    · by_cases atOld : i=s
      · subst i
        change C.token (B2 old)=true ∧ C.first (B2 old)=decide (s=s+1) ∧ C.last (B2 old)=decide (s=1)
        have no : decide (s=s+1)=false:=decide_eq_false_iff_not.mpr (by omega)
        rw [B2old,B1old,no]
        have f:=C.exact (B old) false (C.last (B old))
        exact ⟨f.1,f.2.1,f.2.2.1.trans (oldChart s positive (Nat.le_refl _)).2.2⟩
      · have ho : z≠old:=by
          intro eq
          have cast : Int.ofNat i=Int.ofNat s:=by dsimp only [z,old] at eq; omega
          exact atOld (Int.ofNat.inj cast)
        have hf : z≠fresh:=by
          intro eq
          have cast : Int.ofNat i=Int.ofNat (s+1):=by dsimp only [z,fresh] at eq; omega
          exact atNew (Int.ofNat.inj cast)
        rw [sameOutside z ho hf]
        have f:=oldChart i pos (by omega)
        exact ⟨f.1,f.2.1.trans (decide_eq_decide.mpr (by omega)),f.2.2⟩
  · intro z
    by_cases same : z=fresh
    · subst z
      rw [B2fresh]
      exact (C.exact _ _ _).2.2.2.trans (firstHeld fresh)
    · rw [show B2 z=B1 z from ite_eq_right same]
      exact firstHeld z

end TwoTapes.Physical.Preparation
