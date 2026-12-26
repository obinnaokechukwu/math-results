module
public import WindowTexOriginalHierarchyBinaryBitLengthMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The exact integer predicate from the manuscript. No real
logarithm is evaluated by this selector. J and V are the two
physically computable integer bit lengths. -/
def TexHierarchyLambdaGoodMaterial (J V lambda : Nat):Prop:=J*J≤lambda*lambda*V

instance texHierarchyLambdaGoodDecidableMaterial (J V lambda : Nat):Decidable (TexHierarchyLambdaGoodMaterial J V lambda):=
  inferInstanceAs (Decidable (J*J≤lambda*lambda*V))

def texHierarchyLambdaSearchMaterial (J V : Nat):Nat→Nat→Nat
  | 0,start=>start
  | fuel+1,start=>
    if TexHierarchyLambdaGoodMaterial J V start then start
    else texHierarchyLambdaSearchMaterial J V fuel (start+1)

/-- The finite increasing candidate test stops at the first
successful integer when its final candidate is known to work.
This is the precise arithmetic invariant for the physical
unary product-and-comparison loop, not an assumed clock
constructibility theorem. -/
theorem texHierarchyLambdaSearchExactMaterial (J V fuel start : Nat)
    (last : TexHierarchyLambdaGoodMaterial J V (start+fuel)):
    let result:=texHierarchyLambdaSearchMaterial J V fuel start
    start≤result ∧ result≤start+fuel ∧ TexHierarchyLambdaGoodMaterial J V result ∧
    (∀ candidate,start≤candidate → candidate<result → ¬TexHierarchyLambdaGoodMaterial J V candidate) :=by
  induction fuel generalizing start with
  | zero=>
    intro result
    refine ⟨Nat.le_refl _,by simp [result,texHierarchyLambdaSearchMaterial],?_,?_⟩
    · simpa [result,texHierarchyLambdaSearchMaterial] using last
    · intro candidate low high
      change candidate<start at high
      omega
  | succ fuel ih=>
    intro result
    by_cases good : TexHierarchyLambdaGoodMaterial J V start
    · have same : result=start:=by simp [result,texHierarchyLambdaSearchMaterial,good]
      rw [same]
      refine ⟨Nat.le_refl _,by omega,good,?_⟩
      intro candidate low high
      omega
    · have lastNext : TexHierarchyLambdaGoodMaterial J V (start+1+fuel):=by
        have same : start+1+fuel=start+(fuel+1):=by omega
        rw [same]
        exact last
      obtain ⟨low,high,final,noEarlier⟩:=ih (start+1) lastNext
      have same : result=texHierarchyLambdaSearchMaterial J V fuel (start+1):=by
        simp [result,texHierarchyLambdaSearchMaterial,good]
      rw [same]
      refine ⟨by omega,by omega,final,?_⟩
      intro candidate first earlier
      by_cases equal : candidate=start
      · simpa only [equal] using good
      · exact noEarlier candidate (by omega) earlier

def texHierarchyClockJMaterial (n : Nat):Nat:=1+n.log2
def texHierarchyClockVMaterial (n : Nat):Nat:=1+(texHierarchyClockJMaterial n).log2

def texHierarchyClockLambdaMaterial (n : Nat):Nat:=
  texHierarchyLambdaSearchMaterial (texHierarchyClockJMaterial n) (texHierarchyClockVMaterial n)
    (texHierarchyClockJMaterial n-1) 1

/-- The exact least positive integer satisfying the literal
manuscript's inequality, searched only among candidates 1..J.
There is no real-valued rounding or unproved existence. -/
theorem texHierarchyClockLambdaExactMaterial (n : Nat):
    let J:=texHierarchyClockJMaterial n
    let V:=texHierarchyClockVMaterial n
    let lambda:=texHierarchyClockLambdaMaterial n
    1≤lambda ∧ lambda≤J ∧ J*J≤lambda*lambda*V ∧
      (∀ candidate,1≤candidate → candidate<lambda → ¬J*J≤candidate*candidate*V) :=by
  intro J V lambda
  have Jpos : 0<J:=by dsimp [J,texHierarchyClockJMaterial];omega
  have Vpos : 1≤V:=by dsimp [V,texHierarchyClockVMaterial];omega
  have endIndex : 1+(J-1)=J:=by omega
  have last : TexHierarchyLambdaGoodMaterial J V (1+(J-1)):=by
    rw [endIndex]
    unfold TexHierarchyLambdaGoodMaterial
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (J*J) Vpos)
  obtain ⟨low,high,good,minimal⟩:=texHierarchyLambdaSearchExactMaterial J V (J-1) 1 last
  exact ⟨low,Nat.le_trans high (Nat.le_of_eq endIndex),good,minimal⟩

end TwoTapes.Physical.Preparation
