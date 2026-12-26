module
public import WindowTexActualEpochFixedUnitBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual stationary logical lane and permanent A tuples
have the same finite alphabet, while independent alignment
and B guide bits are separate finite products. These choices
depend only on fixed logical k,g, never an epoch size or input. -/
structure TexActualFiniteRootLogicalAlphabetChoiceMaterial (k g : Nat) where
  perm : Nat
  guides : Nat
  p : Nat
  h : Nat
  permPositive : 0<perm
  guidePositive : 0<guides
  pPositive : 0<p
  hPositive : 0<h
  EP : Fin perm≃(Fin k→Fin g×Bool)
  EG : Fin guides≃(Fin k→Bool)
  E : Fin p≃(Fin k→Fin g×Bool)
  D : (Fin (k+1)→Bool)≃Fin h

/-- Explicit bit equivalence, with no additional finite-type instance
or cardinality axiom. -/
def texActualFiniteRootBitEquivMaterial : Bool≃Fin 2 where
  toFun
    | false=>0
    | true=>1
  invFun i:=decide (i=1)
  left_inv x:=by cases x <;> rfl
  right_inv i:=by
    have h:=i.isLt
    have which : i.val=0∨i.val=1:=by omega
    rcases which with e|e
    · have eq : i=(0:Fin 2):=Fin.ext e
      rw [eq]
      rfl
    · have eq : i=(1:Fin 2):=Fin.ext e
      rw [eq]
      rfl

/-- Lift a finite code independently over the k logical tracks,
using the same actual finite-word enumeration as the unit reader. -/
def texActualFiniteRootFunctionEquivMaterial {X : Type} {n : Nat}
    (k : Nat) (e : X≃Fin n) : (Fin k→X)≃Fin (n^k):=
  let tuple : (Fin k→X)≃(Fin k→Fin n):=
    {toFun:=fun w j=>e (w j)
     invFun:=fun w j=>e.symm (w j)
     left_inv:=fun w=>funext fun j=>e.symm_apply_apply (w j)
     right_inv:=fun w=>funext fun j=>e.apply_symm_apply (w j)}
  tuple.trans (finFunctionFinEquiv (m:=n) (n:=k))

/-- Choose the actual finite symbol enumerations explicitly by Fin
products/powers. The permanent and logical tuples contain one
symbol and mark per track; guides and B record guides are separate
finite bit products. This construction does not depend on an epoch
size, command, or horizon. -/
noncomputable def texActualFiniteRootLogicalAlphabetChoiceMaterial (k g : Nat) (gPositive : 0<g) :
    TexActualFiniteRootLogicalAlphabetChoiceMaterial k g :=by
  let perm:=(g*2)^k
  let guides:=2^k
  let h:=2^(k+1)
  have permPositive : 0<perm:=Nat.pow_pos (Nat.mul_pos gPositive (by decide))
  have guidePositive : 0<guides:=Nat.pow_pos (by decide)
  have hPositive : 0<h:=Nat.pow_pos (by decide)
  let letter : (Fin g×Bool)≃Fin (g*2):=
    (Equiv.prodCongr (Equiv.refl (Fin g)) texActualFiniteRootBitEquivMaterial).trans finProdFinEquiv
  let letters:= (texActualFiniteRootFunctionEquivMaterial k letter).symm
  let guideBits:=texActualFiniteRootFunctionEquivMaterial k texActualFiniteRootBitEquivMaterial
  let recordBits:=texActualFiniteRootFunctionEquivMaterial (k+1) texActualFiniteRootBitEquivMaterial
  exact {
    perm := perm
    guides := guides
    p := perm
    h := h
    permPositive := permPositive
    guidePositive := guidePositive
    pPositive := permPositive
    hPositive := hPositive
    EP := letters
    EG := guideBits.symm
    E := letters
    D := recordBits }

end TwoTapes.Physical.Preparation
