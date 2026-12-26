module
public import WindowTexOriginalHierarchyOrdinaryPhysicalRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The stored low-first finite binary counter increment. Carry
past the most significant one appends one new physical bit. -/
def texHierarchyBinaryIncrementMaterial : List Bool→List Bool
  | []=>[true]
  | false::tail=>true::tail
  | true::tail=>false::texHierarchyBinaryIncrementMaterial tail

def texHierarchyBinaryLowOnesMaterial : List Bool→Nat
  | []=>0
  | false::_=>0
  | true::tail=>texHierarchyBinaryLowOnesMaterial tail+1

def texHierarchyBinaryOnesMaterial : List Bool→Nat
  | []=>0
  | false::tail=>texHierarchyBinaryOnesMaterial tail
  | true::tail=>texHierarchyBinaryOnesMaterial tail+1

def texHierarchyBinaryValueMaterial : List Bool→Nat
  | []=>0
  | false::tail=>2*texHierarchyBinaryValueMaterial tail
  | true::tail=>2*texHierarchyBinaryValueMaterial tail+1

/-- Every actual carry replaces its trailing ones by zeros and
then introduces exactly one new one. The potential equation
pays for both the forward carry and backward head travel. -/
theorem texHierarchyBinaryIncrementPotentialMaterial (word : List Bool):
    texHierarchyBinaryOnesMaterial (texHierarchyBinaryIncrementMaterial word)+
      texHierarchyBinaryLowOnesMaterial word=texHierarchyBinaryOnesMaterial word+1 :=by
  induction word with
  | nil=>rfl
  | cons b tail ih=>
    cases b with
    | false=>simp [texHierarchyBinaryIncrementMaterial,texHierarchyBinaryLowOnesMaterial,texHierarchyBinaryOnesMaterial]
    | true=>
      simp only [texHierarchyBinaryIncrementMaterial,texHierarchyBinaryLowOnesMaterial,texHierarchyBinaryOnesMaterial]
      omega

theorem texHierarchyBinaryIncrementValueMaterial (word : List Bool):
    texHierarchyBinaryValueMaterial (texHierarchyBinaryIncrementMaterial word)=
      texHierarchyBinaryValueMaterial word+1 :=by
  induction word with
  | nil=>rfl
  | cons b tail ih=>
    cases b with
    | false=>rfl
    | true=>
      simp only [texHierarchyBinaryIncrementMaterial,texHierarchyBinaryValueMaterial]
      omega

/-- Exact mathematical counter after n successive increments. -/
def texHierarchyBinaryCountMaterial : Nat→List Bool
  | 0=>[]
  | n+1=>texHierarchyBinaryIncrementMaterial (texHierarchyBinaryCountMaterial n)

def texHierarchyBinaryCarryTotalMaterial : Nat→Nat
  | 0=>0
  | n+1=>texHierarchyBinaryCarryTotalMaterial n+
      texHierarchyBinaryLowOnesMaterial (texHierarchyBinaryCountMaterial n)

theorem texHierarchyBinaryCountValueMaterial (n : Nat):
    texHierarchyBinaryValueMaterial (texHierarchyBinaryCountMaterial n)=n :=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [texHierarchyBinaryCountMaterial,texHierarchyBinaryIncrementValueMaterial,ih]

/-- The sum of actual low-order carry lengths is at most the
number of increments. This derives the manuscript's linear
counter charge without assuming a per-increment constant. -/
theorem texHierarchyBinaryCarryTotalPotentialMaterial (n : Nat):
    texHierarchyBinaryCarryTotalMaterial n+texHierarchyBinaryOnesMaterial (texHierarchyBinaryCountMaterial n)=n :=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have step:=texHierarchyBinaryIncrementPotentialMaterial (texHierarchyBinaryCountMaterial n)
    simp only [texHierarchyBinaryCarryTotalMaterial,texHierarchyBinaryCountMaterial]
    omega

theorem texHierarchyBinaryCarryTotalBoundMaterial (n : Nat):
    texHierarchyBinaryCarryTotalMaterial n≤n :=by
  have total:=texHierarchyBinaryCarryTotalPotentialMaterial n
  omega

end TwoTapes.Physical.Preparation
