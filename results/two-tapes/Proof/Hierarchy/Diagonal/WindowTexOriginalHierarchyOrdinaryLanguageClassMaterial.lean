module
public import WindowTexOriginalHierarchyPhysicalDiagonalFiniteMaterial
public import WindowTexOriginalHierarchyLittleOClockMarginMaterial
public import Mathlib.Data.Nat.Find
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput

/-- Ordinary deterministic fixed finite multitape decider with
one physical binary input tape and cold blank work tapes.
The state/alphabet encodings witness finiteness, separately
from the mathematical time bound. -/
structure TexHierarchyOrdinaryDeciderMaterial where
  p : Nat
  Q : Type
  Γ : Type
  stateCode : TexHierarchyPhysicalFiniteCodeMaterial Q
  symbolCode : TexHierarchyPhysicalFiniteCodeMaterial Γ
  input : Fin p
  table : TexHierarchyOrdinaryTableMaterial p Q Γ
  entry : Q
  blank : Γ
  zero : Γ
  one : Γ
  zeroNeOne : zero≠one
  blankNeZero : blank≠zero
  blankNeOne : blank≠one
  answer : Q → Option Bool

def texHierarchyOrdinaryDeciderColdMaterial (D : TexHierarchyOrdinaryDeciderMaterial) (bits : List Bool):
    TexHierarchyOrdinaryConfigurationMaterial D.p D.Q D.Γ:=
  ⟨D.entry,fun _=>0,fun z=>if z.1=D.input∧0≤z.2 then
      match bits[z.2.toNat]? with | none=>D.blank | some b=>if b then D.one else D.zero
    else D.blank⟩

def TexHierarchyOrdinaryFirstHaltMaterial (D : TexHierarchyOrdinaryDeciderMaterial) (bits : List Bool) (t : Nat) (b : Bool):Prop:=
  (∀ i<t,D.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table) i
    (texHierarchyOrdinaryDeciderColdMaterial D bits)).state=none) ∧
  D.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table) t
    (texHierarchyOrdinaryDeciderColdMaterial D bits)).state=some b

/-- Exact deterministic multitape DT(f): all inputs are
actually decided at first halt; the O(f(n)) bound holds
uniformly for sufficiently long inputs, with a fixed finite
machine chosen before all words and time horizons. -/
def TexHierarchyOrdinaryDTMaterial (f : Nat → Nat) (L : List Bool → Bool):Prop:=
  ∃ D : TexHierarchyOrdinaryDeciderMaterial,∃ C N : Nat,
    (∀ bits,∃ t,TexHierarchyOrdinaryFirstHaltMaterial D bits t (L bits)) ∧
    (∀ bits,N≤bits.length→∃ t≤C*f bits.length,TexHierarchyOrdinaryFirstHaltMaterial D bits t (L bits))

/-- The non-strict hierarchy inclusion is already a theorem,
using the native exact real-rate asymptotic inequality.
There is no two-tape simulation existence premise here. -/
theorem texHierarchyOrdinaryDTInclusionMaterial (f g : Nat → Nat)
    (atLeastInput : ∀ n,n≤f n) (little : TexHierarchyRateLittleOMaterial f g)
    (L : List Bool → Bool) (member : TexHierarchyOrdinaryDTMaterial f L):
    TexHierarchyOrdinaryDTMaterial g L:=by
  obtain ⟨D,C,N,total,bound⟩:=member
  obtain ⟨N',order⟩:=texHierarchyEventuallyIncludedRateMaterial f g atLeastInput little
  refine ⟨D,C*3,max N N',total,?_⟩
  intro bits long
  obtain ⟨t,paid,first⟩:=bound bits ((Nat.le_max_left _ _).trans long)
  have compare : f bits.length≤3*g bits.length:=by exact_mod_cast order bits.length ((Nat.le_max_right _ _).trans long)
  refine ⟨t,?_ ,first⟩
  calc
    t≤C*f bits.length:=paid
    _≤C*(3*g bits.length):=Nat.mul_le_mul_left _ compare
    _=(C*3)*g bits.length:=(Nat.mul_assoc _ _ _).symm

/-- A measured later absorbing verdict yields the genuine
earliest halting time and the same answer. This finite-minimum
step does not assert that a run or halt exists when none was
measured. -/
theorem texHierarchyOrdinaryFirstHaltFromVerdictMaterial (D : TexHierarchyOrdinaryDeciderMaterial)
    (absorbing : ∀ (c : TexHierarchyOrdinaryConfigurationMaterial D.p D.Q D.Γ) b,
      D.answer c.state=some b → ∀ n,D.answer (texHierarchyPrimitiveRunMaterial
        (texHierarchyOrdinaryStepMaterial D.table) n c).state=some b)
    (bits : List Bool) (paid : Nat) (b : Bool)
    (reached : D.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table)
      paid (texHierarchyOrdinaryDeciderColdMaterial D bits)).state=some b):
    ∃ t≤paid,TexHierarchyOrdinaryFirstHaltMaterial D bits t b:=by
  classical
  let step:=texHierarchyOrdinaryStepMaterial D.table
  let cold:=texHierarchyOrdinaryDeciderColdMaterial D bits
  let hit : Nat→Prop:=fun t=>∃ ans : Bool,D.answer (texHierarchyPrimitiveRunMaterial step t cold).state=some ans
  have existsHit : ∃ t,hit t:=⟨paid,b,reached⟩
  let t:=Nat.find existsHit
  have small : t≤paid:=Nat.find_min' existsHit ⟨b,reached⟩
  obtain ⟨actual,atT⟩:=Nat.find_spec existsHit
  let later:=paid-t
  have clock : paid=t+later:=by dsimp [later];omega
  have verdict : D.answer (texHierarchyPrimitiveRunMaterial step paid cold).state=some actual:=by
    rw [clock,texHierarchyPrimitiveRunAppendMaterial]
    exact absorbing (texHierarchyPrimitiveRunMaterial step t cold) actual atT later
  have same : actual=b:=Option.some.inj (verdict.symm.trans reached)
  refine ⟨t,small,?_,atT.trans (congrArg some same)⟩
  intro i short
  cases eq : D.answer (texHierarchyPrimitiveRunMaterial step i cold).state with
  | none=>rfl
  | some a=>
    have bad : t ≤ i :=Nat.find_min' existsHit ⟨a,eq⟩
    omega

end TwoTapes.Physical.Preparation
