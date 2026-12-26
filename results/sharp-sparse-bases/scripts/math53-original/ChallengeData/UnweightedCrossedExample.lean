module
public import ChallengeData.UnweightedWitness
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

@[expose] public section

namespace SharpSparseBases

open scoped BigOperators

abbrev CrossDraw (N:ℕ) := UnweightedSample (fun _ : Fin 1=>ZMod N) (ZMod N) 2

def crossedEquations {N:ℕ} (a c:ZMod N) (s:CrossDraw N) : Prop :=
  s.2 0=s.1 0 0+a ∧ s.2 1=s.1 0 1+c ∧
  s.2 1=s.1 0 0+c ∧ s.2 0=s.1 0 1+a

theorem crossedEquations_probability {N:ℕ} [NeZero N] (a c:ZMod N) :
    uniformProb (crossedEquations a c) = 1/(N:ℝ)^3 := by
  sorry

def crossedAdditionTable (N:ℕ) : SolvedTable (ZMod N) (ZMod N) (fun _ : Fin 1=>ZMod N) (ZMod N) where
  F x a z:=x+(z 0+a)
  injective_row _ _ _ _ h:=add_right_cancel h
  injective_target _ _ _ _ h:=add_left_cancel (add_left_cancel h)
  injective_middle x a z i y y' h:=by
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    simpa using add_right_cancel (add_left_cancel h)

def crossedTargets {N:ℕ} (a c:ZMod N) (hne:a≠c) : {S:Finset (ZMod N) // S.card=2} :=
  ⟨{a,c},by simp [hne]⟩

def crossedPosition {N:ℕ} (a c:ZMod N) (hne:a≠c) : {x // x∈(crossedTargets a c hne).val} ↪ Fin 2 where
  toFun x:=if x.val=a then 0 else 1
  inj' := by
    intro x y h
    apply Subtype.ext
    have hx : x.val=a ∨ x.val=c := by simpa [crossedTargets] using x.property
    have hy : y.val=a ∨ y.val=c := by simpa [crossedTargets] using y.property
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp_all [Ne.symm hne]

def crossedWitnessFirst {N:ℕ} (a c:ZMod N) (hne:a≠c) : UnweightedWitness (ZMod N) 1 2 2 :=
  ⟨crossedTargets a c hne,fun _=>crossedPosition a c hne⟩

def crossedWitnessSecond {N:ℕ} (a c:ZMod N) (hne:a≠c) : UnweightedWitness (ZMod N) 1 2 2 :=
  ⟨crossedTargets a c hne,fun i=>if i=0 then (crossedPosition a c hne).trans (Equiv.swap (0:Fin 2) 1).toEmbedding
    else crossedPosition a c hne⟩

theorem crossedWitness_bound_attained {N:ℕ} [NeZero N] (a c:ZMod N) (hne:a≠c) :
    uniformProb (fun s=>witnessSuccess (crossedAdditionTable N) 0 (crossedWitnessFirst a c hne) s ∧
      witnessSuccess (crossedAdditionTable N) 0 (crossedWitnessSecond a c hne) s)*(N:ℝ)^4 =
      ((1:ℝ)^2*(N:ℝ)^(1/(2*(2:ℝ))))^4 := by
  sorry

end SharpSparseBases

