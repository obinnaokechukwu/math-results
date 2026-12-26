module
public import SharpSparseBases.UnweightedWitness
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Literal four-cycle example in §4: two distinct symbols and two
crossed witnesses in an addition-table row. -/
@[expose] public section
namespace SharpSparseBases
open scoped BigOperators

abbrev CrossDraw (N:ℕ) := UnweightedSample (fun _ : Fin 1=>ZMod N) (ZMod N) 2

def crossedEquations {N:ℕ} (a c:ZMod N) (s:CrossDraw N) : Prop :=
  s.2 0=s.1 0 0+a ∧ s.2 1=s.1 0 1+c ∧
  s.2 1=s.1 0 0+c ∧ s.2 0=s.1 0 1+a

theorem crossedEquations_iff {N:ℕ} (a c:ZMod N) (s:CrossDraw N) :
    crossedEquations a c s ↔ s.1 0 0=s.1 0 1 ∧
      s.2 0=s.1 0 0+a ∧ s.2 1=s.1 0 1+c := by
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨add_right_cancel (h1.symm.trans h4),h1,h2⟩
  · rintro ⟨he,h1,h2⟩
    exact ⟨h1,h2,he.symm ▸ h2,he ▸ h1⟩

def crossedSuccessEquiv {N:ℕ} (a c:ZMod N) : ZMod N ≃ {s:CrossDraw N // crossedEquations a c s} where
  toFun z := ⟨⟨fun _ _=>z,fun j=>if j=0 then z+a else z+c⟩,by simp [crossedEquations]⟩
  invFun s := s.val.1 0 0
  left_inv _:=rfl
  right_inv s:=by
    have h:=(crossedEquations_iff a c s.val).mp s.property
    apply Subtype.ext
    apply Prod.ext
    · funext i j
      fin_cases i
      fin_cases j
      · rfl
      · exact h.1
    · funext j
      fin_cases j
      · simpa using h.2.1.symm
      · simpa [←h.1] using h.2.2.symm

theorem crossedEquations_probability {N:ℕ} [NeZero N] (a c:ZMod N) :
    uniformProb (crossedEquations a c) = 1/(N:ℝ)^3 := by
  classical
  rw [uniformProb_eq_card,←Fintype.card_congr (crossedSuccessEquiv a c),ZMod.card]
  have hc : Fintype.card (CrossDraw N)=N^4 := by
    simp [CrossDraw,UnweightedSample,Fintype.card_prod,Fintype.card_pi,ZMod.card]
    ring
  rw [hc]
  push_cast
  field_simp [show (N:ℝ)≠0 by exact_mod_cast NeZero.ne N]

theorem crossedEquations_normalized {N:ℕ} [NeZero N] (a c:ZMod N) :
    uniformProb (crossedEquations a c)*(N:ℝ)^4=N := by
  rw [crossedEquations_probability]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast NeZero.ne N]

theorem crossedEdgeBound_eq {N:ℕ} [NeZero N] :
    ((1:ℝ)^2*(N:ℝ)^(1/(2*(2:ℝ))))^4=N := by
  rw [one_pow,one_mul,←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
  norm_num

/-- The actual solved restriction of the addition table. -/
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

@[simp] theorem crossedPosition_apply {N:ℕ} (a c:ZMod N) (hne:a≠c)
    (x:{x // x∈(crossedTargets a c hne).val}) : crossedPosition a c hne x = if x.val=a then 0 else 1 := rfl

def crossedWitnessFirst {N:ℕ} (a c:ZMod N) (hne:a≠c) : UnweightedWitness (ZMod N) 1 2 2 :=
  ⟨crossedTargets a c hne,fun _=>crossedPosition a c hne⟩

def crossedWitnessSecond {N:ℕ} (a c:ZMod N) (hne:a≠c) : UnweightedWitness (ZMod N) 1 2 2 :=
  ⟨crossedTargets a c hne, fun i => @ite _ (i = (0 : Fin (1+1))) (instDecidableEqFin (1+1) i 0)
    ((crossedPosition a c hne).trans (@Equiv.swap (Fin 2) (instDecidableEqFin 2) 0 1).toEmbedding)
    (crossedPosition a c hne)⟩

theorem crossedWitness_joint_iff {N:ℕ} (a c:ZMod N) (hne:a≠c) (s:CrossDraw N) :
    witnessSuccess (crossedAdditionTable N) 0 (crossedWitnessFirst a c hne) s ∧
    witnessSuccess (crossedAdditionTable N) 0 (crossedWitnessSecond a c hne) s ↔ crossedEquations a c s := by
  let aa : {x // x∈(crossedTargets a c hne).val} := ⟨a,by simp [crossedTargets]⟩
  let cc : {x // x∈(crossedTargets a c hne).val} := ⟨c,by simp [crossedTargets]⟩
  have ha0 : crossedPosition a c hne aa=0 := by
    change (if a=a then (0:Fin 2) else 1)=0
    simp
  have hc1 : crossedPosition a c hne cc=1 := by
    change (if c=a then (0:Fin 2) else 1)=1
    simp [Ne.symm hne]
  have hfirstA : ∀ h:witnessSuccess (crossedAdditionTable N) 0 (crossedWitnessFirst a c hne) s,
      s.2 0=s.1 0 0+a := by
    intro h
    have hh:=h aa
    change s.2 (crossedPosition a c hne aa)=0+(s.1 0 (crossedPosition a c hne aa)+a) at hh
    simpa [ha0] using hh
  have hfirstC : ∀ h:witnessSuccess (crossedAdditionTable N) 0 (crossedWitnessFirst a c hne) s,
      s.2 1=s.1 0 1+c := by
    intro h
    have hh:=h cc
    change s.2 (crossedPosition a c hne cc)=0+(s.1 0 (crossedPosition a c hne cc)+c) at hh
    simpa [hc1] using hh
  have swapA : (Equiv.swap (0:Fin 2) 1) (crossedPosition a c hne aa)=1 := by rw [ha0,Equiv.swap_apply_left]
  have swapC : (Equiv.swap (0:Fin 2) 1) (crossedPosition a c hne cc)=0 := by rw [hc1,Equiv.swap_apply_right]
  constructor
  · rintro ⟨h1,h2⟩
    have h2a:=h2 aa
    have h2c:=h2 cc
    change s.2 (crossedPosition a c hne aa)=0+(s.1 0 ((Equiv.swap (0:Fin 2) 1) (crossedPosition a c hne aa))+a) at h2a
    change s.2 (crossedPosition a c hne cc)=0+(s.1 0 ((Equiv.swap (0:Fin 2) 1) (crossedPosition a c hne cc))+c) at h2c
    exact ⟨hfirstA h1,hfirstC h1,by simpa [hc1,swapC] using h2c,by simpa [ha0,swapA] using h2a⟩
  · rintro ⟨h1,h2,h3,h4⟩
    have hx (x:{x // x∈(crossedTargets a c hne).val}) : x=aa ∨ x=cc := by
      have hh : x.val=a ∨ x.val=c := by simpa [crossedTargets] using x.property
      exact hh.imp Subtype.ext Subtype.ext
    refine ⟨?_,?_⟩
    · intro x
      rcases hx x with rfl|rfl
      · change s.2 (crossedPosition a c hne aa)=0+(s.1 0 (crossedPosition a c hne aa)+a)
        simpa [ha0] using h1
      · change s.2 (crossedPosition a c hne cc)=0+(s.1 0 (crossedPosition a c hne cc)+c)
        simpa [hc1] using h2
    · intro x
      rcases hx x with rfl|rfl
      · change s.2 (crossedPosition a c hne aa)=0+(s.1 0 ((Equiv.swap (0:Fin 2) 1) (crossedPosition a c hne aa))+a)
        simpa [ha0,swapA] using h4
      · change s.2 (crossedPosition a c hne cc)=0+(s.1 0 ((Equiv.swap (0:Fin 2) 1) (crossedPosition a c hne cc))+c)
        simpa [hc1,swapC] using h3

/-- Exact equality of the displayed per-edge normalized bound for the
actual two witnesses. -/
theorem crossedWitness_bound_attained {N:ℕ} [NeZero N] (a c:ZMod N) (hne:a≠c) :
    uniformProb (fun s=>witnessSuccess (crossedAdditionTable N) 0 (crossedWitnessFirst a c hne) s ∧
      witnessSuccess (crossedAdditionTable N) 0 (crossedWitnessSecond a c hne) s)*(N:ℝ)^4 =
      ((1:ℝ)^2*(N:ℝ)^(1/(2*(2:ℝ))))^4 := by
  rw [show (fun s=>witnessSuccess (crossedAdditionTable N) 0 (crossedWitnessFirst a c hne) s ∧
      witnessSuccess (crossedAdditionTable N) 0 (crossedWitnessSecond a c hne) s) = crossedEquations a c from
      funext fun s=>propext (crossedWitness_joint_iff a c hne s),
    crossedEquations_normalized,crossedEdgeBound_eq]

end SharpSparseBases
