module
public import SharpSparseBases.AlgorithmGridAtoms
public import SharpSparseBases.AlgorithmLocalFinite
import all SharpSparseBases.WeightedGridSelection
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
universe u
variable {d : ℕ} {b : Fin d→ℕ} {Z : Fin d→Type u} {X Y : Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)]

abbrev GridSupports (Z : Fin d→Type u) (b : Fin d→ℕ) :=
  ∀ i : GridSlot b,Finset (Z i.1)

def supportGrid {S : GridSupports Z b} (g : SupportAssignment S) : GridDraw Z b :=
  fun i j=>(g ⟨i,j⟩).val

def rawEval (F : Finset (GridCell X Y Z)) (S : GridSupports Z b)
    (base : SupportAssignment S) : ℚ :=
  ∑ x : X,∑ p : GridIndex b × Y,
    localFiniteMean S (tupleSlots p.1) base fun g=>
      if (x,gridValue (supportGrid g) p.1,p.2)∈F then 1 else 0

def withinEval (F : Finset (GridCell X Y Z)) (S : GridSupports Z b)
    (base : SupportAssignment S) : ℚ :=
  ∑ x : X,∑ p : (GridIndex b × Y) × (GridIndex b × Y),
    localFiniteMean S (tupleSlots p.1.1 ∪ tupleSlots p.2.1) base fun g=>
      if p.1.2=p.2.2 ∧ p.1.1≠p.2.1 ∧
        (x,gridValue (supportGrid g) p.1.1,p.1.2)∈F ∧
        (x,gridValue (supportGrid g) p.2.1,p.2.2)∈F then 1 else 0

def crossEval (F : Finset (GridCell X Y Z)) (S : GridSupports Z b)
    (base : SupportAssignment S) (x x' : X) (i : Fin d) (a : ℕ) : ℚ :=
  ∑ p : Fin a→CrossIndex b Y,
    localFiniteMean S (crossSlots p) base fun g=>
      if distinctAxis i p=true ∧ ∀ t,
        (x,gridValue (supportGrid g) (p t).1,(p t).2.2)∈F ∧
        (x',gridValue (supportGrid g) (p t).2.1,(p t).2.2)∈F then 1 else 0

omit [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)] in
theorem supportGrid_agrees {S : GridSupports Z b} {g h : SupportAssignment S}
    {D : Finset (GridSlot b)} (H : ∀ i∈D,g i=h i) :
    Agrees D (supportGrid g) (supportGrid h) :=
  fun s hs=>congrArg Subtype.val (H s hs)

omit [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem rawEval_exact (F : Finset (GridCell X Y Z)) (S : GridSupports Z b)
    (base : SupportAssignment S) :
    (rawEval F S base : ℝ)=uniformMean (fun g : SupportAssignment S=>totalRawSites F (supportGrid g)) := by
  unfold rawEval
  simp_rw [←rawAtoms_exact,rawAtoms]
  push_cast
  simp_rw [uniformMean_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro p _
  apply localFiniteMean_exact
  intro g h ha
  have he := rawAtom_local F x p.2 p.1 _ _ (supportGrid_agrees ha)
  split_ifs <;> tauto

omit [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem withinEval_exact (F : Finset (GridCell X Y Z)) (S : GridSupports Z b)
    (base : SupportAssignment S) :
    (withinEval F S base : ℝ)=uniformMean (fun g : SupportAssignment S=>totalWithinCollisions F (supportGrid g)) := by
  unfold withinEval
  simp_rw [←withinAtoms_exact,withinAtoms]
  push_cast
  simp_rw [uniformMean_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro p _
  apply localFiniteMean_exact
  intro g h ha
  by_cases hp : p.1.2=p.2.2
  · have he := withinAtom_local F x p.1.1 p.2.1 p.1.2 _ _ (supportGrid_agrees ha)
    rw [←hp] at *
    split_ifs <;> tauto
  · simp [hp]

omit [Fintype X] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem crossEval_exact (F : Finset (GridCell X Y Z)) (S : GridSupports Z b)
    (base : SupportAssignment S) (x x' : X) (i : Fin d) (a : ℕ) :
    (crossEval F S base x x' i a : ℝ)=
      uniformMean (fun g : SupportAssignment S=>(crossLists F (supportGrid g) x x' i a).card) := by
  unfold crossEval
  simp_rw [←crossAtoms_exact,crossAtoms]
  push_cast
  simp_rw [uniformMean_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply localFiniteMean_exact
  intro g h ha
  have he := crossAtom_local F x x' i p _ _ (supportGrid_agrees ha)
  rw [←distinctAxis_exact] at he
  split_ifs <;> tauto

def gridEvaluate (F : Finset (GridCell X Y Z)) (S : GridSupports Z b)
    (base : SupportAssignment S) (a : ℕ) (B RT : ℚ) : ℚ :=
  rawEval F S base-withinEval F S base-
    RT*(∑ x : X,∑ x' : X,∑ i : Fin d,if x≠x' then crossEval F S base x x' i a/B else 0)

private theorem mean_sub {Ω : Type u} [Fintype Ω] (f g : Ω→ℝ) :
    uniformMean (fun w=>f w-g w)=uniformMean f-uniformMean g := by
  unfold uniformMean
  rw [Finset.sum_sub_distrib,sub_div]

private theorem mean_div {Ω : Type u} [Fintype Ω] (f : Ω→ℝ) (c : ℝ) :
    uniformMean (fun w=>f w/c)=uniformMean f/c := by
  unfold uniformMean
  rw [←Finset.sum_div]
  ring

omit [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
theorem gridEvaluate_exact (F : Finset (GridCell X Y Z)) (S : GridSupports Z b)
    (base : SupportAssignment S) (a : ℕ) (B RT : ℚ) :
    (gridEvaluate F S base a B RT : ℝ)=
      uniformMean (fun g : SupportAssignment S=>gridScore F (supportGrid g) a B RT) := by
  let _ : Nonempty (SupportAssignment S) := ⟨base⟩
  unfold gridEvaluate gridScore
  push_cast
  rw [rawEval_exact,withinEval_exact,mean_sub,mean_sub,uniformMean_mul_const]
  congr 1
  congr 1
  simp_rw [uniformMean_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro x' _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x=x'
  · simp [h,uniformMean_const]
  · simp only [h,ne_eq,not_false_eq_true,ite_true,Rat.cast_div]
    rw [mean_div,crossEval_exact]

end SharpSparseBases.Algorithm
