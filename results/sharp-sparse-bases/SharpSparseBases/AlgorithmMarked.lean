module
public import SharpSparseBases.AlgorithmChoices
public import SharpSparseBases.WeightedMarked
import all SharpSparseBases.WeightedMarked
import Mathlib.Tactic

/-! # Literal marked positions in the last-column coefficient -/

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.Algorithm

def selectedSlots {b : ℕ} (s : Fin b→Fin 3) : Finset (Fin b) :=
  Finset.univ.filter fun i => s i ≠ 0

def markedSlots {b : ℕ} (s : Fin b→Fin 3) : Finset (Fin b) :=
  Finset.univ.filter fun i => s i = 2

def selectedStates (b k : ℕ) : Finset (Fin b→Fin 3) :=
  Finset.univ.filter fun s => (selectedSlots s).card=k ∧ (markedSlots s).card=1

def markedState {b : ℕ} (D : Finset (Fin b)) (i : Fin b) : Fin b→Fin 3 :=
  fun j => if i=j then 2 else if j∈D then 1 else 0

theorem selectedSlots_state {b : ℕ} {D : Finset (Fin b)} {i : Fin b} (hi : i∈D) :
    selectedSlots (markedState D i)=D := by
  ext j
  simp only [selectedSlots,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : i=j
  · subst j; simp [markedState,hi]
  · by_cases hj : j∈D <;> simp [markedState,h,hj]

theorem markedSlots_state {b : ℕ} (D : Finset (Fin b)) (i : Fin b) :
    markedSlots (markedState D i)={i} := by
  ext j
  by_cases h : i=j
  · subst j; simp [markedSlots,markedState]
  · by_cases hj : j∈D <;> simp [markedSlots,markedState,h,hj,Ne.symm h]

theorem markedState_surjective {b k : ℕ} {s : Fin b→Fin 3} (hs : s∈selectedStates b k) :
    ∃ D ∈ WeightedMarked.witnessSets b k, ∃ i∈D, markedState D i=s := by
  classical
  have hc := (Finset.mem_filter.mp hs).2
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc.2
  let D := selectedSlots s
  have hiM : i∈markedSlots s := hi.symm ▸ Finset.mem_singleton_self i
  have his : s i=2 := (Finset.mem_filter.mp hiM).2
  have hiD : i∈D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [his]; decide⟩
  refine ⟨D,WeightedMarked.witnessSets_mem.mpr hc.1,i,hiD,?_⟩
  funext j
  by_cases hj : i=j
  · subst j; simp [markedState,his]
  · have hnot : s j≠2 := by
      intro h
      have hM : j∈markedSlots s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [hi] at hM
      exact hj (Finset.mem_singleton.mp hM).symm
    by_cases hsel : j∈D
    · have hn : s j≠0 := (Finset.mem_filter.mp hsel).2
      have h1 : s j=1 := by omega
      simp [markedState,hj,hsel,h1]
    · have h0 : s j=0 := by
        by_contra h
        exact hsel (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp [markedState,hj,hsel,h0]

/-- The actual local factor 1+t*hit+t*u*mark. The inconsistent state
weights are zero rather than deleting their positions. -/
def markedTerm (hit marked : Bool) (a : Fin 3) : ℕ × ℕ × ℕ :=
  if a=0 then (0,0,1) else if a=1 then (1,0,hit.toNat) else (1,1,marked.toNat)

def markedFactor (hit marked : Bool) : Factor :=
  List.ofFn fun a : Fin 3 =>
    ([(markedTerm hit marked a).1,(markedTerm hit marked a).2.1],(markedTerm hit marked a).2.2)

def markedWeight {N b : ℕ} (I Ic : Finset (Fin N)) (Y : WeightedMarked.Sample N b)
    (s : Fin b→Fin 3) (j : Fin b) : ℕ :=
  (markedTerm (decide (Y j∈I)) (decide (Y j∈Ic)) (s j)).2.2

theorem markedTerm_first (hit marked : Bool) (a : Fin 3) :
    (markedTerm hit marked a).1 = if a≠0 then 1 else 0 := by
  fin_cases a <;> decide +revert

theorem markedTerm_second (hit marked : Bool) (a : Fin 3) :
    (markedTerm hit marked a).2.1 = if a=2 then 1 else 0 := by
  fin_cases a <;> decide +revert

theorem markedCoefficient_states {N b : ℕ} (k : ℕ)
    (I Ic : Finset (Fin N)) (Y : WeightedMarked.Sample N b) :
    expansionCoeff (List.ofFn fun j => markedFactor (decide (Y j∈I)) (decide (Y j∈Ic))) [k,1] =
      ∑ s∈selectedStates b k, ∏ j,markedWeight I Ic Y s j := by
  rw [show (List.ofFn fun j : Fin b => markedFactor (decide (Y j∈I)) (decide (Y j∈Ic))) =
      (List.ofFn fun j => List.ofFn fun a : Fin 3 =>
        ([(markedTerm (decide (Y j∈I)) (decide (Y j∈Ic)) a).1,
          (markedTerm (decide (Y j∈I)) (decide (Y j∈Ic)) a).2.1],
          (markedTerm (decide (Y j∈I)) (decide (Y j∈Ic)) a).2.2)) from rfl]
  rw [expansionCoeff_twoChoices]
  unfold selectedStates
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  simp only [markedTerm_first,markedTerm_second,markedWeight]
  have hD : ∑ j : Fin b, (if s j≠0 then 1 else 0 : ℕ) = (selectedSlots s).card := by
    rw [selectedSlots,Finset.card_eq_sum_ones,Finset.sum_filter]
  have hM : ∑ j : Fin b, (if s j=2 then 1 else 0 : ℕ) = (markedSlots s).card := by
    rw [markedSlots,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [hD,hM]

private theorem markedWeight_state {N b : ℕ} (I Ic : Finset (Fin N))
    (Y : WeightedMarked.Sample N b) (D : Finset (Fin b)) (i : Fin b) :
    (∏ j,markedWeight I Ic Y (markedState D i) j : ℕ) =
      if Y i∈Ic ∧ ∀ j∈D.erase i,Y j∈I then 1 else 0 := by
  classical
  by_cases h : Y i∈Ic ∧ ∀ j∈D.erase i,Y j∈I
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro j _
    by_cases hj : i=j
    · subst j; simp [markedWeight,markedTerm,markedState,h.1]
    · by_cases hd : j∈D
      · have hy := h.2 j (Finset.mem_erase.mpr ⟨Ne.symm hj,hd⟩)
        simp [markedWeight,markedTerm,markedState,hj,hd,hy]
      · simp [markedWeight,markedTerm,markedState,hj,hd]
  · rw [ite_eq_right h]
    by_cases hi : Y i∈Ic
    · have hn : ¬ ∀ j∈D.erase i,Y j∈I := fun hh => h ⟨hi,hh⟩
      push Not at hn
      obtain ⟨j,hj,hy⟩ := hn
      have hji := (Finset.mem_erase.mp hj).1
      have hd := (Finset.mem_erase.mp hj).2
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [markedWeight,markedTerm,markedState,Ne.symm hji,hd,hy]
    · apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [markedWeight,markedTerm,markedState,hi]

/-- The actual coefficient of t^k u counts the source's distinguished
positions in successful k-sets, with multiplicities even for repeated
drawn columns. -/
theorem markedCoefficient_Zrow {N b : ℕ} (k : ℕ)
    (I Ic : Finset (Fin N)) (Y : WeightedMarked.Sample N b) :
    ((expansionCoeff (List.ofFn fun j =>
      markedFactor (decide (Y j∈I)) (decide (Y j∈Ic))) [k,1] : ℕ) : ℝ) =
      WeightedMarked.Zrow k I Ic Y := by
  classical
  rw [markedCoefficient_states]
  push_cast
  unfold WeightedMarked.Zrow
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun p _ => markedState p.1 p.2)
  · intro p hp
    obtain ⟨hD,hi⟩ := Finset.mem_sigma.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [selectedSlots_state hi,markedSlots_state,Finset.card_singleton,
        WeightedMarked.witnessSets_mem.mp hD]
      simp⟩
  · intro p hp q hq he
    obtain ⟨_,hi⟩ := Finset.mem_sigma.mp hp
    obtain ⟨_,hj⟩ := Finset.mem_sigma.mp hq
    have hD := congrArg selectedSlots he
    rw [selectedSlots_state hi,selectedSlots_state hj] at hD
    have hI := congrArg markedSlots he
    rw [markedSlots_state,markedSlots_state,Finset.singleton_inj] at hI
    exact Sigma.ext hD (heq_of_eq hI)
  · intro s hs
    obtain ⟨D,hD,i,hi,he⟩ := markedState_surjective hs
    exact ⟨⟨D,i⟩,Finset.mem_sigma.mpr ⟨hD,hi⟩,he⟩
  · intro p _
    unfold WeightedMarked.markedOccurrence WeightedMarked.indicator
    have h := markedWeight_state I Ic Y p.1 p.2
    rw [←Nat.cast_prod,h]
    split <;> simp

end SharpSparseBases.Algorithm
