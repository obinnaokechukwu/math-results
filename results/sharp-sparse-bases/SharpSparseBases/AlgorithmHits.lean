module
public import SharpSparseBases.AlgorithmMarked
import Mathlib.Tactic

/-! # Counting successful sets with prescribed included positions -/

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.Algorithm

def unmarkedStates (b k : ℕ) : Finset (Fin b→Fin 3) :=
  Finset.univ.filter fun s => (selectedSlots s).card=k ∧ (markedSlots s).card=0

def hitState {b : ℕ} (D : Finset (Fin b)) : Fin b→Fin 3 :=
  fun j => if j∈D then 1 else 0

theorem selectedSlots_hitState {b : ℕ} (D : Finset (Fin b)) :
    selectedSlots (hitState D)=D := by
  ext j
  simp only [selectedSlots,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : j∈D <;> simp [hitState,h]

theorem markedSlots_hitState {b : ℕ} (D : Finset (Fin b)) :
    markedSlots (hitState D)=∅ := by
  ext j
  simp only [markedSlots,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty]
  by_cases h : j∈D <;> simp [hitState,h]

theorem hitState_surjective {b k : ℕ} {s : Fin b→Fin 3} (hs : s∈unmarkedStates b k) :
    ∃ D∈WeightedMarked.witnessSets b k,hitState D=s := by
  classical
  have hc := (Finset.mem_filter.mp hs).2
  let D := selectedSlots s
  refine ⟨D,WeightedMarked.witnessSets_mem.mpr hc.1,?_⟩
  funext j
  have hnot : s j≠2 := by
    intro he
    have hmem : j∈markedSlots s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    rw [Finset.card_eq_zero.mp hc.2] at hmem
    simp at hmem
  by_cases hj : j∈D
  · have hn : s j≠0 := (Finset.mem_filter.mp hj).2
    have h1 : s j=1 := by omega
    simp [hitState,hj,h1]
  · have h0 : s j=0 := by
      by_contra h
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp [hitState,hj,h0]

/-- A forced included slot disables its constant term. Otherwise the
constant term permits not selecting this position. -/
def hitTerm (must hit : Bool) (a : Fin 3) : ℕ × ℕ × ℕ :=
  if a=0 then (0,0,(!must).toNat) else if a=1 then (1,0,hit.toNat) else (1,1,0)

def hitFactor (must hit : Bool) : Factor :=
  List.ofFn fun a : Fin 3 =>
    ([(hitTerm must hit a).1,(hitTerm must hit a).2.1],(hitTerm must hit a).2.2)

def hitWeight {b : ℕ} (need hit : Fin b→Bool) (s : Fin b→Fin 3) (j : Fin b) : ℕ :=
  (hitTerm (need j) (hit j) (s j)).2.2

theorem hitTerm_first (must hit : Bool) (a : Fin 3) :
    (hitTerm must hit a).1=if a≠0 then 1 else 0 := by fin_cases a <;> decide +revert
theorem hitTerm_second (must hit : Bool) (a : Fin 3) :
    (hitTerm must hit a).2.1=if a=2 then 1 else 0 := by fin_cases a <;> decide +revert

theorem hitCoefficient_states {b : ℕ} (k : ℕ) (need hit : Fin b→Bool) :
    expansionCoeff (List.ofFn fun j => hitFactor (need j) (hit j)) [k,0] =
      ∑ s∈unmarkedStates b k,∏ j,hitWeight need hit s j := by
  unfold hitFactor
  rw [expansionCoeff_twoChoices]
  unfold unmarkedStates
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  simp only [hitTerm_first,hitTerm_second,hitWeight]
  have hD : ∑ j : Fin b, (if s j≠0 then 1 else 0 : ℕ) = (selectedSlots s).card := by
    rw [selectedSlots,Finset.card_eq_sum_ones,Finset.sum_filter]
  have hM : ∑ j : Fin b, (if s j=2 then 1 else 0 : ℕ) = (markedSlots s).card := by
    rw [markedSlots,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [hD,hM]

theorem hitWeight_state {b : ℕ} (need hit : Fin b→Bool) (D : Finset (Fin b)) :
    (∏ j,hitWeight need hit (hitState D) j : ℕ) =
      if (∀ j, need j=true → j∈D) ∧ (∀ j∈D,hit j=true) then 1 else 0 := by
  classical
  by_cases h : (∀ j, need j=true → j∈D) ∧ (∀ j∈D,hit j=true)
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro j _
    by_cases hd : j∈D
    · simp [hitWeight,hitTerm,hitState,hd,h.2 j hd]
    · have hn : need j=false := by
        cases he : need j
        · rfl
        · exact (hd (h.1 j he)).elim
      simp [hitWeight,hitTerm,hitState,hd,hn]
  · rw [ite_eq_right h]
    by_cases hneed : ∀ j,need j=true → j∈D
    · have hn : ¬∀ j∈D,hit j=true := fun hh => h ⟨hneed,hh⟩
      push Not at hn
      obtain ⟨j,hj,hfalse⟩ := hn
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hitWeight,hitTerm,hitState,hj,hfalse]
    · push Not at hneed
      obtain ⟨j,hj,hd⟩ := hneed
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hitWeight,hitTerm,hitState,hd,hj]

/-- The source's k-set condition, with an arbitrary forced subfamily of
positions. This is a finite coefficient identity, not enumeration in
the executable DP. -/
theorem hitCoefficient_sets {b : ℕ} (k : ℕ) (need hit : Fin b→Bool) :
    expansionCoeff (List.ofFn fun j => hitFactor (need j) (hit j)) [k,0] =
      ∑ D∈WeightedMarked.witnessSets b k,
        if (∀ j, need j=true → j∈D) ∧ (∀ j∈D,hit j=true) then 1 else 0 := by
  classical
  rw [hitCoefficient_states]
  symm
  apply Finset.sum_bij (fun D _ => hitState D)
  · intro D hD
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [selectedSlots_hitState,markedSlots_hitState,Finset.card_empty,
        WeightedMarked.witnessSets_mem.mp hD]; simp⟩
  · intro D _ E _ he
    have hh := congrArg selectedSlots he
    simpa only [selectedSlots_hitState] using hh
  · intro s hs
    obtain ⟨D,hD,he⟩ := hitState_surjective hs
    exact ⟨D,hD,he⟩
  · intro D _
    exact (hitWeight_state need hit D).symm

end SharpSparseBases.Algorithm
