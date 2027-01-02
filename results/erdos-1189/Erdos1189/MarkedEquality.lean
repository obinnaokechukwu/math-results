module
public import Erdos1189.MarkedBinaryModel
public import Erdos1189.EqualityDigit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

theorem binaryPrimeAlphabet_ge (p : ℕ) (hp : 2≤p) (i : BinaryPrimeDigit) :
    2 ≤ binaryPrimeAlphabet p i := by
  cases i <;> simp [binaryPrimeAlphabet,hp]

theorem marked_mixed_card_lower (p a : ℕ) (hp : 2≤p) (P B : Finset ℕ)
    (hI : RowIrreducible (binaryPrimeAlphabet p) (markedSupport true a) (markedRows P B)) :
    p-1 ≤ B.card := by
  have hs : ({none}:Finset BinaryPrimeDigit) ⊆ usedDigits (markedSupport true a) (markedRows P B) := by
    intro i hi
    have he : i=none := Finset.mem_singleton.mp hi
    subst i
    exact (mem_usedDigits _ _ _).mpr ⟨none,mark_mem_markedRows P B,by simp [markedSupport]⟩
  have h := local_hall (binaryPrimeAlphabet p) (binaryPrimeAlphabet_ge p hp)
    _ _ hI {none} ⟨none,Finset.mem_singleton_self _⟩ hs
  rw [primeIncidentRows, markedRows_card,digitCost,Finset.sum_singleton,Finset.card_empty] at h
  change 1+(p-1)≤1+0+B.card at h
  omega

theorem marked_top_degree (p a : ℕ) (hp : 2≤p) (P B : Finset ℕ)
    (hP : P⊆Finset.Icc 1 (a+1)) (hB : B⊆Finset.Icc 0 (a+1))
    (hcard : 1+P.card+B.card=a+1+p) (hmore : p-1<B.card)
    (hI : RowIrreducible (binaryPrimeAlphabet p) (markedSupport true (a+1)) (markedRows P B)) :
    (incidentRows (markedSupport true (a+1)) (markedRows P B) {some a}).card=2 := by
  classical
  let A := markedSupport true (a+1)
  let R := markedRows P B
  let U := binaryPrimeSupport true (a+1)
  have hPb : ∀ j∈P,j≤a+1 := fun j hj=>(Finset.mem_Icc.mp (hP hj)).2
  have hBb : ∀ j∈B,j≤a+1 := fun j hj=>(Finset.mem_Icc.mp (hB hj)).2
  have hUsed : usedDigits A R = U := markedUsedDigits (a+1) P B hPb hBb
  have hU : U.Nonempty := ⟨none,by simp [U]⟩
  have hAll : incidentRows A R U=R := by
    ext r
    rw [mem_incidentRows]
    constructor
    · exact And.left
    · intro hr
      refine ⟨hr,?_⟩
      intro hd
      cases r with
      | none => exact Finset.disjoint_left.mp hd (show none∈A none by simp [A,markedSupport]) (by simp [U])
      | some r =>
        rcases r with ⟨b,j⟩
        cases b with
        | false =>
          have hj : j∈P := (pure_mem_markedRows P B j).mp hr
          have hj1 := (Finset.mem_Icc.mp (hP hj)).1
          exact Finset.disjoint_left.mp hd (show some 0∈A (some (false,j)) by simp [A,markedSupport]; omega)
            (show some 0∈U by simp [U])
        | true =>
          exact Finset.disjoint_left.mp hd (show none∈A (some (true,j)) by simp [A,markedSupport]) (by simp [U])
  have hEq : (incidentRows A R U).card = 1+digitCost (binaryPrimeAlphabet p) U := by
    rw [hAll]
    change (markedRows P B).card=1+digitCost (binaryPrimeAlphabet p) (binaryPrimeSupport true (a+1))
    rw [markedRows_card,markedDigitCost,hcard]
    omega
  obtain ⟨i,hi,hD⟩ := exists_equality_digit _ (binaryPrimeAlphabet_ge p hp) A R hI U hU (by rw [hUsed]) hEq
  have hTopMem : ({some a}:Finset BinaryPrimeDigit)⊆usedDigits A R := by
    rw [hUsed]
    intro j hj
    have he := Finset.mem_singleton.mp hj
    subst j
    simp [U]
  have hLow := local_hall (binaryPrimeAlphabet p) (binaryPrimeAlphabet_ge p hp)
    A R hI {some a} ⟨some a,Finset.mem_singleton_self _⟩ hTopMem
  rw [digitCost,Finset.sum_singleton] at hLow
  change 2≤(incidentRows A R {some a}).card at hLow
  cases i with
  | none =>
    change (incidentRows (markedSupport true (a+1)) (markedRows P B) {none}).card=p at hD
    rw [primeIncidentRows,markedRows_card,Finset.card_empty] at hD
    omega
  | some j =>
    have hj : j<a+1 := (some_mem_binaryPrimeSupport true (a+1) j).mp hi
    have hsub : incidentRows A R {some a} ⊆ incidentRows A R {some j} := by
      change incidentRows (markedSupport true (a+1)) (markedRows P B) {some a} ⊆
        incidentRows (markedSupport true (a+1)) (markedRows P B) {some j}
      rw [binaryIncidentRows _ _ (by omega),binaryIncidentRows _ _ hj]
      intro r hr
      cases r with
      | none => simp
      | some r =>
        rcases r with ⟨b,k⟩
        cases b with
        | false =>
          obtain ⟨hk,hka⟩ := Finset.mem_filter.mp ((pure_mem_markedRows _ _ k).mp hr)
          exact (pure_mem_markedRows _ _ k).mpr (Finset.mem_filter.mpr ⟨hk,by omega⟩)
        | true =>
          obtain ⟨hk,hka⟩ := Finset.mem_filter.mp ((mixed_mem_markedRows _ _ k).mp hr)
          exact (mixed_mem_markedRows _ _ k).mpr (Finset.mem_filter.mpr ⟨hk,by omega⟩)
    have hle := Finset.card_le_card hsub
    change (incidentRows A R {some j}).card=2 at hD
    change (incidentRows A R {some a}).card=2
    omega

theorem high_filter_eq (a : ℕ) (P : Finset ℕ) (hP : ∀ j∈P,j≤a+1) :
    (P.filter fun j=>a<j) = P∩{a+1} := by
  ext j
  simp only [Finset.mem_filter,Finset.mem_inter,Finset.mem_singleton]
  constructor
  · exact fun ⟨hj,hle⟩=>⟨hj,by have := hP j hj; omega⟩
  · exact fun ⟨hj,he⟩=>⟨hj,by omega⟩

theorem top_degree_iff (P B : Finset ℕ) (a : ℕ)
    (hP : ∀ j∈P,j≤a+1) (hB : ∀ j∈B,j≤a+1) :
    (incidentRows (markedSupport true (a+1)) (markedRows P B) {some a}).card=2 ↔
      ((a+1∈P ∧ a+1∉B) ∨ (a+1∉P ∧ a+1∈B)) := by
  classical
  rw [binaryIncidentRows _ _ (by omega), high_filter_eq a P hP,high_filter_eq a B hB,markedRows_card]
  by_cases hp : a+1∈P <;> by_cases hb : a+1∈B
  · simp [hp,hb]
  · have h2 : B∩{a+1}=∅ := by ext j; simp; aesop
    simp [h2,hp,hb]
  · have h1 : P∩{a+1}=∅ := by ext j; simp; aesop
    simp [h1,hp,hb]
  · have h1 : P∩{a+1}=∅ := by ext j; simp; aesop
    have h2 : B∩{a+1}=∅ := by ext j; simp; aesop
    simp [h1,h2,hp,hb]

end Erdos1189
