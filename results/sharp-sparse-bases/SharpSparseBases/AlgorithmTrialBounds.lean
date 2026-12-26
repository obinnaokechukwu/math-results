module
public import SharpSparseBases.AlgorithmTrialDomains
public import SharpSparseBases.WeightedUpper
import all SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

theorem ceilRoot_correct (k n:ℕ) (hk:0<k) (hn:0<n) :
    ceilRoot k n=⌈(n:ℝ)^((1:ℝ)/k)⌉₊ := by
  let p:=fun x:ℕ=>decide (n≤x^k)
  have hpow:n≤n^k := by
    have hh := pow_le_pow_right₀ (show 1≤n by omega) (show 1≤k by omega)
    simpa using hh
  have hsome : ∃ x,(List.range (n+1)).find? p=some x := by
    have hh : ((List.range (n+1)).find? p).isSome=true := List.find?_isSome.mpr ⟨n,List.mem_range.mpr (by omega),decide_eq_true hpow⟩
    cases he:(List.range (n+1)).find? p with
    | none=>simp [he] at hh
    | some x=> exact ⟨x,rfl⟩
  obtain ⟨x,hx⟩:=hsome
  obtain ⟨hfit,i,hi,hix,hprev⟩:=List.find?_eq_some_iff_getElem.mp hx
  have hix' : i=x := by simpa using hix
  have hi' : i<n+1 := by simpa using hi
  let c := ⌈(n:ℝ)^((1:ℝ)/k)⌉₊
  have hrpow (y:ℕ) : n≤y^k ↔ c≤y := by
    rw [Nat.ceil_le]
    have h1 : (n:ℝ)^((1:ℝ)/k)≤y ↔ ((n:ℝ)^((1:ℝ)/k))^(k:ℝ) ≤ (y:ℝ)^(k:ℝ) :=
      (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by positivity)).symm
    rw [h1,one_div,Real.rpow_inv_rpow (by positivity) (by positivity : (k:ℝ)≠0),Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  have hcx : c≤x := hrpow x |>.mp (of_decide_eq_true hfit)
  have hxc : x≤c := by
    by_contra! h
    have hcidx : c < i := by omega
    have hfalse := hprev c hcidx
    have htrue : p c=true := decide_eq_true ((hrpow c).mpr le_rfl)
    have he : (List.range (n+1))[c]'(by omega)=c := by simp
    rw [he,htrue] at hfalse
    simp at hfalse
  unfold ceilRoot
  change ((List.range (n+1)).find? p).getD n = c
  rw [hx]
  exact le_antisymm hxc hcx

theorem lengthOrders_length (d r:ℕ) : (lengthOrders d r).length=r^d := by
  unfold lengthOrders
  rw [enumeratePi_length]
  simp

theorem flatMap_length_bound {A B:Type*} (xs:List A) (f:A→List B) (K:ℕ)
    (h:∀ a∈xs,(f a).length≤K) : (xs.flatMap f).length≤xs.length*K := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul]
    simpa [Nat.add_comm] using Nat.add_le_add (h a (by simp)) (ih (fun x hx=>h x (by simp [hx])))

variable {d R N C:ℕ} {Z:Fin d→Type}
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)]

omit [∀ i,Nonempty (Z i)] in
/-- Even though the outer v-loop scans all r+1 indices, a nonempty
class bounds 2^v≤r. The threshold loop never has exponential size. -/
theorem sampledLengthsTrial_length_bound (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (seed:∀i,Z i) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (globalN A v:ℕ) (S:Finset (Fin C)) (b:Fin d→ℕ) (hN:0<N)
    (costMid:Fin d→ℚ) (costLast:ℚ) :
    (sampledLengthsTrial order horder seed E globalN A v S b hN costMid costLast).length≤
      2*S.card^4 := by
  unfold sampledLengthsTrial
  dsimp only
  split
  · simp
  rename_i hclass
  have hne : (dyadicClass (restrictRemaining E S) v).Nonempty := by
    by_contra! h
    exact hclass (Or.inl h)
  have hmult := class_exponent_le_current E S hne
  split
  · simp
  apply (flatMap_length_bound _ _ (S.card*(2*S.card^2)) ?_).trans
  · simp;ring_nf; exact le_refl _
  · intro l0 hl0
    apply (flatMap_length_bound _ _ (2*S.card^2) ?_).trans
    · simp only [List.length_range]
      exact Nat.mul_le_mul_right _ (by omega)
    · intro k0 hk0
      have hk : k0+2≤S.card := by
        have hh:=List.mem_range.mp hk0
        omega
      refine (List.length_filterMap_le _ _).trans ?_
      simp only [List.length_range,pow_two]
      nlinarith [Nat.mul_le_mul hmult hk]

omit [∀ i,Nonempty (Z i)] in
theorem allSampleTrials_length_bound (order:∀i,List (Z i)) (horder:∀i a,a∈order i)
    (seed:∀i,Z i) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (globalN A:ℕ) (S:Finset (Fin C)) (hN:0<N)
    (costMid:Fin d→ℚ) (costLast:ℚ) :
    (allSampleTrials order horder seed E globalN A S hN costMid costLast).length≤
      (S.card+1)*S.card^d*(2*S.card^4) := by
  unfold allSampleTrials
  apply (flatMap_length_bound _ _ (S.card^d*(2*S.card^4)) ?_).trans
  · simp only [List.length_range];ring_nf; exact le_refl _
  · intro v _
    apply (flatMap_length_bound _ _ (2*S.card^4) ?_).trans
    · rw [lengthOrders_length]
    · intro b _
      exact sampledLengthsTrial_length_bound order horder seed E globalN A v S b hN costMid costLast

end SharpSparseBases.Algorithm
