module
public import Erdos1189.LastSmallTupleMass
public import Erdos1189.SmallTupleAllowance
public import Erdos1189.TestCandidateSmallSet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Candidate hit event used in the union bound, with the earlier
large-symbol requirements dropped. A missing original labelled row
has the empty event. -/
def candidateSimpleHit {P D R:Type*} {A:P → Type*}
    (retained:Finset R) (r:R) (E:Finset P) (v:∀ q,A q) (last:D)
    (z:(∀ q,A q)×D) : Prop :=
  r∈retained ∧ (∀ q∈E,z.1 q=v q) ∧ z.2=last

/-- Exact quantitative candidate bound from the unconditioned original
small sample and independent final symbol. Missing rows or a small
symbol other than its sole reservation lose at least half the row's
allowance, as in the manuscript. -/
theorem test_candidate_hit_mass_bound {I:Type*} [Fintype I] [DecidableEq I]
    {Q:I → Type*} [∀ i,Fintype (Q i)] [∀ i,DecidableEq (Q i)]
    {Code:I → Type*} [∀ i,DecidableEq (Code i)]
    {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (i:Fin b)
    (T:∀ i:I,Finset (Code i)) (p:∀ i,Q i → ℕ) (small:Finset I)
    (t:∀ i,Q i → Option (↥(T i))) (res:∀ i q,Finset (Fin (p i q)))
    (S:∀ i q,Code i → Finset (Fin (p i q)))
    (hT:∀ i,(T i).Nonempty) (hp:∀ i q,0<p i q)
    (hQ:∀ i,0<Fintype.card (Q i))
    (hA:∀ i∈small,∀ q z,
      (reservedAlphabet (t i q) (res i q) (fun y:↥(T i)=>S i q y.val) z).Nonempty)
    (hM:∀ i∈small,∀ q a,
      reservationMarginal (t i q) (res i q) (fun z:↥(T i)=>S i q z.val) a≤
        1/(Fintype.card (Q i):ℝ))
    (hHalf:∀ i∈small,∀ q a,¬((res i q).card=1 ∧ a∈res i q) →
      reservationMarginal (t i q) (res i q) (fun z:↥(T i)=>S i q z.val) a≤
        1/(2*(Fintype.card (Q i):ℝ)))
    (choice:∀ j,Option (Q j)) (dummy:∀ j,Q j)
    (retained:Finset (ConstructionPattern Q w))
    (v:ConstructionPattern Q w → ∀ q:ConstructionPrime I Q,Fin (p q.1 q.2))
    {D:Type*} [Fintype D] [DecidableEq D] (A:Finset D) (hApos:A.Nonempty)
    (last:ConstructionPattern Q w → D)
    (z:TestCandidate (Q:=Q) w i)
    (hsmall:smallTypeBins z.1.1.val⊆small) :
    let r:=testCandidateRow choice dummy z
    let mass:=∑ y:((∀ i,↥(T i)) × (∀ q:ConstructionPrime I Q,Fin (p q.1 q.2)))×D,
      if candidateSimpleHit retained r (patternSmallPrimeSet r) (v r) (last r) (y.1.2,y.2)
      then (globalCodeMass T y.1.1*finiteProductMass (globalSymbolMass T p small t res S y.1.1) y.1.2)*
        uniformDigitMass A y.2 else 0
    mass≤1/((A.card:ℝ)*(Fintype.card (SmallTypeTuple (Q:=Q) z.1.1.val):ℝ)) ∧
      ((r∉retained ∨ ∃ q∈patternSmallPrimeSet r,
          ¬((res q.1 q.2).card=1 ∧ v r q∈res q.1 q.2)) →
        mass≤1/(2*(A.card:ℝ)*(Fintype.card (SmallTypeTuple (Q:=Q) z.1.1.val):ℝ))) := by
  let r:=testCandidateRow choice dummy z
  let B:=smallTypeBins z.1.1.val
  let M:↥B → ℝ:=fun j=>reservationMarginal (t j.val (z.2 j)) (res j.val (z.2 j))
    (fun code:↥(T j.val)=>S j.val (z.2 j) code.val) (v r ⟨j.val,z.2 j⟩)
  let n:ℝ:=Fintype.card (SmallTypeTuple (Q:=Q) z.1.1.val)
  let Acount:ℝ:=A.card
  have hAcount:0<Acount:=by unfold Acount;exact_mod_cast Finset.card_pos.mpr hApos
  have hn:0<n:=by
    unfold n
    exact_mod_cast (show 0<Fintype.card (SmallTypeTuple (Q:=Q) z.1.1.val) by
      rw [smallTypeTuple_card]
      exact Finset.prod_pos (fun j _=>hQ j))
  have hm0 (j:↥B):0≤M j := by
    unfold M reservationMarginal
    exact div_nonneg (Finset.sum_nonneg (fun _ _=>uniformDigitMass_nonneg _ _)) (by positivity)
  have hm1 (j:↥B):M j≤1/(Fintype.card (Q j.val):ℝ):=
    hM j.val (hsmall j.property) (z.2 j) (v r ⟨j.val,z.2 j⟩)
  obtain ⟨hprod,hprodHalf⟩:=small_type_tuple_allowance z.1.1.val hQ M hm0 hm1
  let mass:=∑ y:((∀ i,↥(T i)) × (∀ q:ConstructionPrime I Q,Fin (p q.1 q.2)))×D,
    if candidateSimpleHit retained r (patternSmallPrimeSet r) (v r) (last r) (y.1.2,y.2)
    then (globalCodeMass T y.1.1*finiteProductMass (globalSymbolMass T p small t res S y.1.1) y.1.2)*
      uniformDigitMass A y.2 else 0
  change mass≤1/(Acount*n) ∧ ((r∉retained ∨ _)→mass≤1/(2*Acount*n))
  by_cases hr:r∈retained
  · have he:mass=(∏ j:↥B,M j)*uniformDigitMass A (last r) := by
      unfold mass candidateSimpleHit
      simp only [hr,true_and]
      rw [testCandidateRow_small_set choice dummy z]
      rw [Finset.prod_coe_sort_eq_attach]
      exact last_small_tuple_mass T p small t res S hT hp hA B hsmall z.2 (v r) A (last r)
    have hlast:=uniformDigitMass_le A (last r)
    have hlast0:=uniformDigitMass_nonneg A (last r)
    have hM0:0≤∏ j:↥B,M j:=Finset.prod_nonneg (fun j _=>hm0 j)
    refine ⟨?_,?_⟩
    · rw [he]
      calc
        _ ≤ (1/n)*(1/Acount):=mul_le_mul hprod hlast hlast0 (by positivity)
        _ = _ := by ring
    · rintro (hmiss|⟨q,hq,hbad⟩)
      · exact False.elim (hmiss hr)
      · have hq':q∈B.attach.image (fun j=>(⟨j.val,z.2 j⟩:ConstructionPrime I Q)):=by
          simpa only [r,testCandidateRow_small_set] using hq
        obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hq'
        have hhalf:=hHalf j.val (hsmall j.property) (z.2 j) (v r ⟨j.val,z.2 j⟩) hbad
        rw [he]
        calc
          _ ≤ (1/(2*n))*(1/Acount):=mul_le_mul (hprodHalf j hhalf) hlast hlast0 (by positivity)
          _ = _ := by ring
  · have hzero:mass=0:=by simp [mass,candidateSimpleHit,hr]
    rw [hzero]
    exact ⟨by positivity,fun _=>by positivity⟩

end Erdos1189
