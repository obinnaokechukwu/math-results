module
public import SharpSparseBases.AlgorithmTwoCompleted
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

/-! # Exact multiplicity fibres for independent uniform draws.
Label each occurrence of each column, so every ordering of the true
multiset has exactly the product of multiplicity factorials labelings. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

abbrev MultiplicityFibre {N l : ℕ} (i : Fin N→ℕ) :=
  {w : Fin l→Fin N // ∀ j,occurrenceCount w j=i j}

noncomputable def letterFibreEquiv {N l : ℕ} (i : Fin N→ℕ)
    (w : MultiplicityFibre (l:=l) i) (j : Fin N) :
    {p : Fin l // w.val p=j} ≃ Fin (i j) := by
  classical
  have he : Fintype.card {p : Fin l // w.val p=j}=i j := by
    simpa [Fintype.card_subtype,occurrenceCount] using w.property j
  exact (Fintype.equivFin _).trans (finCongr he)

/-- Sum of literal column occurrence counts equals number of independent
sample positions. -/
theorem occurrenceCount_sum {N l : ℕ} (w : Fin l→Fin N) :
    ∑ j,occurrenceCount w j=l := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv w)
  rw [Fintype.card_sigma,Fintype.card_fin] at h
  simpa [Fintype.card_subtype,occurrenceCount] using h

/-- Equivalence labels all occurrences within a fixed actual word. -/
noncomputable def labelWord {N l : ℕ} (i : Fin N→ℕ)
    (w : MultiplicityFibre (l:=l) i) :
    Fin l ≃ (Σ j : Fin N,Fin (i j)) :=
  (Equiv.sigmaFiberEquiv w.val).symm.trans (Equiv.sigmaCongrRight (letterFibreEquiv i w))

@[simp] theorem labelWord_letter {N l : ℕ} (i : Fin N→ℕ)
    (w : MultiplicityFibre (l:=l) i) (p : Fin l) :
    (labelWord i w p).1=w.val p := rfl

/-- Exact fibre equivalence induced by the labelled ordering. -/
noncomputable def labelFibreEquiv {N l : ℕ} (i : Fin N→ℕ)
    (e : Fin l≃Σ j : Fin N,Fin (i j)) (j : Fin N) :
    {p : Fin l // (e p).1=j} ≃ Fin (i j) := by
  classical
  exact
    { toFun := fun p=>⟨(e p.val).2.val,by
        have hp := (e p.val).2.isLt
        exact lt_of_lt_of_eq hp (congrArg i p.property)⟩
      invFun := fun k=>⟨e.symm ⟨j,k⟩,by simp⟩
      left_inv := fun p=>by
        apply Subtype.ext
        apply e.injective
        simp only [Equiv.apply_symm_apply]
        have he : (e p.val).1=j := p.property
        apply Sigma.ext he.symm
        apply (Fin.heq_ext_iff (congrArg i he.symm)).mpr
        rfl
      right_inv := fun k=>by
        apply Fin.ext
        have hh := congrArg (fun x : Σ j : Fin N, Fin (i j)=>x.2.val) (e.apply_symm_apply ⟨j,k⟩)
        simpa using hh }
/-- Forget occurrence labels from an arbitrary labelled ordering. -/
noncomputable def forgetWordLabels {N l : ℕ} (i : Fin N→ℕ)
    (e : Fin l≃Σ j : Fin N,Fin (i j)) : MultiplicityFibre (l:=l) i := by
  classical
  refine ⟨fun p=>(e p).1,fun j=>?_⟩
  have h := Fintype.card_congr (labelFibreEquiv i e j)
  simpa [Fintype.card_subtype,occurrenceCount] using h

abbrev LabelledWords {N l : ℕ} (i : Fin N→ℕ) :=
  Σ w : MultiplicityFibre (l:=l) i,
    ∀ j : Fin N, {p : Fin l // w.val p=j} ≃ Fin (i j)

noncomputable def labelsToOrdering {N l : ℕ} (i : Fin N→ℕ)
    (p : LabelledWords (l:=l) i) : Fin l≃Σ j : Fin N,Fin (i j) :=
  (Equiv.sigmaFiberEquiv p.1.val).symm.trans (Equiv.sigmaCongrRight p.2)

@[simp] theorem labelsToOrdering_letter {N l : ℕ} (i : Fin N→ℕ)
    (p : LabelledWords (l:=l) i) (x : Fin l) :
    (labelsToOrdering i p x).1=p.1.val x := rfl

theorem labelsToOrdering_injective {N l : ℕ} (i : Fin N→ℕ) :
    Function.Injective (labelsToOrdering (l:=l) i) := by
  intro ⟨w,f⟩ ⟨w',f'⟩ h
  have hw : w=w' := by
    apply Subtype.ext
    funext x
    have he := congrArg (fun e : Fin l≃Σ j : Fin N,Fin (i j)=>(e x).1) h
    exact he
  subst w'
  congr 1
  funext j
  apply Equiv.ext
  intro p
  have hh := congrArg (fun e : Fin l≃Σ j : Fin N,Fin (i j)=>e p.val) h
  have hL : labelsToOrdering i ⟨w,f⟩ p.val=⟨j,f j p⟩ := by
    obtain ⟨p,hp⟩:=p
    subst j
    rfl
  have hR : labelsToOrdering i ⟨w,f'⟩ p.val=⟨j,f' j p⟩ := by
    obtain ⟨p,hp⟩:=p
    subst j
    rfl
  rw [hL,hR] at hh
  exact (Sigma.mk.inj_iff.mp hh).2 |> eq_of_heq

theorem labelsToOrdering_surjective {N l : ℕ} (i : Fin N→ℕ) :
    Function.Surjective (labelsToOrdering (l:=l) i) := by
  intro e
  let w := forgetWordLabels i e
  let f (j : Fin N) : {p : Fin l // w.val p=j}≃Fin (i j) := labelFibreEquiv i e j
  refine ⟨⟨w,f⟩,?_⟩
  apply Equiv.ext
  intro p
  change ⟨(e p).1,f (e p).1 ⟨p,rfl⟩⟩=e p
  apply Sigma.ext rfl
  apply heq_of_eq
  apply Fin.ext
  simp [f,labelFibreEquiv]

noncomputable def labelledWordsEquiv {N l : ℕ} (i : Fin N→ℕ) :
    LabelledWords (l:=l) i ≃ (Fin l≃Σ j : Fin N,Fin (i j)) :=
  Equiv.ofBijective _ ⟨labelsToOrdering_injective i,labelsToOrdering_surjective i⟩

/-- Exact number of words times the product of local factorials equals
l!, whenever prescribed multiplicities sum to l. -/
theorem multiplicityFibre_card_mul {N l : ℕ} (i : Fin N→ℕ) (hi : ∑ j,i j=l) :
    Fintype.card (MultiplicityFibre (l:=l) i)*(∏ j,(i j).factorial)=l.factorial := by
  classical
  have hcard : Fintype.card (Σ j : Fin N,Fin (i j))=l := by simpa [Fintype.card_sigma] using hi
  let e : Fin l≃Σ j : Fin N,Fin (i j) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,hcard])
  have h := Fintype.card_congr (labelledWordsEquiv (l:=l) i)
  rw [Fintype.card_equiv e,Fintype.card_fin,Fintype.card_sigma] at h
  have hcnt (w : MultiplicityFibre (l:=l) i) :
      Fintype.card (∀ j : Fin N,{p : Fin l // w.val p=j}≃Fin (i j))=∏ j,(i j).factorial := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro j _
    rw [Fintype.card_equiv (letterFibreEquiv i w j)]
    congr 1
    simpa [Fintype.card_subtype,occurrenceCount] using w.property j
  simp_rw [hcnt] at h
  simpa using h

/-- Bounded multiplicity vector of actual independent draw positions. -/
def occurrenceVector {N l : ℕ} (w : Fin l→Fin N) : Fin N→Fin (l+1) :=
  fun j=>⟨occurrenceCount w j,by
    unfold occurrenceCount
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin l)) (fun p=>w p=j)
    simp only [Finset.card_univ,Fintype.card_fin] at h
    omega⟩

theorem occurrenceVector_fibre_card_mul {N l : ℕ} (i : Fin N→Fin (l+1))
    (hi : ∑ j,(i j).val=l) :
    (Finset.univ.filter (fun w : Fin l→Fin N=>occurrenceVector w=i)).card *
      (∏ j,(i j).val.factorial)=l.factorial := by
  classical
  have hE (w : Fin l→Fin N) : occurrenceVector w=i ↔
      ∀ j,occurrenceCount w j=(i j).val := by
    constructor
    · intro h j; exact congrArg (fun v : Fin N→Fin (l+1)=>(v j).val) h
    · intro h; funext j; exact Fin.ext (h j)
  have h := multiplicityFibre_card_mul (l:=l) (fun j=>(i j).val) hi
  simpa [MultiplicityFibre,Fintype.card_subtype,hE] using h

theorem occurrenceVector_fibre_empty {N l : ℕ} (i : Fin N→Fin (l+1))
    (hi : (∑ j,(i j).val)≠l) :
    (Finset.univ.filter (fun w : Fin l→Fin N=>occurrenceVector w=i))=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have he : occurrenceVector w=i := (Finset.mem_filter.mp hw).2
  exact hi (by rw [←he]; exact occurrenceCount_sum w)

/-- Exact rational expectation of any function of multiplicities,
expressed using the denominator-cleared factorial weights in the
actual source coefficient program. -/
theorem multiplicity_expectation {N l : ℕ} (hN : 0<N)
    (v : (Fin N→Fin (l+1))→ℕ) :
    (∑ w : Fin l→Fin N,(v (occurrenceVector w):ℚ))/(N:ℚ)^l =
      (l.factorial:ℚ)*(∑ i : Fin N→Fin (l+1),
        if (∑ j,(i j).val)=l then (∏ j,(factorialWeight l (i j).val:ℚ))*(v i:ℚ) else 0)/
        ((N:ℚ)^l*(l.factorial:ℚ)^N) := by
  classical
  have hfac : (l.factorial:ℚ)≠0 := by positivity
  have hprod (i : Fin N→Fin (l+1)) :
      (∏ j,(factorialWeight l (i j).val:ℚ))=
        (l.factorial:ℚ)^N/(∏ j,((i j).val.factorial:ℚ)) := by
    have he (j : Fin N) : (factorialWeight l (i j).val:ℚ)=(l.factorial:ℚ)/((i j).val.factorial:ℚ) :=
      factorialWeight_cast (by have := (i j).isLt; omega)
    simp_rw [he,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hsum : (∑ w : Fin l→Fin N,(v (occurrenceVector w):ℚ))=
      ∑ i : Fin N→Fin (l+1),
        ((Finset.univ.filter (fun w : Fin l→Fin N=>occurrenceVector w=i)).card:ℚ)*v i := by
    rw [←Finset.sum_fiberwise Finset.univ occurrenceVector (fun w : Fin l→Fin N=>(v (occurrenceVector w):ℚ))]
    apply Finset.sum_congr rfl
    intro i _
    have he : (∑ w∈Finset.univ.filter (fun w : Fin l→Fin N=>occurrenceVector w=i),
      (v (occurrenceVector w):ℚ))=∑ _w∈Finset.univ.filter (fun w : Fin l→Fin N=>occurrenceVector w=i),(v i:ℚ) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [(Finset.mem_filter.mp hw).2]
    rw [he,Finset.sum_const,nsmul_eq_mul]
  rw [hsum]
  field_simp [hfac,(show (N:ℚ)≠0 by positivity)]
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (∑ j,(i j).val)=l
  · rw [ite_eq_left hi]
    have hcard := occurrenceVector_fibre_card_mul i hi
    have hc : ((Finset.univ.filter (fun w : Fin l→Fin N=>occurrenceVector w=i)).card:ℚ)*
        (∏ j,((i j).val.factorial:ℚ))=(l.factorial:ℚ) := by exact_mod_cast hcard
    rw [hprod]
    have hp : (∏ j,((i j).val.factorial:ℚ))≠0 := by positivity
    field_simp [hp]
    nlinarith only [hc]
  · rw [ite_eq_right hi,occurrenceVector_fibre_empty i hi]
    simp

end SharpSparseBases.Algorithm
