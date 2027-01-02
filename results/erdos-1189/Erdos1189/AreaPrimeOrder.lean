module
public import Erdos1189.AreaPoolCount
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Actual prefix roster in any finite prime sequence. -/
def primeOrderPrefix {m:ℕ} (p:Fin m→ℕ) (n a:ℕ) : Finset (Fin m) :=
  univ.filter (fun i=>i.val<n∧p i=a)
def primeOrderCount {m:ℕ} (p:Fin m→ℕ) (n a:ℕ) : ℕ :=
  (primeOrderPrefix p n a).card
def primeOrderProduct {m:ℕ} (p:Fin m→ℕ) (n:ℕ) : ℕ :=
  ∏ i∈univ.filter (fun i:Fin m=>i.val<n),p i

theorem primeOrderCount_mono {m:ℕ} (p:Fin m→ℕ) {n n':ℕ} (h:n≤n') (a:ℕ) :
    primeOrderCount p n a≤primeOrderCount p n' a := by
  apply card_le_card
  intro i hi
  have hh: i.val<n∧p i=a:=(mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,hh.1.trans_le h,hh.2⟩

theorem primeOrderCount_succ {m:ℕ} (p:Fin m→ℕ) (i:Fin m) (a:ℕ) :
    primeOrderCount p (i.val+1) a=primeOrderCount p i.val a+(if p i=a then 1 else 0) := by
  classical
  by_cases h:p i=a
  · have he:primeOrderPrefix p (i.val+1) a=insert i (primeOrderPrefix p i.val a):=by
      ext j
      simp only [primeOrderPrefix,mem_filter,mem_univ,true_and,mem_insert]
      constructor
      · intro hj
        by_cases hh:j.val=i.val
        · exact Or.inl (Fin.ext hh)
        · exact Or.inr ⟨by omega,hj.2⟩
      · rintro (rfl|hj)
        · exact ⟨by omega,h⟩
        · exact ⟨by omega,hj.2⟩
    unfold primeOrderCount
    rw [he,card_insert_of_notMem (show i∉primeOrderPrefix p i.val a by simp [primeOrderPrefix]),ite_eq_left h]
  · have he:primeOrderPrefix p (i.val+1) a=primeOrderPrefix p i.val a:=by
      ext j
      simp only [primeOrderPrefix,mem_filter,mem_univ,true_and]
      constructor
      · intro hj
        refine ⟨?_,hj.2⟩
        by_contra hh
        have he:j=i:=Fin.ext (by omega)
        exact h (he ▸ hj.2)
      · exact fun hj=>⟨by omega,hj.2⟩
    unfold primeOrderCount
    rw [he,ite_eq_right h,add_zero]

/-- Every positive level at a prime within a prefix comes from exactly
an actual occurrence at that prime before the prefix boundary. -/
theorem primeOrderCount_occurrence {m:ℕ} (p:Fin m→ℕ) (n a j:ℕ) (hn:n≤m)
    (hj:0<j) (hle:j≤primeOrderCount p n a) :
    ∃ i:Fin m,i.val<n∧p i=a∧primeOrderCount p i.val a+1=j := by
  induction n with
  | zero=>simp [primeOrderCount,primeOrderPrefix] at hle;omega
  | succ n ih=>
    let i:Fin m:=⟨n,by omega⟩
    have he:=primeOrderCount_succ p i a
    change primeOrderCount p (n+1) a=primeOrderCount p n a+(if p i=a then 1 else 0) at he
    by_cases h:j≤primeOrderCount p n a
    · obtain ⟨r,hr,hp,hj'⟩:=ih (by omega) h
      exact ⟨r,by omega,hp,hj'⟩
    · by_cases hp:p i=a
      · rw [ite_eq_left hp] at he
        exact ⟨i,by simp [i],hp,by change primeOrderCount p n a+1=j;omega⟩
      · rw [ite_eq_right hp,add_zero] at he
        omega

theorem primeOrderProduct_pos {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) (n:ℕ) :
    0<primeOrderProduct p n := prod_pos (fun i _=>(hp i).pos)

theorem primeOrderProduct_factorization {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) (n a:ℕ) :
    (primeOrderProduct p n).factorization a=primeOrderCount p n a := by
  classical
  unfold primeOrderProduct primeOrderCount primeOrderPrefix
  rw [Nat.factorization_prod_apply (fun i _=>(hp i).ne_zero)]
  simp_rw [Nat.Prime.factorization (hp _),Finsupp.single_apply]
  have he:(univ.filter (fun i:Fin m=>i.val<n)).filter (fun i=>p i=a)=
      univ.filter (fun i=>i.val<n∧p i=a):=by ext i;simp
  simp_rw [eq_comm (a:=a)]
  rw [←sum_filter,he]
  simp

end Erdos1189
