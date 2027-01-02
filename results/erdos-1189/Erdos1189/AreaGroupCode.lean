module
public import Erdos1189.AreaPeriodCode
public import Erdos1189.AreaGroupRun
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Fintype.Prod
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A group list is decoded from its length and a label at every digit.
Label zero denotes a digit outside the processed groups. -/
def decodeGroupCode (k : ℕ) (c : Fin (k+1)×(ι→Fin (k+1))) : List (Finset ι) :=
  List.ofFn fun j : Fin c.1.val => Finset.univ.filter fun i=>(c.2 i).val=j.val+1

noncomputable def groupCodeRoster (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Finset (List (Finset ι)) := by
  classical
  exact Finset.univ.image (decodeGroupCode (ι:=ι) k)

/-- Pairwise disjoint, ordered groups are completely determined by the
label of their unique containing group or zero if absent. -/
theorem groupCodeRoster_mem (k : ℕ) (G : List (Finset ι)) (hLen : G.length≤k)
    (hDis : G.Pairwise Disjoint) : G∈groupCodeRoster ι k := by
  classical
  have uniqueIndex (i : ι) (j l : Fin G.length) (hj : i∈G.get j) (hl : i∈G.get l) : j=l := by
    rcases lt_trichotomy j l with h | h | h
    · exact False.elim (Finset.disjoint_left.mp (hDis.rel_get_of_lt h) hj hl)
    · exact h
    · exact False.elim (Finset.disjoint_left.mp (hDis.rel_get_of_lt h) hl hj)
  let label : ι→Fin (k+1) := fun i=>if h : ∃ j : Fin G.length,i∈G.get j then
    ⟨(Classical.choose h).val+1,by have := (Classical.choose h).isLt; omega⟩ else ⟨0,by omega⟩
  let len : Fin (k+1) := ⟨G.length,by omega⟩
  have hLabel (i : ι) (j : Fin G.length) : (label i).val=j.val+1 ↔ i∈G.get j := by
    by_cases h : ∃ l : Fin G.length,i∈G.get l
    · simp only [label,dite_eq_left h]
      constructor
      · intro he
        have he' : Classical.choose h=j := Fin.ext (by omega)
        exact he' ▸ Classical.choose_spec h
      · intro hj
        have he' := uniqueIndex i (Classical.choose h) j (Classical.choose_spec h) hj
        exact congrArg (fun z : Fin G.length=>z.val+1) he'
    · simp only [label,dite_eq_right h]
      constructor
      · intro he
        omega
      · intro hj
        exact False.elim (h ⟨j,hj⟩)
  have hDecode : decodeGroupCode k (len,label)=G := by
    change List.ofFn (fun j : Fin G.length => Finset.univ.filter fun i=>(label i).val=j.val+1)=G
    calc
      _ = List.ofFn (fun j : Fin G.length => G.get j) := by
        congr 1
        funext j
        ext i
        simp [hLabel]
      _ = G := List.ofFn_get G
  exact Finset.mem_image.mpr ⟨(len,label),Finset.mem_univ _,hDecode⟩

theorem groupCodeRoster_card (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (groupCodeRoster ι k).card≤(k+1)^(Fintype.card ι+1) := by
  classical
  unfold groupCodeRoster
  have h := Finset.card_image_le (s:=(Finset.univ : Finset (Fin (k+1)×(ι→Fin (k+1))))) (f:=decodeGroupCode k)
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at h
  rw [pow_succ,mul_comm]
  exact h

/-- Genuine area-run groups are pairwise disjoint, and their count cannot
exceed the number of starting digits. -/
theorem AreaGroupRun.group_code_properties {N L : ℕ} {U : Finset (Digit N)} {A : Finset ℕ}
    {steps : List (AreaGroupStep N)} {remaining : Finset ℕ}
    (h : AreaGroupRun N L U A steps remaining) :
    (steps.map Prod.fst).Pairwise Disjoint ∧ (steps.map Prod.fst).length≤U.card ∧
      ∀ V∈steps.map Prod.fst,V⊆U := by
  induction h with
  | done A => simp
  | @step U V A W tail remaining hV hSub hW hCost hTail ih =>
    obtain ⟨hd,hlen,hinside⟩ := ih
    simp only [List.map_cons,List.pairwise_cons,List.length_cons]
    refine ⟨⟨?_,hd⟩,?_,?_⟩
    · intro C hC
      exact Finset.disjoint_left.mpr fun i hi hj => (Finset.mem_sdiff.mp (hinside C hC hj)).2 hi
    · have hc := Finset.card_sdiff_add_card_eq_card hSub
      have hv := Finset.card_pos.mpr hV
      omega
    · intro C hC
      rcases List.mem_cons.mp hC with rfl | hC
      · exact hSub
      · exact (hinside C hC).trans Finset.sdiff_subset

end Erdos1189
