module
public import Erdos1189.FreeExtension
public import Erdos1189.RestoredSupportCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Incompatible rows are removed exactly when a fixed coordinate
disagrees. Remaining supports are precisely the original support minus
the fixed coordinates. -/
noncomputable def compatibleRows {I R:Type*} [DecidableEq I]
    {A:I → Type*} [∀ i,DecidableEq (A i)]
    (T:Finset R) (E:R → Finset I) (v:R → ∀ i,A i)
    (B:Finset I) (z:∀ i,A i) : Finset R :=
  T.filter (fun r=>∀ q∈E r∩B,z q=v r q)

theorem mem_compatibleRows {I R:Type*} [DecidableEq I]
    {A:I → Type*} [∀ i,DecidableEq (A i)]
    (T:Finset R) (E:R → Finset I) (v:R → ∀ i,A i)
    (B:Finset I) (z:∀ i,A i) (r:R) :
    r∈compatibleRows T E v B z ↔ r∈T ∧ ∀ q∈E r∩B,z q=v r q :=
  Finset.mem_filter

/-- Exact finite partial-escape extension: the same fixed word is
preserved, every new digit belongs to its available alphabet, and
all original labelled patterns are avoided. -/
theorem partial_escape_extend {I R:Type*} [Fintype I] [DecidableEq I] [DecidableEq R]
    {A:I → Type*} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
    (S:∀ i,Finset (A i)) (hs:∀ i,(S i).Nonempty)
    (T:Finset R) (E:R → Finset I) (v:R → ∀ i,A i)
    (B:Finset I) (z:∀ i,A i)
    (hfixed:∀ i∈B,S i={z i})
    (hNoFull:∀ r∈T,E r⊆B → ¬∀ q∈E r,z q=v r q)
    (havoid:∀ p∉B,(∑ r∈(compatibleRows T E v B z).filter (fun r=>p∈E r\B),
      ∏ q∈E r\B,2/((S q).card:ℝ))≤1) :
    ∃ z':(∀ i,A i),(∀ i,z' i∈S i) ∧
      (∀ i∈B,z' i=z i) ∧ ∀ r∈T,¬∀ q∈E r,z' q=v r q := by
  let U:=compatibleRows T E v B z
  let E':R → Finset I:=fun r=>E r\B
  have hn:∀ r∈U,(E' r).Nonempty := by
    intro r hr
    obtain ⟨hrT,hcompat⟩:=(mem_compatibleRows T E v B z r).mp hr
    by_contra hn
    have he:E r⊆B:=by
      intro q hq
      by_contra hqB
      exact hn ⟨q,Finset.mem_sdiff.mpr ⟨hq,hqB⟩⟩
    apply hNoFull r hrT he
    intro q hq
    exact hcompat q (Finset.mem_inter.mpr ⟨hq,he hq⟩)
  have hav:∀ p:I,(∑ r∈U.filter (fun r=>p∈E' r),∏ q∈E' r,2/((S q).card:ℝ))≤1 := by
    intro p
    by_cases hp:p∈B
    · have he:U.filter (fun r=>p∈E' r)=∅ := by
        ext r
        simp [E',hp]
      rw [he,Finset.sum_empty]
      norm_num
    · exact havoid p hp
  obtain ⟨z',hz',hgood⟩:=free_extension S hs U E' v hn hav
  have he:∀ i∈B,z' i=z i := by
    intro i hi
    have h:=hz' i
    rw [hfixed i hi] at h
    exact Finset.mem_singleton.mp h
  refine ⟨z',hz',he,?_⟩
  intro r hrT hhit
  have hr: r∈U:=by
    apply (mem_compatibleRows T E v B z r).mpr
    refine ⟨hrT,?_⟩
    intro q hq
    have hh:=Finset.mem_inter.mp hq
    exact (he q hh.2).symm.trans (hhit q hh.1)
  apply hgood r hr
  intro q hq
  exact hhit q (Finset.mem_sdiff.mp hq).1

/-- A common bound on original large-part fibres yields precisely
the local estimate needed for partial extension after fixing at most
h coordinates from the fixed set. -/
theorem partial_escape_weight_bound {I R:Type*} [DecidableEq I] [DecidableEq R]
    (T:Finset R) (E:R → Finset I) (B F:Finset I) (p:I)
    (u:I → ℝ) (hu:∀ q,0≤u q) (h N:ℕ)
    (hE:∀ r∈T,E r\B⊆F) (hcard:∀ r∈T,(E r).card≤h)
    (hN:∀ J:Finset I,(T.filter fun r=>E r=J).card≤N) :
    (∑ r∈T.filter (fun r=>p∈E r\B),∏ q∈E r\B,u q)≤
      (((B.card+1)^h*N:ℕ):ℝ)*u p*∏ q∈F.erase p,(1+u q) := by
  let T' := T.filter (fun r=>p∈E r\B)
  change (∑ r∈T',∏ q∈E r\B,u q)≤_
  apply free_support_weight_bound F p T' (fun r=>E r\B) u hu
    (((B.card+1)^h*N:ℕ):ℝ) (by positivity)
  · intro r hr
    exact ⟨hE r (Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hr).2⟩
  · intro J _ _
    have hm:=restored_support_multiplicity T E B J h N hcard hN
    have hsub:T'.filter (fun r=>E r\B=J)⊆T.filter (fun r=>E r\B=J) := by
      intro r hr
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1,
        (Finset.mem_filter.mp hr).2⟩
    exact_mod_cast (Finset.card_le_card hsub).trans hm

end Erdos1189
