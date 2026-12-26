module
public import SharpSparseBases.AlgorithmMachineLocalGridPlanBounds
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridLocalPlan
universe u
variable {d L:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u}
  {S:GridSupports Z b} {D:Finset (GridSlot b)} {sizes:Fin d→ℕ}
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

theorem rankSupport_none {A:Type u} [Fintype A] [DecidableEq A] {n:ℕ} (e:A≃Fin n):
    rankSupport e none=Finset.univ:=by
  ext a
  simp only [rankSupport,Finset.mem_map,Finset.mem_univ,true_and,iff_true]
  exact ⟨e a,e.symm_apply_apply a⟩

def planFromSupport (order:Fin L≃↥D) (alphabet:∀i,Z i≃Fin (sizes i))
    (base:SupportAssignment S) (h:FullOrSingleton S):Plan S D L sizes where
  order:=order
  alphabet:=alphabet
  fixed:=fun j=>if S (order j).val=Finset.univ then none else some (base (order j).val).val
  support:=by
    intro j
    by_cases he:S (order j).val=Finset.univ
    · simp [he,rankSupport_none]
    · obtain ⟨a,ha⟩:∃a,S (order j).val={a}:=(h _).resolve_left he
      let a0:Z (order j).val.1:=(base (order j).val).val
      have ht:a0∈S (order j).val:=(base _).property
      have hb:a0=a:=by rwa [ha,Finset.mem_singleton] at ht
      simp only [he,ite_false,rankSupport]
      exact ha.trans (congrArg (fun z => ({z}:Finset (Z (order j).val.1))) hb.symm)

end SharpSparseBases.Algorithm.Binary.GridLocalPlan
