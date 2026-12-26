module
public import SharpSparseBases.AlgorithmMachineGridSourceMasterRestored
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSharedScore
open GridDynamicOwners GridOnline
theorem nonsupport_frame {d J M:ℕ} (w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ) (data:List Bool)
    (S T:Fin d→List ℕ) (src:Fin M→ℕ) (high:Fin M→List Bool) (p:Bool)
    (k:GridJobIteration.Bank d J M) (h:∀i,k≠localHome (.support i)):
    GridJobIteration.owners p (GridJobIteration.inputFrame (J:=J) w B RT s rad data S src) high k=
    GridJobIteration.owners p (GridJobIteration.inputFrame (J:=J) w B RT s rad data T src) high k:=by
  cases k with
  | inr k=>cases k <;> rfl
  | inl k=>cases k with
    | inr k=>cases p <;> rfl
    | inl k=>cases k with
      | inr k=>cases k <;> cases p <;> rfl
      | inl k=>cases k with
        | inl k=>cases p <;> rfl
        | inr k=>cases k with
          | axis i=>exact False.elim (h i rfl)
          | _=>cases p <;> rfl
theorem nonsupport_of_none {d J M:ℕ} (p:Bool) (k:GridJobIteration.Bank d J M)
    (h:GridSharedScore.select p k=none):∀i,k≠localHome (.support i):=by
  intro i e
  have he:localHome (.support i)=@home d J M p (.support i):=rfl
  rw [e,he,select_home] at h
  contradiction
end SharpSparseBases.Algorithm.Binary.GridSharedScore
namespace SharpSparseBases.Algorithm.Binary.GridSourceMaster
open GridDynamicOwners GridOnline GridSharedScore
theorem stage_nonsupport {d:ℕ} (b:Fin d→ℕ) (R N a:ℕ) (i:Fin (d+2)) (w B RT:ℕ)
    (s:State) (rad:Fin (K d)→ℕ) (data:List Bool) (S T:Fin d→List ℕ)
    (n:ℕ) (p:Bool) (k:Banks d a i) (h:selectors i p k=none):
    stageFrame b R N a i w B RT s rad data S n p k=
      stageFrame b R N a i w B RT s rad data T n p k:=by
  induction i using Fin.cases with
  | zero=>exact nonsupport_frame w B RT s rad data S T _ _ p k (nonsupport_of_none p k h)
  | succ i=>induction i using Fin.cases with
    | zero=>cases k with
      | inr k=>rfl
      | inl k=>exact nonsupport_frame w B RT s rad data S T _ _ p k (nonsupport_of_none p k h)
    | succ i=>cases k with
      | inr k=>rfl
      | inl k=>cases k with
        | inr k=>rfl
        | inl k=>exact nonsupport_frame w B RT s rad data S T _ _ p k (nonsupport_of_none p k h)
theorem localInitial_support {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (S T:Fin d→List ℕ):
    localInitial b R N a w B RT rad data S=localInitial b R N a w B RT rad data T:=by
  funext i k
  unfold localInitial
  by_cases h:selectors i false k=none
  · rw [ite_eq_left h,ite_eq_left h]
    exact stage_nonsupport b R N a i w B RT zero rad data S T 0 false k h
  · simp [h]
end SharpSparseBases.Algorithm.Binary.GridSourceMaster
