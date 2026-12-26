module
public import SharpSparseBases.AlgorithmMachineGridSourceMasterFrame
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSharedScore
open Turing ConditionalTM2 GridDynamicOwners GridOnline
theorem nonledger_state {d J M:ℕ} (w B RT:ℕ) (s t:State) (rad:Fin (K d)→ℕ)
    (data:List Bool) (support:Fin d→List ℕ) (src:Fin M→ℕ) (high:Fin M→List Bool)
    (p:Bool) (k:GridJobIteration.Bank d J M)
    (h:∀b c,k≠localHome (.ledger b c)):
    GridJobIteration.owners p (GridJobIteration.inputFrame (J:=J) w B RT s rad data support src) high k=
      GridJobIteration.owners false (GridJobIteration.inputFrame (J:=J) w B RT t rad data support src) high k:=by
  cases k with
  | inr k=>cases k <;> rfl
  | inl k=>cases k with
    | inl k=>cases p <;> rfl
    | inr k=>cases k with
      | inl k=>cases p <;> rfl
      | inr k=>cases k with
        | inr k=>cases p <;> rfl
        | inl k=>
          cases k <;> try (cases p <;> rfl)
          all_goals first | exact False.elim (h false .den rfl) | exact False.elim (h false .pos rfl) | exact False.elim (h false .neg rfl) | exact False.elim (h true .den rfl) | exact False.elim (h true .pos rfl) | exact False.elim (h true .neg rfl)
theorem nonshared_nonledger {d J M:ℕ} (p:Bool) (k:GridJobIteration.Bank d J M)
    (h:GridSharedScore.select p k=none):∀b c,k≠localHome (.ledger b c):=by
  intro b c e
  have hj:@localHome d J M (Shared.ledger b c)=home p (parityShared p (Shared.ledger b c)):=by
    unfold home
    rw [Function.comp_apply,parityShared_involutive]
  rw [e,hj,select_home] at h
  contradiction

theorem nonshared_frame {d J M:ℕ} (w B RT:ℕ) (s t:State) (rad:Fin (K d)→ℕ)
    (data:List Bool) (support:Fin d→List ℕ) (src:Fin M→ℕ) (high:Fin M→List Bool)
    (p q:Bool) (k:GridJobIteration.Bank d J M)
    (h:GridSharedScore.select p k=none):
    GridJobIteration.owners q (GridJobIteration.inputFrame (J:=J) w B RT s rad data support src) high k=
      GridJobIteration.owners false (GridJobIteration.inputFrame (J:=J) w B RT t rad data support src) high k:=
  nonledger_state w B RT s t rad data support src high q k (nonshared_nonledger p k h)

end SharpSparseBases.Algorithm.Binary.GridSharedScore
namespace SharpSparseBases.Algorithm.Binary.GridSourceMaster
open Turing ConditionalTM2 GridDynamicOwners GridOnline GridSharedScore
theorem local_frame {d:ℕ} (b:Fin d→ℕ) (R N a:ℕ) (i:Fin (d+2))
    (w B RT:ℕ) (s t:State) (rad:Fin (K d)→ℕ) (data:List Bool) (support:Fin d→List ℕ)
    (n:ℕ) (p q:Bool) (k:Banks d a i) (h:selectors i p k=none):
    stageFrame b R N a i w B RT s rad data support n q k=stageFrame b R N a i w B RT t rad data support n false k:=by
  induction i using Fin.cases with
  | zero=>
    exact nonshared_frame w B RT s t rad data support _ _ p q k h
  | succ i=>induction i using Fin.cases with
    | zero=>
      cases k with
      | inr k=>rfl
      | inl k=>exact nonshared_frame w B RT s t rad data support _ _ p q k h
    | succ i=>
      cases k with
      | inr k=>rfl
      | inl k=>cases k with
        | inr k=>rfl
        | inl k=>exact nonshared_frame w B RT s t rad data support _ _ p q k h
end SharpSparseBases.Algorithm.Binary.GridSourceMaster
