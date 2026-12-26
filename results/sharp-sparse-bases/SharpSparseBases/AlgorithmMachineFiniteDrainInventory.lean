module
public import SharpSparseBases.AlgorithmMachineFiniteDrain
public import SharpSparseBases.AlgorithmMachineRunGrowth
import Mathlib.Tactic

/-! Exact fixed finite scratch-bank inventory and physical retirement
after actual prior machine transitions. Every bank outside the keep
set appears exactly once. The machine bound charges actual occupancy
derived from stack growth, not a fresh empty configuration. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FiniteDrain
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
abbrev Scratch {B:Type} (keep:B→Bool):Type:={k:B // keep k=false}
noncomputable def scratchSlots {B:Type} [Fintype B] (keep:B→Bool):
    Fin (Fintype.card (Scratch keep))→B:=
  fun j=>((Fintype.equivFin (Scratch keep)).symm j).val
theorem scratchSlots_inj {B:Type} [Fintype B] (keep:B→Bool):Function.Injective (scratchSlots keep):=by
  intro x y h
  apply (Fintype.equivFin (Scratch keep)).symm.injective
  exact Subtype.ext h
theorem scratchSlots_exact {B:Type} [Fintype B] (keep:B→Bool) (k:B):
    (∃ j,k=scratchSlots keep j)↔keep k=false:=by
  constructor
  · rintro ⟨j,rfl⟩
    exact ((Fintype.equivFin (Scratch keep)).symm j).property
  · intro h
    exact ⟨Fintype.equivFin (Scratch keep) ⟨k,h⟩,by simp [scratchSlots]⟩
theorem scratchSlots_count {B:Type} [Fintype B] (keep:B→Bool):
    Fintype.card (Scratch keep)≤Fintype.card B:=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective
theorem actual_clear {B:Type} [DecidableEq B] [Fintype B] (keep:B→Bool)
    (s:B→List Bool) (r:Register) (U:ℕ) (hU:∀k,(s k).length≤U):
    let slots:=scratchSlots keep
    ∃ n≤Fintype.card B*(U+1)+1,∃ z,
      Ticks (TM2.step (machine slots)) n (cfg (some (start (Fintype.card (Scratch keep)))) r s) z ∧
        z.l=none ∧ z.var=none ∧
        ∀ k,z.stk k=(if keep k then s k else []) :=by
  intro slots
  obtain ⟨n,hn,z,h,hl,hv,hclear,hkeep⟩:=encoded_frame slots (scratchSlots_inj keep) s r U hU
  refine ⟨n,hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (scratchSlots_count keep)) _),z,h,hl,hv,?_⟩
  intro k
  cases hk:keep k
  · obtain ⟨j,rfl⟩:=(scratchSlots_exact keep k).mpr hk
    simpa [hk] using hclear j
  · exact (hkeep k (by intro j h;have he:keep k=false:=(scratchSlots_exact keep k).mp ⟨j,h⟩;rw [hk] at he;contradiction)).trans (by simp)
theorem actual_clear_after {B P:Type} [DecidableEq B] [Fintype B] (keep:B→Bool)
    (M:P→TM2.Stmt (@Alphabet B) P Register) (a b:TM2.Cfg (@Alphabet B) P Register) (t L C:ℕ)
    (h:Ticks (TM2.step M) t a b) (hL:Bounded a.stk L) (hC:∀ p,stackCalls (M p)≤C):
    let slots:=scratchSlots keep
    ∃ n≤Fintype.card B*(L+t*C+1)+1,∃ z,
      Ticks (TM2.step (machine slots)) n (cfg (some (start (Fintype.card (Scratch keep)))) b.var b.stk) z ∧
        z.l=none ∧ z.var=none ∧
        ∀ k,z.stk k=(if keep k then b.stk k else []) :=by
  exact actual_clear keep b.stk b.var (L+t*C) (CountedStackCompiler.run_bound M h L C hL hC)
end SharpSparseBases.Algorithm.Binary.FiniteDrain
