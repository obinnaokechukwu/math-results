module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler

/-! Physical occupancy growth from actual finite-stack transitions.
A run of t real steps with at most B stack accesses per step can
increase any one physical owner length by at most t*B. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CountedStackCompiler
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
variable {K Λ σ : Type} {Γ : K→Type} [DecidableEq K]

theorem run_bound (M : Λ→TM2.Stmt Γ Λ σ) {c d : TM2.Cfg Γ Λ σ} {t : ℕ}
    (h : Ticks (TM2.step M) t c d) (n B : ℕ) (hs : Bounded c.stk n)
    (hB : ∀ q,stackCalls (M q)≤B) : Bounded d.stk (n+t*B) := by
  induction h generalizing n with
  | nil c=>simpa using hs
  | @cons t c d e hd th ih=>
    obtain ⟨q,v,s⟩:=c
    cases q with
    | none=>simp [TM2.step] at hd
    | some q=>
      simp only [TM2.step,Option.some.injEq] at hd
      subst d
      have h₀:=bound_mono (statement_size (M q) v n hs) (Nat.add_le_add_left (hB q) n)
      have hh:=ih (n+B) h₀
      exact bound_mono hh (by rw [Nat.succ_mul];omega)

end SharpSparseBases.Algorithm.Binary.CountedStackCompiler
