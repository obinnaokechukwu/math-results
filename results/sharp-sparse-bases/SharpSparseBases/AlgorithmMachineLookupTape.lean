module
public import SharpSparseBases.AlgorithmMachineLookup

/-! # Standard one-tape row lookup at a physically encoded unary address -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RowLookup
open Turing Turing.TM2to1
open CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def input (pre word tail : List Bool) : Cfg :=
  cfg (some .seek) none (pre++word++tail) (tokens pre.length) (tokens word.length) [] [] []

def output (pre word tail : List Bool) : Cfg :=
  cfg none none (pre++word++tail) [] [] [] [] word

def inputLength (pre word tail : List Bool) : ℕ := pre.length+word.length+tail.length

theorem input_bound (pre word tail : List Bool) : Bounded (input pre word tail).stk (inputLength pre word tail) := by
  intro b
  cases b <;> simp [input,cfg,owners,tokens,inputLength] <;> omega

def lookupClock (n : ℕ) : ℕ :=
  let t:=3*n+5
  t*(1+4*(2*(n+t*4)+3))

theorem lookup_one_tape (pre word tail : List Bool) :
    ∃ z : TapeCfg Alphabet Phase Register, ∃ t≤lookupClock (inputLength pre word tail),
      TrCfg (output pre word tail) z ∧
      Ticks (TM1.step (tr machine)) t
        (packedTape (inputLength pre word tail) (input pre word tail)) z := by
  have h := lookup_run pre word tail
  obtain ⟨z,t,ht,hr,hs⟩ := translate_run machine h
    (packedTape_related _ _ (input_bound pre word tail)) _ 4 (input_bound pre word tail) stack_calls
  refine ⟨z,t,ht.trans ?_,hr,hs⟩
  unfold lookupClock
  have hn : 2*pre.length+3*word.length+5≤3*inputLength pre word tail+5 := by
    unfold inputLength
    omega
  exact Nat.mul_le_mul hn (by omega)

end SharpSparseBases.Algorithm.Binary.RowLookup
