module
public import SharpSparseBases.AlgorithmCoefficientBounds
public import SharpSparseBases.AlgorithmMachineLookupTape
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open Binary
open Turing Turing.TM2to1
open Binary.ConditionalTM2 (Ticks)
open Binary.CountedTapeShuttle (TapeCfg)

def encodeRow (w : ℕ) (table : CoeffTable) : List Bool :=
  table.flatMap fun p => bits w p.2

theorem encodeRow_length (w : ℕ) (table : CoeffTable) :
    (encodeRow w table).length = table.length*w := by
  induction table with
  | nil => simp [encodeRow]
  | cons m ms ih =>
    simp only [encodeRow,List.flatMap_cons,List.length_append,bits_length,List.length_cons]
    change w+(encodeRow w ms).length = _
    rw [ih,Nat.add_mul,one_mul,add_comm]

theorem lookup_at_split (pre post : CoeffTable) (q : Degree) (v : ℕ)
    (h : ∀ p∈pre,p.1≠q) : lookup (pre++(q,v)::post) q=v := by
  induction pre with
  | nil => simp [lookup]
  | cons m ms ih =>
    simp only [List.cons_append,lookup,ite_eq_right (h m (by simp))]
    exact ih (fun p hp=>h p (by simp [hp]))

/-- The exact table lookup at a physically supplied unary row offset.
The prefix has no earlier matching degree, as required by the existing
linear association-list lookup; the numerical address's construction is
not charged or assumed here. -/
theorem encoded_coefficient_lookup (w : ℕ) (pre post : CoeffTable) (q : Degree) (v : ℕ)
    (h : ∀ p∈pre,p.1≠q) (hv : v<2^w) :
    ∃ z : TapeCfg RowLookup.Alphabet RowLookup.Phase RowLookup.Register,
      ∃ t≤RowLookup.lookupClock ((pre.length+1+post.length)*w),
        TrCfg (RowLookup.output (encodeRow w pre) (bits w v) (encodeRow w post)) z ∧
        Ticks (TM1.step (tr RowLookup.machine)) t
          (packedTape ((pre.length+1+post.length)*w)
            (RowLookup.input (encodeRow w pre) (bits w v) (encodeRow w post))) z ∧
        value (bits w v)=lookup (pre++(q,v)::post) q := by
  have hc : RowLookup.inputLength (encodeRow w pre) (bits w v) (encodeRow w post) =
      (pre.length+1+post.length)*w := by
    simp only [RowLookup.inputLength,encodeRow_length,bits_length]
    ring
  obtain ⟨z,t,ht,hr,hs⟩ := RowLookup.lookup_one_tape (encodeRow w pre) (bits w v) (encodeRow w post)
  rw [hc] at ht hs
  exact ⟨z,t,ht,hr,hs,by rw [value_bits hv,lookup_at_split pre post q v h]⟩

end SharpSparseBases.Algorithm
