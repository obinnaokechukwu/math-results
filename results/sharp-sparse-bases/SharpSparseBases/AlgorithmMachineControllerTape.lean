module
public import SharpSparseBases.AlgorithmMachineRatioPreserve
public import SharpSparseBases.AlgorithmMachineBitmap
public import SharpSparseBases.AlgorithmMachineChooseWord
public import SharpSparseBases.AlgorithmMachineFieldParse

/-! Exact ordinary single-tape realizations of controller kernels,
using the explicit multi-track wire encoding and checked stack compiler. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

namespace Bitmap
theorem input_bound {K:ℕ} (m:Mode) (S T:Finset (Fin K)) (r:Register) :
    Bounded (cfg (some (.first m)) r (mask S) (mask T) [] []).stk K := by
  intro k
  cases k <;> simp [cfg,owners,mask_length]

def maskClock (K:ℕ):ℕ:=(3*K+3)*(1+2*(2*(K+(3*K+3)*2)+3))

theorem encoded_union_one_tape {K:ℕ} (S T:Finset (Fin K)) :
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤maskClock K,
      TrCfg (cfg none none [] [] [] (mask (S∪T))) z ∧ Ticks (TM1.step (tr machine)) t
        (packedTape K (cfg (some (.first .union)) none (mask S) (mask T) [] [])) z := by
  have hb:=input_bound .union S T none
  exact translate_run machine (encoded_union S T none) (packedTape_related K _ hb) K 2 hb stack_calls

theorem encoded_remove_one_tape {K:ℕ} (S T:Finset (Fin K)) :
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤maskClock K,
      TrCfg (cfg none none [] [] [] (mask (S\T))) z ∧ Ticks (TM1.step (tr machine)) t
        (packedTape K (cfg (some (.first .remove)) none (mask S) (mask T) [] [])) z := by
  have hb:=input_bound .remove S T none
  exact translate_run machine (encoded_remove S T none) (packedTape_related K _ hb) K 2 hb stack_calls
end Bitmap

namespace CopyWord
theorem input_bound (b:Bool) (xs:List Bool) (r:Register) :
    Bounded (cfg (some (.read b)) r xs [] [] []).stk xs.length := by
  intro k
  cases k <;> simp [cfg,owners]

def copyClock (n:ℕ):ℕ:=(3*n+4)*(1+3*(2*(n+(3*n+4)*3)+3))

theorem encoded_forward_one_tape (xs:List Bool) :
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤copyClock xs.length,
      TrCfg (cfg none none xs [] [] xs) z ∧ Ticks (TM1.step (tr machine)) t
        (packedTape xs.length (cfg (some (.read false)) none xs [] [] [])) z := by
  have hb:=input_bound false xs none
  exact translate_run machine (encoded_forward_copy xs none) (packedTape_related _ _ hb) _ 3 hb stack_calls

theorem encoded_reverse_one_tape (xs:List Bool) :
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤copyClock xs.length,
      TrCfg (cfg none none xs [] xs.reverse []) z ∧ Ticks (TM1.step (tr machine)) t
        (packedTape xs.length (cfg (some (.read true)) none xs [] [] [])) z := by
  have hb:=input_bound true xs none
  obtain ⟨z,t,ht,hrel,htr⟩:=translate_run machine (encoded_reverse_copy xs none) (packedTape_related _ _ hb) _ 3 hb stack_calls
  refine ⟨z,t,ht.trans ?_,hrel,htr⟩
  unfold copyClock
  exact Nat.mul_le_mul (by omega) (by omega)
end CopyWord

namespace RatioPreserve
theorem input_bound (w a b c d:ℕ):Bounded (input w a b c d).stk w := by
  intro k
  cases k with
  | arg o=>cases o <;> simp [input,state,owners,bits_length]
  | _=>simp [input,state,owners]

def ordinaryClock (w:ℕ):ℕ:=
  let t:=40*w^2+52*w+32
  t*(1+3*(2*(w+t*3)+3))

theorem encoded_ratio_one_tape (w a b c d:ℕ)
    (ha:a<2^w) (hb:b<2^w) (hc:c<2^w) (hd:d<2^w)
    (had:a*d<2^w) (hcb:c*b<2^w) :
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock w,
      TrCfg (state none none (owners (bits w a) (bits w b) (bits w c) (bits w d)
        (RatioCompare.terminalOwners w a b c d (decide (a*d≤c*b))) [] [])) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape w (input w a b c d)) z := by
  obtain ⟨n,hn,ht⟩:=encoded_preserved_ratio w a b c d ha hb hc hd had hcb
  have hb:=input_bound w a b c d
  obtain ⟨z,t,hclock,hrel,htr⟩:=translate_run machine ht (packedTape_related _ _ hb) w 3 hb stack_calls
  refine ⟨z,t,hclock.trans ?_,hrel,htr⟩
  unfold ordinaryClock
  exact Nat.mul_le_mul hn (by omega)
end RatioPreserve

end SharpSparseBases.Algorithm.Binary
