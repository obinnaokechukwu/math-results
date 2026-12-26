module
public import SharpSparseBases.AlgorithmMachinePivotLoopBudget
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRoundLoop
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
theorem envelope_widen {C s W cap N w w':ℕ} (h:Envelope C s W cap N w) (hw:w≤w'):
    Envelope C s W cap N w':=by
  have hp:2^w≤2^w':=Nat.pow_le_pow_right (by decide) hw
  exact ⟨h.hs,h.h1.trans_le hp,h.hquota.trans_le hp,h.hweight.trans_le hp,h.hcap.trans_le hp,
    h.hN.trans_le hp,h.hpow.trans_le hp,h.hfull.trans_le hp,h.hcost.trans_le hp,h.hcross.trans_le hp⟩
theorem encoded_source_wide {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (d S P s B W D w:ℕ)
    (hw:AxisCompactWidth.pivotWidth d S P≤w)
    (hs:0<s) (hD:0<D) (hsP:s≤P) (hC:C≤P) (hm:ms.length≤P)
    (hW:W≤2^AxisSelectedWeight.sourceWidth d S)
    (hB:B+ms.length*W≤(2*P+d+1)*2^AxisSelectedWeight.sourceWidth d S):
    ∃ t≤P*roundBound C P w P+2,∃ (V:Finset (Fin C)) (B':ℕ),
      Ticks (TM2.step machine) t (cfg (some .next) none (ready ms U w s B W []))
        (cfg none none (ready [] V w s B' W ((SharpSparseBases.Algorithm.pivotSelect (1/(s:ℚ)) ((B:ℚ)/D) U
          (PivotInteger.columns D W ms)).reverse))) :=by
  obtain ⟨t,ht,V,B',hr⟩:=encoded_all ms U w s B W ((2*P+d+1)*2^AxisSelectedWeight.sourceWidth d S) P P []
    (envelope_widen (source_envelope d S P C s W _ P hs hsP hC (le_refl _) hW (le_refl _)) hw) hm hB (by simpa using hm)
  rw [PivotInteger.select_exact s D B W hs hD] at hr
  simp only [List.append_nil] at hr
  exact ⟨t,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _),V,B',hr⟩
end SharpSparseBases.Algorithm.Binary.PivotRoundLoop
