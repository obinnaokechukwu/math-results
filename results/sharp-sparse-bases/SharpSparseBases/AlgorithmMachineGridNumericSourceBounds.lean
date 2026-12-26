module
public import SharpSparseBases.AlgorithmMachineGridNumericPolynomial
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridNumericGuard
open Turing ConditionalTM2 GridPrep GridJobs
def scalarU (r A v:ℕ):ℕ:=r+A+v+2^v+33
theorem source_caps_bounds {d:ℕ} (r A v:ℕ) (b:Fin d→ℕ) (hb:∀i,b i≤r):
    (∀i,ParameterFloorProduct.sourceNumerator r b i≤scalarU r A v) ∧
    (∀i,ParameterFloorProduct.sourceDenominator A v i≤scalarU r A v) ∧
    (∀j,(SampleT0Caps.wordAt (SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b)) j).length≤scalarU r A v):=by
  have hpow:0<(2:ℕ)^v:=by positivity
  have h1:r≤scalarU r A v:=by unfold scalarU;omega
  have h2:A≤scalarU r A v:=by unfold scalarU;omega
  have h3:v+1≤scalarU r A v:=by unfold scalarU;omega
  have h4:2^v≤scalarU r A v:=by unfold scalarU;omega
  have h5:32≤scalarU r A v:=by unfold scalarU;omega
  refine ⟨?_,?_,?_⟩
  · intro i;refine Fin.cases ?_ (fun j=>?_) i
    · exact h1
    · exact (hb _).trans h1
  · intro i;fin_cases i <;> first | exact h2 | exact h3 | exact h4 | exact h5
  · intro j
    unfold SampleT0Caps.wordAt
    cases e:SampleT0Caps.route j <;> simp [SampleT0Caps.seeded,SampleT0Caps.sourceWords] <;>
      first | exact h1 | exact h2 | exact h4 | exact h5 | exact (by omega) | exact (hb _).trans h1
theorem scalarU_bound (r A v P:ℕ) (hr:r≤P) (hA:A≤P) (hv:v≤r) (hg:2^v≤r):
    scalarU r A v≤4*P+33:=by unfold scalarU;omega
theorem encoded_source_auto {d:ℕ} (hd:0<d) (w globalN R r A v:ℕ) (b:Fin d→ℕ) (m S:ℕ)
    (hr:0<r) (hA:0<A) (hb:∀i,0<b i)
    (hg0:0<globalN) (hm:m≤S) (hrm:r≤m) (hbr:∀i,b i≤r) (hg:globalN≤m^(2*(d+2))) (hRg:R≤globalN)
    (hw:gridRawWord d (GridPrep.sampleA d) S≤w):
    let U:=scalarU r A v
    let T:=GridPrep.sampleT b r
    let Q:=T/divisor A v
    ∃ t≤price w globalN R r A v b U U,∃ z,
      Ticks (TM2.step machine) t (initial w globalN R r A v b) (output z w globalN R T Q) ∧
      z (.child .T)=List.replicate T true ∧ z (.child (SampleT0.quotaKey d))=List.replicate Q true ∧
      ∀j,z (.src j)=SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b) j:=by
  obtain ⟨hU,hV,hL⟩:=source_caps_bounds r A v b hbr
  exact encoded_source hd w globalN R r A v b _ _ m S hr hA hb hU hV hL hg0 hm hrm hbr hg hRg hw
open Turing.TM2to1 CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
theorem encoded_source_auto_one_tape {d:ℕ} (hd:0<d) (w globalN R r A v:ℕ) (b:Fin d→ℕ) (m S:ℕ)
    (hr:0<r) (hA:0<A) (hb:∀i,0<b i)
    (hg0:0<globalN) (hm:m≤S) (hrm:r≤m) (hbr:∀i,b i≤r) (hg:globalN≤m^(2*(d+2))) (hRg:R≤globalN)
    (hw:gridRawWord d (GridPrep.sampleA d) S≤w):
    let U:=scalarU r A v
    let T:=GridPrep.sampleT b r
    let Q:=T/divisor A v
    let V:=uniformV d U U globalN R
    ∃ z,∃ tape:TapeCfg Alphabet (Phase d) Reg,∃ t≤tapeClock d (w+R+U) (budgetP d V w),
      TrCfg (output z w globalN R T Q) tape ∧
      Ticks (TM1.step (tr machine)) t (packedTape (w+R+U) (initial w globalN R r A v b)) tape ∧
      z (.child .T)=List.replicate T true ∧ z (.child (SampleT0.quotaKey d))=List.replicate Q true ∧
      ∀j,z (.src j)=SampleT0Caps.seeded (SampleT0Caps.sourceWords r A v (2^v) b) j:=by
  obtain ⟨hU,hV,hL⟩:=source_caps_bounds r A v b hbr
  exact encoded_source_one_tape hd w globalN R r A v b _ _ m S hr hA hb hU hV hL hg0 hm hrm hbr hg hRg hw
end SharpSparseBases.Algorithm.Binary.GridNumericGuard
