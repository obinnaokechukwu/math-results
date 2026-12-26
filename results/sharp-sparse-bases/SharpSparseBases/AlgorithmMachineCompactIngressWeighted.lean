module
public import SharpSparseBases.AlgorithmMachineCompactIngressMachine
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactIngressMachine
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks)
open SharpSparseBases.Algorithm CompactIngress CompactWidthHorner

theorem compact_eq {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):
    CompactPad.sourceInput (values N qs.length sizes fr) qs=compactInput N sizes qs fr:=rfl
theorem padded_eq {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction) (w:ℕ):
    CompactPad.paddedInput w (values N qs.length sizes fr) qs=
      RawHeader.wireFrom (RawRationalReady.headerFields w N qs.length sizes fr) 0++
      SparseRepresentatives.inputWire (SparseExpand.encodeBinary w qs):=by
  rw [padded_header]
  rfl
theorem encoded_weighted {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):
    let raw:=compactInput N sizes qs fr
    let p:=widthPoly (d+2)
    let L:=p.natDegree+1
    let w:=2*RawArithmeticBudget.weightedWidth N sizes qs fr+1
    let v:=UnaryHornerCircuit.evalFrom gates 0 (CompactWidthHorner.seed p L raw.length)
    let padded:=RawHeader.wireFrom (RawRationalReady.headerFields w N qs.length sizes fr) 0++
      SparseRepresentatives.inputWire (SparseExpand.encodeBinary w qs)
    ∃ t≤clock p raw.length,
      Ticks (TM2.step (machine p)) t (initial (3*(d+2)+2) L raw) (output none padded v):=by
  intro raw p L w v padded
  have he:p.eval raw.length=w:=by
    unfold p raw w
    rw [widthPoly_eval,compactInput_length,weightedWidth_eq]
  have hh:∀i,(RawPadding.compactWord (values N qs.length sizes fr i)).length≤w:=
    source_header_fit N sizes qs fr
  have hq:∀r∈qs,∀c∈r,∀x∈c,(RawPadding.compactWord x).length≤w:=by
    intro r hr c hc x hx
    apply source_incidence_fit N sizes qs fr
      (r.map fun c=>c.map RawPadding.compactWord) (List.mem_map.mpr ⟨r,hr,rfl⟩)
      (c.map RawPadding.compactWord) (List.mem_map.mpr ⟨c,hc,rfl⟩)
      (RawPadding.compactWord x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have h:=encoded p (values N qs.length sizes fr) qs
  rw [compact_eq] at h
  have hf:∀i,(RawPadding.compactWord (values N qs.length sizes fr i)).length≤p.eval raw.length:=by rw [he]; exact hh
  have hq':∀r∈qs,∀c∈r,∀x∈c,(RawPadding.compactWord x).length≤p.eval raw.length:=by rw [he];exact hq
  obtain ⟨t,ht,hT⟩:=h hf hq'
  have hE:CompactPad.paddedInput (p.eval raw.length) (values N qs.length sizes fr) qs=padded:=by rw [he];exact padded_eq N sizes qs fr w
  rw [hE] at hT
  exact ⟨t,ht,hT⟩
end SharpSparseBases.Algorithm.Binary.CompactIngressMachine
