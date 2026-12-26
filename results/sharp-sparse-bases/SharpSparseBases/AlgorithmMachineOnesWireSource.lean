module
public import SharpSparseBases.AlgorithmMachineOnesWire
public import SharpSparseBases.AlgorithmMachineMultiplierProduct
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.OnesWire
open Turing
open ConditionalTM2 (Ticks)
theorem bits_zero_word (w:ℕ):bits w 0=List.replicate w false:=by induction w <;> simp [bits,List.replicate_succ, *]
theorem bits_one_word (w:ℕ):(bits (w+1) 1).reverse=List.replicate w false++[true]:=by
  simp [bits,bits_zero_word,List.reverse_cons]
theorem field_zero_word (w:ℕ):CoeffLoad.bitField (List.replicate w false++[true])=
    (List.replicate w [true,false]).flatten++[true,true,false]:=by
  induction w with
  | zero=>rfl
  | succ w ih=>simp [List.replicate_succ,CoeffLoad.bitField,ih]
theorem record_source (w:ℕ) (hw:0<w):oneRecord w=true::CoeffLoad.bitField (bits w 1).reverse:=by
  cases w with
  | zero=>omega
  | succ w=>rw [bits_one_word,field_zero_word];rfl
theorem wire_source (w J:ℕ) (hw:0<w):wire w J=MultiplierProduct.wire w (List.replicate J 1):=by
  unfold wire MultiplierProduct.wire
  induction J with
  | zero=>rfl
  | succ J ih=>
    simp only [List.replicate_succ,List.flatten_cons,List.flatMap_cons]
    rw [List.append_assoc,List.append_assoc,ih,record_source w hw]
theorem encoded_source (w J:ℕ) (hw:0<w):
    ∃ n≤2*w+2+J*(4*w+8)+2,∃ z,
      Ticks (TM2.step machine) n (input w J) z ∧ z.l=none ∧ z.var=none ∧
        z.stk .out=MultiplierProduct.wire w (List.replicate J 1) ∧ z.stk .width=List.replicate w false :=by
  let z:=output w J
  refine ⟨2*w+2+J*(2*(oneRecord w).length+4)+2,?_,z,encoded w J hw,rfl,rfl,?_,rfl⟩
  · rw [record_length]
    have h:2*(2*(w-1)+4)+4=4*w+8:=by omega
    rw [h]
  · exact wire_source w J hw
end SharpSparseBases.Algorithm.Binary.OnesWire
