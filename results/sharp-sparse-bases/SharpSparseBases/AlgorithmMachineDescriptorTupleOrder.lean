module
public import SharpSparseBases.AlgorithmMachineDescriptorTupleEmit
public import SharpSparseBases.AlgorithmMachineDescriptorEnumeration
import Mathlib.Tactic

/-! Literal field reversal between the physical odometer emitter and
source context parser. The record bytes are identical, not simply a
permutation of decoded ranks. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorTupleLoad
theorem ofFn_reverse {H:ℕ} {α:Type} (f:Fin H→α):
    (List.ofFn f).reverse=List.ofFn (fun i=>f i.rev):=by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp [List.getElem_reverse,Fin.rev]
  apply congrArg f
  apply Fin.ext
  change H-1-j=H-(j+1)
  omega
theorem payload_wire {K:ℕ} {rad:Fin K→ℕ} (x:∀i,Fin (rad i)):
    DescriptorEnumeration.payload x=UnaryTupleRead.wire (fun i=>(x i.rev).val):=by
  unfold DescriptorEnumeration.payload UnaryTupleEmit.payload UnaryTupleRead.wire
  rw [ofFn_reverse]
theorem hit_wire {R:ℕ} (x:Fin R):
    DescriptorEnumeration.payload (DescriptorRanks.hitDigits x)=UnaryTupleRead.wire (![x.val]:Fin 1→ℕ):=by
  rw [payload_wire]
  congr 1
  funext i
  fin_cases i
  rfl
theorem penalty_wire {R B N:ℕ} (x:Fin R) (i j:Fin B) (a d:Fin N):
    DescriptorEnumeration.payload (DescriptorRanks.penaltyDigits x i j a d)=
      UnaryTupleRead.wire (![x.val,i.val,j.val,a.val,d.val]:Fin 5→ℕ):=by
  rw [payload_wire]
  congr 1
  funext z
  fin_cases z <;> rfl
theorem paired_wire {R C:ℕ} (c:Fin C) (x y:Fin R):
    DescriptorEnumeration.payload (DescriptorRanks.pairedDigits c x y)=
      UnaryTupleRead.wire (![c.val,x.val,y.val]:Fin 3→ℕ):=by
  rw [payload_wire]
  congr 1
  funext z
  fin_cases z <;> rfl
theorem hit_not_index (i:Fin 1):hitMap i≠19:=by fin_cases i;decide
theorem penalty_not_index (i:Fin 5):penaltyMap i≠19:=by fin_cases i <;> decide
theorem paired_not_index (i:Fin 3):pairedMap i≠19:=by fin_cases i <;> decide
end SharpSparseBases.Algorithm.Binary.DescriptorTupleLoad
