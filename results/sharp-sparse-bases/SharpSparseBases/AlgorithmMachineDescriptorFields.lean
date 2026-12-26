module
public import SharpSparseBases.AlgorithmMachineLocalRouteCopy
import Mathlib.Tactic

/-! Actual repeated job field fanout. One set of fixed shape templates
is retained, and the current physical magnitude and unary index are
copied into actual writer slots 10 and 11. Slot 4 is physically empty:
DescriptorJob supplies the actual aggregate-factor emitter output.
No raw job packet list is supplied. The fixed template producer and
dynamic index/weight owner linkage are separate. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFields
open Turing
open ConditionalTM2 (Ticks)
def source (base:Fin 12→List Bool) (num idx:List Bool):Fin 14→List Bool:=
  fun i=>if h:i.val<12 then base ⟨i.val,h⟩ else if i.val=12 then num else idx
def route (i:Fin 12):Fin 14:=if i=10 then 12 else if i=11 then 13 else ⟨i.val,by omega⟩
def fields (base:Fin 12→List Bool) (num idx:List Bool):Fin 12→List Bool:=
  fun i=>if i=10 then num else if i=11 then idx else base i
theorem route_fields (base:Fin 12→List Bool) (num idx:List Bool):
    (fun i=>source base num idx (route i))=fields base num idx:=by
  funext i; fin_cases i <;> rfl
theorem encoded (base:Fin 12→List Bool) (num idx:List Bool):
    let src:=source base num idx
    Ticks (TM2.step (LocalRouteCopy.machine route))
      (LocalRouteCopy.priceFrom route 0 src)
      (LocalRouteCopy.cfg (some (LocalRouteCopy.firstPhase 12)) none src (fun _=>[]))
      (LocalRouteCopy.cfg none none src (fields base num idx)) :=by
  intro src
  have h:=LocalRouteCopy.encoded_from route 0 src (fun _=>[]) none
  have he:(fun i:Fin 12=>if (0:Fin 12).val ≤ i.val then src (route i)++[] else [])=fields base num idx:=by
    simp [src,route_fields]
  rw [he] at h
  exact h

end SharpSparseBases.Algorithm.Binary.DescriptorFields
