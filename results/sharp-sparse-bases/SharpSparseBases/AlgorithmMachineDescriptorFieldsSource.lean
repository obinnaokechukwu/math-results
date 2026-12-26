module
public import SharpSparseBases.AlgorithmMachineDescriptorFields
public import SharpSparseBases.AlgorithmMachineIntegerPrefix
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFields
def shape (paired:Bool) (k:ℕ):Degree:=if paired then [k,1,k,1] else [k,0]
def base (paired:Bool) (k b w V:ℕ):Fin 12→List Bool:=
  ![OdometerInit.capsWire (shape paired k),[false],bits b 0,[false],[],[false,false],
    AddressPair.degreeSingle b (shape paired k),[false],List.replicate w false,
    List.replicate (V-w) false,[],[]]
theorem source_fields {α:Type} (t:CoefficientTerm α) (k b T W M V:ℕ)
    (paired:Bool) (pre:List α) (ss:List (List α)) (i:ℕ)
    (hcap:t.caps=shape paired k) (hq:t.query=t.caps)
    (hV:FactorLoop.commonWidth (aggregate (sampleOf t.factors pre ss)) T W≤V):
    let j:=RawScoreLoop.sourceJob b T W M V pre ss t i
    fields (base paired k b j.width V) (bits V t.multiplier.num.natAbs).reverse (List.replicate i false)=
      Function.update j.fields 4 []:=by
  intro j
  funext q
  fin_cases q <;> simp [fields,base,RawScoreLoop.Job.fields,j,RawScoreLoop.sourceJob,RawScoreLoop.Job.width,hcap,hq,RawScoreLoop.Job.accWidth,Nat.add_sub_of_le hV]
end SharpSparseBases.Algorithm.Binary.DescriptorFields
