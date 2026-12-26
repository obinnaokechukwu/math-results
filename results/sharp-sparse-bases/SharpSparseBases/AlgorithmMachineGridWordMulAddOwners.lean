module
public import SharpSparseBases.AlgorithmMachineGridWordMulAdd
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridWordMulAdd

def preOwners (w x y a:ℕ):Bank→List Bool
  | .inr _=>bits w x
  | .inl (.mul .factor)=>bits w y
  | .inl .running=>bits w a
  | _=>[]
def postOwners (w x y a:ℕ):Bank→List Bool
  | .inl (.mul .factor)=>bits w y
  | .inl .result=>bits w (x*y+a)
  | _=>[]

theorem input_owners (w x y a:ℕ):(input w x y a).stk=preOwners w x y a:=by
  funext k
  cases k with
  | inr k=>cases k;rfl
  | inl k=>cases k with
    | mul k=>cases k <;> first | rfl | rename_i k;cases k <;> rfl
    | running=>rfl
    | work=>rfl
    | addPacket=>rfl
    | addScratch=>rfl
    | result=>rfl

theorem output_owners (w x y a:ℕ) (v:Reg):
    (cfg none v (MulAdd.afterAdd w x y a) []).stk=postOwners w x y a:=by
  funext k
  cases k with
  | inr k=>cases k;rfl
  | inl k=>cases k with
    | mul k=>cases k <;> first | rfl | rename_i k;cases k <;> rfl
    | running=>rfl
    | work=>rfl
    | addPacket=>rfl
    | addScratch=>rfl
    | result=>rfl

end SharpSparseBases.Algorithm.Binary.GridWordMulAdd
