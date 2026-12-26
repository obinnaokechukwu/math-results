module
public import SharpSparseBases.AlgorithmMachineGridPrepSpec
public import SharpSparseBases.AlgorithmMachineGridInitPlan
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridPrep
open GridSourceMaster GridSharedScore GridDynamicOwners GridOnline GridInitCommand GridCandidateMaster
def rawShared {d:ℕ} (w B RT:ℕ) (rad:Fin (K d)→ℕ) (data:List Bool):Shared d→List Bool
  | .radix i=>RowLookup.tokens (rad i)
  | .data=>data
  | .B=>bits w B
  | .RT=>bits w RT
  | .zero=>bits w 0
  | .one=>bits w 1
  | _=>[]
def rawCandidate {d a:ℕ} (w B RT:ℕ) (rad:Fin (K d)→ℕ) (data:List Bool):GridCandidateMaster.Bank d a→List Bool
  | .inl (.inl j)=>rawShared w B RT rad data j
  | _=>[]
def rawFrame {d a:ℕ} (b sizes:Fin d→ℕ) (R N w B RT:ℕ) (data:List Bool):Host d a→List Bool:=
  GridSlotsLoop.owners (rawCandidate w B RT (LocalGridLookup.rad d R N sizes) data) b [] (fun _=>[])
noncomputable def prepared {d:ℕ} (b sizes:Fin d→ℕ) (R N a w B RT:ℕ) (data:List Bool):Host d a→List Bool:=
  GridSlotsLoop.owners (words b R N a w B RT (LocalGridLookup.rad d R N sizes) data
    (fun i=>List.replicate (b i) 0) (ledgerWords w zero false) 0 0 0 [] []) b [] (fun _=>[])
theorem raw_dest_empty {d a:ℕ} (b sizes:Fin d→ℕ) (R N w B RT:ℕ) (data:List Bool) (i:Index d a):
    rawFrame b sizes R N w B RT data (dest i)=[]:=by
  cases i with
  | inl i=>rfl
  | inr i=>cases i <;> rfl
theorem rowRad {d:ℕ} (b:Fin d→ℕ) (R N:ℕ):LocalGridLookup.rad d R N b 0=R:=rfl
theorem lastRad {d:ℕ} (b:Fin d→ℕ) (R N:ℕ):LocalGridLookup.rad d R N b (Fin.last (d+1))=N:=by
  simp [LocalGridLookup.rad,LocalGridMembership.dims,List.getElem_append_right]
theorem raw_radix {d a:ℕ} (b sizes:Fin d→ℕ) (R N w B RT:ℕ) (data:List Bool) (i:InputRad d):
    rawFrame (a:=a) b sizes R N w B RT data (radixOwner i)=RowLookup.tokens (radixValue b R N i):=by
  cases i with
  | row=>rfl
  | last=>change RowLookup.tokens (LocalGridLookup.rad d R N sizes (Fin.last (d+1)))=_;rw [lastRad];rfl
  | count i=>rfl
theorem prepared_local {d:ℕ} (b sizes:Fin d→ℕ) (R N a w B RT:ℕ) (data:List Bool)
    (i:Fin (d+2)) (k:Banks d a i):
    prepared b sizes R N a w B RT data (loc i k)=
      match classifyLocal i k with | none=>[] | some v=>rawInitLocal w (stageRadix b R N a i) v:=by
  exact localInitial_exact b R N a w B RT _ _ _ i k
theorem destination_value {d a:ℕ} (b sizes:Fin d→ℕ) (R N w B RT:ℕ) (data:List Bool) (i:Index d a):
    prepared b sizes R N a w B RT data (dest i)=GridInitCommand.value (kind i)
      (rawFrame b sizes R N w B RT data (source i)):=by
  cases i with
  | inl i=>change UnaryRecordLookup.wire (List.replicate (b i) 0)=UnaryRecordLookup.wire (List.replicate (RowLookup.tokens (b i)).length 0);simp [RowLookup.tokens]
  | inr i=>cases i with
    | inl c=>cases c <;> rfl
    | inr i=>rcases i with ⟨i,j⟩
             cases j with
             | inl p=>
               change prepared b sizes R N a w B RT data (loc i (embedLocal i (rawTarget (.inl p))))=bits w 0
               rw [prepared_local,classify_embed];rfl
             | inr j=>
               change prepared b sizes R N a w B RT data (loc i (embedLocal i (rawTarget (.inr j))))=
                 (rawFrame b sizes R N w B RT data (radixOwner (stageInput d a i j))).tail
               rw [prepared_local,classify_embed,raw_radix,stageInput_exact]
               change RowLookup.tokens (stageRadix b R N a i j-1)=(RowLookup.tokens (stageRadix b R N a i j)).tail
               cases stageRadix b R N a i j <;> rfl
theorem raw_valid {d a:ℕ} (b sizes:Fin d→ℕ) (R N w B RT:ℕ) (data:List Bool) (i:Index d a):
    valid (kind i) (rawFrame b sizes R N w B RT data (source i)):=by
  cases i with
  | inl i=>intro _;change RowLookup.tokens (b i)=RowLookup.tokens (RowLookup.tokens (b i)).length;simp [RowLookup.tokens]
  | inr i=>cases i with
    | inl c=>cases c <;> intro h <;> cases h
    | inr i=>rcases i with ⟨i,j⟩;cases j <;> intro h <;> cases h
theorem raw_source_bound {d a:ℕ} (b sizes:Fin d→ℕ) (R N w B RT U:ℕ) (data:List Bool)
    (hR:R≤U) (hN:N≤U) (hb:∀ i,b i≤U) (hw:w≤U) (i:Index d a):
    (rawFrame b sizes R N w B RT data (source i)).length≤U:=by
  cases i with
  | inl i=>simpa [source,rawFrame,count,GridSlotsLoop.owners,RowLookup.tokens] using hb i
  | inr i=>cases i with
    | inl c=>cases c <;> change (bits w _).length≤U <;> simpa only [bits_length] using hw
    | inr i=>rcases i with ⟨i,j⟩;cases j with
      | inl p=>change (bits w 0).length≤U;simpa only [bits_length] using hw
      | inr j=>change (rawFrame b sizes R N w B RT data (radixOwner (stageInput d a i j))).length≤U
               rw [raw_radix];simp [RowLookup.tokens]
               cases stageInput d a i j <;> simp [radixValue,hR,hN,hb]
end SharpSparseBases.Algorithm.Binary.GridPrep
