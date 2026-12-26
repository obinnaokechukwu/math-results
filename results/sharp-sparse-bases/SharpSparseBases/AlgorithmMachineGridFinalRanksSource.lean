module
public import SharpSparseBases.AlgorithmMachineGridFinalRanks
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridFinalRanks
open Turing ConditionalTM2 GridJobs GridSupportLookup
theorem scanPrice_wire (ds:List ℕ):scanPrice ds=(UnaryRecordLookup.wire ds).length:=by
  induction ds with
  | nil=>rfl
  | cons n ds ih=>
    by_cases h:n=0 <;> simp [scanPrice,UnaryRecordLookup.wire,Recount.addrWire,List.length_flatMap,h] at *
    all_goals omega

theorem output_length_le (ds:List ℕ):
    (UnaryRecordLookup.wire (ds.map fun n=>n-1)).length≤(UnaryRecordLookup.wire ds).length:=by
  induction ds with
  | nil=>rfl
  | cons n ds ih=>
    simp [UnaryRecordLookup.wire,Recount.addrWire,List.length_flatMap] at *
    omega

universe u
variable {d:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type u} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

theorem singleton_rank_codes (S:GridSupports Z b) (base:SupportAssignment S)
    (g:GridDraw Z b) (hS:∀s,S s={g s.1 s.2})
    (alphabet:∀i,Z i≃Fin (sizes i)) (i:Fin d):
    (supportCodes S alphabet base i).map (fun n=>n-1)=List.ofFn (fun j:Fin (b i)=>(alphabet i (g i j)).val):=by
  unfold supportCodes
  rw [List.map_ofFn]
  congr 1
  funext j
  let s:GridSlot b:=⟨i,j⟩
  have hb:(base s).val=g i j:=Finset.mem_singleton.mp ((hS s) ▸ (base s).property)
  by_cases h:S s=Finset.univ
  · have hcard:0<sizes i:=by have h:= (alphabet i (g i j)).isLt;omega
    let v:Z i:=(alphabet i).symm ⟨0,hcard⟩
    have hv:v∈S s:=by rw [h];exact Finset.mem_univ _
    have he:v=g i j:=Finset.mem_singleton.mp ((hS s) ▸ hv)
    have hr:(alphabet i (g i j)).val=0:=by rw [←he];simp [v]
    simp [Function.comp_apply,fixedFor,show S ⟨i,j⟩=Finset.univ from h,GridSupportLookup.code,hr]
  · simp [Function.comp_apply,fixedFor,show S ⟨i,j⟩≠Finset.univ from h,show (base ⟨i,j⟩).val=g i j from hb,GridSupportLookup.code]

theorem encoded_final_ranks (S:GridSupports Z b) (base:SupportAssignment S)
    (g:GridDraw Z b) (hS:∀s,S s={g s.1 s.2}) (alphabet:∀i,Z i≃Fin (sizes i))
    (i:Fin d) (r:Reg):
    let ds:=supportCodes S alphabet base i
    ∃ t≤2*(UnaryRecordLookup.wire ds).length+3,
      Ticks (TM2.step machine) t (cfg (some .header) r (UnaryRecordLookup.wire ds) [] [])
        (cfg none none [] [] (UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(alphabet i (g i j)).val))):=by
  dsimp only
  let ds:=supportCodes S alphabet base i
  have h:=encoded ds r
  have hp:scanPrice ds+(UnaryRecordLookup.wire (ds.map fun n=>n-1)).length+3≤2*(UnaryRecordLookup.wire ds).length+3:=by
    rw [scanPrice_wire]
    have hh:=output_length_le ds
    omega
  rw [singleton_rank_codes S base g hS alphabet i] at h
  refine ⟨scanPrice ds+(UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(alphabet i (g i j)).val)).length+3,?_,h⟩
  change _≤2*(UnaryRecordLookup.wire ds).length+3
  rw [show ds.map (fun n=>n-1)=List.ofFn (fun j:Fin (b i)=>(alphabet i (g i j)).val) from singleton_rank_codes S base g hS alphabet i] at hp
  exact hp

end SharpSparseBases.Algorithm.Binary.GridFinalRanks
