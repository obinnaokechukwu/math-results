module
public import SharpSparseBases.AlgorithmMachineGridSupportInitLoop
public import SharpSparseBases.AlgorithmMachineGridOccurrenceRouteFlags
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open Turing ConditionalTM2 GridLocalPlan GridSupportLookup
universe u
variable {d a:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
variable {S:GridSupports Z b} (q:Job X Y b a)

def occAxis (j:Fin (arity q*d)):Fin d:=(finProdFinEquiv.symm j).2

def occIndex (j:Fin (arity q*d)):ℕ:=
  let z:Occ q:=finProdFinEquiv.symm j
  ((cells q z.1).2.1 z.2).val

theorem source_idx (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (j:Fin (arity q*d)):
    occIndex q j<(supportCodes S alphabet base (occAxis q j)).length:=by
  simp only [occIndex,occAxis,supportCodes,List.length_ofFn]
  exact Fin.isLt _

theorem decoded_code (v:Option ℕ):GridSupportInitLoop.decoded (GridSupportLookup.code v)=v:=by
  cases v <;> simp [GridSupportInitLoop.decoded,GridSupportLookup.code]

def fixedRank (p:OccPlan S q sizes) (j:Fin (arity q*d)):Option ℕ:=
  let z:Occ q:=finProdFinEquiv.symm j
  (p.fixed z).map fun v=>(p.alphabet z.2 v).val

theorem decoded_support_exact (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (h:FullOrSingleton S) (j:Fin (arity q*d)):
    GridSupportInitLoop.decoded ((supportCodes S alphabet base (occAxis q j)).get
        ⟨occIndex q j,source_idx q alphabet base j⟩)=fixedRank q (sourceOccPlan S alphabet base q h) j:=by
  unfold supportCodes
  rw [List.get_eq_getElem,List.getElem_ofFn]
  rw [decoded_code]
  rfl

theorem init_flags_exact (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (h:FullOrSingleton S):
    GridSupportInitLoop.finalFlags (occAxis q) (supportCodes S alphabet base) (occIndex q)
      (source_idx q alphabet base)=fun j=>(sourceOccPlan S alphabet base q h).fixed (finProdFinEquiv.symm j) |>.isSome :=by
  funext j
  unfold GridSupportInitLoop.finalFlags
  rw [decoded_support_exact q alphabet base h j]
  simp [fixedRank]

theorem init_constant_exact (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (h:FullOrSingleton S):
    GridSupportInitLoop.finalConstant (occAxis q) (supportCodes S alphabet base) (occIndex q)
      (source_idx q alphabet base)=fun j=>(fixedRank q (sourceOccPlan S alphabet base q h) j).getD 0:=by
  funext j
  unfold GridSupportInitLoop.finalConstant
  rw [decoded_support_exact q alphabet base h j]

theorem init_high_exact (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (h:FullOrSingleton S):
    GridSupportInitLoop.finalHigh (occAxis q) sizes (supportCodes S alphabet base) (occIndex q)
      (source_idx q alphabet base)=fun j=>occRadix (sourceOccPlan S alphabet base q h) j-1:=by
  funext j
  unfold GridSupportInitLoop.finalHigh
  rw [init_flags_exact q alphabet base h]
  simp [occAxis,occRadix,rankRadix]
  split_ifs <;> simp

theorem encoded_source_plan (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (h:FullOrSingleton S) (hs:∀i,0<sizes i) (r:GridSupportInitLoop.Reg):
    let p:=sourceOccPlan S alphabet base q h
    let support:=supportCodes S alphabet base
    let cost:=GridSupportInitLoop.onePrice (occAxis q) sizes support (occIndex q) (source_idx q alphabet base)
    ∃ t≤(List.ofFn cost).sum+arity q*d+3, ∃ r',
      Ticks (TM2.step (GridSupportInitLoop.machine (occAxis q))) t
        (GridSupportInitLoop.cfg (some (GridSupportInitLoop.start (fun _=>false))) r sizes support (occIndex q) (fun _=>0) (fun _=>0))
        (GridSupportInitLoop.withFlags none r' sizes support (occIndex q)
          (fun j=>(fixedRank q p j).getD 0) (fun j=>occRadix p j-1)
          (List.ofFn (fun j=>(p.fixed (finProdFinEquiv.symm j)).isSome))) :=by
  dsimp only
  obtain ⟨t,ht,r',he⟩:=GridSupportInitLoop.encoded (occAxis q) sizes (supportCodes S alphabet base) (occIndex q) hs
    (source_idx q alphabet base) r
  rw [init_flags_exact q alphabet base h,init_constant_exact q alphabet base h,init_high_exact q alphabet base h] at he
  exact ⟨t,ht,r',he⟩

end SharpSparseBases.Algorithm.Binary.GridJobs
