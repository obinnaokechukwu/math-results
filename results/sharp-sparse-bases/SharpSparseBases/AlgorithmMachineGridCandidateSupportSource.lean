module
public import SharpSparseBases.AlgorithmMachineGridCandidateWords
public import SharpSparseBases.AlgorithmMachineGridSourceMasterBound
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridCandidateMaster
open Turing ConditionalTM2 GridJobs GridOnline GridDynamicOwners GridSupportLookup GridJobIteration GridSourceMaster GridSharedScore
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem support_fix_all (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (h:FullOrSingleton S) (i:Fin d) (j:Fin (b i)) (z:↥(S ⟨i,j⟩)) (base':SupportAssignment (fixSupport S ⟨i,j⟩ z)):
    supportCodes (fixSupport S ⟨i,j⟩ z) alphabet base'=
      Function.update (supportCodes S alphabet base) i (supportCodes (fixSupport S ⟨i,j⟩ z) alphabet base' i):=by
  funext k
  by_cases he:k=i
  · subst k;simp
  · rw [Function.update_of_ne he]
    unfold supportCodes
    congr 1;funext l
    rw [fixedFor_other S base h ⟨i,j⟩ z base' ⟨k,l⟩]
    intro hh;exact he (congrArg Sigma.fst hh)
theorem raw_code_zero (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (i:Fin d) (j:Fin (b i)) (h:S ⟨i,j⟩=Finset.univ):
    (supportCodes S alphabet base i)[j.val]'(by simp [supportCodes])=0:=by
  simp [supportCodes,fixedFor,h,GridSupportLookup.code]
theorem axis_rad (i:Fin d):LocalGridLookup.rad d R N sizes i.castSucc.succ=sizes i:=by
  unfold LocalGridLookup.rad LocalGridMembership.dims
  change (List.ofFn sizes ++ [N])[i.val] = sizes i
  rw [List.getElem_append_left (by simp only [List.length_ofFn];exact i.isLt),List.getElem_ofFn]
theorem support_restore (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (h:FullOrSingleton S) (i:Fin d) (j:Fin (b i)) (z:↥(S ⟨i,j⟩)) (base':SupportAssignment (fixSupport S ⟨i,j⟩ z)):
    Function.update (supportCodes (fixSupport S ⟨i,j⟩ z) alphabet base') i (supportCodes S alphabet base i)=supportCodes S alphabet base:=by
  rw [support_fix_all S alphabet base h i j z base',Function.update_idem,Function.update_eq_self]
theorem fix_run_source (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (h:FullOrSingleton S) (i:Fin d) (j:Fin (b i)) (z:↥(S ⟨i,j⟩)) (base':SupportAssignment (fixSupport S ⟨i,j⟩ z))
    (ha:0<a) (w B RT:ℕ) (data:List Bool) (best:ℕ) (P N':List Bool) (first:Bool) (hs:0<sizes i):
    let rad:=LocalGridLookup.rad d R N sizes
    let cur:=(alphabet i z.val).val
    let sup:=supportCodes S alphabet base
    let L:=ledgerWords w zero false
    let k:=GridSupportReplace.price ((sup i).take j.val) ((sup i)[j.val]'(by simp [sup,supportCodes]))
      (if sizes i=1 then 0 else cur+1)
    ∃ t≤2*cur+9+k,
      Ticks (TM2.step (GridCandidateMaster.machine i ha)) t
        (cfg (some (.fix first (.code .first))) none (words b R N a w B RT rad data sup L j.val cur best P N'))
        (cfg (some (.score first (scoreStart d a))) none
          (words b R N a w B RT rad data (supportCodes (fixSupport S ⟨i,j⟩ z) alphabet base') L j.val cur best P N')):=by
  dsimp only
  let rad:=LocalGridLookup.rad d R N sizes
  let cur:=(alphabet i z.val).val
  let sup:=supportCodes S alphabet base
  let L:=ledgerWords w zero false
  let sup':=supportCodes (fixSupport S ⟨i,j⟩ z) alphabet base'
  obtain ⟨t,ht,hc⟩:=GridSelectedSupportWrite.encoded_source_fix S base h alphabet i j z base' none hs
  have hp:=write_project b R N a w B RT rad data sup L j.val cur best P N' i false
  have hrad:rad i.castSucc.succ=sizes i:=axis_rad i
  rw [hrad] at hp
  have hrun:=fix_run i ha first none (words b R N a w B RT rad data sup L j.val cur best P N') _ _ t hp hc
  have he:=write_after b R N a w B RT rad data sup L j.val cur best P N' i false (sup' i)
  rw [hrad,←support_fix_all S alphabet base h i j z base'] at he
  change Ticks (TM2.step (GridCandidateMaster.machine i ha)) t _ (cfg (some (.score first (scoreStart d a))) none
    (stageAfter (writeLayout d a i false) (words b R N a w B RT rad data sup L j.val cur best P N')
      (GridSelectedSupportWrite.owners j.val (sup' i) (sizes i) cur 0))) at hrun
  change stageAfter (writeLayout d a i false) (words b R N a w B RT rad data sup L j.val cur best P N') (GridSelectedSupportWrite.owners j.val (sup' i) (sizes i) cur 0)=_ at he
  rw [he] at hrun
  exact ⟨t,ht,hrun⟩
end SharpSparseBases.Algorithm.Binary.GridCandidateMaster
