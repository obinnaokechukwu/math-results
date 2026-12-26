module
public import SharpSparseBases.AlgorithmMachineGridRankLoopSourceFrame
public import SharpSparseBases.AlgorithmMachineGridRankLoopCommit
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRankLoop
open Turing ConditionalTM2 GridJobs GridOnline GridCandidateMaster GridSupportLookup GridDynamicOwners GridSourceMaster
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
def scanP (d a U w:ℕ):ℕ:=2*U+4+U*(candidateP d a U w+1)
set_option maxHeartbeats 1200000 in
theorem encoded_scan (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (i:Fin d) (j:Fin (b i)) (hs:S ⟨i,j⟩=Finset.univ):
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let sup:=supportCodes S alphabet base
    let last:Fin (sizes i):=⟨sizes i-1,by have:=L.hspos i;omega⟩
    ∃ n≤scanP d a L.U L.w,∃ y:↥(S ⟨i,j⟩),
      chooseCoordinate (fun s:GridSlot b=>List.ofFn (alphabet s.1).symm)
        (fun S base=>gridEvaluate F S base a L.B L.RT) S ⟨i,j⟩ base=some y ∧
      Ticks (TM2.step (machine i L.ha)) n
        (cfg (some (.prepare .take)) none
          (words b R N a L.w L.B L.RT rad data sup (ledgerWords L.w zero false) j.val 0 0 [] []) [])
        (cfg (some (.commit (.code .first))) none (sourceInput L F S alphabet base i j (zAt S alphabet i j hs last) (some y)) []):=by
  dsimp only
  let n:=sizes i
  have hn:0<n:=L.hspos i
  let C:=candidateP d a L.U L.w
  let z:=zAt S alphabet i j hs
  let p:=bestBefore L F S alphabet base i j hs
  let f:=fun k:Fin n=>sourceInput L F S alphabet base i j (z k) (p k.val)
  let hi:=fun k:ℕ=>RowLookup.tokens (n-1-k)
  have hprefix (k:ℕ) (hk:k<n):∃ t≤k*(C+1),
      Ticks (TM2.step (machine i L.ha)) t
        (cfg (some (.candidate (.fix true (.code .first)))) none (f ⟨0,hn⟩) (hi 0))
        (cfg (some (.candidate (.fix (p k).isNone (.code .first)))) none (f ⟨k,hk⟩) (hi k)):=by
    induction k with
    | zero=>exact ⟨0,by simp,.nil _⟩
    | succ k ih=>
      let q:Fin n:=⟨k,by omega⟩
      let q':Fin n:=⟨k+1,hk⟩
      obtain ⟨t,ht,h₀⟩:=ih q.isLt
      obtain ⟨u,hu,hc⟩:=encoded_candidate L F S alphabet base h i j (z q) hs (p k)
      have h₁:=candidate_run i L.ha (p k).isNone (f q) _ (hi k) u hc
      have hp:=bestBefore_next L F S alphabet base i j hs q
      change p (k+1)=some (nextBest L F S base i j (z q) (p k)) at hp
      rw [←hp] at h₁
      let next:=sourceInput L F S alphabet base i j (z q) (p (k+1))
      have hhi:hi k=false::hi (k+1):=by
        have e:n-1-k=(n-1-(k+1))+1:=by omega
        unfold hi
        conv_lhs=>rw [e]
        rfl
      have h₂:=advance_run i L.ha next (hi (k+1)) none
      rw [←hhi] at h₂
      have he:(alphabet i (z q').val).val=(alphabet i (z q).val).val+1:=by
        dsimp [z];rw [zAt_rank,zAt_rank]
      have hnew:=current_shift L F S alphabet base i j (z q) (z q') (p (k+1)) he
      change Function.update next currentRank (false::next currentRank)=f q' at hnew
      rw [hnew] at h₂
      have hbest:(p (k+1)).isNone=false:=bestBefore_some L F S alphabet base i j hs (k+1) (by omega) hk.le
      rw [hbest]
      exact ⟨t+u+1,by change u≤C at hu;rw [Nat.succ_mul];omega,ticks_join (ticks_join h₀ h₁) h₂⟩
  let qlast:Fin n:=⟨n-1,by omega⟩
  obtain ⟨t,ht,h₀⟩:=hprefix qlast.val qlast.isLt
  obtain ⟨u,hu,hc⟩:=encoded_candidate L F S alphabet base h i j (z qlast) hs (p qlast.val)
  have h₁:=candidate_run i L.ha (p qlast.val).isNone (f qlast) _ (hi qlast.val) u hc
  have hp:=bestBefore_next L F S alphabet base i j hs qlast
  have e:qlast.val+1=n:=by dsimp [qlast];omega
  rw [e] at hp
  let y:=nextBest L F S base i j (z qlast) (p qlast.val)
  have hfinal:chooseCoordinate (fun s:GridSlot b=>List.ofFn (alphabet s.1).symm)
        (fun S base=>gridEvaluate F S base a L.B L.RT) S ⟨i,j⟩ base=some y:=
    (best_final L F S alphabet base i j hs).symm.trans hp
  have hi0:hi qlast.val=[]:=by simp [hi,qlast,RowLookup.tokens]
  rw [hi0] at h₀ h₁
  have h₂:=advance_done i L.ha (sourceInput L F S alphabet base i j (z qlast) (some y)) none
  have hprep:=prepare_run i L.ha (f ⟨0,hn⟩) n (source_size L F S alphabet base i j (z ⟨0,hn⟩) (p 0)) hn
  have hst:f ⟨0,hn⟩=words b R N a L.w L.B L.RT (LocalGridLookup.rad d R N sizes)
      (LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn (LocalGridLookup.rad d R N sizes)))
      (supportCodes S alphabet base) (ledgerWords L.w zero false) j.val 0 0 [] []:=source_start L F S alphabet base i j hs
  have hiStart:hi 0=RowLookup.tokens (n-1):=by simp [hi]
  rw [hiStart] at h₀
  have hrun:=ticks_join (ticks_join (ticks_join hprep h₀) h₁) h₂
  rw [hst] at hrun
  have hB:n≤L.U:=L.hsize i
  have hmul:n*(C+1)≤L.U*(C+1):=Nat.mul_le_mul_right _ hB
  have hcount:qlast.val*(C+1)+(C+1)=n*(C+1):=by simpa [Nat.add_mul] using congrArg (fun x=>x*(C+1)) e
  refine ⟨_,?_,y,hfinal,hrun⟩
  unfold scanP
  change u≤C at hu
  change _≤2*L.U+4+L.U*(C+1)
  omega
end SharpSparseBases.Algorithm.Binary.GridRankLoop
