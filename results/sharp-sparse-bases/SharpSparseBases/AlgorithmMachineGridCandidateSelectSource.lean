module
public import SharpSparseBases.AlgorithmMachineGridCandidateChooseFrame
public import SharpSparseBases.AlgorithmMachineGridCandidateScoreSource
public import SharpSparseBases.AlgorithmMachineGridCandidateCompareFit
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridCandidateMaster
open Turing ConditionalTM2 GridJobs GridOnline GridDynamicOwners GridSharedScore
theorem first_run {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (s:State) (p:Bool) (idx cur:ℕ) (i:Fin d) (ha:0<a):
    Ticks (TM2.step (machine i ha)) (4*w+2*cur+10)
      (cfg (some (.copy p true (.copy .pos .take))) none (words b R N a w B RT rad data sup (ledgerWords w s p) idx cur 0 [] []))
      (cfg (some (.restore .skip)) none (words b R N a w B RT rad data sup (ledgerWords w s p) idx cur cur (bits w s.pos) (bits w s.neg))):=by
  let L:=ledgerWords w s p
  let u:GridBestCopy.Field→List Bool:=fun f=>match f with | .pos=>bits w s.pos | .neg=>bits w s.neg | .rank=>RowLookup.tokens cur
  have hc:=GridBestCopy.encoded_first u none
  change Ticks (TM2.step (GridBestCopy.machine true)) (2*(bits w s.pos).length+2*(bits w s.neg).length+2*(RowLookup.tokens cur).length+10) _ _ at hc
  simp only [bits_length,RowLookup.tokens,List.length_replicate] at hc
  have hp:=copy_project b R N a w B RT rad data sup L p idx cur 0 [] []
  have hproj:StackLinker.project (copyLayout d a p) (words b R N a w B RT rad data sup L idx cur 0 [] [])=GridBestCopy.owners u (fun _=>[] ) :=by
    rw [hp]
    funext j
    cases j with
    | current j=>cases j <;> cases p <;> rfl
    | best j=>cases j <;> rfl
    | work=>rfl
  have hrun:=copy_run i ha p true none (words b R N a w B RT rad data sup L idx cur 0 [] []) _ _ _ hproj hc
  have he:=copy_after b R N a w B RT rad data sup L p idx cur 0 [] [] true
  have hOut:stageAfter (copyLayout d a p) (words b R N a w B RT rad data sup L idx cur 0 [] []) (GridBestCopy.owners u u)=
    words b R N a w B RT rad data sup L idx cur cur (bits w s.pos) (bits w s.neg):=by
    cases p <;> exact he
  rw [hOut] at hrun
  convert hrun using 1; omega

theorem select_run_source {d:ℕ} (b:Fin d→ℕ) (R N a w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (sup:Fin d→List ℕ) (s t:State) (p:Bool) (idx cur best:ℕ) (i:Fin d) (ha:0<a)
    (h₁:s.pos+t.neg<2^w) (h₂:t.pos+s.neg<2^w):
    let keep:=decide (s.pos+t.neg≤t.pos+s.neg)
    let L:=afterCompare (ledgerWords w s p) p keep
    let best':=if keep then best else cur
    let chosen:=if keep then t else s
    ∃ k≤42*w+2*cur+best+58,∃ r,
      Ticks (TM2.step (machine i ha)) k
        (cfg (some (.choose p (.compare (.compare (.copy .a (.read false)))))) none
          (words b R N a w B RT rad data sup (ledgerWords w s p) idx cur best (bits w t.pos) (bits w t.neg)))
        (cfg (some (.restore .skip)) r (words b R N a w B RT rad data sup L idx cur best' (bits w chosen.pos) (bits w chosen.neg))):=by
  dsimp only
  let keep:=decide (s.pos+t.neg≤t.pos+s.neg)
  let L:=afterCompare (ledgerWords w s p) p keep
  obtain ⟨k,hk,hc⟩:=GridSelectRank.encoded w s.pos s.neg t.pos t.neg cur best h₁ h₂
  have hp:=choose_project b R N a w B RT rad data sup s p idx cur best t.pos t.neg
  have hrun:=choose_run i ha p keep (words b R N a w B RT rad data sup (ledgerWords w s p) idx cur best (bits w t.pos) (bits w t.neg)) _ _ k hp hc
  rw [choose_after] at hrun
  change Ticks (TM2.step (machine i ha)) (k+1) _
      (cfg (some (if keep then .restore .skip else .copy p false (.copy .pos .take))) (some keep)
        (words b R N a w B RT rad data sup L idx cur (if keep then best else cur) (if keep then bits w t.pos else []) (if keep then bits w t.neg else []))) at hrun
  cases hkeep:keep with
  | true=>
    change ∃ k≤42*w+2*cur+best+58,∃ r,Ticks (TM2.step (machine i ha)) k _
      (cfg (some (.restore .skip)) r (words b R N a w B RT rad data sup L idx cur (if keep then best else cur)
        (bits w (if keep then t else s).pos) (bits w (if keep then t else s).neg)))
    simp only [hkeep,ite_true] at hrun ⊢
    exact ⟨k+1,by omega,some true,hrun⟩
  | false=>
    let u:GridBestCopy.Field→List Bool:=fun f=>match f with | .pos=>bits w s.pos | .neg=>bits w s.neg | .rank=>RowLookup.tokens cur
    let v:GridBestCopy.Field→List Bool:=fun f=>match f with | .pos=>[] | .neg=>[] | .rank=>RowLookup.tokens cur
    have hcopy:=GridBestCopy.encoded_pair u v (some false) rfl rfl
    have hproj:=copy_project b R N a w B RT rad data sup L p idx cur cur [] []
    have hproj':StackLinker.project (copyLayout d a p) (words b R N a w B RT rad data sup L idx cur cur [] [])=GridBestCopy.owners u v:=by
      rw [hproj]
      funext j;cases j with
        | current f=>cases f <;> cases p <;> simp [L,afterCompare,hkeep,u,GridBestCopy.owners,ledgerWords]
        | best f=>cases f <;> rfl
        | work=>rfl
    have hc₂:=copy_run i ha p false (some false) (words b R N a w B RT rad data sup L idx cur cur [] []) _ _ _ hproj' hcopy
    have he:=copy_after b R N a w B RT rad data sup L p idx cur cur [] [] false
    have he':stageAfter (copyLayout d a p) (words b R N a w B RT rad data sup L idx cur cur [] [])
      (GridBestCopy.owners u (fun f=>if f=.rank then v f else u f))=
      words b R N a w B RT rad data sup L idx cur cur (bits w s.pos) (bits w s.neg):=by
      have hP:L p .pos=bits w s.pos:=by simp [L,afterCompare,hkeep,ledgerWords]
      have hN:L p .neg=bits w s.neg:=by simp [L,afterCompare,hkeep,ledgerWords]
      rw [hP,hN] at he
      have heq:(fun f=>if f=GridBestCopy.Field.rank then v f else u f)=u:=by funext f;cases f <;> rfl
      rw [heq]
      exact he
    rw [he'] at hc₂
    change Ticks (TM2.step (machine i ha)) (2*(bits w s.pos).length+2*(bits w s.neg).length+7) _ _ at hc₂
    simp only [bits_length] at hc₂
    simp only [hkeep] at hrun
    change ∃ n≤42*w+2*cur+best+58,∃ r,Ticks (TM2.step (machine i ha)) n _
      (cfg (some (.restore .skip)) r (words b R N a w B RT rad data sup L idx cur (if keep then best else cur)
        (bits w (if keep then t else s).pos) (bits w (if keep then t else s).neg)))
    simp only [hkeep]
    exact ⟨_,by omega,none,ticks_join hrun hc₂⟩
end SharpSparseBases.Algorithm.Binary.GridCandidateMaster
