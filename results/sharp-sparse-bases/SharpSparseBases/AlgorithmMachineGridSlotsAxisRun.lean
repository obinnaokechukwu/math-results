module
public import SharpSparseBases.AlgorithmMachineGridSlotsAxisState
public import SharpSparseBases.AlgorithmMachineGridSlotsLoopTrace
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSlotsLoop
open Turing ConditionalTM2 GridJobs GridCandidateMaster GridOnline GridDynamicOwners GridSupportLookup
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
def axisP (d a U w:ℕ):ℕ:=3*U+5+U*(GridRankLoop.slotP d a U w+1)
set_option maxHeartbeats 1400000 in
theorem encoded_axis (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (i:Fin d) (h:FullOrSingleton s.1)
    (hfull:∀j:Fin (b i),s.1 ⟨i,j⟩=Finset.univ) (hb:0<b i) (result:Fin d→List Bool):
    ∃ t≤axisP d a L.U L.w,
      Ticks (TM2.step (machine L.ha)) t
        (cfg (some (.prepare i .take)) none (stateWords L F alphabet s 0) b [] result)
        (cfg (some (afterAxis i)) none (stateWords L F alphabet (axisState L F alphabet s i (b i)) 0) b [] result):=by
  let n:=b i
  let C:=GridRankLoop.slotP d a L.U L.w
  let q:=axisState L F alphabet s i
  let f:=fun k:ℕ=>stateWords L F alphabet (q k) k
  let hi:=fun k:ℕ=>RowLookup.tokens (n-1-k)
  have hstep (j:Fin n):∃ t≤C,
      Ticks (TM2.step (machine L.ha)) t
        (cfg (some (.slot i (.prepare .take))) none (f j.val) b (hi j.val) result)
        (cfg (some (.advance i)) none (stateWords L F alphabet (q (j.val+1)) j.val) b (hi j.val) result):=by
    obtain ⟨t,ht,y,hy,hc⟩:=GridRankLoop.encoded_slot L F (q j.val).1 alphabet (q j.val).2
      (axisState_shape L F alphabet s i j.val h) i j (axisState_full L F alphabet s i j hfull)
    have he:q (j.val+1)=⟨fixSupport (q j.val).1 ⟨i,j⟩ y,fixedBase (q j.val).1 ⟨i,j⟩ y (q j.val).2⟩:=by
      rw [show q (j.val+1)=chooseStep L F alphabet (q j.val) ⟨i,j⟩ from axisState_next L F alphabet s i j]
      unfold chooseStep;rw [hy]
    rw [he]
    exact ⟨t,ht,slot_run i L.ha _ _ b (hi j.val) result t hc⟩
  have hprefix (j:ℕ) (hj:j<n):∃ t≤j*(C+1),
      Ticks (TM2.step (machine L.ha)) t
        (cfg (some (.slot i (.prepare .take))) none (f 0) b (hi 0) result)
        (cfg (some (.slot i (.prepare .take))) none (f j) b (hi j) result):=by
    induction j with
    | zero=>exact ⟨0,by simp,.nil _⟩
    | succ j ih=>
      let k:Fin n:=⟨j,by omega⟩
      obtain ⟨t,ht,h₀⟩:=ih k.isLt
      obtain ⟨u,hu,h₁⟩:=hstep k
      let s':=stateWords L F alphabet (q (j+1)) j
      have h₂:=advance_run i L.ha s' b (hi (j+1)) result
      have hhi:hi j=false::hi (j+1):=by
        have e:n-1-j=(n-1-(j+1))+1:=by omega
        unfold hi
        conv_lhs=>rw [e]
        rfl
      rw [←hhi] at h₂
      have he:Function.update s' childIndex (false::s' childIndex)=f (j+1):=by
        unfold s'
        rw [stateWords_index]
        change Function.update (stateWords L F alphabet (q (j+1)) j) childIndex (RowLookup.tokens (j+1))=_
        exact stateWords_update_index L F alphabet (q (j+1)) j (j+1)
      change Ticks (TM2.step (machine L.ha)) 1 _ (cfg _ none (Function.update s' childIndex (false::s' childIndex)) b _ result) at h₂
      rw [he] at h₂
      exact ⟨t+u+1,by rw [Nat.succ_mul];omega,ticks_join (ticks_join h₀ h₁) h₂⟩
  let k:Fin n:=⟨n-1,by change 0<n at hb;omega⟩
  obtain ⟨t,ht,h₀⟩:=hprefix k.val k.isLt
  obtain ⟨u,hu,h₁⟩:=hstep k
  have e:k.val+1=n:=by dsimp [k,n];omega
  rw [e] at h₁
  have hi0:hi k.val=[]:=by simp [hi,k,RowLookup.tokens]
  rw [hi0] at h₀ h₁
  have h₂:=advance_done i L.ha (stateWords L F alphabet (q n) k.val) b result
  have h₃:=clear_run i L.ha (stateWords L F alphabet (q n) 0) b result (RowLookup.tokens k.val) none
  change Ticks (TM2.step (machine L.ha)) _ (cfg _ none (Function.update (stateWords L F alphabet (q n) 0) childIndex (RowLookup.tokens k.val)) b [] result)
    (cfg _ none (Function.update (stateWords L F alphabet (q n) 0) childIndex (RowLookup.tokens 0)) b [] result) at h₃
  rw [stateWords_update_index,stateWords_update_index] at h₃
  simp only [RowLookup.tokens,List.length_replicate] at h₃
  have hprep:=prepare_run i L.ha (f 0) b result hb
  have hirst:hi 0=RowLookup.tokens (b i-1):=by simp [hi,n]
  rw [hirst] at h₀
  have hrun:=ticks_join (ticks_join (ticks_join (ticks_join hprep h₀) h₁) h₂) h₃
  have hn:n≤L.U:=L.hslots i
  have hm:n*(C+1)≤L.U*(C+1):=Nat.mul_le_mul_right _ hn
  have hcount:k.val*(C+1)+(C+1)=n*(C+1):=by simpa [Nat.add_mul] using congrArg (fun x=>x*(C+1)) e
  refine ⟨_,?_,hrun⟩
  unfold axisP
  change _≤3*L.U+5+L.U*(C+1)
  have hkr:k.val≤L.U:=k.isLt.le.trans hn
  omega
end SharpSparseBases.Algorithm.Binary.GridSlotsLoop
