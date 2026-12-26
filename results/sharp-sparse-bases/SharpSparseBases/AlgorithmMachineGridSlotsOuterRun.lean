module
public import SharpSparseBases.AlgorithmMachineGridSlotsAxisRun
public import SharpSparseBases.AlgorithmMachineGridSlotsOuterState
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSlotsLoop
open Turing ConditionalTM2 GridJobs GridCandidateMaster GridOnline
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
def slotsP (d a U w:ℕ):ℕ:=d*axisP d a U w
set_option maxHeartbeats 1000000 in
theorem encoded_slots (L:Limits b sizes R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (alphabet:∀i,Z i≃Fin (sizes i)) (s:Packed Z b) (h:∀k,s.1 k=Finset.univ)
    (hb:∀i,0<b i):
    ∃ t≤slotsP d a L.U L.w,
      Ticks (TM2.step (machine L.ha)) t
        (cfg (some (beginSlots d a)) none (stateWords L F alphabet s 0) b [] (fun _=>[]))
        (cfg (some .slotsDone) none (stateWords L F alphabet (outerState L F alphabet s d) 0) b [] (fun _=>[])):=by
  let C:=axisP d a L.U L.w
  let q:=outerState L F alphabet s
  let f:=fun i=>stateWords L F alphabet (q i) 0
  have hshape:FullOrSingleton s.1:=fun k=>Or.inl (h k)
  by_cases hd:0<d
  · have hstep (i:Fin d):∃ t≤C,
      Ticks (TM2.step (machine L.ha)) t
        (cfg (some (.prepare i .take)) none (f i.val) b [] (fun _=>[]))
        (cfg (some (afterAxis i)) none (f (i.val+1)) b [] (fun _=>[])):=by
      obtain ⟨t,ht,hc⟩:=encoded_axis L F alphabet (q i.val) i
        (outerState_shape L F alphabet s i.val hshape) (fun j=>outerState_full L F alphabet s i j h) (hb i) (fun _=>[])
      have he:=outerState_next L F alphabet s i
      change q (i.val+1)=axisState L F alphabet (q i.val) i (b i) at he
      rw [←he] at hc
      exact ⟨t,ht,hc⟩
    have hprefix (i:ℕ) (hi:i<d):∃t ≤ i*C,
        Ticks (TM2.step (machine L.ha)) t
          (cfg (some (beginSlots d a)) none (f 0) b [] (fun _=>[]))
          (cfg (some (.prepare ⟨i,hi⟩ .take)) none (f i) b [] (fun _=>[])):=by
      induction i with
      | zero=>
        simp [beginSlots,hd]
        exact .nil _
      | succ i ih=>
        let j:Fin d:=⟨i,by omega⟩
        obtain ⟨t,ht,h₀⟩:=ih j.isLt
        obtain ⟨u,hu,h₁⟩:=hstep j
        have hnext:afterAxis (a:=a) j=.prepare ⟨i+1,hi⟩ .take:=by
          unfold afterAxis;rw [dite_eq_left hi]
        rw [hnext] at h₁
        exact ⟨t+u,by rw [Nat.succ_mul];omega,ticks_join h₀ h₁⟩
    let j:Fin d:=⟨d-1,by omega⟩
    obtain ⟨t,ht,h₀⟩:=hprefix j.val j.isLt
    obtain ⟨u,hu,h₁⟩:=hstep j
    have he:j.val+1=d:=by dsimp [j];omega
    rw [he] at h₁
    have hnext:afterAxis (a:=a) j=.slotsDone:=by unfold afterAxis;rw [dite_eq_right (by omega)]
    rw [hnext] at h₁
    have hcount:j.val*C+C=d*C:=by simpa [Nat.add_mul] using congrArg (fun x=>x*C) he
    exact ⟨t+u,by unfold slotsP;change t+u≤d*C;omega,ticks_join h₀ h₁⟩
  · have he:d=0:=by omega
    subst d
    exact ⟨0,by simp,.nil _⟩
end SharpSparseBases.Algorithm.Binary.GridSlotsLoop
