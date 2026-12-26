module
public import SharpSparseBases.AlgorithmMachineMappedCompactCopy
public import SharpSparseBases.AlgorithmMachineLocalRouteCopy
import Mathlib.Tactic
/-! Physical routed copies with a fixed finite symbol map per destination.
Uses the exact LocalRouteCopy bank/control/clock and per-word map copy. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MappedRouteCopy
open Turing CountedStackCompiler StackLinker LocalRouteCopy
open ConditionalTM2 (Ticks ticks_join ticks_one)
def machine {S D:ℕ} (route:Fin D→Fin S) (f:Fin D→Bool→Bool):Phase D→Stmt S D
  | .copy i q=>relocate (layout (route i) i) (.copy i) (fun _=>.boundary i) (MappedCompactCopy.machine (f i) q)
  | .boundary i=>.goto fun _=>nextPhase i
  | .done=>.halt

theorem stack_calls {S D:ℕ} (route:Fin D→Fin S) (f:Fin D→Bool→Bool) (q:Phase D):stackCalls (machine route f q)≤3:=by
  cases q with
  | copy i q=>simp only [machine,relocate_calls];exact MappedCompactCopy.stack_calls (f i) q
  | boundary=>simp [machine,stackCalls,nextPhase]
  | done=>simp [machine,stackCalls]

theorem copy_one {S D:ℕ} (route:Fin D→Fin S) (f:Fin D→Bool→Bool) (i:Fin D) (src:Fin S→List Bool)
    (dest:Fin D→List Bool) (v:Reg):
    Ticks (TM2.step (machine route f)) (2*(src (route i)).length+3)
      (cfg (some (.copy i .take)) v src dest)
      (cfg (some (.boundary i)) none src (Function.update dest i ((src (route i)).map (f i)++dest i))) := by
  have hc:=MappedCompactCopy.encoded_copy (f i) (src (route i)) (dest i) v
  have hb:Related (layout (route i) i) (.copy i) (fun _=>.boundary i)
      (CompactCopy.cfg .take v (src (route i)) [] (dest i))
      (cfg (some (.copy i .take)) v src dest):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,layout,slot,cfg,owners,CompactCopy.cfg,CompactCopy.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (layout (route i) i) (.copy i) (fun _=>.boundary i)
      (MappedCompactCopy.machine (f i)) (machine route f) (fun _=>rfl) hc hb
  have he:z=cfg (some (.boundary i)) none src (Function.update dest i ((src (route i)).map (f i)++dest i)):=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.boundary i) at hq
    change r=none at hr
    subst q;subst r
    congr 1
    funext k
    have hs (k:CompactCopy.Bank):st (slot (route i) i k)=
        CompactCopy.owners (src (route i)) [] ((src (route i)).map (f i)++dest i) k:=by
      have hh:=congrFun hproj k
      simp [project,layout] at hh
      exact hh
    cases k with
    | work=>exact hs .work
    | source j=>
      by_cases hj:j=route i
      · subst j;exact hs .source
      · exact hf (.source j) (by intro c;cases c <;> simp [layout,slot,hj])
    | dest j=>
      by_cases hj:j=i
      · subst j;simpa [slot,owners,CompactCopy.owners] using hs .out
      · have ht:=hf (.dest j) (by intro c;cases c <;> simp [layout,slot,hj])
        simpa [cfg,owners,hj] using ht
  exact he ▸ hz

theorem boundary_step {S D:ℕ} (route:Fin D→Fin S) (f:Fin D→Bool→Bool) (i:Fin D) (src:Fin S→List Bool)
    (dest:Fin D→List Bool):
    TM2.step (machine route f) (cfg (some (.boundary i)) none src dest)=
      some (cfg (some (nextPhase i)) none src dest):=rfl

theorem encoded_from {S D:ℕ} (route:Fin D→Fin S) (f:Fin D→Bool→Bool) (i:Fin D)
    (src:Fin S→List Bool) (dest:Fin D→List Bool) (v:Reg):
    Ticks (TM2.step (machine route f)) (priceFrom route i src)
      (cfg (some (.copy i .take)) v src dest)
      (cfg none none src (fun j=>if i.val≤j.val then (src (route j)).map (f j)++dest j else dest j)) := by
  classical
  let dest':=Function.update dest i ((src (route i)).map (f i)++dest i)
  have h₁:=copy_one route f i src dest v
  have h₂:=ticks_one (boundary_step route f i src dest')
  rw [priceFrom]
  by_cases hi:i.val+1<D
  · rw [dite_eq_left hi]
    rw [nextPhase,dite_eq_left hi] at h₂
    have h₃:=encoded_from route f ⟨i.val+1,hi⟩ src dest' none
    have he:(fun (j:Fin D)=>if i.val+1≤j.val then (src (route j)).map (f j)++dest' j else dest' j)=
        (fun (j:Fin D)=>if i.val≤j.val then (src (route j)).map (f j)++dest j else dest j):=by
      funext j
      by_cases hj:j=i
      · subst j;simp [dest']
      · have hne:j.val≠i.val:=fun h=>hj (Fin.ext h)
        have hiff:i.val+1≤j.val ↔ i.val≤j.val:=by omega
        simp [dest',hj,hiff]
    simp only at h₃
    rw [he] at h₃
    have ht:=ticks_join (ticks_join h₁ h₂) h₃
    convert ht using 1
  · rw [dite_eq_right hi]
    rw [nextPhase,dite_eq_right hi] at h₂
    have he:dest'=(fun (j:Fin D)=>if i.val≤j.val then (src (route j)).map (f j)++dest j else dest j):=by
      funext j
      by_cases hj:j=i
      · subst j;simp [dest']
      · have hne:j.val≠i.val:=fun h=>hj (Fin.ext h)
        have hlt:¬i.val≤j.val:=by have:=j.isLt;omega
        simp [dest',hj,hlt]
    have h₃:TM2.step (machine route f) (cfg (some .done) none src dest')=
        some (cfg none none src dest'):=rfl
    have ht:=ticks_join (ticks_join h₁ h₂) (ticks_one h₃)
    rw [he] at ht
    convert ht using 1
termination_by D-i.val
decreasing_by omega

end SharpSparseBases.Algorithm.Binary.MappedRouteCopy
