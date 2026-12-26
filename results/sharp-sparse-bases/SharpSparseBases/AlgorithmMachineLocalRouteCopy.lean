module
public import SharpSparseBases.AlgorithmMachineCompactCopy
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalRouteCopy
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)

inductive Bank (S D:ℕ) | source (s:Fin S) | dest (d:Fin D) | work
deriving DecidableEq, Fintype, Repr
inductive Phase (D:ℕ) | copy (d:Fin D) (q:CompactCopy.Phase) | boundary (d:Fin D) | done
deriving DecidableEq, Fintype, Repr
abbrev Alphabet {S D:ℕ} (_:Bank S D):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt (S D:ℕ):=TM2.Stmt (Alphabet (S:=S) (D:=D)) (Phase D) Reg
abbrev Cfg (S D:ℕ):=TM2.Cfg (Alphabet (S:=S) (D:=D)) (Phase D) Reg

def slot {S D:ℕ} (s:Fin S) (d:Fin D):CompactCopy.Bank→Bank S D
  | .source=>.source s | .out=>.dest d | .work=>.work

def layout {S D:ℕ} (s:Fin S) (d:Fin D):
    Layout CompactCopy.Alphabet (Alphabet (S:=S) (D:=D)) where
  slot:=⟨slot s d,by intro x y h;cases x <;> cases y <;> simp_all [slot]⟩
  symbols:=fun _=>Equiv.refl Bool

def nextPhase {D:ℕ} (i:Fin D):Phase D :=
  if h:i.val+1<D then .copy ⟨i.val+1,h⟩ .take else .done

def firstPhase (D:ℕ):Phase D:=if h:0<D then .copy ⟨0,h⟩ .take else .done

def machine {S D:ℕ} (route:Fin D→Fin S):Phase D→Stmt S D
  | .copy i q=>relocate (layout (route i) i) (.copy i) (fun _=>.boundary i) (CompactCopy.machine q)
  | .boundary i=>.goto fun _=>nextPhase i
  | .done=>.halt

def owners {S D:ℕ} (src:Fin S→List Bool) (dest:Fin D→List Bool):Bank S D→List Bool
  | .source s=>src s | .dest i=>dest i | .work=>[]
def cfg {S D:ℕ} (q:Option (Phase D)) (v:Reg) (src:Fin S→List Bool) (dest:Fin D→List Bool):Cfg S D:=
  ⟨q,v,owners src dest⟩

theorem stack_calls {S D:ℕ} (route:Fin D→Fin S) (q:Phase D):stackCalls (machine route q)≤3:=by
  cases q with
  | copy i q=>simp only [machine,relocate_calls];exact CompactCopy.stack_calls q
  | boundary=>simp [machine,stackCalls,nextPhase]
  | done=>simp [machine,stackCalls]

theorem copy_one {S D:ℕ} (route:Fin D→Fin S) (i:Fin D) (src:Fin S→List Bool)
    (dest:Fin D→List Bool) (v:Reg):
    Ticks (TM2.step (machine route)) (2*(src (route i)).length+3)
      (cfg (some (.copy i .take)) v src dest)
      (cfg (some (.boundary i)) none src (Function.update dest i (src (route i)++dest i))) := by
  have hc:=CompactCopy.encoded_copy (src (route i)) (dest i) v
  have hb:Related (layout (route i) i) (.copy i) (fun _=>.boundary i)
      (CompactCopy.cfg .take v (src (route i)) [] (dest i))
      (cfg (some (.copy i .take)) v src dest):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,layout,slot,cfg,owners,CompactCopy.cfg,CompactCopy.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (layout (route i) i) (.copy i) (fun _=>.boundary i)
      CompactCopy.machine (machine route) (fun _=>rfl) hc hb
  have he:z=cfg (some (.boundary i)) none src (Function.update dest i (src (route i)++dest i)):=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.boundary i) at hq
    change r=none at hr
    subst q;subst r
    congr 1
    funext k
    have hs (k:CompactCopy.Bank):st (slot (route i) i k)=
        CompactCopy.owners (src (route i)) [] (src (route i)++dest i) k:=by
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

theorem boundary_step {S D:ℕ} (route:Fin D→Fin S) (i:Fin D) (src:Fin S→List Bool)
    (dest:Fin D→List Bool):
    TM2.step (machine route) (cfg (some (.boundary i)) none src dest)=
      some (cfg (some (nextPhase i)) none src dest):=rfl

def priceFrom {S D:ℕ} (route:Fin D→Fin S) (i:Fin D) (src:Fin S→List Bool):ℕ :=
  2*(src (route i)).length+4+(if h:i.val+1<D then priceFrom route ⟨i.val+1,h⟩ src else 1)
termination_by D-i.val
decreasing_by omega

theorem encoded_from {S D:ℕ} (route:Fin D→Fin S) (i:Fin D)
    (src:Fin S→List Bool) (dest:Fin D→List Bool) (v:Reg):
    Ticks (TM2.step (machine route)) (priceFrom route i src)
      (cfg (some (.copy i .take)) v src dest)
      (cfg none none src (fun j=>if i.val≤j.val then src (route j)++dest j else dest j)) := by
  classical
  let dest':=Function.update dest i (src (route i)++dest i)
  have h₁:=copy_one route i src dest v
  have h₂:=ticks_one (boundary_step route i src dest')
  rw [priceFrom]
  by_cases hi:i.val+1<D
  · rw [dite_eq_left hi]
    rw [nextPhase,dite_eq_left hi] at h₂
    have h₃:=encoded_from route ⟨i.val+1,hi⟩ src dest' none
    have he:(fun (j:Fin D)=>if i.val+1≤j.val then src (route j)++dest' j else dest' j)=
        (fun (j:Fin D)=>if i.val≤j.val then src (route j)++dest j else dest j):=by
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
    have he:dest'=(fun (j:Fin D)=>if i.val≤j.val then src (route j)++dest j else dest j):=by
      funext j
      by_cases hj:j=i
      · subst j;simp [dest']
      · have hne:j.val≠i.val:=fun h=>hj (Fin.ext h)
        have hlt:¬i.val≤j.val:=by have:=j.isLt;omega
        simp [dest',hj,hlt]
    have h₃:TM2.step (machine route) (cfg (some .done) none src dest')=
        some (cfg none none src dest'):=rfl
    have ht:=ticks_join (ticks_join h₁ h₂) (ticks_one h₃)
    rw [he] at ht
    convert ht using 1
termination_by D-i.val
decreasing_by omega

end SharpSparseBases.Algorithm.Binary.LocalRouteCopy
