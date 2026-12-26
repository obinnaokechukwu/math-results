module
public import SharpSparseBases.AlgorithmMachineGridSupportInitLoop
public import SharpSparseBases.AlgorithmMachineGridOccurrenceRouteFlags
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridFlagParse
open Turing ConditionalTM2 CountedStackCompiler
abbrev Bank:=Unit
abbrev Alphabet (_:Bank):=Bool
abbrev Flags (L:ℕ):=Fin L→Bool
inductive Phase (L:ℕ)
  | read (i:Fin L) (f:Flags L)
  | done (f:Flags L)
deriving Fintype
abbrev Reg:=Option Bool
abbrev Stmt (L:ℕ):=TM2.Stmt Alphabet (Phase L) Reg
abbrev Cfg (L:ℕ):=TM2.Cfg Alphabet (Phase L) Reg
def next {L:ℕ} (i:Fin L) (f:Flags L) (r:Reg):Phase L:=
  let g:=Function.update f i (r.getD false)
  if h:i.val+1<L then .read ⟨i.val+1,h⟩ g else .done g
def machine {L:ℕ}:Phase L→Stmt L
  | .read i f=>.pop () (fun _ x=>x) (.goto fun r=>next i f r)
  | .done _=>.halt
def cfg {L:ℕ} (q:Option (Phase L)) (r:Reg) (xs:List Bool):Cfg L:=⟨q,r,fun _=>xs⟩
def start {L:ℕ}:Phase L:=if h:0<L then .read ⟨0,h⟩ (fun _=>false) else .done (fun _=>false)

theorem run_from {L:ℕ} (f g:Flags L) (i:Fin L) (r:Reg)
    (h:GridSupportInitLoop.flagsPrefix g f i.val):
    ∃ r',Ticks (TM2.step (@machine L)) (L-i.val)
      (cfg (some (.read i g)) r ((List.ofFn f).drop i.val))
      (cfg (some (.done f)) r' []) :=by
  let g':=Function.update g i (f i)
  have hdrop:i.val<(List.ofFn f).length:=by simp
  have hd: (List.ofFn f).drop i.val=f i::(List.ofFn f).drop (i.val+1):=by
    rw [List.drop_eq_getElem_cons hdrop,List.getElem_ofFn]
  have h₁:TM2.step (@machine L) (cfg (some (.read i g)) r ((List.ofFn f).drop i.val))=
      some (cfg (some (next i g (some (f i)))) (some (f i)) ((List.ofFn f).drop (i.val+1))):=by
    rw [hd]
    simp [TM2.step,TM2.stepAux,machine,cfg]
    funext j;cases j;rfl
  have hg:GridSupportInitLoop.flagsPrefix g' f (i.val+1):=GridSupportInitLoop.flags_update _ _ _ h
  by_cases hi:i.val+1<L
  · let j:Fin L:=⟨i.val+1,hi⟩
    have hnext:next i g (some (f i))=.read j g':=by simp [next,hi,j,g']
    rw [hnext] at h₁
    obtain ⟨r',h₂⟩:=run_from f g' j (some (f i)) hg
    refine ⟨r',?_⟩
    convert ticks_join (ticks_one h₁) h₂ using 1
    dsimp [j];omega
  · have hL:i.val+1=L:=by omega
    have he:g'=f:=by funext j;rw [hg j];simp [hL]
    have hnext:next i g (some (f i))=.done f:=by
      unfold next
      rw [dite_eq_right hi]
      exact congrArg Phase.done he
    have hd0:(List.ofFn f).drop (i.val+1)=[]:=List.drop_eq_nil_of_le (by simp [hL])
    rw [hnext,hd0] at h₁
    refine ⟨some (f i),?_⟩
    convert ticks_one h₁ using 1
    omega
termination_by L-i.val
decreasing_by omega

theorem encoded {L:ℕ} (f:Flags L) (r:Reg):
    ∃ r',Ticks (TM2.step (@machine L)) L (cfg (some start) r (List.ofFn f))
      (cfg (some (.done f)) r' []) :=by
  by_cases h:0<L
  · let i:Fin L:=⟨0,h⟩
    have hp:GridSupportInitLoop.flagsPrefix (fun _=>false) f i.val:=by intro k;simp [i]
    obtain ⟨r',hr⟩:=run_from f (fun _=>false) i r hp
    exact ⟨r',by simpa [start,h,i] using hr⟩
  · have hz:L=0:=by omega
    subst L
    have hf:f=(fun _=>false):=by funext i;exact Fin.elim0 i
    rw [hf]
    exact ⟨r,Ticks.nil _⟩

end SharpSparseBases.Algorithm.Binary.GridFlagParse
