module
public import SharpSparseBases.AlgorithmMachineTwoDirectScratchSeedData
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectScratchSeed
open TwoDirectRoundHost
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 500000
local instance bankEq2:DecidableEq TwoDirectRoundHost.Bank:=TwoDirectRoundHost.bankEq
abbrev Host:=TwoDirectRoundHost.Bank
abbrev Bank:=FiniteFanout.Bank Host 7
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | seed | copy (p:FiniteFanout.Phase 11) | done
  deriving DecidableEq,Fintype,Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def cfg (p:Option Phase) (s:Host→List Bool) (src:Fin 7→List Bool):Cfg:=⟨p,none,FiniteFanout.owners s src⟩
def initial (x w:List Bool):Fin 7→List Bool:=![x,w,[],[],[],[],[]]
def ready (x w:List Bool):Fin 7→List Bool:=![x,w,[false],[false,false],[false,false,false],[true],[true,true]]
noncomputable def machine:Phase→TM2.Stmt Alphabet Phase Reg
  | .seed=>(.push (.source 2) (fun _=>false) (.push (.source 3) (fun _=>false) (.push (.source 3) (fun _=>false) (.push (.source 4) (fun _=>false) (.push (.source 4) (fun _=>false) (.push (.source 4) (fun _=>false) (.push (.source 5) (fun _=>true) (.push (.source 6) (fun _=>true) (.push (.source 6) (fun _=>true) (.goto fun _=>.copy (.run (LocalRouteCopy.firstPhase 11))))))))))))
  | .copy p=>relocate ⟨(Equiv.refl _).toEmbedding,fun _=>Equiv.refl Bool⟩ Phase.copy (fun _=>.done)
      (FiniteFanout.machine slots slots_inj route p)
  | .done=>.halt
def afterSeed (s:Host→List Bool) (x w:List Bool):Cfg:=cfg (some (.copy (.run (LocalRouteCopy.firstPhase 11)))) s (ready x w)
theorem seeds (s:Host→List Bool) (x w:List Bool):
    Ticks (TM2.step machine) 1 (cfg (some .seed) s (initial x w)) (afterSeed s x w):=by
  apply ticks_one
  simp only [cfg,machine,TM2.step,TM2.stepAux,afterSeed]
  congr 2
  funext j
  cases j with
  | child j=>rfl
  | source j=>fin_cases j <;> rfl
  | work=>rfl
noncomputable def filled (s:Host→List Bool) (x w:List Bool):Host→List Bool:=
  fun j=>if h:∃ i,slots i=j then ready x w (route (Classical.choose h)) else s j
theorem filled_at (s:Host→List Bool) (x w:List Bool) (i:Fin 11):
    filled s x w (slots i)=ready x w (route i):=by
  unfold filled
  rw [dite_eq_left ⟨i,rfl⟩]
  congr 2
  exact slots_inj (Classical.choose_spec (show ∃ j,slots j=slots i from ⟨i,rfl⟩))
theorem filled_other (s:Host→List Bool) (x w:List Bool) (k:Host) (h:∀i,k≠slots i):
    filled s x w k=s k:=by
  unfold filled
  rw [dite_eq_right]
  intro ⟨i,hi⟩;exact h i hi.symm
theorem encoded_seeds (s:Host→List Bool) (x w:List Bool) (he:∀ i,s (slots i)=[]):
    Ticks (TM2.step machine) (1+LocalRouteCopy.priceFrom route 0 (ready x w)+2)
      (cfg (some .seed) s (initial x w)) (cfg none (filled s x w) (ready x w)):=by
  obtain ⟨z,h,hz,hv,hc,hf,hs,hw⟩:=FiniteFanout.encoded_active slots slots_inj route s (ready x w) (by decide) he
  let e:Layout (FiniteFanout.Alphabet (B:=Host) (S:=7)) Alphabet:=⟨(Equiv.refl _).toEmbedding,fun _=>Equiv.refl Bool⟩
  have hr:Related e Phase.copy (fun _=>.done)
      (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase 11))) none s (ready x w)) (afterSeed s x w):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨u,hu,hrel,_⟩:=relocate_run e Phase.copy (fun _=>.done)
      (FiniteFanout.machine slots slots_inj route) machine (fun _=>rfl) h hr
  have hz':z.stk=FiniteFanout.owners (filled s x w) (ready x w):=by
    funext j
    cases j with
    | source i=>exact hs i
    | work=>exact hw
    | child k=>
      by_cases hj:∃ i,slots i=k
      · obtain ⟨i,rfl⟩:=hj
        change z.stk (.child (slots i))=filled s x w (slots i)
        rw [filled_at];exact hc i
      · change z.stk (.child k)=filled s x w k
        rw [filled_other];exact hf k (fun i hi=>hj ⟨i,hi.symm⟩)
        exact fun i hi=>hj ⟨i,hi.symm⟩
  have hu':u=cfg (some (.copy .done)) (filled s x w) (ready x w):=by
    cases u
    congr 1
    · exact hrel.1.trans (by simp [Label,hz])
    · exact hrel.2.1.trans hv
    · funext j
      have h:=congrFun hrel.2.2 j
      change List.map id _=_ at h
      rw [show e.slot j=j from rfl] at h
      simpa [hz',cfg] using h
  subst u
  exact ticks_join (ticks_join (seeds s x w) hu) (ticks_join (ticks_one (show TM2.step machine (cfg (some (.copy .done)) (filled s x w) (ready x w))=some (cfg (some .done) (filled s x w) (ready x w)) from rfl)) (ticks_one rfl))

theorem stack_calls (p:Phase):stackCalls (machine p)≤9:=by
  cases p with
  | seed=>decide
  | copy p=>rw [machine,relocate_calls];exact (FiniteFanout.calls slots slots_inj route p).trans (by decide)
  | done=>decide
theorem price_bound (x w:List Bool) (U:ℕ) (hU:3≤U) (hx:x.length≤U) (hw:w.length≤U):
    1+LocalRouteCopy.priceFrom route 0 (ready x w)+2≤11*(2*U+4)+4:=by
  have h:=LocalRoutedAtom.copy_price_bound route 0 (ready x w) U (by
    intro j;fin_cases j <;> simp [ready,hx,hw] <;> omega)
  simp only [Fin.val_zero,Nat.sub_zero] at h
  simpa using (show 1+LocalRouteCopy.priceFrom route 0 (ready x w)+2≤11*(2*U+4)+4 from by omega)

end SharpSparseBases.Algorithm.Binary.TwoDirectScratchSeed
