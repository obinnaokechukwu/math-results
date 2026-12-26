module
public import SharpSparseBases.AlgorithmMachineLocalEnumeration
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalIterator
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open LocalOdometer (Banks State initialState iterate overflow capacity rank)

inductive Phase (K:ℕ) | advance (q:LocalOdometer.Phase K) | after | done
deriving DecidableEq, Fintype, Repr
abbrev Alphabet {K:ℕ}:LocalOdometer.Bank K→Type:=LocalOdometer.Alphabet
abbrev Reg:=Option Bool
abbrev Stmt (K:ℕ):=TM2.Stmt (Alphabet (K:=K)) (Phase K) Reg
abbrev Cfg (K:ℕ):=TM2.Cfg (Alphabet (K:=K)) (Phase K) Reg
def layout (K:ℕ):Layout (Alphabet (K:=K)) (Alphabet (K:=K)) where
  slot:=Function.Embedding.refl _
  symbols:=fun _=>Equiv.refl Bool

def machine {K:ℕ}:Phase K→Stmt K
  | .advance q=>relocate (layout K) .advance (fun _=>.after) (LocalOdometer.machine q)
  | .after=>.branch (fun r=>r.getD false) (.goto fun _=>.done)
      (.goto fun _=>.advance (LocalOdometer.firstPhase K))
  | .done=>.halt

def cfg {K:ℕ} (q:Phase K) (v:Reg) (s:State K):Cfg K:=
  ⟨some q,v,LocalOdometer.owners s.1 s.2⟩

theorem stack_calls {K:ℕ} (q:Phase K):stackCalls (machine q)≤2:=by
  cases q with
  | advance q=>simp only [machine,relocate_calls];exact LocalOdometer.stack_calls q
  | after=>simp [machine,stackCalls]
  | done=>simp [machine,stackCalls]

theorem encoded_stage {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U n:ℕ)
    (hU:∀i,r i≤U) (v:Reg):
    let s:=iterate (initialState r) n
    let z:=iterate (initialState r) (n+1)
    ∃ t≤K*(U+2)+2,Ticks (TM2.step machine) t
      (cfg (.advance (LocalOdometer.firstPhase K)) v s)
      (cfg (if overflow s then .done else .advance (LocalOdometer.firstPhase K))
        (some (overflow s)) z) := by
  dsimp only
  let s:=iterate (initialState r) n
  let z:=iterate (initialState r) (n+1)
  obtain ⟨t,ht,hc⟩:=LocalOdometer.actual_iterate_step r hr U n hU v
  have hb:Related (layout K) .advance (fun _=>.after)
      (LocalOdometer.cfg (LocalOdometer.firstPhase K) v s.1 s.2)
      (cfg (.advance (LocalOdometer.firstPhase K)) v s):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (LocalOdometer.owners s.1 s.2 k).map id=LocalOdometer.owners s.1 s.2 k
    simp
  obtain ⟨m,hm,hmr,_⟩:=relocate_run (layout K) .advance (fun _=>.after)
      LocalOdometer.machine machine (fun _=>rfl) hc hb
  have he:m=cfg .after (some (overflow s)) z:=by
    rcases m with ⟨q,v',st⟩
    obtain ⟨hq,hv,hst⟩:=hmr
    change q=some .after at hq
    change v'=some (overflow s) at hv
    subst q;subst v'
    congr 1
    funext k
    have hh:=congrFun hst k
    simp [project,layout] at hh
    exact hh
  rw [he] at hm
  have hh:TM2.step machine (cfg .after (some (overflow s)) z)=
      some (cfg (if overflow s then .done else .advance (LocalOdometer.firstPhase K))
        (some (overflow s)) z):=by
    cases ho:overflow s <;> simp [TM2.step,TM2.stepAux,machine,cfg]
  exact ⟨t+1,by omega,ticks_join hm (ticks_one hh)⟩

theorem encoded_until_end {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U n:ℕ)
    (hU:∀i,r i≤U) (hn:n<capacity (initialState r)) (v:Reg):
    let C:=capacity (initialState r)
    ∃ t≤(C-n)*(K*(U+2)+2),
      Ticks (TM2.step machine) t
        (cfg (.advance (LocalOdometer.firstPhase K)) v (iterate (initialState r) n))
        (cfg .done (some true) (iterate (initialState r) C)) := by
  dsimp only
  let C:=capacity (initialState r)
  obtain ⟨t,ht,hs⟩:=encoded_stage r hr U n hU v
  have ho:=LocalOdometer.iterate_overflow r n hn
  by_cases he:n+1=C
  · simp [ho,show n+1=capacity (initialState r) from he] at hs
    have hcap:C-n=1:=by omega
    refine ⟨t,?_,?_⟩
    · change t≤(C-n)*(K*(U+2)+2)
      rwa [hcap,Nat.one_mul]
    · exact hs
  · have hn':n+1<capacity (initialState r):=by change n+1<C;omega
    simp [ho,show n+1≠capacity (initialState r) from he] at hs
    obtain ⟨u,hu,hrest⟩:=encoded_until_end r hr U (n+1) hU hn' (some false)
    refine ⟨t+u,?_,ticks_join hs hrest⟩
    change t+u≤(C-n)*(K*(U+2)+2)
    have hcap:C-n=(C-(n+1))+1:=by omega
    rw [hcap,Nat.add_mul,Nat.one_mul]
    dsimp [C]; omega
termination_by capacity (initialState r)-n
decreasing_by omega

end SharpSparseBases.Algorithm.Binary.LocalIterator
