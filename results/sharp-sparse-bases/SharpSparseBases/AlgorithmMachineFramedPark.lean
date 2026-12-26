module
public import SharpSparseBases.AlgorithmMachineSingletonTape
import Mathlib.Tactic
/-! Generic actual branch parking, not an oracle: run a real child, then
perform the paid finite-bank drain. Any protected field must be proved
physically preserved; any retired bank must have been actually blank at
entry. The result is the exact original host stack function with just the
one output owner changed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FramedPark
open Turing StackLinker CountedStackCompiler ConditionalTM2
variable {B H P:Type} [DecidableEq B] [Fintype B]
abbrev Alphabet (_:H):Type:=Bool
abbrev ChildAlphabet (_:B):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase (B P:Type) [Fintype B] (keep:B→Bool) | run (p:P) |
  drain (p:FiniteDrain.Phase (Fintype.card (FiniteDrain.Scratch keep))) | done
instance : Inhabited (Phase B P keep):=⟨.done⟩
noncomputable section
deriving instance Fintype for Phase
end
abbrev Stmt (keep:B→Bool):=TM2.Stmt (Alphabet (H:=H)) (Phase B P keep) Reg
abbrev Cfg (keep:B→Bool):=TM2.Cfg (Alphabet (H:=H)) (Phase B P keep) Reg
noncomputable def drainSlots (keep:B→Bool):Fin (Fintype.card (FiniteDrain.Scratch keep))→B:=FiniteDrain.scratchSlots keep
noncomputable def drainStart (keep:B→Bool):FiniteDrain.Phase (Fintype.card (FiniteDrain.Scratch keep)):=FiniteDrain.start _
noncomputable def machine (e:Layout (ChildAlphabet (B:=B)) (Alphabet (H:=H)))
    (child:P→TM2.Stmt (ChildAlphabet (B:=B)) P Reg) (keep:B→Bool):Phase B P keep→Stmt (H:=H) (P:=P) keep
  | .run p=>relocate e Phase.run (fun _=>.drain (drainStart keep)) (child p)
  | .drain p=>relocate e Phase.drain (fun _=>.done) (FiniteDrain.machine (drainSlots keep) p)
  | .done=>.halt
omit [DecidableEq B] in
theorem stack_calls (e:Layout (ChildAlphabet (B:=B)) (Alphabet (H:=H)))
    (child:P→TM2.Stmt (ChildAlphabet (B:=B)) P Reg) (keep:B→Bool) (calls:ℕ)
    (hc:∀p,stackCalls (child p)≤calls) (p:Phase B P keep):stackCalls (machine e child keep p)≤calls+1:=by
  cases p with
  | run p=>rw [machine,relocate_calls];exact (hc p).trans (by omega)
  | drain p=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ p).trans (by omega)
  | done=>simp [machine,stackCalls]
omit [DecidableEq B] in
theorem finite_support [Fintype H] [DecidableEq H] [Fintype P]
    (e:Layout (ChildAlphabet (B:=B)) (Alphabet (H:=H)))
    (child:P→TM2.Stmt (ChildAlphabet (B:=B)) P Reg) (keep:B→Bool):
    ∃S,TM1.Supports (Turing.TM2to1.tr (machine e child keep)) S:=SingletonTape.finite_support _
def price (B:Type) [Fintype B] (L t calls:ℕ):ℕ:=t+Fintype.card B*(L+t*calls+1)+2
theorem encoded [DecidableEq H]
    (e:Layout (ChildAlphabet (B:=B)) (Alphabet (H:=H))) (hsym:∀k,e.symbols k=Equiv.refl Bool)
    (child:P→TM2.Stmt (ChildAlphabet (B:=B)) P Reg) (keep:B→Bool)
    (start:P) (s:H→List Bool) (a z:B→List Bool) (v:Reg) (n L calls:ℕ) (key:B) (out:List Bool)
    (hProjection:project e s=a) (hL:Bounded a L) (hCalls:∀p,stackCalls (child p)≤calls)
    (hRun:Ticks (TM2.step child) n ⟨some start,none,a⟩ ⟨none,v,z⟩)
    (hKey:keep key=true) (hOut:z key=out)
    (hKeep:∀k,keep k=true→k≠key→z k=a k)
    (hBlank:∀k,keep k=false→a k=[]):
    ∃t≤price B L n calls,Ticks (TM2.step (machine e child keep)) t
      (⟨some (.run start),none,s⟩:Cfg (H:=H) (P:=P) keep)
      ⟨none,none,Function.update s (e.slot key) out⟩:=by
  obtain ⟨r,hr,hp,hf⟩:=halt_to_next e Phase.run (fun _=>.drain (drainStart keep)) child
    (machine e child keep) (fun _=>rfl) hRun (b:=⟨some (.run start),none,s⟩) ⟨rfl,rfl,hProjection⟩
  obtain ⟨m,hm,t,ht,htH,htV,htP⟩:=FiniteDrain.actual_clear_after keep child
    ⟨some start,none,a⟩ ⟨none,v,z⟩ n L calls hRun hL hCalls
  have hShape:t.stk=Function.update a key out:=by
    funext k
    rw [htP]
    by_cases he:k=key
    · subst k;rw [Function.update_self,ite_eq_left hKey];exact hOut
    · rw [Function.update_of_ne he]
      cases hb:keep k
      · exact (hBlank k hb).symm
      · exact hKeep k hb he
  have ht':t=FiniteDrain.cfg none none (Function.update a key out):=by
    cases t;simp only [FiniteDrain.cfg] at *;congr
  rw [ht'] at ht
  obtain ⟨u,hu,hup,huf⟩:=halt_to_next e Phase.drain (fun _=>.done)
    (FiniteDrain.machine (drainSlots keep)) (machine e child keep) (fun _=>rfl) ht
    (b:=⟨some (.drain (drainStart keep)),v,r⟩) ⟨rfl,rfl,hp⟩
  have he:u=Function.update s (e.slot key) out:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have H:=congrFun hup k
      simp only [project,hsym,Equiv.refl_symm] at H
      change List.map id _=_ at H; rw [List.map_id] at H
      change u (e.slot k)=Function.update a key out k at H
      by_cases hk:k=key
      · subst k;rw [H,Function.update_self,Function.update_self]
      · rw [H,Function.update_of_ne hk,Function.update_of_ne (fun h=>hk (e.slot.injective h))]
        have H:=congrFun hProjection k
        simp only [project,hsym,Equiv.refl_symm] at H
        change List.map id _=_ at H; rw [List.map_id] at H
        exact H.symm
    · rw [Function.update_of_ne (fun h=>hj ⟨key,h⟩)]
      exact (huf j (fun k h=>hj ⟨k,h⟩)).trans (hf j (fun k h=>hj ⟨k,h⟩))
  rw [he] at hu
  have hh:TM2.step (machine e child keep) (⟨some .done,none,Function.update s (e.slot key) out⟩:Cfg (H:=H) (P:=P) keep)=
    some ⟨none,none,Function.update s (e.slot key) out⟩:=rfl
  refine ⟨_,?_,ticks_join (ticks_join hr hu) (ticks_one hh)⟩
  unfold price;omega
end SharpSparseBases.Algorithm.Binary.FramedPark
