module
public import SharpSparseBases.AlgorithmMachineGridOnlineStepTape
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridOnlineRetire
open Turing ConditionalTM2 StackLinker CountedStackCompiler
open GridOnline GridOnlineStep
abbrev Bank:=GridOnlineStep.Bank
abbrev Alphabet (_:Bank):=Bool
inductive Phase | run (p:GridOnlineStep.Phase) | num | den | done
deriving DecidableEq,Repr
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def layout:Layout GridOnlineStep.Alphabet Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def machine (b:Bool):Phase→Stmt
  | .run p=>relocate layout .run (fun _=>.num) (GridOnlineStep.machine b p)
  | .num=>.pop (.inl .num) (fun _ x=>x) (.goto fun r=>if r.isSome then .num else .den)
  | .den=>.pop (.inl .den) (fun _ x=>x) (.goto fun r=>if r.isSome then .den else .done)
  | .done=>.halt
def cfg (p:Option Phase) (r:Reg) (s:Words):Cfg:=⟨p,r,owners s⟩
def retireWords (s:Words):Words:=Function.update (Function.update s .num []) .den []

theorem step_run (w:ℕ) (s:State) (q:Atom) (r:Reg)
    (hD:s.den<2^w) (hP:s.pos<2^w) (hN:s.neg<2^w)
    (hn:q.num<2^w) (hd:q.den<2^w) (hterm:s.den*q.num<2^w)
    (hD':(step s q).den<2^w) (hP':(step s q).pos<2^w) (hN':(step s q).neg<2^w):
    ∃ t≤GridOnlineStep.price w, ∃ v,
      Ticks (TM2.step (machine q.positive)) t
        (cfg (some (.run (.copy .dCopy .take))) r (inputWords w s q))
        (cfg (some .num) v (outputWords w s q)):=by
  obtain ⟨t,ht,v,hc⟩:=encoded_step w s q r hD hP hN hn hd hterm hD' hP' hN'
  have hb:Related layout .run (fun _=>.num)
      (GridOnlineStep.cfg (some (.copy .dCopy .take)) r (inputWords w s q))
      (cfg (some (.run (.copy .dCopy .take))) r (inputWords w s q)):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (owners (inputWords w s q) k).map id=_;simp [GridOnlineStep.cfg]
  obtain ⟨z,hz,hr,_⟩:=relocate_run layout .run (fun _=>.num) (GridOnlineStep.machine q.positive) (machine q.positive) (fun _=>rfl) hc hb
  have he:z=cfg (some .num) v (outputWords w s q):=by
    rcases z with ⟨p,r',st⟩
    obtain ⟨hp,hv,hproj⟩:=hr
    change p=some .num at hp
    change r'=v at hv
    subst p;subst r';congr 1;funext k
    have hh:=congrFun hproj k
    change (st k).map id=owners (outputWords w s q) k at hh
    simpa using hh
  exact ⟨t,ht,v,he ▸ hz⟩

theorem drain (b denFlag:Bool) (s:Words) (xs:List Bool) (r:Reg):
    let k:Word:=if denFlag then .den else .num
    let p:Phase:=if denFlag then .den else .num
    let p':Phase:=if denFlag then .done else .den
    Ticks (TM2.step (machine b)) (xs.length+1)
      (cfg (some p) r (Function.update s k xs))
      (cfg (some p') none (Function.update s k [])):=by
  dsimp only
  induction xs generalizing r with
  | nil=>
    apply ticks_one
    cases denFlag <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  | cons x xs ih=>
    let k:Word:=if denFlag then .den else .num
    let p:Phase:=if denFlag then .den else .num
    have h:TM2.step (machine b) (cfg (some p) r (Function.update s k (x::xs)))=
        some (cfg (some p) (some x) (Function.update s k xs)):=by
      cases denFlag <;> simp [k,p,TM2.step,TM2.stepAux,machine,cfg,owners]
      all_goals funext k;cases k with
        | inr k=>rfl
        | inl k=>cases k <;> rfl
    simpa [k,p] using Ticks.cons h (ih (some x))

theorem encoded (w:ℕ) (s:State) (q:Atom) (r:Reg)
    (hD:s.den<2^w) (hP:s.pos<2^w) (hN:s.neg<2^w)
    (hn:q.num<2^w) (hd:q.den<2^w) (hterm:s.den*q.num<2^w)
    (hD':(step s q).den<2^w) (hP':(step s q).pos<2^w) (hN':(step s q).neg<2^w):
    ∃ t≤GridOnlineStep.price w+2*w+3,
      Ticks (TM2.step (machine q.positive)) t
        (cfg (some (.run (.copy .dCopy .take))) r (inputWords w s q))
        (cfg none none (retireWords (outputWords w s q))):=by
  let W:=outputWords w s q
  let W':=Function.update W .num []
  obtain ⟨t,ht,v,h₁⟩:=step_run w s q r hD hP hN hn hd hterm hD' hP' hN'
  have h₂:=drain q.positive false W (bits w q.num) v
  have hset:Function.update W .num (bits w q.num)=W:=by
    apply Function.update_eq_self
  change Ticks (TM2.step (machine q.positive)) ((bits w q.num).length+1) (cfg (some .num) v (Function.update W .num (bits w q.num))) (cfg (some .den) none W') at h₂
  rw [hset,bits_length] at h₂
  change Ticks (TM2.step (machine q.positive)) (w+1) (cfg (some .num) v W) (cfg (some .den) none W') at h₂
  have h₃:=drain q.positive true W' (bits w q.den) none
  have hset':Function.update W' .den (bits w q.den)=W':=by apply Function.update_eq_self
  change Ticks (TM2.step (machine q.positive)) ((bits w q.den).length+1) (cfg (some .den) none (Function.update W' .den (bits w q.den))) (cfg (some .done) none (retireWords W)) at h₃
  rw [hset',bits_length] at h₃
  change Ticks (TM2.step (machine q.positive)) (w+1) (cfg (some .den) none W')
     (cfg (some .done) none (retireWords W)) at h₃
  have h₄:TM2.step (machine q.positive) (cfg (some .done) none (retireWords W))=
    some (cfg none none (retireWords W)):=rfl
  exact ⟨t+(w+1)+(w+1)+1,by omega,ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄)⟩

end SharpSparseBases.Algorithm.Binary.GridOnlineRetire
