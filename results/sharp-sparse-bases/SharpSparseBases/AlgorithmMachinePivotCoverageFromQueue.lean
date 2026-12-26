module
public import SharpSparseBases.AlgorithmMachinePivotPowerEval
public import SharpSparseBases.AlgorithmMachinePivotCoverageLoop
import Mathlib.Tactic
/-! Compute actual power from the shared literal suffix queue before the
all-target coverage loop. Queue, raw factor words and computed power
are physical shared aliases; no supplied exponent or power. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotCoverageFromQueue
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | power (b:PivotPowerEval.Bank) | cover (b:PivotCoverageLoop.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase | power (p:PivotPowerEval.Phase) | cover (p:PivotCoverageLoop.Phase) | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def queueBank:PivotCoverageLoop.Bank:=.child (.miss .original)
def wordBank (b:Bool):PivotCoverageLoop.Bank:=.child (.miss (.miss (.wire (.word b))))
def powerBank:PivotCoverageLoop.Bank:=.child (.cover .power)
def powerResult:PivotPowerEval.Bank:=.miss (.prod MultiplierProduct.result)
def coverSlot (b:PivotCoverageLoop.Bank):Bank:=
  if b=queueBank then .power .original else if b=wordBank false then .power (.miss (.wire (.word false)))
  else if b=wordBank true then .power (.miss (.wire (.word true))) else if b=powerBank then .power powerResult
  else .cover b
def unslot:Bank→PivotCoverageLoop.Bank
  | .cover b=>b
  | .power .original=>queueBank
  | .power (.miss (.wire (.word b)))=>wordBank b
  | .power _=>powerBank
theorem cover_injective:Function.Injective coverSlot:=by
  apply Function.LeftInverse.injective (g:=unslot)
  intro b
  by_cases h1:b=queueBank
  · subst b;rfl
  · by_cases h2:b=wordBank false
    · subst b;rfl
    · by_cases h3:b=wordBank true
      · subst b;rfl
      · by_cases h4:b=powerBank
        · subst b;rfl
        · simp [coverSlot,h1,h2,h3,h4,unslot]
def coverLayout:Layout PivotCoverageLoop.Alphabet Alphabet:=⟨⟨coverSlot,cover_injective⟩,fun _=>Equiv.refl Bool⟩
def powerLayout:Layout PivotPowerEval.Alphabet Alphabet:=⟨⟨Bank.power,fun _ _ h=>Bank.power.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .power p=>relocate powerLayout Phase.power (fun _=>.cover .next) (PivotPowerEval.machine p)
  | .cover p=>relocate coverLayout Phase.cover (fun _=>.done) (PivotCoverageLoop.machine p)
  | .done=>.halt
def owners (p:PivotPowerEval.Bank→List Bool) (c:PivotCoverageLoop.Bank→List Bool):Bank→List Bool
  | .power b=>p b
  | .cover b=>if b=queueBank ∨ b=wordBank false ∨ b=wordBank true ∨ b=powerBank then [] else c b
def cfg (q:Option Phase) (v:Register) (p:PivotPowerEval.Bank→List Bool) (c:PivotCoverageLoop.Bank→List Bool):Cfg:=⟨q,v,owners p c⟩
theorem stack_calls (q:Phase):stackCalls (machine q)≤4:=by cases q with
  | power p=>rw [machine,relocate_calls];exact PivotPowerEval.stack_calls p
  | cover p=>rw [machine,relocate_calls];exact PivotCoverageLoop.stack_calls p
  | done=>decide
theorem project_cover (p:PivotPowerEval.Bank→List Bool) (c:PivotCoverageLoop.Bank→List Bool)
    (hq:p .original=c queueBank)
    (hword:∀b:Bool,p (.miss (.wire (.word b)))=c (wordBank b))
    (hp:p powerResult=c powerBank):
    project coverLayout (owners p c)=c:=by
  funext b
  change List.map id _=_
  rw [List.map_id]
  by_cases h1:b=queueBank
  · subst b;exact hq
  · by_cases h2:b=wordBank false
    · subst b;exact hword false
    · by_cases h3:b=wordBank true
      · subst b;exact hword true
      · by_cases h4:b=powerBank
        · subst b;exact hp
        · simp [coverLayout,coverSlot,owners,h1,h2,h3,h4]
theorem powerStage (p p':PivotPowerEval.Bank→List Bool) (c:PivotCoverageLoop.Bank→List Bool) (n:ℕ)
    (h:Ticks (TM2.step PivotPowerEval.machine) n ⟨some (.copy (.read false)),none,p⟩ ⟨none,none,p'⟩):
    Ticks (TM2.step machine) n (cfg (some (.power (.copy (.read false)))) none p c)
      (cfg (some (.cover .next)) none p' c):=by
  have ha:Related powerLayout Phase.power (fun _=>.cover .next) ⟨some (.copy (.read false)),none,p⟩
    (cfg (some (.power (.copy (.read false)))) none p c):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next powerLayout Phase.power (fun _=>.cover .next) PivotPowerEval.machine machine (fun _=>rfl) h ha
  have he:t=owners p' c:=by
    funext b;cases b with
    | power b=>have H:=congrFun hp b;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | cover b=>exact hf _ (by intro k h;cases h)
  rw [he] at ht;exact ht

theorem coverStage (p:PivotPowerEval.Bank→List Bool) (c c':PivotCoverageLoop.Bank→List Bool) (n:ℕ)
    (hq:p .original=c queueBank) (hw:∀b:Bool,p (.miss (.wire (.word b)))=c (wordBank b)) (hp:p powerResult=c powerBank)
    (hq':p .original=c' queueBank) (hw':∀b:Bool,p (.miss (.wire (.word b)))=c' (wordBank b)) (hp':p powerResult=c' powerBank)
    (h:Ticks (TM2.step PivotCoverageLoop.machine) n ⟨some .next,none,c⟩ ⟨none,none,c'⟩):
    Ticks (TM2.step machine) n (cfg (some (.cover .next)) none p c) (cfg (some .done) none p c'):=by
  have ha:Related coverLayout Phase.cover (fun _=>.done) ⟨some .next,none,c⟩ (cfg (some (.cover .next)) none p c):=
    ⟨rfl,rfl,project_cover p c hq hw hp⟩
  obtain ⟨t,ht,hproj,hf⟩:=halt_to_next coverLayout Phase.cover (fun _=>.done) PivotCoverageLoop.machine machine (fun _=>rfl) h ha
  have H:=project_cover p c' hq' hw' hp'
  have he:t=owners p c':=by
    funext b
    by_cases hB:∃k,b=coverLayout.slot k
    · obtain ⟨k,rfl⟩:=hB
      have h1:=congrFun hproj k
      have h2:=congrFun H k
      change List.map id _=_ at h1 h2
      rw [List.map_id] at h1 h2
      exact h1.trans h2.symm
    · have hB':∀k,b≠coverLayout.slot k:=fun k h=>hB ⟨k,h⟩
      rw [hf b hB']
      cases b with
      | power b=>rfl
      | cover b=>
        by_cases hk:b=queueBank ∨ b=wordBank false ∨ b=wordBank true ∨ b=powerBank
        · simp [cfg,owners,hk]
        · exfalso;apply hB;refine ⟨b,?_⟩
          rcases not_or.mp hk with ⟨h1,hh⟩
          rcases not_or.mp hh with ⟨h2,hh⟩
          rcases not_or.mp hh with ⟨h3,h4⟩
          simp [coverLayout,coverSlot,h1,h2,h3,h4]
  rw [he] at ht;exact ht
theorem encoded_source_coverage {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (w s:ℕ)
    (hs:0<s) (h1:1<2^w) (hcap:s<2^w) (hpow:s^ms.length<2^w) (hfull:C*s^ms.length<2^w):
    let ws:=ms.map Bitmap.mask
    let queue:=TrialList.queueWire ws
    let words:=PivotMissEval.rawWords w s
    let flags:=List.replicate ms.length false
    let p:=PivotPowerEval.owners queue [] [] words [] (bits w 1).reverse []
    let p':=PivotPowerEval.owners queue [] [] words [] [] (bits w (s^ms.length))
    let c:=PivotCoverageLoop.owners (PivotCoverageLoop.sourceOwner ms U w s 0 [] (bits w 0) []) (bits w 1).reverse C []
    let c':=PivotCoverageLoop.owners (PivotCoverageLoop.sourceOwner ms U w s C [] (bits w (PivotInteger.coverageNum s U ms)) []) (bits w 1).reverse 0 []
    ∃n≤3*queue.length+4+ms.length*(5*C+7)+2+
      (flags.length*(2*w+4)+1+(PivotFactorWire.records words flags).length+3+
      flags.length*(20*w^2+21*w+9)+w+4)+1+
      (C*PivotCoverageLoop.stagePrice C ms.length queue.length w+2)+1,
      Ticks (TM2.step machine) n (cfg (some (.power (.copy (.read false)))) none p c)
        (cfg none none p' c'):=by
  intro ws queue words flags p p' c c'
  have hws:∀ x∈ws,x.length≤C:=by
    intro x hx
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
    simp [Bitmap.mask]
  obtain ⟨n,hn,hr⟩:=PivotPowerEval.encoded_power ws C w s hws hs h1 hcap (by simpa [ws] using hpow)
  simp only [ws,List.length_map] at hn hr
  obtain ⟨m,hm,ht⟩:=PivotCoverageLoop.encoded_coverage ms U w s hs h1 hcap hpow hfull
  have hp:=powerStage p p' c n hr
  have hc:=coverStage p' c c' m (by rfl) (by intro b;cases b <;> rfl) (by rfl)
    (by rfl) (by intro b;cases b <;> rfl) (by rfl) ht
  have hdone:TM2.step machine (cfg (some .done) none p' c')=some (cfg none none p' c'):=rfl
  change n≤3*queue.length+4+ms.length*(5*C+7)+2+
      (flags.length*(2*w+4)+1+(PivotFactorWire.records words flags).length+3+
      flags.length*(20*w^2+21*w+9)+w+4)+1 at hn
  change m≤C*PivotCoverageLoop.stagePrice C ms.length queue.length w+2 at hm
  exact ⟨n+m+1,by omega,ticks_join (ticks_join hp hc) (ticks_one hdone)⟩

end SharpSparseBases.Algorithm.Binary.PivotCoverageFromQueue
