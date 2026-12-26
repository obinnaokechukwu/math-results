module
public import SharpSparseBases.AlgorithmMachineTwoTemplateWords

/-! Actual six-owner H2 future-count template update. Decrement each
branch's unary factorial count and unary first cap by one physical pop,
then decrement its first marked binary query coordinate. All other
static template owners are exact and physically preserved. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTemplateUpdate
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoTemplateLower TwoCandidateCycle TwoCountJobs
inductive Bank | template (j:S) | saved deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | ell (b:Bool) | cap (b:Bool) | query (b:Bool) (p:TwoDegreePred.Phase) | done deriving DecidableEq,Fintype
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def slot (b:Bool):TwoDegreePred.Bank→Bank
  | .source=>.template (queryBank b) | .saved=>.saved
def layout (b:Bool):Layout TwoDegreePred.Alphabet Alphabet:=
  ⟨⟨slot b,by intro a c h;cases a <;> cases c <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def next (b:Bool):Phase:=if b then .done else .ell true
def machine:Phase→Stmt
  | .ell b=>.pop (.template (ellBank b)) (fun _ _=>none) (.goto fun _=>.cap b)
  | .cap b=>.pop (.template (capBank b)) (fun _ _=>none) (.goto fun _=>.query b .header)
  | .query b p=>relocate (layout b) (Phase.query b) (fun _=>next b) (TwoDegreePred.machine p)
  | .done=>.halt
def owners (s:S→List Bool):Bank→List Bool | .template j=>s j | .saved=>[]
def cfg (p:Phase) (s:S→List Bool):Cfg:=⟨some p,none,owners s⟩
def lower (b:Bool) (w l k:ℕ) (s:S→List Bool):S→List Bool:=
  Function.update (Function.update (Function.update s (ellBank b) (List.replicate l true))
    (capBank b) (OdometerInit.capsWire (l::tailCaps b k))) (queryBank b) (AddressPair.degreeSingle w (l::tailCaps b k))
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | query b p=>rw [machine,relocate_calls];exact TwoDegreePred.stack_calls p
  | ell b | cap b=>cases b <;> decide
  | done=>decide

theorem distinct (a b:Bool):
    ellBank a≠capBank b ∧ ellBank a≠queryBank b ∧ capBank a≠queryBank b:=by
  cases a <;> cases b <;> decide
theorem sideDistinct:
    ellBank false≠ellBank true ∧ capBank false≠capBank true ∧ queryBank false≠queryBank true:=by decide

set_option linter.unusedSimpArgs false in
theorem one_side (b:Bool) (w l k:ℕ) (s:S→List Bool) (hfit:l+1<2^w)
    (he:s (ellBank b)=List.replicate (l+1) true)
    (hc:s (capBank b)=OdometerInit.capsWire ((l+1)::tailCaps b k))
    (hq:s (queryBank b)=AddressPair.degreeSingle w ((l+1)::tailCaps b k)):
    ∃ t≤4*w+7,Ticks (TM2.step machine) t (cfg (.ell b) s) (cfg (next b) (lower b w l k s)):=by
  let s1:=Function.update s (ellBank b) (List.replicate l true)
  let s2:=Function.update s1 (capBank b) (OdometerInit.capsWire (l::tailCaps b k))
  have h1:TM2.step machine (cfg (.ell b) s)=some (cfg (.cap b) s1):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,he,List.replicate_succ]
    funext j;cases j with
    | template j=>by_cases hj:j=ellBank b <;> simp [s1,owners,Function.update,hj,he,List.replicate_succ]
    | saved=>rfl
  have hcap:s1 (capBank b)=true::OdometerInit.capsWire (l::tailCaps b k):=by
    unfold s1;rw [Function.update_of_ne (distinct b b).1.symm,hc]
    simp [OdometerInit.capsWire,OdometerInit.capRecord,List.replicate_succ]
  have h2:TM2.step machine (cfg (.cap b) s1)=some (cfg (.query b .header) s2):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,hcap]
    funext j;cases j with
    | template j=>by_cases hj:j=capBank b <;> simp [s2,owners,Function.update,hj,hcap]
    | saved=>rfl
  have hquery:s2 (queryBank b)=AddressPair.degreeSingle w ((l+1)::tailCaps b k):=by
    unfold s2 s1;rw [Function.update_of_ne (distinct b b).2.2.symm,Function.update_of_ne (distinct b b).2.1.symm,hq]
  obtain ⟨t,ht,h⟩:=TwoDegreePred.encoded w (l+1) (tailCaps b k) (by omega) hfit
  have hrel:Related (layout b) (Phase.query b) (fun _=>next b)
    (TwoDegreePred.input w (l+1) (tailCaps b k)) (cfg (.query b .header) s2):=by
    refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,layout,slot,cfg,owners,TwoDegreePred.input,TwoDegreePred.cfg,TwoDegreePred.owners,hquery]
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next (layout b) (Phase.query b) (fun _=>next b) TwoDegreePred.machine machine (fun _=>rfl) h hrel
  have he:u=owners (lower b w l k s):=by
    funext j;cases j with
    | template j=>
      by_cases hj:j=queryBank b
      · subst j;have h:=congrFun hp TwoDegreePred.Bank.source
        change (u (.template (queryBank b))).map id=_ at h
        rw [List.map_id] at h
        change u (.template (queryBank b))=_
        rw [owners,lower,Function.update_self]
        simpa [TwoDegreePred.output,TwoDegreePred.owners] using h
      · rw [huf (.template j) (by intro k e;cases k with | source=>exact hj (Bank.template.inj e) | saved=>cases e)]
        simp [cfg,owners,lower,Function.update_of_ne hj,s2,s1]
    | saved=>have h:=congrFun hp TwoDegreePred.Bank.saved;change (u .saved).map id=[] at h;rw [List.map_id] at h;exact h
  subst u
  refine ⟨2+t,by omega,ticks_join (ticks_join (ticks_one h1) (ticks_one h2)) hu⟩

end SharpSparseBases.Algorithm.Binary.TwoTemplateUpdate
