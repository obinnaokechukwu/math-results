module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixFlagsSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixGuarded
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open DescriptorPrefixInput
abbrev CBank:=DescriptorPrefixPreparedRun.Bank
abbrev Bank:=Option CBank
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | start | scanJ (jp:Bool) (p:WordNonzero.Phase) | resetCommon (jp jnz:Bool)
  | scanCommon (jp jnz:Bool) (p:WordNonzero.Phase) | resetPrefix (jp jnz nz:Bool)
  | prefix (jp jnz nz:Bool) (p:DescriptorPrefixPreparedRun.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
noncomputable def wordKey (common:Bool):Bank:=.some (.source (sources (if common then .common else .jmag)))
noncomputable def scanSlot (common:Bool):WordNonzero.Bank→Bank
 | .word=>wordKey common | .saved=>none
noncomputable def scanLayout (common:Bool):Layout WordNonzero.Alphabet Alphabet:=
  ⟨⟨scanSlot common,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def prefixLayout:Layout DescriptorPrefixPreparedRun.Alphabet Alphabet:=
  ⟨⟨some,fun _ _ h=>Option.some.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
 | .start=>.branch (fun r=>r.getD false)
      (.load (fun _=>none) (.goto fun _=>.scanJ true (.scan false)))
      (.load (fun _=>none) (.goto fun _=>.scanJ false (.scan false)))
 | .scanJ jp p=>relocate (scanLayout false) (Phase.scanJ jp) (fun r=>.resetCommon jp (r.getD false)) (WordNonzero.machine p)
 | .resetCommon jp jnz=>.load (fun _=>none) (.goto fun _=>.scanCommon jp jnz (.scan false))
 | .scanCommon jp jnz p=>relocate (scanLayout true) (Phase.scanCommon jp jnz)
     (fun r=>.resetPrefix jp jnz (r.getD false)) (WordNonzero.machine p)
 | .resetPrefix jp jnz nz=>.load (fun _=>none) (.goto fun _=>.prefix jp jnz nz (.fan fanStart))
 | .prefix jp jnz nz p=>if jp && jnz && nz then relocate prefixLayout (Phase.prefix jp jnz nz) (fun _=>.done)
      (DescriptorPrefixPreparedRun.machine nz jp jnz (!jp||!jnz) true p) else .load (fun _=>some false) .halt
 | .done=>.load (fun _=>some true) .halt
def owners (s:CBank→List Bool):Bank→List Bool | some b=>s b | none=>[]
def cfg (p:Option Phase) (r:Register) (s:CBank→List Bool):Cfg:=⟨p,r,owners s⟩
theorem scan_run (common:Bool) (s:CBank→List Bool) (word:List Bool)
    (hword:owners s (wordKey common)=word)
    (tag:WordNonzero.Phase→Phase) (finish:Register→Phase)
    (hcode:∀ p,machine (tag p)=relocate (scanLayout common) tag finish (WordNonzero.machine p)):
    Ticks (TM2.step machine) (2*word.length+3)
      (cfg (some (tag (.scan false))) none s) (cfg (some (finish (some (word.any id)))) (some (word.any id)) s):=by
  have hr:Related (scanLayout common) tag finish (WordNonzero.cfg (some (.scan false)) none word [])
      (cfg (some (tag (.scan false))) none s):=by
    refine ⟨rfl,rfl,?_⟩
    funext b
    cases b with
    | word=>change (owners s (wordKey common)).map id=word;simpa using hword
    | saved=>rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (scanLayout common) tag finish WordNonzero.machine machine hcode
    (WordNonzero.encoded word none) hr
  have he:u=owners s:=by
    funext b
    by_cases h:b=wordKey common
    · subst b;have e:=congrFun hp WordNonzero.Bank.word;change (u (wordKey common)).map id=word at e;simpa [hword] using e
    · cases b with
      | none=>have e:=congrFun hp WordNonzero.Bank.saved;change (u none).map id=[] at e;simpa [owners] using e
      | some b=>
        apply hf;intro q
        cases q with
        | word=>exact h
        | saved=>change some b≠none;simp
  rw [he] at hu;exact hu
theorem flags_run (s:CBank→List Bool) (jp:Bool) (J K:List Bool)
    (hj:owners s (wordKey false)=J) (hk:owners s (wordKey true)=K):
    Ticks (TM2.step machine) (2*J.length+2*K.length+9)
      (cfg (some .start) (some jp) s)
      (cfg (some (.prefix jp (J.any id) (K.any id) (.fan fanStart))) none s):=by
  have h0:TM2.step machine (cfg (some .start) (some jp) s)=some (cfg (some (.scanJ jp (.scan false))) none s):=by cases jp <;> rfl
  have h1:=scan_run false s J hj (Phase.scanJ jp) (fun r=>.resetCommon jp (r.getD false)) (fun _=>rfl)
  have h2:TM2.step machine (cfg (some (.resetCommon jp (J.any id))) (some (J.any id)) s)=
      some (cfg (some (.scanCommon jp (J.any id) (.scan false))) none s):=rfl
  have h3:=scan_run true s K hk (Phase.scanCommon jp (J.any id)) (fun r=>.resetPrefix jp (J.any id) (r.getD false)) (fun _=>rfl)
  have h4:TM2.step machine (cfg (some (.resetPrefix jp (J.any id) (K.any id))) (some (K.any id)) s)=
      some (cfg (some (.prefix jp (J.any id) (K.any id) (.fan fanStart))) none s):=rfl
  have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h0) h1) (ticks_one h2)) h3) (ticks_one h4)
  convert h using 1;omega
theorem prefix_run (jp jnz nz:Bool) (s t:CBank→List Bool) (n:ℕ)
    (hguard:(jp && jnz && nz) = true)
    (h:Ticks (TM2.step (DescriptorPrefixPreparedRun.machine nz jp jnz (!jp||!jnz) true)) n
      ⟨some (.fan fanStart),none,s⟩ ⟨none,none,t⟩):
    Ticks (TM2.step machine) (n+1) (cfg (some (.prefix jp jnz nz (.fan fanStart))) none s) (cfg none (some true) t):=by
  have hr:Related prefixLayout (Phase.prefix jp jnz nz) (fun _=>.done)
    ⟨some (.fan fanStart),none,s⟩ (cfg (some (.prefix jp jnz nz (.fan fanStart))) none s):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change (s b).map id=s b;simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next prefixLayout (Phase.prefix jp jnz nz) (fun _=>.done)
    (DescriptorPrefixPreparedRun.machine nz jp jnz (!jp||!jnz) true) machine (fun _=>by rw [machine,ite_eq_left hguard]) h hr
  have he:u=owners t:=by
    funext b;cases b with
    | none=>apply hf;intro q;change none≠some q;simp
    | some b=>have e:=congrFun hp b;change (u (some b)).map id=t b at e;simpa [owners] using e
  rw [he] at hu
  exact ticks_join hu (ticks_one (by rfl))
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixGuarded
