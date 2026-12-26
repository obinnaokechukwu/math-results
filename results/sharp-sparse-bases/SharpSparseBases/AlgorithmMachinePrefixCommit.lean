module
public import SharpSparseBases.AlgorithmMachinePrefixRankAppend
public import SharpSparseBases.AlgorithmMachineRawArgmaxTape

/-! Physically commit the winning raw Argmax token to the persistent
source prefix. The same actual token owner is consumed by rank append;
the winning score words are physically retired. All other Argmax
workspace/denominator/zero-template owners are kept by the frame. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PrefixCommit
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option synthInstance.maxSize 1000
inductive Bank | argmax (b:RawArgmax.Bank) | pre | temp deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | append (free:Bool) (p:PrefixRankAppend.Phase) | clear (free sign:Bool) | done
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def appendSlot (free:Bool):PrefixRankAppend.Bank→Bank
  | .pre=>.pre | .temp=>.temp | .rank=>.argmax (.token (!free))
def layout (free:Bool):Layout PrefixRankAppend.Alphabet Alphabet :=
  ⟨⟨appendSlot free,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def scoreSlot (free sign:Bool):Bank:=.argmax (RawArgmax.scoreBank (!free) sign)
def go (p:Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
  | .append f p=>relocate (layout f) (Phase.append f) (fun _=>.clear f true) (PrefixRankAppend.machine p)
  | .clear f s=>.pop (scoreSlot f s) (fun _ x=>x)
      (.branch Option.isSome (go (.clear f s)) (go (if s then .clear f false else .done)))
  | .done=>.halt
def owners (raw:RawArgmax.Bank→List Bool) (pre tmp:List Bool):∀ k:Bank,List (Alphabet k)
  | .argmax b=>raw b | .pre=>pre | .temp=>tmp
def active (p:Phase) (r:Register) (s:∀ k:Bank,List (Alphabet k)):Cfg:=⟨some p,r,s⟩
def rawOwners (free:Bool) (w:ℕ) (ds:List ℕ) (p n tok:List Bool):RawArgmax.Bank→List Bool :=
  RawArgmax.paired free (bits w 0) (MultiplierProduct.wire w ds) [] [] [] p n [] tok
def input (free:Bool) (w:ℕ) (ds:List ℕ) (p n j:ℕ) (pre:List ℕ):Cfg:=
  active (.append free (.reverse .move)) (some free)
    (owners (rawOwners free w ds (bits w p) (bits w n) (List.replicate j false)) (PrefixRankAppend.wire pre) [])
def output (free:Bool) (w:ℕ) (ds:List ℕ) (pre:List ℕ):Cfg:=
  ⟨none,none,owners (rawOwners free w ds [] [] []) (PrefixRankAppend.wire pre) []⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by
  cases p with
  | append f p=>rw [machine,relocate_calls];exact PrefixRankAppend.stack_calls p
  | _=>decide +revert
theorem raw_append_project (free:Bool) (w:ℕ) (ds:List ℕ) (p n j:ℕ) (pre:List ℕ):
    project (layout free) (input free w ds p n j pre).stk=(PrefixRankAppend.input pre j (some free)).stk := by
  funext k
  change List.map id ((input free w ds p n j pre).stk (appendSlot free k))=_
  simp only [List.map_id_fun,id_eq]
  cases free <;> cases k <;> rfl
theorem append_stage (free:Bool) (w:ℕ) (ds:List ℕ) (p n j:ℕ) (pre:List ℕ):
    Ticks (TM2.step machine) (2*(PrefixRankAppend.wire pre).length+j+9)
      (input free w ds p n j pre)
      (active (.clear free true) none
        (owners (rawOwners free w ds (bits w p) (bits w n) []) (PrefixRankAppend.wire (pre++[j])) [])) := by
  have hr:Related (layout free) (Phase.append free) (fun _=>.clear free true)
      (PrefixRankAppend.input pre j (some free)) (input free w ds p n j pre):=
    ⟨rfl,rfl,raw_append_project free w ds p n j pre⟩
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (layout free) (Phase.append free) (fun _=>.clear free true)
    PrefixRankAppend.machine machine (fun _=>rfl) (PrefixRankAppend.encoded pre j (some free)) hr
  have he:u=owners (rawOwners free w ds (bits w p) (bits w n) []) (PrefixRankAppend.wire (pre++[j])) []:=by
    funext k
    cases k with
    | pre=>
      have h:=congrFun hp PrefixRankAppend.Bank.pre
      change (u .pre).map id=PrefixRankAppend.wire (pre++[j]) at h
      simpa only [List.map_id_fun,id_eq,owners] using h
    | temp=>
      have h:=congrFun hp PrefixRankAppend.Bank.temp
      change (u .temp).map id=[] at h
      simpa only [List.map_id_fun,id_eq,owners] using h
    | argmax b=>
      by_cases hb:b=RawArgmax.Bank.token (!free)
      · subst b
        have h:=congrFun hp PrefixRankAppend.Bank.rank
        change (u (.argmax (.token (!free)))).map id=[] at h
        cases free
        · change u (.argmax (.token true))=[]
          change (u (.argmax (.token true))).map id=[] at h
          rwa [List.map_id_fun] at h
        · change u (.argmax (.token false))=[]
          change (u (.argmax (.token false))).map id=[] at h
          rwa [List.map_id_fun] at h
      · rw [hf _ (by intro a e;cases a with
          | rank=>exact hb (Bank.argmax.inj e)
          | pre=>cases e
          | temp=>cases e)]
        cases free <;> cases b with
        | token v=>cases v <;> first | rfl | exact False.elim (hb rfl)
        | _=>rfl
  rw [he] at hu
  exact hu
set_option linter.unusedSimpArgs false in
theorem clear_stage (f s:Bool) (u:∀ k:Bank,List (Alphabet k)) (r:Register):
    Ticks (TM2.step machine) ((u (scoreSlot f s)).length+1) (active (.clear f s) r u)
      (active (if s then .clear f false else .done) none (Function.update u (scoreSlot f s) [])) := by
  generalize hL:u (scoreSlot f s)=L
  induction L generalizing u r with
  | nil=>
    have he:Function.update u (scoreSlot f s) []=u:=by
      funext k
      by_cases h:k=scoreSlot f s
      · subst k;simp [hL]
      · exact Function.update_of_ne h _ _
    rw [he]
    exact ticks_one (by simp [machine,active,go,TM2.step,TM2.stepAux,hL])
  | cons x xs ih=>
    have h₁:TM2.step machine (active (.clear f s) r u)=
      some (active (.clear f s) (some x) (Function.update u (scoreSlot f s) xs)):=by
      simp [machine,active,go,TM2.step,TM2.stepAux,hL]
    have h₂:=ih (Function.update u (scoreSlot f s) xs) (some x) (by simp)
    simpa [Function.update_idem] using Ticks.cons h₁ h₂
theorem encoded (free:Bool) (w:ℕ) (ds:List ℕ) (p n j:ℕ) (pre:List ℕ):
    Ticks (TM2.step machine) (2*(PrefixRankAppend.wire pre).length+j+2*w+12)
      (input free w ds p n j pre) (output free w ds (pre++[j])) := by
  let s:=owners (rawOwners free w ds (bits w p) (bits w n) []) (PrefixRankAppend.wire (pre++[j])) []
  let t:=owners (rawOwners free w ds [] (bits w n) []) (PrefixRankAppend.wire (pre++[j])) []
  let u:=owners (rawOwners free w ds [] [] []) (PrefixRankAppend.wire (pre++[j])) []
  have h₁:=append_stage free w ds p n j pre
  have h₂:=clear_stage free true s none
  have h₃:=clear_stage free false t none
  have hlen₁:(s (scoreSlot free true)).length=w:=by cases free <;> exact bits_length _ _
  have hlen₂:(t (scoreSlot free false)).length=w:=by cases free <;> exact bits_length _ _
  have he₁:Function.update s (scoreSlot free true) []=t:=by
    funext k
    cases free <;> cases k with
    | argmax b=>cases b with
      | cmp c=>cases c with
        | arg o=>cases o <;> rfl
        | _=>rfl
      | token b=>cases b <;> rfl
      | _=>rfl
    | _=>rfl
  have he₂:Function.update t (scoreSlot free false) []=u:=by
    funext k
    cases free <;> cases k with
    | argmax b=>cases b with
      | cmp c=>cases c with
        | arg o=>cases o <;> rfl
        | _=>rfl
      | token b=>cases b <;> rfl
      | _=>rfl
    | _=>rfl
  rw [hlen₁,he₁] at h₂
  rw [hlen₂,he₂] at h₃
  have h₄:TM2.step machine (active .done none u)=some (output free w ds (pre++[j])):=rfl
  have h:=ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄)
  convert h using 1;omega

end SharpSparseBases.Algorithm.Binary.PrefixCommit
