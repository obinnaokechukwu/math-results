module
public import SharpSparseBases.AlgorithmMachineGridPowerZero
public import SharpSparseBases.AlgorithmMachineGridInitCommand
public import SharpSparseBases.AlgorithmMachineWordCompare
public import SharpSparseBases.AlgorithmMachineUnaryBinary
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRootMachine
open Turing ConditionalTM2 StackLinker
inductive Extra | n | one | cmpL | cmpR | incCount | incWork deriving DecidableEq,Fintype,Repr
abbrev Host:=FixedPower.Bank⊕Extra
abbrev Bank:=GridInitCommand.Bank Host
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
def factor:Host:=.inl (.inl .factor)
def pow:Host:=.inl FixedPower.result
def count:Bank:=.inl (.inl FixedPower.count)
def copyCmd (p:Bool):GridInitCommand.Command Host:=
  ⟨.inr .one,if p then pow else factor,by cases p <;> decide,.copy⟩
def powerLayout:Layout FixedPower.Alphabet Alphabet:=⟨⟨fun k=>.inl (.inl k),by intro x y h;exact Sum.inl.inj (Sum.inl.inj h)⟩,fun _=>Equiv.refl Bool⟩
def cmpSlot:WordCompare.Bank→Bank
  | .left=>.inl pow
  | .right=>.inl (.inr .n)
  | .saveLeft=>.inl (.inr .cmpL)
  | .saveRight=>.inl (.inr .cmpR)
def cmpLayout:Layout WordCompare.Alphabet Alphabet:=⟨⟨cmpSlot,by decide⟩,fun _=>Equiv.refl Bool⟩
def incSlot:UnaryBinary.Bank→Bank
  | .count=>.inl (.inr .incCount)
  | .word=>.inl factor
  | .work=>.inl (.inr .incWork)
def incLayout:Layout UnaryBinary.Alphabet Alphabet:=⟨⟨incSlot,by decide⟩,fun _=>Equiv.refl Bool⟩
inductive Phase
  | copy (p:Bool) (q:GridInitCommand.Phase)
  | tokens
  | power (q:FixedPower.Phase)
  | compare (q:WordCompare.Phase)
  | retire (ok:Bool)
  | increment (q:UnaryBinary.Phase)
  | done
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def copyLayout:Layout (GridInitCommand.Alphabet (H:=Host)) Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def copyNext (p:Bool):Phase:=if p then .tokens else .copy true (.copy .take)
def pushCount : ℕ→Stmt→Stmt
  | 0,s=>s
  | n+1,s=>.push count (fun _=>false) (pushCount n s)
def machine (k:ℕ):Phase→Stmt
  | .copy p q=>relocate copyLayout (.copy p) (fun _=>copyNext p) (GridInitCommand.machine (copyCmd p) q)
  | .tokens=>pushCount k (.goto fun _=>.power .initial)
  | .power q=>relocate powerLayout .power (fun _=>.compare (.left false)) (FixedPower.machine q)
  | .compare q=>relocate cmpLayout .compare (fun r=>.retire (r.getD false)) (WordCompare.machine q)
  | .retire ok=>.pop (.inl pow) (fun _ x=>x) (.branch Option.isSome (.goto fun _=>.retire ok)
      (if ok then .goto fun _=>.done else .push (.inl (.inr .incCount)) (fun _=>false) (.goto fun _=>.increment .next)))
  | .increment q=>relocate incLayout .increment (fun _=>.copy true (.copy .take)) (UnaryBinary.machine q)
  | .done=>.halt
def words (n one x p c inc:List Bool):Host→List Bool
  | .inl k=>FixedPower.owners [] x [] c p k
  | .inr .n=>n
  | .inr .one=>one
  | .inr .incCount=>inc
  | _=>[]
def cfg (p:Option Phase) (r:Reg) (n one x v c inc:List Bool):Cfg:=⟨p,r,GridInitCommand.owners (words n one x v c inc)⟩
def frame (w N x:ℕ) (p:Option ℕ) (c t:ℕ):Bank→List Bool:=
  GridInitCommand.owners (words (bits w N) (bits w 1) (bits w x) (p.elim [] (bits w)) (List.replicate c false) (List.replicate t false))
theorem liftExact {K P:Type} [DecidableEq K] (k:ℕ) (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Reg→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Reg) (code:∀p,machine k (tag p)=relocate e tag finish (child p))
    {t:ℕ} {u:TM2.Cfg (fun _:K=>Bool) P Reg} {v:Reg} {s:K→List Bool}
    (h:Ticks (TM2.step child) t u ⟨none,v,s⟩) {q:P} {a b:Bank→List Bool}
    (ha:Related e tag finish u ⟨some (tag q),u.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀i,j≠e.slot i)→b j=a j):
    Ticks (TM2.step (machine k)) t ⟨some (tag q),u.var,a⟩ ⟨some (finish v),v,b⟩:=by
  obtain ⟨z,hz,hrel,hfr⟩:=relocate_run e tag finish child (machine k) code h ha
  rcases z with ⟨p,r,stk⟩
  obtain ⟨hp,hr,hpr⟩:=hrel
  change p=some (finish v) at hp;change r=v at hr;subst p;subst r
  have he:stk=b:=by
    classical
    funext j;by_cases hh:∃i,e.slot i=j
    · obtain ⟨i,rfl⟩:=hh
      have h₁:=congrFun hpr i
      have h₂:=congrFun hb i
      change (stk (e.slot i)).map (e.symbols i).symm=s i at h₁
      change (b (e.slot i)).map (e.symbols i).symm=s i at h₂
      have hh:=congrArg (List.map (e.symbols i)) (h₁.trans h₂.symm)
      simpa [List.map_map,Function.comp_def] using hh
    · have hn:∀i,j≠e.slot i:=fun i hi=>hh ⟨i,hi.symm⟩
      exact (hfr j hn).trans (hf j hn).symm
  rw [he] at hz;exact hz
end SharpSparseBases.Algorithm.Binary.GridRootMachine
