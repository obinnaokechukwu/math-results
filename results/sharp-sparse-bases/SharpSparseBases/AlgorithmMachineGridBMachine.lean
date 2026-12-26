module
public import SharpSparseBases.AlgorithmMachineGridRootScan
public import SharpSparseBases.AlgorithmMachineBinaryUnaryCount
public import SharpSparseBases.AlgorithmMachineUnaryFloorDiv
public import SharpSparseBases.AlgorithmMachineReverseMove
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridBMachine
open Turing ConditionalTM2 StackLinker
inductive Extra | total | zero | reverse | decodeWork | convertWork deriving DecidableEq,Fintype,Repr
inductive Host
  | root (k:GridRootMachine.Bank)
  | div (k:UnaryFloorDiv.Bank)
  | power (k:FixedPower.Bank)
  | ext (k:Extra)
deriving DecidableEq,Fintype
abbrev Bank:=GridInitCommand.Bank Host
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
def rootWord:Host:=.root (.inl GridRootMachine.factor)
def Nword:Host:=.root (.inl (.inr .n))
def oneWord:Host:=.root (.inl (.inr .one))
def Bword:Host:=.power FixedPower.result
def baseWord:Host:=.power (.inl .factor)
def rootLayout:Layout GridRootMachine.Alphabet Alphabet:=⟨⟨fun k=>.inl (.root k),by intro x y h;exact Host.root.inj (Sum.inl.inj h)⟩,fun _=>Equiv.refl Bool⟩
def reverseSlot:ReverseMove.Bank→Bank
  | .word=>.inl rootWord
  | .out=>.inl (.ext .reverse)
def reverseLayout:Layout ReverseMove.Alphabet Alphabet:=⟨⟨reverseSlot,by decide⟩,fun _=>Equiv.refl Bool⟩
def decodeSlot:BinaryUnaryCount.Bank→Bank
  | .word=>.inl (.ext .reverse)
  | .count=>.inl (.div .divisor)
  | .work=>.inl (.ext .decodeWork)
def decodeLayout:Layout BinaryUnaryCount.Alphabet Alphabet:=⟨⟨decodeSlot,by decide⟩,fun _=>Equiv.refl Bool⟩
def divLayout:Layout UnaryFloorDiv.Alphabet Alphabet:=⟨⟨fun k=>.inl (.div k),by intro x y h;exact Host.div.inj (Sum.inl.inj h)⟩,fun _=>Equiv.refl Bool⟩
def convertSlot:UnaryBinary.Bank→Bank
  | .count=>.inl (.div .out)
  | .word=>.inl baseWord
  | .work=>.inl (.ext .convertWork)
def convertLayout:Layout UnaryBinary.Alphabet Alphabet:=⟨⟨convertSlot,by decide⟩,fun _=>Equiv.refl Bool⟩
def powerLayout:Layout FixedPower.Alphabet Alphabet:=⟨⟨fun k=>.inl (.power k),by intro x y h;exact Host.power.inj (Sum.inl.inj h)⟩,fun _=>Equiv.refl Bool⟩
inductive Copy | T | zero | one deriving DecidableEq,Fintype,Repr
def cmd:Copy→GridInitCommand.Command Host
  | .T=>⟨.ext .total,.div .numerator,by decide,.copy⟩
  | .zero=>⟨.ext .zero,baseWord,by decide,.copy⟩
  | .one=>⟨oneWord,Bword,by decide,.copy⟩
def copyLayout:Layout (GridInitCommand.Alphabet (H:=Host)) Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
inductive Phase
  | root (q:GridRootMachine.Phase)
  | shift
  | reverse (q:ReverseMove.Phase)
  | decode (q:BinaryUnaryCount.Phase)
  | copy (c:Copy) (q:GridInitCommand.Phase)
  | divide (q:UnaryFloorDiv.Phase)
  | convert (q:UnaryBinary.Phase)
  | tokens
  | power (q:FixedPower.Phase)
  | done
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def copyNext:Copy→Phase
  | .T=>.divide .start
  | .zero=>.convert .next
  | .one=>.tokens
def pushCount : ℕ→Stmt→Stmt
  | 0,s=>s
  | n+1,s=>.push (.inl (.power FixedPower.count)) (fun _=>false) (pushCount n s)
def machine (k a:ℕ):Phase→Stmt
  | .root q=>relocate rootLayout .root (fun _=>.shift) (GridRootMachine.machine k q)
  | .shift=>.push (.inl rootWord) (fun _=>false) (.goto fun _=>.reverse .move)
  | .reverse q=>relocate reverseLayout .reverse (fun _=>.decode .next) (ReverseMove.machine q)
  | .decode q=>relocate decodeLayout .decode (fun _=>.copy .T (.copy .take)) (BinaryUnaryCount.machine q)
  | .copy c q=>relocate copyLayout (.copy c) (fun _=>copyNext c) (GridInitCommand.machine (cmd c) q)
  | .divide q=>relocate divLayout .divide (fun _=>.copy .zero (.copy .take)) (UnaryFloorDiv.machine q)
  | .convert q=>relocate convertLayout .convert (fun _=>.copy .one (.copy .take)) (UnaryBinary.machine q)
  | .tokens=>pushCount a (.goto fun _=>.power .initial)
  | .power q=>relocate powerLayout .power (fun _=>.done) (FixedPower.machine q)
  | .done=>.halt
def words (r:GridRootMachine.Bank→List Bool) (a b q:ℕ) (p:FixedPower.Bank→List Bool) (T z rev:List Bool):Host→List Bool
  | .root k=>r k
  | .div k=>UnaryFloorDiv.owners a b 0 q k
  | .power k=>p k
  | .ext .total=>T
  | .ext .zero=>z
  | .ext .reverse=>rev
  | _=>[]
def cfg (p:Option Phase) (r:Reg) (s:Host→List Bool):Cfg:=⟨p,r,GridInitCommand.owners s⟩
def powFrame (x y c:List Bool):FixedPower.Bank→List Bool:=FixedPower.owners [] x [] c y
def rootFrame (n one root:List Bool):GridRootMachine.Bank→List Bool:=GridInitCommand.owners (GridRootMachine.words n one root [] [] [])
theorem liftExact {K P:Type} [DecidableEq K] (k a:ℕ) (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Reg→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Reg) (code:∀p,machine k a (tag p)=relocate e tag finish (child p))
    {t:ℕ} {u:TM2.Cfg (fun _:K=>Bool) P Reg} {v:Reg} {s:K→List Bool}
    (h:Ticks (TM2.step child) t u ⟨none,v,s⟩) {q:P} {x y:Bank→List Bool}
    (ha:Related e tag finish u ⟨some (tag q),u.var,x⟩) (hb:project e y=s) (hf:∀j,(∀i,j≠e.slot i)→y j=x j):
    Ticks (TM2.step (machine k a)) t ⟨some (tag q),u.var,x⟩ ⟨some (finish v),v,y⟩:=by
  obtain ⟨z,hz,hrel,hfr⟩:=relocate_run e tag finish child (machine k a) code h ha
  rcases z with ⟨p,r,stk⟩
  obtain ⟨hp,hr,hpr⟩:=hrel
  change p=some (finish v) at hp;change r=v at hr;subst p;subst r
  have he:stk=y:=by
    classical
    funext j;by_cases hh:∃i,e.slot i=j
    · obtain ⟨i,rfl⟩:=hh
      have h₁:=congrFun hpr i
      have h₂:=congrFun hb i
      change (stk (e.slot i)).map (e.symbols i).symm=s i at h₁
      change (y (e.slot i)).map (e.symbols i).symm=s i at h₂
      have hh:=congrArg (List.map (e.symbols i)) (h₁.trans h₂.symm)
      simpa [List.map_map,Function.comp_def] using hh
    · have hn:∀i,j≠e.slot i:=fun i hi=>hh ⟨i,hi.symm⟩
      exact (hfr j hn).trans (hf j hn).symm
  rw [he] at hz;exact hz
end SharpSparseBases.Algorithm.Binary.GridBMachine
