module
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionQueueBound
public import SharpSparseBases.AlgorithmMachineSampleClassPark
public import SharpSparseBases.AlgorithmMachineSampleMultiplicity
public import SharpSparseBases.AlgorithmMachineSampleShapeWords
public import SharpSparseBases.AlgorithmMachineSampleRestrictedIncidence
public import SharpSparseBases.AlgorithmMachineGridNumericGuard
import Mathlib.Tactic
/-! A literal weighted (v,b) group attempt. All stage layouts share the
actual protected raw input, computed class, normalized shapes, residual
restriction, numeric scalars and prior queue, never a duplicate bank. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
noncomputable section
inductive Source (d:ℕ)
 | axis (i:Fin (d+2)) | radix (i:Fin (d+2)) | count (i:Fin d) | level | residualCount | A | Nbits | unit | zero | zeroCount | incidence | residual | C
 deriving DecidableEq,Fintype
abbrev a (d:ℕ):=GridPrep.sampleA d
inductive Bank (d:ℕ)
 | source (k:Source d) | queue
 | classPart (k:SampleClassPark.Bank d)
 | multiplicity (k:SampleMultiplicity.Bank)
 | shape (k:SampleShapeWords.Bank d)
 | restricted (k:SampleRestrictedIncidence.Bank)
 | numeric (k:GridNumericGuard.Bank d)
 | group (k:WeightedGroupProvision.Bank d (a d))
 deriving DecidableEq,Fintype
abbrev Alphabet {d:ℕ} (_:Bank d):=Bool
def clsSlot {d:ℕ}:SampleClassPark.Bank d→Bank d
 | .guard (.cls (.axis i))=>.source (.axis i.rev)
 | .guard (.cls (.radix i))=>.source (.radix i.rev)
 | .guard (.cls .unit)=>.source .unit
 | .guard (.cls (.static .incidence))=>.source .incidence
 | .guard (.cls (.static .residual))=>.source .residual
 | .guard (.cls (.static .zeroNum))=>.source .zero
 | .guard (.cls (.static .zeroCount))=>.source .zeroCount
 | .guard (.cls .target)=>.source .level
 | j=>.classPart j
def clsBack {d:ℕ}:Bank d→SampleClassPark.Bank d
 | .source (.axis i)=>.guard (.cls (.axis i.rev))
 | .source (.radix i)=>.guard (.cls (.radix i.rev))
 | .source .unit=>.guard (.cls .unit)
 | .source .incidence=>.guard (.cls (.static .incidence))
 | .source .residual=>.guard (.cls (.static .residual))
 | .source .zero=>.guard (.cls (.static .zeroNum))
 | .source .zeroCount=>.guard (.cls (.static .zeroCount))
 | .source .level=>.guard (.cls .target)
 | .classPart j=>j
 | _=>.flag
theorem cls_left {d:ℕ}:Function.LeftInverse (clsBack (d:=d)) clsSlot:=by
  intro j
  cases j with
  | guard j=>cases j with
    | cls j=>cases j with
      | static j=>cases j <;> rfl
      | axis i=>simp [clsSlot,clsBack]
      | radix i=>simp [clsSlot,clsBack]
      | _=>rfl
    | saved=>rfl
  | flag=>rfl
def clsLayout (d:ℕ):Layout (SampleClassPark.Alphabet (d:=d)) (Alphabet (d:=d)):=
  ⟨⟨clsSlot,cls_left.injective⟩,fun _=>Equiv.refl Bool⟩
def multSlot {d:ℕ}:SampleMultiplicity.Bank→Bank d
 | .level=>.source .level | j=>.multiplicity j
def multBack {d:ℕ}:Bank d→SampleMultiplicity.Bank
 | .source .level=>.level | .multiplicity j=>j | _=>.out
theorem mult_left {d:ℕ}:Function.LeftInverse (multBack (d:=d)) multSlot:=by intro j;cases j <;> rfl
def multLayout (d:ℕ):Layout SampleMultiplicity.Alphabet (Alphabet (d:=d)):=
  ⟨⟨multSlot,mult_left.injective⟩,fun _=>Equiv.refl Bool⟩
def shapeSlot {d:ℕ}:SampleShapeWords.Bank d→Bank d
 | .src (.axis i)=>.source (.axis i)
 | .src (.count i)=>.source (.count i)
 | .src .residual=>.source .residualCount
 | j=>.shape j
def shapeBack {d:ℕ}:Bank d→SampleShapeWords.Bank d
 | .source (.axis i)=>.src (.axis i)
 | .source (.count i)=>.src (.count i)
 | .source .residualCount=>.src .residual
 | .shape j=>j
 | _=>.saved
theorem shape_left {d:ℕ}:Function.LeftInverse (shapeBack (d:=d)) shapeSlot:=by
  intro j;cases j with | src j=>cases j <;> rfl | _=>rfl
def shapeLayout (d:ℕ):Layout (SampleShapeWords.Alphabet d) (Alphabet (d:=d)):=
  ⟨⟨shapeSlot,shape_left.injective⟩,fun _=>Equiv.refl Bool⟩
def resSlot {d:ℕ}:SampleRestrictedIncidence.Bank→Bank d
 | .incidence=>.source .incidence | .residual=>.source .residual | j=>.restricted j
def resBack {d:ℕ}:Bank d→SampleRestrictedIncidence.Bank
 | .source .incidence=>.incidence | .source .residual=>.residual | .restricted j=>j | _=>.saved
theorem res_left {d:ℕ}:Function.LeftInverse (resBack (d:=d)) resSlot:=by intro j;cases j <;> rfl
def resLayout (d:ℕ):Layout SampleRestrictedIncidence.Alphabet (Alphabet (d:=d)):=
  ⟨⟨resSlot,res_left.injective⟩,fun _=>Equiv.refl Bool⟩
def numSlot {d:ℕ}:GridNumericGuard.Bank d→Bank d
 | .caps (.src .r)=>.source .residualCount
 | .caps (.src (.b i))=>.source (.count i)
 | .caps (.src .A)=>.source .A
 | .caps (.src .v)=>.source .level
 | .caps (.src .g)=>.multiplicity .out
 | .N=>.source .Nbits
 | .R=>.shape (.out (.axis 0))
 | .zero=>.source .zero
 | .one=>.source .unit
 | j=>.numeric j
def numBack {d:ℕ}:Bank d→GridNumericGuard.Bank d
 | .source .residualCount=>.caps (.src .r)
 | .source (.count i)=>.caps (.src (.b i))
 | .source .A=>.caps (.src .A)
 | .source .level=>.caps (.src .v)
 | .multiplicity .out=>.caps (.src .g)
 | .source .Nbits=>.N
 | .shape (.out (.axis _))=>.R
 | .source .zero=>.zero
 | .source .unit=>.one
 | .numeric j=>j
 | _=>.one
theorem num_left {d:ℕ}:Function.LeftInverse (numBack (d:=d)) numSlot:=by
  intro j;cases j with
  | caps j=>cases j with | src j=>cases j <;> rfl | _=>rfl
  | _=>rfl
def numLayout (d:ℕ):Layout (GridNumericGuard.Alphabet (d:=d)) (Alphabet (d:=d)):=
  ⟨⟨numSlot,num_left.injective⟩,fun _=>Equiv.refl Bool⟩
def denseKey (d:ℕ):SampleClassPark.Bank d:=.guard (.cls (ClassRawQuery.denseKey (d+2)))
def groupSlot {d:ℕ}:WeightedGroupProvision.Bank d (a d)→Bank d
 | .source (.axis i)=>.shape (.out (.axis i))
 | .source (.count i)=>.shape (.out (.count i))
 | .source .B=>.numeric GridNumericGuard.Bword
 | .source .RT=>.numeric GridNumericGuard.RTword
 | .source .zero=>.source .zero
 | .source .one=>.source .unit
 | .source .dense=>.classPart (denseKey d)
 | .source .incidence=>.restricted (.child .out)
 | .source .C=>.source .C
 | .source .quota=>.numeric (GridNumericGuard.quota d)
 | .source .residual=>.shape (.out .residual)
 | .source .mult=>.multiplicity .out
 | .group j=>if j=WeightedGroupProvision.queue then .queue else .group (.group j)
 | .work=>.group .work
def groupBack {d:ℕ}:Bank d→WeightedGroupProvision.Bank d (a d)
 | .shape (.out (.axis i))=>.source (.axis i)
 | .shape (.out (.count i))=>.source (.count i)
 | .shape (.out .residual)=>.source .residual
 | .numeric j=>if j=GridNumericGuard.Bword then .source .B else if j=GridNumericGuard.RTword then .source .RT else .source .quota
 | .source .zero=>.source .zero
 | .source .unit=>.source .one
 | .classPart _=>.source .dense
 | .restricted _=>.source .incidence
 | .source .C=>.source .C
 | .multiplicity _=>.source .mult
 | .queue=>.group WeightedGroupProvision.queue
 | .group j=>j
 | _=>.work
theorem B_ne_RT {d:ℕ}:GridNumericGuard.Bword (d:=d)≠GridNumericGuard.RTword:=by intro h;cases h
theorem quota_ne_B {d:ℕ}:GridNumericGuard.quota d≠GridNumericGuard.Bword:=by intro h;cases h
theorem quota_ne_RT {d:ℕ}:GridNumericGuard.quota d≠GridNumericGuard.RTword:=by intro h;cases h
theorem group_left {d:ℕ}:Function.LeftInverse (groupBack (d:=d)) groupSlot:=by
  intro j
  cases j with
  | source j=>cases j <;> simp [groupSlot,groupBack,B_ne_RT.symm,quota_ne_B,quota_ne_RT]
  | group j=>by_cases h:j=WeightedGroupProvision.queue <;> simp [groupSlot,groupBack,h]
  | work=>rfl
def groupLayout (d:ℕ):Layout (WeightedGroupProvision.Alphabet (d:=d) (a:=a d)) (Alphabet (d:=d)):=
  ⟨⟨groupSlot,group_left.injective⟩,fun _=>Equiv.refl Bool⟩
def keep {d:ℕ}:Bank d→Bool | .source _=>true | .queue=>true | _=>false
abbrev K (d:ℕ):=Fintype.card (FiniteDrain.Scratch (@keep d))
def identityLayout (d:ℕ):Layout (Alphabet (d:=d)) (Alphabet (d:=d)):=
  ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
inductive Phase (d:ℕ)
 | cls (p:SampleClassPark.Phase d)
 | classGuard
 | mult (p:SampleMultiplicity.Phase)
 | shape (p:SampleShapeWords.Phase d)
 | restricted (p:SampleRestrictedIncidence.Phase)
 | numeric (p:GridNumericGuard.Phase d)
 | quotaGuard
 | group (p:WeightedGroupProvision.Phase d (a d))
 | clear (p:FiniteDrain.Phase (K d))
 | done
abbrev Cfg d:=TM2.Cfg (Alphabet (d:=d)) (Phase d) (Option Bool)
abbrev Stmt d:=TM2.Stmt (Alphabet (d:=d)) (Phase d) (Option Bool)
def start (d:ℕ):Phase d:=.cls (.guard (.cls (.prep (.copy (.read true)))))
def clearStart (d:ℕ):Phase d:=.clear (FiniteDrain.start (K d))
def machine (d:ℕ):Phase d→Stmt d
 | .cls p=>relocate (clsLayout d) .cls (fun _=>.classGuard) (SampleClassPark.machine d p)
 | .classGuard=>.peek (.classPart .flag) (fun _ x=>x)
    (.branch (fun x=>x.getD false) (.load (fun _=>none) (.goto fun _=>.mult (.copy (.read false))))
      (.load (fun _=>none) (.goto fun _=>clearStart d)))
 | .mult p=>relocate (multLayout d) .mult (fun _=>.shape (SampleShapeWords.atCount d 0)) (SampleMultiplicity.machine p)
 | .shape p=>relocate (shapeLayout d) .shape (fun _=>.restricted (.copy false (.read false))) (SampleShapeWords.machine p)
 | .restricted p=>relocate (resLayout d) .restricted (fun _=>.numeric (.caps (.seed 0))) (SampleRestrictedIncidence.machine p)
 | .numeric p=>relocate (numLayout d) .numeric (fun _=>.quotaGuard) (GridNumericGuard.machine p)
 | .quotaGuard=>.peek (.numeric (GridNumericGuard.quota d)) (fun _ x=>x)
    (.branch Option.isSome (.load (fun _=>none) (.goto fun _=>.group (WeightedGroupProvision.initialPhase d (a d))))
      (.load (fun _=>none) (.goto fun _=>clearStart d)))
 | .group p=>relocate (groupLayout d) .group (fun _=>clearStart d)
    (WeightedGroupProvision.machine d (a d) (by unfold a GridPrep.sampleA;omega) p)
 | .clear p=>relocate (identityLayout d) .clear (fun _=>.done) (FiniteDrain.machine (FiniteDrain.scratchSlots (@keep d)) p)
 | .done=>.halt
def owners {d:ℕ} (src:Source d→List Bool) (out:List Bool):Bank d→List Bool
 | .source j=>src j | .queue=>out | _=>[]
def input {d:ℕ} (src:Source d→List Bool) (out:List Bool):Cfg d:=⟨some (start d),none,owners src out⟩
end
end SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
