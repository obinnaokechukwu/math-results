module
public import SharpSparseBases.AlgorithmMachineRawCompactPrep
public import SharpSparseBases.AlgorithmMachineSelectedMultiplierSource
public import SharpSparseBases.AlgorithmMachineScoreTerm

/-! Shared-bank raw coefficient/cleared multiplier score pipeline.
The raw caps odometer, compact source factors, degree query, actual
denominator table and unary chosen term index are stored once.
Physical prep fills the exact count/width/offset/wire score banks;
denominator selection and product fill the exact schoolbook input.
No externally furnished expanded action/degree table or numeric
multiplier product. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScore
set_option synthInstance.maxSize 1000
open Turing
open StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)

abbrev Bank := ScoreTerm.Bank ⊕ (RawCompactPrep.Bank ⊕ SelectedMultiplier.Bank)
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
def countBank : ScoreTerm.Bank := .inl (.inl (.inr false))
def wireBank : ScoreTerm.Bank := .inl (.inl (.inl (.core .stream)))
def zeroBank : ScoreTerm.Bank := .inl (.inl (.inl .zero))
def offsetBank : ScoreTerm.Bank := .inl (.inr .skip)
def strideBank : ScoreTerm.Bank := .inl (.inr .width)
def multiplierBank : ScoreTerm.Bank := .inr (.inl (.mul .multiplier))
def multiplierOut : SelectedMultiplier.Bank := .inl (.inr ())

def prepAlias : RawCompactPrep.Bank→Option ScoreTerm.Bank
  | .prep .count=>some countBank
  | .prep .dpWire=>some wireBank
  | .prep (.core (.row (.entry .template)))=>some zeroBank
  | .prep .offset=>some offsetBank
  | .prep .queryWidth=>some strideBank
  | _=>none
def prepSlot (k : RawCompactPrep.Bank) : Bank :=
  match prepAlias k with | some b=>.inl b | none=>.inr (.inl k)
def multiplierSlot (k : SelectedMultiplier.Bank) : Bank :=
  if k=multiplierOut then .inl multiplierBank else .inr (.inr k)
def prepLayout : Layout RawCompactPrep.Alphabet Alphabet :=
  ⟨⟨prepSlot,by decide⟩,fun _=>Equiv.refl Bool⟩
def multiplierLayout : Layout SelectedMultiplier.Alphabet Alphabet :=
  ⟨⟨multiplierSlot,by
    intro a b h
    by_cases ha:a=multiplierOut <;> by_cases hb:b=multiplierOut <;>
      simp_all [multiplierSlot]⟩,fun _=>Equiv.refl Bool⟩
def scoreLayout : Layout ScoreTerm.Alphabet Alphabet :=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
inductive Phase | prep (p : RawCompactPrep.Phase) | reset | multiplier (p : SelectedMultiplier.Phase) |
  score (p : ScoreTerm.Phase) | done
deriving DecidableEq, Repr
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def machine : Phase→Stmt
  | .prep p=>relocate prepLayout Phase.prep (fun _=>.reset) (RawCompactPrep.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.multiplier (.select (.head false)))
  | .multiplier p=>relocate multiplierLayout Phase.multiplier (fun _=>.score (.coeff (.dp (.base .next))))
      (SelectedMultiplier.machine p)
  | .score p=>relocate scoreLayout Phase.score (fun _=>.done) (ScoreTerm.machine p)
  | .done=>.halt

def targetInput (w p a : ℕ) : ScoreTerm.Bank→List Bool :=
  ScoreTerm.owners
    (CountCoefficient.owners (BaseFactor.owners [] []
        (RowBridge.owners [] [] [false] (RowLoop.zeroWord w) [] [] [])) [] [] [])
    (MulAdd.owners (MultiplicationTM2.bank (MultiplicationMachine.start [] []))
      (bits (w+p) a) [] [] [] []) (List.replicate p false) []

def owners (score : ScoreTerm.Bank→List Bool) (prep : RawCompactPrep.Bank→List Bool)
    (mul : SelectedMultiplier.Bank→List Bool) : Bank→List Bool
  | .inl k=>score k
  | .inr (.inl k)=>if (prepAlias k).isSome then [] else prep k
  | .inr (.inr k)=>if k=multiplierOut then [] else mul k

def input (b w p a num index : ℕ) (caps q : Degree) (fs : List Factor) (ds : List ℕ) : Cfg :=
  ⟨some (.prep (.odo (.init .next))),none,
    owners (targetInput w p a) (RawCompactPrep.input b w caps fs q).stk
      (SelectedMultiplier.input (w+p) num index ds).stk⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | prep p=>rw [machine,relocate_calls];exact RawCompactPrep.stack_calls p
  | multiplier p=>rw [machine,relocate_calls];exact (SelectedMultiplier.stack_calls p).trans (by decide)
  | score p=>rw [machine,relocate_calls];exact ScoreTerm.stack_calls p
  | _=>decide

theorem prep_project (s : Bank→List Bool) (k : RawCompactPrep.Bank) :
    project prepLayout s k=s (prepSlot k) := by change (s (prepSlot k)).map id=_;simp
theorem multiplier_project (s : Bank→List Bool) (k : SelectedMultiplier.Bank) :
    project multiplierLayout s k=s (multiplierSlot k) := by change (s (multiplierSlot k)).map id=_;simp
theorem score_project (s : Bank→List Bool) (k : ScoreTerm.Bank) :
    project scoreLayout s k=s (.inl k) := by change (s (.inl k)).map id=_;simp

end SharpSparseBases.Algorithm.Binary.RawScore
