module
public import SharpSparseBases.AlgorithmMachineGridRankLoopComplete
public import SharpSparseBases.AlgorithmMachineGridFinalRanks
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSlotsLoop
open Turing ConditionalTM2 StackLinker
inductive Extra (d:ℕ) | count (i:Fin d) | remaining | work | result (i:Fin d) | rev
deriving DecidableEq,Fintype,Repr
abbrev Bank (d a:ℕ):=GridRankLoop.Bank d a⊕Extra d
abbrev Alphabet {d a:ℕ} (_:Bank d a):=Bool
abbrev Reg:=Option Bool
noncomputable instance bankDecEq (d a:ℕ):DecidableEq (Bank d a):=Classical.decEq _
def indexBank {d a:ℕ}:Bank d a:=.inl (.inl (.inr (.write (.inl .index))))
def sourceBank {d a:ℕ} (i:Fin d):Bank d a:=.inl (.inl (GridCandidateMaster.support i))
def prepareSlot {d a:ℕ} (i:Fin d):CompactCopy.Bank→Bank d a
  | .source=>.inr (.count i)
  | .out=>.inr .remaining
  | .work=>.inr .work
def prepareLayout (d a:ℕ) (i:Fin d):Layout CompactCopy.Alphabet (Alphabet (d:=d) (a:=a)):=
  ⟨⟨prepareSlot i,by intro x y h;cases x <;> cases y <;> simp_all [prepareSlot]⟩,fun _=>Equiv.refl Bool⟩
def slotLayout (d a:ℕ):Layout (GridRankLoop.Alphabet (d:=d) (a:=a)) (Alphabet (d:=d) (a:=a)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def decodeSlot {d a:ℕ} (i:Fin d):GridFinalRanks.Bank→Bank d a
  | .source=>sourceBank i
  | .rev=>.inr .rev
  | .out=>.inr (.result i)
def decodeLayout (d a:ℕ) (i:Fin d):Layout GridFinalRanks.Alphabet (Alphabet (d:=d) (a:=a)):=
  ⟨⟨decodeSlot i,by intro x y h;cases x <;> cases y <;> simp_all [decodeSlot,sourceBank]⟩,fun _=>Equiv.refl Bool⟩
inductive Phase (d a:ℕ)
  | prepare (i:Fin d) (q:CompactCopy.Phase)
  | first (i:Fin d)
  | slot (i:Fin d) (q:GridRankLoop.Phase d a)
  | advance (i:Fin d)
  | clear (i:Fin d)
  | decode (i:Fin d) (q:GridFinalRanks.Phase)
  | slotsDone
  | done
def beginSlots (d a:ℕ):Phase d a:=if h:0<d then .prepare ⟨0,h⟩ .take else .slotsDone
def afterAxis {d a:ℕ} (i:Fin d):Phase d a:=
  if h:i.val+1<d then .prepare ⟨i.val+1,h⟩ .take else .slotsDone
def beginDecode (d a:ℕ):Phase d a:=if h:0<d then .decode ⟨0,h⟩ .header else .done
def afterDecode {d a:ℕ} (i:Fin d):Phase d a:=
  if h:i.val+1<d then .decode ⟨i.val+1,h⟩ .header else .done
noncomputable def machine {d a:ℕ} (ha:0<a):Phase d a→TM2.Stmt (Alphabet (d:=d) (a:=a)) (Phase d a) Reg
  | .prepare i q=>relocate (prepareLayout d a i) (.prepare i) (fun _=>.first i) (CompactCopy.machine q)
  | .first i=>.pop (.inr .remaining) (fun _ x=>x)
      (.branch Option.isSome (.load (fun _=>none) (.goto fun _=>.slot i (.prepare .take))) (.goto fun _=>afterAxis i))
  | .slot i q=>relocate (slotLayout d a) (.slot i) (fun _=>.advance i) (GridRankLoop.machine i ha q)
  | .advance i=>.pop (.inr .remaining) (fun _ x=>x)
      (.branch Option.isSome (.push indexBank (fun _=>false) (.load (fun _=>none) (.goto fun _=>.slot i (.prepare .take)))) (.goto fun _=>.clear i))
  | .clear i=>.pop indexBank (fun _ x=>x) (.goto fun r=>if r.isSome then .clear i else afterAxis i)
  | .slotsDone=>.goto fun _=>beginDecode d a
  | .decode i q=>relocate (decodeLayout d a i) (.decode i) (fun _=>afterDecode i) (GridFinalRanks.machine q)
  | .done=>.halt
def owners {d a:ℕ} (s:GridCandidateMaster.Bank d a→List Bool) (count:Fin d→ℕ) (hi:List Bool)
    (result:Fin d→List Bool):Bank d a→List Bool
  | .inl k=>GridRankLoop.owners s [] k
  | .inr (.count i)=>RowLookup.tokens (count i)
  | .inr .remaining=>hi
  | .inr .work=>[]
  | .inr (.result i)=>result i
  | .inr .rev=>[]
def cfg {d a:ℕ} (p:Option (Phase d a)) (r:Reg) (s:GridCandidateMaster.Bank d a→List Bool)
    (count:Fin d→ℕ) (hi:List Bool) (result:Fin d→List Bool):TM2.Cfg (Alphabet (d:=d) (a:=a)) (Phase d a) Reg:=⟨p,r,owners s count hi result⟩
end SharpSparseBases.Algorithm.Binary.GridSlotsLoop
