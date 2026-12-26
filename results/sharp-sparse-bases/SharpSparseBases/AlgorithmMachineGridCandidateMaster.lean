module
public import SharpSparseBases.AlgorithmMachineGridLedgerReset
public import SharpSparseBases.AlgorithmMachineGridBestCopy
public import SharpSparseBases.AlgorithmMachineGridSelectedSupportWrite
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridCandidateMaster
open Turing ConditionalTM2 StackLinker GridSharedScore
inductive Extra
  | choose (k:GridSelectRank.Bank)
  | write (k:GridSelectedSupportWrite.Bank)
  | reset (k:GridLedgerReset.Bank)
  | copy (k:GridBestCopy.Bank)
deriving DecidableEq,Fintype
abbrev Bank (d a:ℕ):=GridSourceMaster.Bank d a⊕Extra
abbrev Alphabet {d a:ℕ} (_:Bank d a):=Bool
abbrev Reg:=Option Bool
noncomputable instance bankDecEq (d a:ℕ):DecidableEq (Bank d a):=Classical.decEq _
def currentRank {d a:ℕ}:Bank d a:=.inr (.choose (.inr .current))
def bestRank {d a:ℕ}:Bank d a:=.inr (.choose (.inr .best))
def bestWord {d a:ℕ} (b:Bool):Bank d a:=.inr (.choose (.inl (.arg (if b then .d else .c))))
def ledger {d a:ℕ} (p:Bool) (c:Component):Bank d a:=.inl (.inl (.ledger p c))
def support {d a:ℕ} (i:Fin d):Bank d a:=.inl (.inl (.support i))
def size {d a:ℕ} (i:Fin d):Bank d a:=.inl (.inl (.radix i.castSucc.succ))
def chooseSlot {d a:ℕ} (p:Bool):GridSelectRank.Bank→Bank d a
  | .inl (.arg .a)=>ledger p .pos
  | .inl (.arg .b)=>ledger p .neg
  | k=>.inr (.choose k)
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
def chooseLayout (d a:ℕ) (p:Bool):Layout GridSelectRank.Alphabet (Alphabet (d:=d) (a:=a)):=
  ⟨⟨chooseSlot p,by
    intro i j h
    cases i with
    | inr i=>cases j with
      | inr j=>simp_all [chooseSlot]
      | inl j=>cases j <;> try simp_all [chooseSlot,ledger]
               rename_i j;cases j <;> simp_all [chooseSlot,ledger]
    | inl i=>cases i with
      | arg i=>cases i <;> cases j with
        | inl j=>cases j <;> try simp_all [chooseSlot,ledger]
                 rename_i j;cases j <;> simp_all [chooseSlot,ledger]
        | inr j=>simp_all [chooseSlot,ledger]
      | ratio i=>cases j with
        | inl j=>cases j <;> try simp_all [chooseSlot,ledger]
                 rename_i j;cases j <;> simp_all [chooseSlot,ledger]
        | inr j=>simp_all [chooseSlot,ledger]
      | saved=>cases j with
        | inl j=>cases j <;> try simp_all [chooseSlot,ledger]
                 rename_i j;cases j <;> simp_all [chooseSlot,ledger]
        | inr j=>simp_all [chooseSlot,ledger]
      | scratch=>cases j with
        | inl j=>cases j <;> try simp_all [chooseSlot,ledger]
                 rename_i j;cases j <;> simp_all [chooseSlot,ledger]
        | inr j=>simp_all [chooseSlot,ledger]⟩,fun _=>Equiv.refl Bool⟩
def copySlot {d a:ℕ} (p:Bool):GridBestCopy.Bank→Bank d a
  | .current .pos=>ledger p .pos
  | .current .neg=>ledger p .neg
  | .current .rank=>currentRank
  | .best .pos=>bestWord false
  | .best .neg=>bestWord true
  | .best .rank=>bestRank
  | .work=>.inr (.copy .work)
set_option linter.unusedSimpArgs false in
def copyLayout (d a:ℕ) (p:Bool):Layout GridBestCopy.Alphabet (Alphabet (d:=d) (a:=a)):=
  ⟨⟨copySlot p,by
    intro i j h
    cases i <;> cases j
    all_goals repeat' cases_type GridBestCopy.Field
    all_goals simp_all [copySlot,currentRank,bestRank,bestWord,ledger]⟩,fun _=>Equiv.refl Bool⟩
def writeSlot {d a:ℕ} (i:Fin d) (commit:Bool):GridSelectedSupportWrite.Bank→Bank d a
  | .inl .source=>support i
  | .inr .size=>size i
  | .inr .rank=>if commit then bestRank else currentRank
  | k=>.inr (.write k)
def writeLayout (d a:ℕ) (i:Fin d) (commit:Bool):Layout GridSelectedSupportWrite.Alphabet (Alphabet (d:=d) (a:=a)):=
  ⟨⟨writeSlot i commit,by
    intro x y h;cases x <;> cases y <;> rename_i x y <;> cases x <;> cases y <;> cases commit <;>
      simp_all [writeSlot,support,size,bestRank,currentRank]⟩,fun _=>Equiv.refl Bool⟩
def restoreSlot {d a:ℕ} (i:Fin d) (k:GridSupportReplace.Bank):Bank d a:=writeSlot i false (.inl k)
def restoreLayout (d a:ℕ) (i:Fin d):Layout GridSupportReplace.Alphabet (Alphabet (d:=d) (a:=a)):=
  ⟨⟨restoreSlot i,fun _ _ h=>Sum.inl.inj ((writeLayout d a i false).slot.injective h)⟩,fun _=>Equiv.refl Bool⟩
def resetSlot {d a:ℕ}:GridLedgerReset.Bank→Bank d a
  | .ledger b c=>ledger b c
  | .zero=>.inl (.inl .zero)
  | .one=>.inl (.inl .one)
  | .work=>.inr (.reset .work)
def resetLayout (d a:ℕ):Layout GridLedgerReset.Alphabet (Alphabet (d:=d) (a:=a)):=
  ⟨⟨resetSlot,by intro x y h;cases x <;> cases y <;> simp_all [resetSlot,ledger]⟩,fun _=>Equiv.refl Bool⟩
def scoreLayout (d a:ℕ):Layout (fun _:GridSourceMaster.Bank d a=>Bool) (Alphabet (d:=d) (a:=a)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
inductive Phase (d a:ℕ)
  | fix (first:Bool) (q:GridSelectedSupportWrite.Phase)
  | score (first:Bool) (q:GridSourceMaster.Phase d a)
  | choose (parity:Bool) (q:GridSelectRank.Phase)
  | afterChoose (parity keep:Bool)
  | copy (parity first:Bool) (q:GridBestCopy.Phase)
  | restore (q:GridSupportReplace.Phase)
  | reset (q:GridLedgerReset.Phase)
  | done
def scoreStart (d a:ℕ):GridSourceMaster.Phase d a:=.run ⟨0,by omega⟩ false (GridSourceMaster.starts d a 0)
def resetStart:GridLedgerReset.Phase:=.clear (FiniteDrain.start GridLedgerReset.D)
noncomputable def machine {d a:ℕ} (i:Fin d) (ha:0<a):Phase d a→TM2.Stmt (Alphabet (d:=d) (a:=a)) (Phase d a) Reg
  | .fix first q=>relocate (writeLayout d a i false) (.fix first) (fun _=>.score first (scoreStart d a)) (GridSelectedSupportWrite.machine q)
  | .score first (.done p)=>.goto fun _=>if first then .copy p true (.copy .pos .take) else .choose p (.compare (.compare (.copy .a (.read false))))
  | .score first q=>relocate (scoreLayout d a) (.score first) (fun _=>.done) (GridSourceMaster.machine d a ha q)
  | .choose p q=>relocate (chooseLayout d a p) (.choose p) (fun r=>.afterChoose p (r.getD false)) (GridSelectRank.machine q)
  | .afterChoose p keep=>.goto fun _=>if keep then .restore .skip else .copy p false (.copy .pos .take)
  | .copy p first q=>relocate (copyLayout d a p) (.copy p first) (fun _=>.restore .skip) (GridBestCopy.machine first q)
  | .restore q=>relocate (restoreLayout d a i) .restore (fun _=>.reset resetStart) (GridSupportReplace.machine q)
  | .reset q=>relocate (resetLayout d a) .reset (fun _=>.done) (GridLedgerReset.machine q)
  | .done=>.halt
end SharpSparseBases.Algorithm.Binary.GridCandidateMaster
