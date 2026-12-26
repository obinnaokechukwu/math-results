module
public import SharpSparseBases.AlgorithmMachineGridCandidateComplete
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRankLoop
open Turing ConditionalTM2 StackLinker GridCandidateMaster
inductive Extra | remaining | work deriving DecidableEq,Fintype,Repr
abbrev Bank (d a:ℕ):=GridCandidateMaster.Bank d a⊕Extra
abbrev Alphabet {d a:ℕ} (_:Bank d a):=Bool
abbrev Reg:=Option Bool
noncomputable instance bankDecEq (d a:ℕ):DecidableEq (Bank d a):=Classical.decEq _
def prepareSlot {d a:ℕ} (axis:Fin d):CompactCopy.Bank→Bank d a
  | .source=>.inl (GridCandidateMaster.size axis)
  | .out=>.inr .remaining
  | .work=>.inr .work
def prepareLayout (d a:ℕ) (axis:Fin d):Layout CompactCopy.Alphabet (Alphabet (d:=d) (a:=a)):=
  ⟨⟨prepareSlot axis,by intro x y h;cases x <;> cases y <;> simp_all [prepareSlot]⟩,fun _=>Equiv.refl Bool⟩
def candidateLayout (d a:ℕ):Layout (GridCandidateMaster.Alphabet (d:=d) (a:=a)) (Alphabet (d:=d) (a:=a)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def commitSlot {d a:ℕ} (axis:Fin d) (k:GridSelectedSupportWrite.Bank):Bank d a:=.inl (GridCandidateMaster.writeSlot axis true k)
def commitLayout (d a:ℕ) (axis:Fin d):Layout GridSelectedSupportWrite.Alphabet (Alphabet (d:=d) (a:=a)):=
  ⟨⟨commitSlot axis,fun _ _ h=>(GridCandidateMaster.writeLayout d a axis true).slot.injective (Sum.inl.inj h)⟩,fun _=>Equiv.refl Bool⟩
inductive Clean | current | best | pos | neg deriving DecidableEq,Fintype,Repr
def cleanSlot {d a:ℕ}:Clean→Bank d a
  | .current=>.inl currentRank
  | .best=>.inl bestRank
  | .pos=>.inl (bestWord false)
  | .neg=>.inl (bestWord true)
def cleanLayout (d a:ℕ):Layout (fun _:Clean=>Bool) (Alphabet (d:=d) (a:=a)):=
  ⟨⟨cleanSlot,by intro x y h;cases x <;> cases y <;> simp_all [cleanSlot,currentRank,bestRank,bestWord]⟩,fun _=>Equiv.refl Bool⟩
def keep (_:Clean):Bool:=false
abbrev D:=Fintype.card (FiniteDrain.Scratch keep)
inductive Phase (d a:ℕ)
  | prepare (q:CompactCopy.Phase)
  | first
  | candidate (q:GridCandidateMaster.Phase d a)
  | advance
  | commit (q:GridSelectedSupportWrite.Phase)
  | clean (q:FiniteDrain.Phase D)
  | done
noncomputable def machine {d a:ℕ} (axis:Fin d) (ha:0<a):Phase d a→TM2.Stmt (Alphabet (d:=d) (a:=a)) (Phase d a) Reg
  | .prepare q=>relocate (prepareLayout d a axis) .prepare (fun _=>.first) (CompactCopy.machine q)
  | .first=>.pop (.inr .remaining) (fun _ x=>x) (.load (fun _=>none) (.goto fun _=>.candidate (.fix true (.code .first))))
  | .candidate q=>relocate (candidateLayout d a) .candidate (fun _=>.advance) (GridCandidateMaster.machine axis ha q)
  | .advance=>.pop (.inr .remaining) (fun _ x=>x)
      (.branch Option.isSome
        (.push (.inl currentRank) (fun _=>false) (.load (fun _=>none) (.goto fun _=>.candidate (.fix false (.code .first)))))
        (.goto fun _=>.commit (.code .first)))
  | .commit q=>relocate (commitLayout d a axis) .commit (fun _=>.clean (FiniteDrain.start D)) (GridSelectedSupportWrite.machine q)
  | .clean q=>relocate (cleanLayout d a) .clean (fun _=>.done) (FiniteDrain.machine (FiniteDrain.scratchSlots keep) q)
  | .done=>.halt
def owners {d a:ℕ} (s:GridCandidateMaster.Bank d a→List Bool) (hi:List Bool):Bank d a→List Bool
  | .inl k=>s k
  | .inr .remaining=>hi
  | .inr .work=>[]
def cfg {d a:ℕ} (p:Option (Phase d a)) (r:Reg) (s:GridCandidateMaster.Bank d a→List Bool) (hi:List Bool):TM2.Cfg (Alphabet (d:=d) (a:=a)) (Phase d a) Reg:=⟨p,r,owners s hi⟩
end SharpSparseBases.Algorithm.Binary.GridRankLoop
