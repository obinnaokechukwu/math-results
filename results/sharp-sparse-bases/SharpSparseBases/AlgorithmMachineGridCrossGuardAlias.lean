module
public import SharpSparseBases.AlgorithmMachineGridCrossMode
public import SharpSparseBases.AlgorithmMachineGridGeometryAlias
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridCrossGuardAlias
open Turing ConditionalTM2 StackLinker GridGeometryAlias GridJobs
inductive Extra | sx | sy | work deriving DecidableEq,Fintype,Repr
abbrev Bank (d a:ℕ) (G:Type):=GridGeometryAlias.Bank d (a*2) (2+a*(d+(d+1))) G⊕Extra
abbrev Alphabet {d a:ℕ} {G:Type} (_:Bank d a G):=Bool
abbrev Reg:=Option Bool
def rowSlot {d a:ℕ} {G:Type} (i:Fin 2):Bank d a G:=
  .inl (.inl (cursorSlot (Fin.castAdd (a*(d+(d+1))) i)))
def boundSlot {d a:ℕ} {G:Type}:Bank d a G:=
  .inl (.inl (.inl (.inr (.inl (.inl .B)))))
def slot {d a:ℕ} {G:Type}:GridCrossMode.Bank→Bank d a G
  | .inl .x=>rowSlot 0
  | .inl .y=>rowSlot 1
  | .inl .sx=>.inr .sx
  | .inl .sy=>.inr .sy
  | .inr .word=>boundSlot
  | .inr .work=>.inr .work
def layout (d a:ℕ) (G:Type):Layout GridCrossMode.Alphabet (Alphabet (d:=d) (a:=a) (G:=G)):=
  ⟨⟨slot,by
    intro i j h
    cases i with
    | inl i=>cases i <;> cases j with
      | inl j=>cases j <;> simp_all [slot,rowSlot,cursorSlot]
      | inr j=>cases j <;> simp_all [slot,rowSlot,cursorSlot,boundSlot]
    | inr i=>cases i <;> cases j with
      | inl j=>cases j <;> simp_all [slot,rowSlot,cursorSlot,boundSlot]
      | inr j=>cases j <;> simp_all [slot,boundSlot]⟩,fun _=>Equiv.refl Bool⟩
def owners {d a:ℕ} {G:Type} (par:GridGeometryAlias.Bank d (a*2) (2+a*(d+(d+1))) G→List Bool):Bank d a G→List Bool
  | .inl k=>par k
  | .inr _=>[]

theorem projection {d a:ℕ} {G:Type} (par:GridGeometryAlias.Bank d (a*2) (2+a*(d+(d+1))) G→List Bool)
    (x y w B:ℕ) (hx:owners par (rowSlot 0)=RowLookup.tokens x)
    (hy:owners par (rowSlot 1)=RowLookup.tokens y) (hB:owners par boundSlot=bits w B):
    project (layout d a G) (owners par)=GridCrossMode.owners x y w B:=by
  funext j
  cases j with
  | inl j=>cases j with
    | x=>change (owners par (rowSlot 0)).map id=RowLookup.tokens x;simpa using hx
    | y=>change (owners par (rowSlot 1)).map id=RowLookup.tokens y;simpa using hy
    | sx=>rfl
    | sy=>rfl
  | inr j=>cases j with
    | word=>change (owners par boundSlot).map id=bits w B;simpa using hB
    | work=>rfl

theorem row_rank_source {d R N a:ℕ} {b:Fin d→ℕ}
    (x:∀j:Fin (2+a*(d+(d+1))),Fin (rankedBlockRadix (crossRadix b N) R 2 a j)):
    let z:=crossRankEquiv b R N a x
    (x (Fin.castAdd (a*(d+(d+1))) 0)).val=z.1.val ∧
      (x (Fin.castAdd (a*(d+(d+1))) 1)).val=z.2.1.val:=by
  dsimp only
  constructor <;> rfl

end SharpSparseBases.Algorithm.Binary.GridCrossGuardAlias
