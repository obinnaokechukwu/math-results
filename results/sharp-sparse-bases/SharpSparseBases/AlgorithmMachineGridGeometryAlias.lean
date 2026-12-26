module
public import SharpSparseBases.AlgorithmMachineGridJobIteration
public import SharpSparseBases.AlgorithmMachineGridWithinGeometryJoin
public import SharpSparseBases.AlgorithmMachineGridGeometrySource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridGeometryAlias
open Turing ConditionalTM2 StackLinker GridDynamicOwners

abbrev Bank (d J M:ℕ) (G:Type):=GridJobIteration.Bank d J M⊕G
abbrev Alphabet {d J M:ℕ} {G:Type} (_:Bank d J M G):=Bool
abbrev Reg:=Option Bool
def cursorSlot {d J M:ℕ} (i:Fin M):GridJobIteration.Bank d J M:=.inl (.inl (.inr (.inl i)))
theorem cursor_injective {d J M:ℕ}:Function.Injective (@cursorSlot d J M):=by
  intro i j h;simpa [cursorSlot] using h

def slot {d J M:ℕ} {G:Type} (which:G→Option (Fin M)) (j:G):Bank d J M G:=
  match which j with
  | some i=>.inl (cursorSlot i)
  | none=>.inr j
def layout (d J M:ℕ) {G:Type} (which:G→Option (Fin M))
    (hinj:∀i j k,which i=some k→which j=some k→i=j):Layout (fun _ : G=>Bool) (Alphabet (d:=d) (J:=J) (M:=M) (G:=G)):=
  ⟨⟨slot which,by
    intro i j h
    cases hi:which i with
    | none=>cases hj:which j with
      | none=>simpa [slot,hi,hj] using h
      | some k=>simp [slot,hi,hj] at h
    | some k=>cases hj:which j with
      | none=>simp [slot,hi,hj] at h
      | some k'=>
        have he:cursorSlot (d:=d) (J:=J) k=cursorSlot k':=by simpa [slot,hi,hj] using h
        have hkk:=cursor_injective he
        subst k';exact hinj i j k hi hj⟩,fun _=>Equiv.refl Bool⟩

def owners {d J M:ℕ} {G:Type} (parent:GridJobIteration.Bank d J M→List Bool) (which:G→Option (Fin M))
    (scratch:G→List Bool):Bank d J M G→List Bool
  | .inl k=>parent k
  | .inr k=>if (which k).isSome then [] else scratch k

theorem projection {d J M:ℕ} {G:Type} (which:G→Option (Fin M))
    (hinj:∀i j k,which i=some k→which j=some k→i=j)
    (par:GridJobIteration.Bank d J M→List Bool) (scratch child:G→List Bool)
    (h:∀j,match which j with | some i=>par (cursorSlot i)=child j | none=>scratch j=child j):
    project (layout d J M which hinj) (owners par which scratch)=child:=by
  funext j
  cases hj:which j with
  | none=>have hh:=h j;rw [hj] at hh;simpa [project,layout,slot,hj,owners] using hh
  | some i=>have hh:=h j;rw [hj] at hh;simpa [project,layout,slot,hj,owners] using hh

end SharpSparseBases.Algorithm.Binary.GridGeometryAlias
