module
public import SharpSparseBases.AlgorithmMachineLocalDense
public import SharpSparseBases.WeightedGrid
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalGridMembership
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open LocalDense
universe u
variable {d n m:ℕ} {b:Fin d→ℕ} {X Y:Type u} {Z:Fin d→Type u}

def dims (d n m:ℕ) (b:Fin d→ℕ):List ℕ:=n::(List.ofFn b++[m])

def key (rx:X≃Fin n) (rz:∀i,Z i≃Fin (b i)) (ry:Y≃Fin m)
    (c:GridCell X Y Z):List ℕ:=
  (rx c.1).val::(List.ofFn (fun i=>(rz i (c.2.1 i)).val)++[(ry c.2.2).val])

theorem valid_append (ns xs ms ys:List ℕ) (h:Valid ns xs) (h':Valid ms ys):
    Valid (ns++ms) (xs++ys) := by
  induction ns generalizing xs with
  | nil=>cases xs <;> simp_all [Valid]
  | cons n ns ih=>
    cases xs with
    | nil=>simp [Valid] at h
    | cons x xs=>exact ⟨h.1,ih xs h.2⟩

theorem valid_ofFn {d:ℕ} (b:Fin d→ℕ) (x:∀i,Fin (b i)):
    Valid (List.ofFn b) (List.ofFn fun i=>(x i).val) := by
  induction d with
  | zero=>simp [Valid]
  | succ d ih=>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact ⟨(x 0).isLt,ih (fun i=>b i.succ) (fun i=>x i.succ)⟩

theorem key_valid (rx:X≃Fin n) (rz:∀i,Z i≃Fin (b i)) (ry:Y≃Fin m)
    (c:GridCell X Y Z):Valid (dims d n m b) (key rx rz ry c) :=
  ⟨(rx c.1).isLt,valid_append _ _ _ _ (valid_ofFn b (fun i=>rz i (c.2.1 i))) ⟨(ry c.2.2).isLt,True.intro⟩⟩

theorem key_injective (rx:X≃Fin n) (rz:∀i,Z i≃Fin (b i)) (ry:Y≃Fin m):
    Function.Injective (key rx rz ry) := by
  intro c c' h
  obtain ⟨h₁,h₂⟩:=List.cons.inj h
  have hx:c.1=c'.1:=rx.injective (Fin.ext h₁)
  have hs: (List.ofFn fun i=>(rz i (c.2.1 i)).val) =
      (List.ofFn fun i=>(rz i (c'.2.1 i)).val) := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      have hh:=congrArg (fun l:List ℕ=>l[i]?) h₂
      rw [List.getElem?_append_left,List.getElem?_append_left] at hh
      · rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem h'] at hh
        exact Option.some.inj hh
      · exact h'
      · exact h
  have hy:c.2.2=c'.2.2:=by
    rw [hs] at h₂
    exact ry.injective (Fin.ext (List.cons.inj (List.append_cancel_left h₂)).1)
  have hz:c.2.1=c'.2.1:=by
    funext i
    apply (rz i).injective
    apply Fin.ext
    have hh:=congrArg (fun l:List ℕ=>l[i.val]?) hs
    simpa [List.getElem?_eq_getElem (show i.val<(List.ofFn fun i=>(rz i (c.2.1 i)).val).length by simp),
      List.getElem?_eq_getElem (show i.val<(List.ofFn fun i=>(rz i (c'.2.1 i)).val).length by simp)] using hh
  exact Prod.ext hx (Prod.ext hz hy)

def predicate (rx:X≃Fin n) (rz:∀i,Z i≃Fin (b i)) (ry:Y≃Fin m)
    (F:Finset (GridCell X Y Z)) (xs:List ℕ):Bool:=decide (xs∈F.image (key rx rz ry))

theorem predicate_exact [DecidableEq (GridCell X Y Z)] (rx:X≃Fin n) (rz:∀i,Z i≃Fin (b i))
    (ry:Y≃Fin m) (F:Finset (GridCell X Y Z)) (c:GridCell X Y Z):
    predicate rx rz ry F (key rx rz ry c)=decide (c∈F) := by
  unfold predicate
  have h : key rx rz ry c ∈ F.image (key rx rz ry) ↔ c∈F := by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨z,hz,he⟩=>(key_injective rx rz ry he) ▸ hz,fun h=>⟨c,h,rfl⟩⟩
  by_cases hc:c∈F <;> simp [hc,h]

theorem actual_grid_membership [DecidableEq (GridCell X Y Z)] (rx:X≃Fin n) (rz:∀i,Z i≃Fin (b i))
    (ry:Y≃Fin m) (F:Finset (GridCell X Y Z)) (c:GridCell X Y Z):
    let ns:=dims d n m b
    let xs:=key rx rz ry c
    let data:=table (predicate rx rz ry F) ns
    Ticks (TM2.step RowLookup.machine) (2*address ns xs+8)
      (RowLookup.cfg (some .seek) none data (RowLookup.tokens (address ns xs)) (RowLookup.tokens 1) [] [] [])
      (RowLookup.cfg none none data [] [] [] [] [decide (c∈F)]) := by
  dsimp only
  have h:=actual_membership (predicate rx rz ry F) (dims d n m b) (key rx rz ry c) (key_valid rx rz ry c)
  rwa [predicate_exact] at h

end SharpSparseBases.Algorithm.Binary.LocalGridMembership
