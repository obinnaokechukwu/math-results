module
public import SharpSparseBases.AlgorithmMachineGridSharedScore
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSharedScore
open Turing ConditionalTM2 StackLinker

-- Each child bank has either an exact shared physical owner or its own
-- disjoint local owner. The finite selector is static, not computed from data.
def place {K L S:Type} (sel:K→Option S) (localMap:K↪L) (k:K):S⊕L:=
  match sel k with
  | some j=>.inl j
  | none=>.inr (localMap k)
theorem place_inj {K L S:Type} (sel:K→Option S) (localMap:K↪L)
    (h:∀i j x,sel i=some x→sel j=some x→i=j):Function.Injective (place sel localMap):=by
  intro i j e
  cases hi:sel i with
  | none=>cases hj:sel j with
    | some x=>simp [place,hi,hj] at e
    | none=>exact localMap.injective (by simpa [place,hi,hj] using e)
  | some x=>cases hj:sel j with
    | none=>simp [place,hi,hj] at e
    | some y=>have xy:x=y:=by simpa [place,hi,hj] using e
              subst y;exact h i j x hi hj
def sharedLayout {K L S:Type} (sel:K→Option S) (localMap:K↪L)
    (h:∀i j x,sel i=some x→sel j=some x→i=j):Layout (fun _:K=>Bool) (fun _:S⊕L=>Bool):=
  ⟨⟨place sel localMap,place_inj sel localMap h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def stageAfter {K B:Type} (e:Layout (fun _:K=>Bool) (fun _:B=>Bool))
    (s:B→List Bool) (child:K→List Bool):B→List Bool:=
  by
  classical
  exact fun j=>if h:∃ k,e.slot k=j then child (Classical.choose h) else s j
theorem after_owner {K B:Type} (e:Layout (fun _:K=>Bool) (fun _:B=>Bool))
    (s:B→List Bool) (child:K→List Bool) (k:K):
    stageAfter e s child (e.slot k)=child k:=by
  classical
  unfold stageAfter
  rw [dite_eq_left ⟨k,rfl⟩]
  have he:=e.slot.injective (Classical.choose_spec (show ∃ j,e.slot j=e.slot k from ⟨k,rfl⟩))
  rw [he]
theorem after_frame {K B:Type} (e:Layout (fun _:K=>Bool) (fun _:B=>Bool))
    (s:B→List Bool) (child:K→List Bool) (j:B) (h:∀k,j≠e.slot k):
    stageAfter e s child j=s j:=by
  classical
  unfold stageAfter
  rw [dite_eq_right]
  rintro ⟨k,e'⟩;exact h k e'.symm

-- Exact relocation output is characterized by actual stack projections,
-- not by a new tape reconstruction operation.
theorem relocated_after {K B:Type} (e:Layout (fun _:K=>Bool) (fun _:B=>Bool))
    (s z:B→List Bool) (child:K→List Bool)
    (he:∀k,e.symbols k=Equiv.refl Bool) (hp:project e z=child) (hf:∀j,(∀k,j≠e.slot k)→z j=s j):
    z=stageAfter e s child:=by
  classical
  funext j
  by_cases h:∃k,e.slot k=j
  · obtain ⟨k,rfl⟩:=h
    have hh:=congrFun hp k
    simp [project,he] at hh
    rw [after_owner]
    exact hh
  · have hh:∀k,j≠e.slot k:=fun k e=>h ⟨k,e.symm⟩
    rw [after_frame e s child j hh]
    exact hf j hh

theorem shared_project {K L S:Type} (sel:K→Option S) (own:K↪L)
    (hinj:∀i j x,sel i=some x→sel j=some x→i=j)
    (s:S⊕L→List Bool) (target:K→List Bool)
    (h:∀k,match sel k with | some j=>s (.inl j)=target k | none=>s (.inr (own k))=target k):
    project (sharedLayout sel own hinj) s=target:=by
  funext k
  have hh:=h k
  cases he:sel k <;> rw [he] at hh <;> simpa [project,sharedLayout,place,he] using hh

-- Transfer between disjoint per-kind local banks with one shared
-- owner inventory; only the shared word owners are changed.
theorem transfer_project {K H L S:Type} (selA:K→Option S) (selB:H→Option S) (ownA:K↪L) (ownB:H↪L)
    (ha:∀i j x,selA i=some x→selA j=some x→i=j)
    (hb:∀i j x,selB i=some x→selB j=some x→i=j)
    (cover:∀x:S,∃i,selA i=some x)
    (disj:∀i j,ownA i≠ownB j)
    (s:S⊕L→List Bool) (a:K→List Bool) (b:H→List Bool)
    (sharedEq:∀i j x,selA i=some x→selB j=some x→a i=b j)
    (localEq:∀j,selB j=none→s (.inr (ownB j))=b j):
    project (sharedLayout selB ownB hb) (stageAfter (sharedLayout selA ownA ha) s a)=b:=by
  apply shared_project
  intro j
  cases hj:selB j with
  | some x=>
    obtain ⟨i,hi⟩:=cover x
    have hslot:(sharedLayout selA ownA ha).slot i=.inl x:=by simp [sharedLayout,place,hi]
    change stageAfter (sharedLayout selA ownA ha) s a (Sum.inl x)=b j
    rw [←hslot,after_owner]
    exact sharedEq i j x hi hj
  | none=>
    rw [after_frame]
    · exact localEq j hj
    · intro i
      cases hi:selA i with
      | some x=>simp [sharedLayout,place,hi]
      | none=>have e:=disj i j;simpa [sharedLayout,place,hi,eq_comm] using e
end SharpSparseBases.Algorithm.Binary.GridSharedScore
