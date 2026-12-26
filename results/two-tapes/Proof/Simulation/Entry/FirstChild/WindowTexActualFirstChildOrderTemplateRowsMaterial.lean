module
public import WindowTexActualFirstChildOrderAndRewindMaterial
public import WindowTexWindowActualDisplacementTemplate
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The original comparator's three real terminal cases have
disjoint fixed author mode pairs. The author live-zero state
continues at the comparator's actual terminal, executing its
first paid row immediately; no free or extra tick is inserted. -/
def texActualFirstChildTemplateModeMaterial (code : Fin 7) (q : Fin 3) : Fin 13 :=
  if q=0 then ⟨code.val,by have h:=code.isLt; omega⟩
  else if code=3 then
    ⟨6+q.val,by have h:=q.isLt; omega⟩
  else if code=6 then
    ⟨8+q.val,by have h:=q.isLt; omega⟩
  else ⟨10+q.val,by have h:=q.isLt; omega⟩

/-- Fixed physical comparator and sign-specific template banks.
All branch choices use actual control only. The template writer
reads the true physical returned mark, never the ghost length. -/
def texActualFirstChildOrderTemplateTableMaterial {a b raw : Nat}
    (F : TexWindowDisplacementTemplateLens a raw) (enter returned : Fin b→Bool) :
    Table 13 a b :=
  let order:=texActualFirstChildMarkOrderAndRewindTableMaterial (a:=a) enter returned
  let forward:=texWindowDisplacementTemplateRows F returned false
  let backward:=texWindowDisplacementTemplateRows F returned true
  let row : Fin 7→Fin 3→Fin a→Fin b→Instruction 13 a b := fun code j x y=>
    let u:= (if code=5 then backward else forward) j x y
    ⟨texActualFirstChildTemplateModeMaterial code u.state,u.writeA,u.writeB,u.moveA,u.moveB⟩
  fun q x y=>
    if q=3 then row 3 0 x y
    else if q=6 then row 6 0 x y
    else if q=5 then row 5 0 x y
    else if q=7 then row 3 1 x y
    else if q=8 then row 3 2 x y
    else if q=9 then row 6 1 x y
    else if q=10 then row 6 2 x y
    else if q=11 then row 5 1 x y
    else if q=12 then row 5 2 x y
    else if h : q.val<7 then
      let u:=order ⟨q.val,h⟩ x y
      ⟨⟨u.state.val,by have z:=u.state.isLt; omega⟩,u.writeA,u.writeB,u.moveA,u.moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texActualFirstChildOrderTemplateOrderRowMaterial {a b raw : Nat}
    (F : TexWindowDisplacementTemplateLens a raw) (enter returned : Fin b→Bool)
    (q : Fin 7) (live : q.val<3 ∨ q=4) (x : Fin a) (y : Fin b) :
    let T:=texActualFirstChildOrderTemplateTableMaterial F enter returned
    let u:=texActualFirstChildMarkOrderAndRewindTableMaterial enter returned q x y
    T ⟨q.val,by have h:=q.isLt; omega⟩ x y=
      ⟨⟨u.state.val,by have h:=u.state.isLt; omega⟩,u.writeA,u.writeB,u.moveA,u.moveB⟩ := by
  intro T u
  have cases : q=0 ∨ q=1 ∨ q=2 ∨ q=4 := by
    rcases live with small|four
    · have vals : q.val=0 ∨ q.val=1 ∨ q.val=2 := by omega
      rcases vals with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr four))
  rcases cases with h|h|h|h <;> subst q <;> rfl


theorem texActualFirstChildOrderTemplateAuthorRowMaterial {a b raw : Nat}
    (F : TexWindowDisplacementTemplateLens a raw) (enter returned : Fin b→Bool)
    (code : Fin 7) (valid : code=3 ∨ code=6 ∨ code=5)
    (q : Fin 3) (x : Fin a) (y : Fin b) :
    let T:=texActualFirstChildOrderTemplateTableMaterial F enter returned
    let u:=texWindowDisplacementTemplateRows F returned (decide (code=5)) q x y
    T (texActualFirstChildTemplateModeMaterial code q) x y=
      ⟨texActualFirstChildTemplateModeMaterial code u.state,u.writeA,u.writeB,u.moveA,u.moveB⟩ := by
  intro T u
  have vals : q.val=0 ∨ q.val=1 ∨ q.val=2 := by have cap:=q.isLt; omega
  have cases : q=0 ∨ q=1 ∨ q=2 := by
    rcases vals with h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases valid with h|h|h <;> subst code <;> rcases cases with h|h|h <;> subst q <;> rfl

end TwoTapes.Physical.Preparation
