module
public import WindowTexWindowTemplateAdvance
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- True signed arc from the actual saved entry p to the actual
returned q in the same stationary record. Zero uses forward.
All coordinates occur as measured chart indices, never a bank
input or runtime numeric mode choice. -/
theorem texActualFirstChildReturnedArcAddressMaterial (S : Int) (p q i used : Nat)
    (length : used=if q<p then p-q else q-p) (hi : i≤used) :
    let reverse:=decide (q<p)
    let j:=if q<p then p-i else p+i
    texWindowTemplateBAddress reverse (S+Int.ofNat p) i=S+Int.ofNat j ∧
      j≤max p q ∧ (j=q ↔ i=used) := by
  intro reverse j
  by_cases neg : q<p
  · rw [ite_eq_left neg] at length
    have il : i≤p := by omega
    have dir : reverse=true := decide_eq_true neg
    have ji : j=p-i := ite_eq_left neg
    rw [dir,ji,Nat.max_eq_left neg.le]
    refine ⟨?_,by omega,by omega⟩
    change S+Int.ofNat p-Int.ofNat i=S+Int.ofNat (p-i)
    simp only [Int.ofNat_eq_natCast,Int.natCast_sub il]
    omega
  · have le : p≤q := by omega
    rw [ite_eq_right neg] at length
    have dir : reverse=false := decide_eq_false neg
    have ji : j=p+i := ite_eq_right neg
    rw [dir,ji,Nat.max_eq_right le]
    refine ⟨?_,by omega,by omega⟩
    change S+Int.ofNat p+Int.ofNat i=S+Int.ofNat (p+i)
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]

theorem texActualFirstChildReturnedArcChartMaterial {b : Nat}
    (marked : Fin b→Bool) (tape : Int→Fin b)
    (S : Int) (p q used : Nat)
    (length : used=if q<p then p-q else q-p)
    (chart : ∀ j≤max p q,marked (tape (S+Int.ofNat j))=decide (j=q))
    (ownsB : Int→Prop) (lease : ∀ j≤max p q,ownsB (S+Int.ofNat j)) :
    let reverse:=decide (q<p)
    (∀ i≤used,marked (tape (texWindowTemplateBAddress reverse (S+Int.ofNat p) i))=decide (i=used)) ∧
    (∀ i≤used,ownsB (texWindowTemplateBAddress reverse (S+Int.ofNat p) i)) ∧
    texWindowTemplateBAddress reverse (S+Int.ofNat p) used=S+Int.ofNat q := by
  intro reverse
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨addr,bound,equiv⟩:=texActualFirstChildReturnedArcAddressMaterial S p q i used length hi
    change texWindowTemplateBAddress reverse (S+Int.ofNat p) i=S+Int.ofNat (if q<p then p-i else p+i) at addr
    rw [addr]
    exact (chart _ bound).trans (decide_eq_decide.mpr equiv)
  · intro i hi
    obtain ⟨addr,bound,_⟩:=texActualFirstChildReturnedArcAddressMaterial S p q i used length hi
    change texWindowTemplateBAddress reverse (S+Int.ofNat p) i=S+Int.ofNat (if q<p then p-i else p+i) at addr
    rw [addr]
    exact lease _ bound
  · obtain ⟨addr,_,equiv⟩:=texActualFirstChildReturnedArcAddressMaterial S p q used used length le_rfl
    change texWindowTemplateBAddress reverse (S+Int.ofNat p) used=S+Int.ofNat (if q<p then p-used else p+used) at addr
    rw [addr,equiv.mpr rfl]

end TwoTapes.Physical.Preparation
