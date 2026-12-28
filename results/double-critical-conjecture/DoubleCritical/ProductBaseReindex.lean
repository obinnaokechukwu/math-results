module

public import DoubleCritical.CopyJoinLoss
public import DoubleCritical.ExtensionTransport

/-! Section 7: a product base of one selected copy and its literal bit
slots/surplus copies is the common finite complete join, after reindexing.
There is no optional extra graph in this use of §4. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

universe u v w

variable {I : Type u} {V : Type v} [DecidableEq I]
variable {b : ℕ} {width : Fin b→ℕ} {extra : ℕ}

/-- The bit and surplus slots biject to all indices except the selected
factor. The empty optional factor contributes no old vertices. -/
def productBaseSplitIso (F : SimpleGraph V) (i : I)
    (e : Slots width extra ≃ OtherCopies i) :
    productBase width extra F F (⊥ : SimpleGraph PEmpty) ≃g
      join F (copyJoin (I:=OtherCopies i) F) where
  toEquiv := Equiv.sumCongr (Equiv.refl V)
    ((Equiv.sumEmpty (Slots width extra × V) PEmpty).trans
      (Equiv.prodCongr e (Equiv.refl V)))
  map_rel_iff' := by
    rintro (x | x | x) (y | y | y)
    · rfl
    · rfl
    · exact y.elim
    · rfl
    · change (e x.1 ≠ e y.1 ∨ F.Adj x.2 y.2) ↔
        (x.1 ≠ y.1 ∨ F.Adj x.2 y.2)
      simp
    · exact y.elim
    · exact x.elim
    · exact x.elim
    · exact x.elim

def productBaseIso (F : SimpleGraph V) (i : I)
    (e : Slots width extra ≃ OtherCopies i) :
    productBase width extra F F (⊥ : SimpleGraph PEmpty) ≃g
      copyJoin (I:=I) F :=
  (productBaseSplitIso F i e).trans (splitCopyIso F i).symm

theorem productBaseIso_selected (F : SimpleGraph V) (i : I)
    (e : Slots width extra ≃ OtherCopies i) (x : V) :
    productBaseIso F i e (Sum.inl x)=(i,x) := by
  rfl

theorem productBaseIso_target_image (F : SimpleGraph V) (i : I)
    (e : Slots width extra ≃ OtherCopies i) (X : Set V) :
    productBaseIso.{u,v,w} F i e '' (Sum.inl '' X) = (fun x => (i,x)) '' X := by
  ext z
  constructor
  · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(productBaseIso_selected.{u,v,w} F i e x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Sum.inl x,⟨x,hx,rfl⟩,productBaseIso_selected.{u,v,w} F i e x⟩

end DoubleCritical.ProductIsolation
