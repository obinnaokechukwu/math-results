module

public import DoubleCritical.CopyJoinLoss
public import DoubleCritical.ExtensionTransport
public import DoubleCritical.JoinExtension

/-! Exact two-added-vertex extension of the common R-fold join in §7.
For R≥2 choose a distinguished copy and a distinct copy; the residual
join is vertex-critical. The two actual old neighborhoods are the
transport of the original bit extension that sees all other copies. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

def commonBitNeighborhood (F : SimpleGraph V) (i : I) (β : V→Bool) :
    Bool → Set (I×V) :=
  transportNeighborhood (splitCopyIso F i).symm (joinExtensionNeighborhood (bitNeighborhood β))

theorem commonBitExtension (F : SimpleGraph V) (β : V→Bool)
    (hbit : BitProperty F β) (i j : I) (hij : j≠i) :
    IsExtension (copyJoin F) (commonBitNeighborhood F i β) := by
  classical
  let _ : Nonempty (OtherCopies i) := ⟨⟨j,hij⟩⟩
  have hother : VertexCritical (copyJoin (I:=OtherCopies i) F) :=
    vertexCritical_copyJoin F hbit.1
  have he := bit_property_join_extension F (copyJoin (I:=OtherCopies i) F) β hbit hother
  exact isExtension_transport (splitCopyIso F i).symm
    (joinExtensionNeighborhood (bitNeighborhood β)) he

end DoubleCritical.ProductIsolation
