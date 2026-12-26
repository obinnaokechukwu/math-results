module
public import WindowTexOriginalHierarchyPhysicalWriteThreeWholeMaterial
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Faithful block coding at literal physical addresses. The
first v cells of one width-a block are actual unary marks;
the next is a real zero (or uninitialized blank when v=0).
No property is required of its irrelevant suffix. -/
def TexHierarchyPhysicalEncodedSymbolMaterial (tape : Int→Option Bool) (address : Int) (v : Nat) : Prop :=
  (∀ i<v,tape (address+Int.ofNat i)=some true) ∧ tape (address+Int.ofNat v)≠some true

def texHierarchyPhysicalBlockAddressMaterial (base : Int) (width : Nat) (z : Int) : Int :=
  base+Int.ofNat width*z

def TexHierarchyPhysicalEncodedTapeMaterial {a : Nat} (tape : Int→Option Bool) (base : Int)
    (original : Int→Fin a) : Prop :=
  ∀ z,TexHierarchyPhysicalEncodedSymbolMaterial tape (texHierarchyPhysicalBlockAddressMaterial base a z) (original z).val

/-- For distinct logical cells, the literal width-a blocks are
disjoint through all actual relevant mark/delimiter indices.
This is the exact exterior custody geometry used by the real
block writer, not a numerical-address instruction in the row. -/
theorem texHierarchyPhysicalEncodedBlocksApartMaterial (a i new : Nat) (hi : i<a) (hn : new<a)
    (base z h : Int) (other : z≠h) :
    let cell:=texHierarchyPhysicalBlockAddressMaterial base a z+Int.ofNat i
    let write:=texHierarchyPhysicalBlockAddressMaterial base a h
    cell<write∨write+Int.ofNat new<cell :=by
  intro cell write
  have ap : 0<a:=by omega
  have apos : 0<(Int.ofNat a):=by simp only [Int.ofNat_eq_natCast];omega
  by_cases left : z<h
  · have near : z+1≤h:=by omega
    have order := Int.mul_le_mul_of_nonneg_left near (show 0≤Int.ofNat a from Int.le_of_lt apos)
    have product : Int.ofNat a*z+Int.ofNat a≤Int.ofNat a*h:=by
      have eq : Int.ofNat a*(z+1)=Int.ofNat a*z+Int.ofNat a:=by ring
      rw [eq] at order
      exact order
    left
    dsimp [cell,write,texHierarchyPhysicalBlockAddressMaterial]
    have small : (i:Int)<(a:Int):=by omega
    simp only [Int.ofNat_eq_natCast] at product
    omega
  · have near : h+1≤z:=by omega
    have order := Int.mul_le_mul_of_nonneg_left near (show 0≤Int.ofNat a from Int.le_of_lt apos)
    have product : Int.ofNat a*h+Int.ofNat a≤Int.ofNat a*z:=by
      have eq : Int.ofNat a*(h+1)=Int.ofNat a*h+Int.ofNat a:=by ring
      rw [eq] at order
      exact order
    right
    dsimp [cell,write,texHierarchyPhysicalBlockAddressMaterial]
    have small : (new:Int)<(a:Int):=by omega
    have nonneg : 0≤(i:Int):=Int.natCast_nonneg _
    simp only [Int.ofNat_eq_natCast] at product
    omega

/-- Actual unary block write preserves the entire logical
encoded tape under the original one-cell overwrite, using
the proved physical exterior behavior and disjoint address
geometry. The new symbol's real delimiter is explicit. -/
theorem texHierarchyPhysicalEncodedTapeWriteMaterial {a : Nat}
    (before after : Int→Option Bool) (base h : Int) (original : Int→Fin a) (new : Fin a)
    (encoded : TexHierarchyPhysicalEncodedTapeMaterial before base original)
    (marks : ∀ i<new.val,after (texHierarchyPhysicalBlockAddressMaterial base a h+Int.ofNat i)=some true)
    (delimiter : after (texHierarchyPhysicalBlockAddressMaterial base a h+Int.ofNat new.val)=some false)
    (exterior : ∀ z,z<texHierarchyPhysicalBlockAddressMaterial base a h∨
      texHierarchyPhysicalBlockAddressMaterial base a h+Int.ofNat new.val<z → after z=before z) :
    TexHierarchyPhysicalEncodedTapeMaterial after base (fun z=>if z=h then new else original z):=by
  intro z
  by_cases here : z=h
  · subst z
    change TexHierarchyPhysicalEncodedSymbolMaterial after (texHierarchyPhysicalBlockAddressMaterial base a h) (if h=h then new else original h).val
    rw [ite_eq_left rfl]
    refine ⟨marks,?_⟩
    rw [delimiter]
    decide
  · change TexHierarchyPhysicalEncodedSymbolMaterial after (texHierarchyPhysicalBlockAddressMaterial base a z) (if z=h then new else original z).val
    rw [ite_eq_right here]
    obtain ⟨oldMarks,oldEnd⟩:=encoded z
    refine ⟨?_,?_⟩
    · intro i hi
      rw [exterior _ (texHierarchyPhysicalEncodedBlocksApartMaterial a i new.val (Nat.lt_trans hi (original z).isLt) new.isLt base z h here)]
      exact oldMarks i hi
    · rw [exterior _ (texHierarchyPhysicalEncodedBlocksApartMaterial a (original z).val new.val (original z).isLt new.isLt base z h here)]
      exact oldEnd

theorem texHierarchyPhysicalBlockAddressMotionMaterial (base : Int) (width : Nat) (h : Int) (m : TwoTapes.StagedDecoder.Motion) :
    texHierarchyPhysicalBlockAddressMaterial base width h+Int.ofNat width*m.offset=
      texHierarchyPhysicalBlockAddressMaterial base width (h+m.offset):=by
  unfold texHierarchyPhysicalBlockAddressMaterial
  ring

end TwoTapes.Physical.Preparation
