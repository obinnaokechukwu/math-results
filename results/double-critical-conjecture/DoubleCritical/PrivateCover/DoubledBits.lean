module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Exact duplicated-bit lifting mechanism (Lemma 3.1)
For each direction, two independently selectable bits are retained.
If the ambient additive group has exponent two on the list of
directions, either bit can be prescribed and the other chosen so that
their total equals the requested single coefficient. This helper does
not claim that a direction list of length ≤48j has yet been constructed.
-/

@[expose] public section
namespace DoubleCritical.PrivateCover
open scoped BigOperators

variable {I V : Type*} [DecidableEq I] [Fintype I] [AddCommGroup V]

def singleBitSum (d : I→V) (c : I→Bool) : V :=
  ∑ i, if c i then d i else 0

def doubleBitSum (d : I→V) (w : I→Bool→Bool) : V :=
  ∑ i, ((if w i false then d i else 0)+(if w i true then d i else 0))

/-- Keep the prescribed bit, set the paired bit to the required parity;
for all other directions use just their first copy. -/
def doubleWord (c : I→Bool) (q : I) (b a : Bool) : I→Bool→Bool :=
  fun i k =>
    if i=q then
      if k=b then a else if c i = a then false else true
    else
      if k=false then c i else false

omit [Fintype I] in
theorem doubleWord_prescribed (c : I→Bool) (q : I) (b a : Bool) :
    doubleWord c q b a q b=a := by
  simp [doubleWord]

theorem doubleWord_sum (d : I→V) (hd : ∀ i,d i+d i=0)
    (c : I→Bool) (q : I) (b a : Bool) :
    doubleBitSum d (doubleWord c q b a) = singleBitSum d c := by
  unfold doubleBitSum singleBitSum
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : i=q
  · subst i
    cases b <;> cases a <;> cases hc : c q <;>
      simp [doubleWord,hc,hd]
  · simp [doubleWord,he]

/-- For any genuinely represented point, prespecifying any one bit
does not remove that point from the doubled image. This supplies the
fixed-bit step once the span/coordinate representation is established. -/
theorem doubleBit_reach (d : I→V) (hd : ∀ i,d i+d i=0)
    {x : V} (hx : ∃ c : I→Bool, singleBitSum d c=x)
    (q : I) (b a : Bool) :
    ∃ w : I→Bool→Bool, doubleBitSum d w=x ∧ w q b=a := by
  obtain ⟨c,hc⟩ := hx
  exact ⟨doubleWord c q b a, (doubleWord_sum d hd c q b a).trans hc,
    doubleWord_prescribed c q b a⟩

end DoubleCritical.PrivateCover
