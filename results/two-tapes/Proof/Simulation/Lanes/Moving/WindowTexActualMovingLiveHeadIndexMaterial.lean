module
public import WindowTexActualMovingOrientedChildCaptureMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The genuine predicted m-tube gives the actual signed logical
slot index between 2m and 4m. The sign is never reselected. -/
theorem texActualMovingLiveHeadIndexMaterial {k:Nat}
    (center head:Fin k→Int)(reverse:Fin k→Bool)(m:Nat)
    (inside:∀l,center l-Int.ofNat m≤head l∧head l≤center l+Int.ofNat m):
    ∃ qAt:Fin k→Nat,(∀l,2*m≤qAt l∧qAt l≤4*m)∧
      ∀l,texActualOrientedWindowColumnMaterial (center l) m (reverse l) (qAt l)=head l :=by
  let offset:=fun l=>if reverse l then center l-head l+Int.ofNat (3*m) else head l-center l+Int.ofNat (3*m)
  let qAt:=fun l=>(offset l).toNat
  have range(l:Fin k):Int.ofNat (2*m)≤offset l ∧ offset l≤Int.ofNat (4*m):=by
    have h:=inside l
    unfold offset
    simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at h ⊢
    split <;> omega
  have cast(l:Fin k):Int.ofNat (qAt l)=offset l:=
    Int.toNat_of_nonneg ((Int.ofNat_le.mpr (Nat.zero_le _)).trans (range l).1)
  refine ⟨qAt,?_,?_⟩
  · intro l
    exact ⟨Int.ofNat_le.mp (by change Int.ofNat (2*m)≤Int.ofNat (qAt l); rw [cast]; exact (range l).1),Int.ofNat_le.mp (by change Int.ofNat (qAt l)≤Int.ofNat (4*m); rw [cast]; exact (range l).2)⟩
  · intro l
    unfold texActualOrientedWindowColumnMaterial
    have value:(qAt l:Int)=offset l:=cast l
    rw [value]
    unfold offset
    cases reverse l <;> simp only [Bool.false_eq_true,ite_false,ite_true,Int.ofNat_eq_natCast] <;> omega

end TwoTapes.Physical.Preparation
