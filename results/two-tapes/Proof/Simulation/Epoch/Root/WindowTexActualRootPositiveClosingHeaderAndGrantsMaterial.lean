module
public import WindowTexActualOuterEpochEnlargedArenaGrantsMaterial
public import WindowTexActualRootHeaderAtClosingHomeMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Read the same actually authored descending-address header
in the increasing-address Bp convention of the genuine forward
closing bank. This is the exact inverse coordinate crosswalk,
not equality with an independently authored header. -/
theorem texActualRootPositiveClosingHeaderForwardChartMaterial {b : Nat}
    (token first last : Fin b→Bool) (tape : Int→Fin b)
    (D0 Bp : Int) (s : Nat) (home : Bp=D0-Int.ofNat s)
    (actual : ∀ i,0<i → i≤s → let w:=tape (D0-Int.ofNat i);token w=true∧first w=decide (i=s)∧last w=decide (i=1)) :
    ∀ i<s,let w:=tape (Bp+Int.ofNat i);token w=true∧first w=decide (i=0)∧last w=decide (i+1=s) :=by
  intro i hi
  let j:=s-i
  have positive : 0<j:=by dsimp [j]; omega
  have jLe : j≤s:=Nat.sub_le _ _
  have cast : Int.ofNat j=Int.ofNat s-Int.ofNat i:=Int.ofNat_sub hi.le
  have addr : Bp+Int.ofNat i=D0-Int.ofNat j:=by rw [home,cast]; omega
  rw [addr]
  have h:=actual j positive jLe
  have lo : decide (j=s)=decide (i=0):=decide_eq_decide.mpr (by dsimp [j]; omega)
  have high : decide (j=1)=decide (i+1=s):=decide_eq_decide.mpr (by dsimp [j]; omega)
  exact ⟨h.1,h.2.1.trans lo,h.2.2.trans high⟩

/-- Actual positive return header walk, caller cell and stationary
copy corridor are licensed by the very same enlarged arena as
the opening and recursive frame. Physical blocks=n=k+10, not a
different logical lane count, and no arbitrary extra grant. -/
theorem texActualRootPositiveClosingArenaGrantsMaterial
    (k K s : Nat) (D0 Bp : Int) (home : Bp=D0-Int.ofNat s) :
    let N:=2^s
    let arena:=texActualOuterEpochArenaRadiusMaterial k K
    let ownsA:=TexActualOuterEpochArenaWithinMaterial 0 arena N
    let ownsB:=TexActualOuterEpochArenaWithinMaterial D0 arena N
    (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ownsA z∧ownsA z) ∧
    (∀ i≤s,ownsB (Bp+Int.ofNat i)) ∧ ownsB (Bp-1) ∧
    ∀ i≤4*N,ownsB (Bp+Int.ofNat s+Int.ofNat i) :=by
  intro N arena ownsA ownsB
  have grants:=texActualOuterEpochEnlargedArenaGrantsMaterial k K s D0
  refine ⟨fun z lo hi=>⟨grants.1 z lo hi,grants.1 z lo hi⟩,?_,?_,?_⟩
  · intro i hi
    have cast : Int.ofNat (s-i)=Int.ofNat s-Int.ofNat i:=Int.ofNat_sub hi
    have addr : Bp+Int.ofNat i=D0-Int.ofNat (s-i):=by rw [home,cast]; omega
    rw [addr]
    exact grants.2.2.1 (s-i) (by omega)
  · have cast : Int.ofNat (s+1)=Int.ofNat s+1:=by simp
    have addr : Bp-1=D0-Int.ofNat (s+1):=by rw [home,cast]; omega
    rw [addr]
    exact grants.2.2.1 (s+1) le_rfl
  · intro i hi
    have addr : Bp+Int.ofNat s+Int.ofNat i=D0+Int.ofNat i:=by rw [home]; omega
    rw [addr]
    exact grants.2.1 i hi

end TwoTapes.Physical.Preparation
