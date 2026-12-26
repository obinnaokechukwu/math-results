module
public import WindowTexOriginalActualShiftFindsActiveStageInlet
public import WindowTexOriginalRetainedRightGuideMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Genuine W-high to reusable child Bc. Follow the actual
inner caller-right guide, never a sign/saved/local window bit.
Stop at literal Bc−1, then pay one right echo. A is parked
at its actual current slot. -/
def texOriginalActualMovingCrossToChild {a b : Nat} : Table 2 a b :=
  fun q x y=>if q=0 then ⟨1,x,y,.stay,.right⟩ else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualMovingFindsSiblingHeader {a b : Nat} (guide : Fin b → Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (W Bc : Int) (m n : Nat) (atWall : c.headB=W+Int.ofNat (6*m))
    (layout : Bc=W+Int.ofNat ((n+2)*m)) (room : c.headB≤Bc-1)
    (chart : ∀ z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (ownsA ownsB : Int → Prop) (park : ownsA c.headA) (lease : ∀ z,c.headB≤z → z≤Bc → ownsB z) :
    let seek:=texOriginalActualShiftChildRightSeek (a:=a) guide
    let cross:=texOriginalActualMovingCrossToChild (a:=a) (b:=b)
    let T:=phaseSpliceTable seek cross (1:Fin 2) (0:Fin 2)
    let d:=((Bc-1)-c.headB).toNat+1
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 c) (d+1) (phaseSpliceNewMode 2 (1:Fin 2))
      c.headA Bc ownsA ownsB ∧ d+1≤(n+2)*m+2 := by
  intro seek cross T d
  have cast : Int.ofNat ((Bc-1)-c.headB).toNat=(Bc-1)-c.headB := Int.toNat_of_nonneg (by omega)
  have first : ReadOnlyBankRun seek c d 1 c.headA (Bc-1) ownsA ownsB :=
    texOriginalRetainedActualParentRight guide c entry (Bc-1) room chart ownsA ownsB park
      (fun z lo hi=>lease z lo (by omega))
  let x : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA,Bc-1⟩
  have echo {n : Nat} (f : Int → Fin n) (z : Int) : overwrite f z (f z)=f := by
    funext i; by_cases eq : i=z <;> simp [overwrite,eq]
  have endExact : run cross x 1=⟨1,c.tapeA,c.tapeB,c.headA,Bc⟩ := by
    change step cross x=_
    unfold step
    dsimp only [cross,x,texOriginalActualMovingCrossToChild]
    rw [ite_eq_left rfl,echo,echo]
    simp only [Motion.delta,Int.add_zero]
    rw [show Bc-1+1=Bc by omega]
  have second : ReadOnlyBankRun cross x 1 1 c.headA Bc ownsA ownsB := by
    refine ⟨?_,endExact,?_⟩
    · intro t ht
      have zero:t=0 := by omega
      subst t
      change (0:Fin 2)≠1
      decide
    · intro t ht
      rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact ⟨park,lease (Bc-1) room (by omega)⟩
      · rw [endExact]; exact ⟨park,lease Bc (by omega) le_rfl⟩
  refine ⟨readOnlyBankAppend seek cross c d 1 (1:Fin 2) (0:Fin 2) (1:Fin 2) c.headA (Bc-1) c.headA Bc
    ownsA ownsB first second (by decide),?_⟩
  have len : ((Bc-1)-c.headB).toNat≤(n+2)*m := by
    apply Int.ofNat_le.mp
    change Int.ofNat ((Bc-1)-c.headB).toNat≤Int.ofNat ((n+2)*m)
    calc
      Int.ofNat ((Bc-1)-c.headB).toNat = Bc-1-c.headB := cast
      _ = Int.ofNat ((n+2)*m)-Int.ofNat (6*m)-1 := by rw [layout,atWall]; omega
      _ ≤ Int.ofNat ((n+2)*m) := by
        have nn:0≤Int.ofNat (6*m):=Int.natCast_nonneg (6*m)
        omega
  dsimp [d]; omega

end TwoTapes.Physical.Preparation
