module
public import WindowTexOriginalWritebackActualBothHomes
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The direction-specific physical W source endpoint is found only
after leaving the caller Bc-1 word. The selected endpoint plane was
cleared over the bounded open parent corridor and written only by
actual W endpoint author; the other W endpoint uses a distinct bit. -/
def texOriginalRetainedLeaveRightGuide {a b : Nat} : Table 2 a b :=
  fun q x y => if q=0 then ⟨1,x,y,.stay,.left⟩ else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalRetainedActuallyFindsSignedWStart {a b : Nat}
    (lo hi : Fin b → Bool) (reverse : Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (right Wlo Whi : Int) (atRight : c.headB=right) (ordered : Wlo≤Whi) (inside : Whi<right)
    (Wlow : ∀ z,Wlo≤z → z≤Whi → lo (c.tapeB z)=decide (z=Wlo))
    (Whigh : ∀ z,Wlo≤z → z≤Whi → hi (c.tapeB z)=decide (z=Whi))
    (outside : ∀ z,Whi<z → z<right → lo (c.tapeB z)=false ∧ hi (c.tapeB z)=false)
    (ownsA ownsB : Int → Prop) (aOwn : ownsA c.headA) (rightOwn : ownsB right)
    (lease : ∀ z,Wlo≤z → z<right → ownsB z) :
    let target := if reverse then Whi else Wlo
    let mark := if reverse then hi else lo
    let old := texOriginalRetainedLeaveRightGuide (a:=a) (b:=b)
    let next := texOriginalWritebackParkedBLeftTable (a:=a) mark
    let T := phaseSpliceTable old next (1 : Fin 2) (0 : Fin 2)
    let time := 1+((right-1-target).toNat+1)
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 c) time (phaseSpliceNewMode 2 (1 : Fin 2))
      c.headA target ownsA ownsB := by
  intro target mark old next _T _time
  have leave : run old c 1=⟨1,c.tapeA,c.tapeB,c.headA,right-1⟩ := by
    have echo {n : Nat} (t : Int → Fin n) (z : Int) : overwrite t z (t z)=t := by
      funext x
      by_cases here : x=z <;> simp [overwrite,here]
    change TwoTapes.Physical.step old c=_
    unfold TwoTapes.Physical.step
    dsimp only
    rw [entry]
    change (⟨1,overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+0,c.headB+(-1)⟩ :
      Configuration 2 a b)=_
    rw [echo,echo,Int.add_zero,atRight]
    rfl
  have first : ReadOnlyBankRun old c 1 1 c.headA (right-1) ownsA ownsB := by
    refine ⟨?_,leave,?_⟩
    · intro t before
      have zero : t=0 := by omega
      subst t
      change c.state≠1
      rw [entry]
      decide
    · intro t cap
      rcases (show t=0∨t=1 by omega) with rfl|rfl
      · change ownsA c.headA ∧ ownsB c.headB
        rw [atRight]
        exact ⟨aOwn,rightOwn⟩
      · rw [leave]
        change ownsA c.headA ∧ ownsB (right-1)
        exact ⟨aOwn,lease (right-1) (by omega) (by omega)⟩
  let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,right-1⟩
  have above : Wlo≤target := by cases reverse <;> simp [target,ordered]
  have below : target≤right-1 := by cases reverse <;> simp [target] <;> omega
  have chart (z : Int) (loz : target≤z) (hiz : z≤right-1) :
      mark (x.tapeB z)=decide (z=target) := by
    change mark (c.tapeB z)=_
    have inLeft : Wlo≤z := above.trans loz
    by_cases within : z≤Whi
    · cases reverse
      · exact Wlow z inLeft within
      · exact Whigh z inLeft within
    · have out := outside z (by omega) (by omega)
      have different : z≠target := by cases reverse <;> simp [target] <;> omega
      rw [decide_eq_false different]
      cases reverse
      · exact out.1
      · exact out.2
  have read (z : Int) (loz : target≤z) (hiz : z≤right-1) : ownsB z :=
    lease z (above.trans loz) (by omega)
  have measured := texOriginalWritebackActualParkedBHome mark x rfl target (right-1)
    below (Int.le_refl _) chart ownsA ownsB aOwn read
  exact readOnlyBankAppend old next c 1 ((right-1-target).toNat+1) 1 0 1 c.headA (right-1)
    c.headA target ownsA ownsB first measured (Nat.succ_pos _)

end TwoTapes.Physical.Preparation
