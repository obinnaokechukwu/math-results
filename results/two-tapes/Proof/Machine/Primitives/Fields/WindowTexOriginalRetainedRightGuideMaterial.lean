module
public import WindowTexCyclicMeasuredParkedBSeek
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Physically reach the parental right navigation guide from the
stationary writeback edge. This guide is *not* the independent newly
written stationary edge or the bit of the Bc-1 opcode. -/
def texOriginalRetainedSeekParentRight {a b : Nat} (guide : Fin b → Bool) : Table 2 a b :=
  fun q x y => if q=0 then ⟨if guide y then 1 else 0,x,y,.stay,if guide y then .stay else .right⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalRetainedActualParentRight {a b : Nat}
    (g : Fin b → Bool) (c : Configuration 2 a b) (start : c.state=0) (right : Int)
    (order : c.headB≤right)
    (chart : ∀ z,c.headB≤z → z≤right → g (c.tapeB z)=decide (z=right))
    (ownsA ownsB : Int → Prop) (parked : ownsA c.headA)
    (lease : ∀ z,c.headB≤z → z≤right → ownsB z) :
    ReadOnlyBankRun (texOriginalRetainedSeekParentRight g) c ((right-c.headB).toNat+1)
      1 c.headA right ownsA ownsB := by
  let T := texOriginalRetainedSeekParentRight (a:=a) g
  let width := (right-c.headB).toNat+1
  have dist : Int.ofNat (right-c.headB).toNat=right-c.headB := Int.toNat_of_nonneg (by omega)
  have addr (i : Nat) : signedRulerAddress c.headB .right i=c.headB+Int.ofNat i := by
    change c.headB+1*Int.ofNat i=_
    rw [Int.one_mul]
  have ran (i : Nat) (h : i<width) : c.headB≤c.headB+Int.ofNat i ∧ c.headB+Int.ofNat i≤right := by
    have small : i≤(right-c.headB).toNat := by dsimp [width] at h; omega
    have h₁ : Int.ofNat i≤Int.ofNat (right-c.headB).toNat := Int.ofNat_le.mpr small
    rw [dist] at h₁
    have nn : 0≤Int.ofNat i := Int.natCast_nonneg _
    omega
  have mark (i : Nat) (h : i<width) :
    g (c.tapeB (signedRulerAddress c.headB .right i))=decide (i+1=width) := by
    obtain ⟨lo,hi⟩ := ran i h
    rw [addr,chart _ lo hi]
    have eq : (c.headB+Int.ofNat i=right)=(i+1=width) := propext (by
      constructor
      · intro same
        have idx : Int.ofNat i=Int.ofNat (right-c.headB).toNat := by rw [dist]; omega
        change i+1=(right-c.headB).toNat+1
        rw [Int.ofNat_inj.mp idx]
      · intro same
        change i+1=(right-c.headB).toNat+1 at same
        rw [show i=(right-c.headB).toNat by omega,dist]
        omega)
    simp only [eq]
  obtain ⟨early,stop,whereAt,holds⟩ := texMeasuredParkedBSeek T (0 : Fin 2) (1 : Fin 2) g .right
    (fun x y=>by simp [T,texOriginalRetainedSeekParentRight]) c width (Nat.succ_pos _) start mark
    ownsA ownsB parked (fun i hi=>by rw [addr]; exact lease _ (ran i hi).1 (ran i hi).2)
  rw [addr] at whereAt
  have place : (run T c width).headB=right := by
    change (run T c width).headB=c.headB+Int.ofNat ((right-c.headB).toNat+1-1) at whereAt
    rw [Nat.add_sub_cancel,dist] at whereAt
    omega
  refine ⟨?_,?_,?_⟩
  · intro t h
    rw [early t h]
    decide
  · obtain ⟨aTip,ta,tb,_,_⟩ := holds width (Nat.le_refl _)
    have cfg (w : Configuration 2 a b) : w=⟨w.state,w.tapeA,w.tapeB,w.headA,w.headB⟩ := by cases w; rfl
    calc
      run T c width=⟨(run T c width).state,(run T c width).tapeA,(run T c width).tapeB,
        (run T c width).headA,(run T c width).headB⟩ := cfg _
      _=⟨1,c.tapeA,c.tapeB,c.headA,right⟩ := by rw [stop,aTip,ta,tb,place]
  · intro t cap
    exact (holds t cap).2.2.2

end TwoTapes.Physical.Preparation
