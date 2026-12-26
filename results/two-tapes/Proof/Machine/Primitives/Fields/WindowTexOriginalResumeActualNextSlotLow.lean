module
public import WindowTexCyclicMeasuredParkedBSeek
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Leave the present slot-low before seeking. The arithmetic B head is
parked; the next slot-low is the first accepted A guide, not a fabricated
coordinate supplied to the table. -/
def texOriginalResumeNextSlotLowTable {a b : Nat} (low : Fin a → Bool) : Table 3 a b :=
  fun q x y =>
    if q=0 then ⟨1,x,y,.right,.stay⟩ else
    if q=1 then ⟨if low x then 2 else 1,x,y,if low x then .stay else .right,.stay⟩ else
    ⟨q,x,y,.stay,.stay⟩

theorem texOriginalResumeActualNextSlotLow {a b : Nat}
    (low : Fin a → Bool) (seed : Configuration 3 a b) (start : seed.state=0)
    (width : Nat) (positive : 0<width)
    (chart : ∀ i<width, low (seed.tapeA (seed.headA+Int.ofNat (i+1)))=decide (i+1=width))
    (ownsA ownsB : Int → Prop) (initialA : ownsA seed.headA) (parked : ownsB seed.headB)
    (lease : ∀ i<width,ownsA (seed.headA+Int.ofNat (i+1))) :
    ReadOnlyBankRun (texOriginalResumeNextSlotLowTable low) seed (1+width) 2
      (seed.headA+Int.ofNat width) seed.headB ownsA ownsB := by
  let T := texOriginalResumeNextSlotLowTable (b:=b) low
  let swap := fun x : Configuration 3 a b =>
    (⟨x.state,x.tapeB,x.tapeA,x.headB,x.headA⟩ : Configuration 3 b a)
  let mirror : Table 3 b a := fun q y x =>
    let r := T q x y
    ⟨r.state,r.writeB,r.writeA,r.moveB,r.moveA⟩
  let after : Configuration 3 a b := ⟨1,seed.tapeA,seed.tapeB,seed.headA+1,seed.headB⟩
  have echo {n : Nat} (f : Int → Fin n) (z : Int) : overwrite f z (f z)=f := by
    funext w
    by_cases eq : w=z <;> simp [overwrite,eq]
  have onFirst : run T seed 1=after := by
    change step T seed=_
    unfold step
    dsimp only
    have row : T seed.state (seed.tapeA seed.headA) (seed.tapeB seed.headB)=
      ⟨1,seed.tapeA seed.headA,seed.tapeB seed.headB,.right,.stay⟩ := by
      rw [start]
      rfl
    rw [row]
    change (⟨1,overwrite seed.tapeA seed.headA (seed.tapeA seed.headA),
      overwrite seed.tapeB seed.headB (seed.tapeB seed.headB),seed.headA+1,seed.headB+0⟩ :
      Configuration 3 a b)=after
    rw [echo,echo,Int.add_zero]
  have mirrorRun (i : Nat) : run mirror (swap after) i=swap (run T after i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change step mirror (run mirror (swap after) i)=swap (step T (run T after i))
      rw [ih]
      rfl
  have se (i : Nat) : signedRulerAddress (swap after).headB .right i=
      seed.headA+Int.ofNat (i+1) := by
    change seed.headA+1+1*Int.ofNat i=seed.headA+Int.ofNat (i+1)
    rw [Int.one_mul]
    have rawAdd : Int.ofNat (i+1)=Int.ofNat i+1 := (Int.ofNat_add_ofNat i 1).symm
    rw [rawAdd]
    omega
  obtain ⟨early,stop,head,all⟩ := texMeasuredParkedBSeek mirror (1 : Fin 3) (2 : Fin 3)
    low .right (fun x y => by simp [mirror,T,texOriginalResumeNextSlotLowTable]) (swap after)
    width positive rfl (fun i hi => by rw [se]; exact chart i hi)
    ownsB ownsA parked (fun i hi => by rw [se]; exact lease i hi)
  have pay (i : Nat) : run T seed (1+i)=run T after i := by
    induction i with
    | zero => exact onFirst
    | succ i ih =>
      change step T (run T seed (1+i))=step T (run T after i)
      rw [ih]
  have full (i : Nat) : run mirror (swap after) i=swap (run T seed (1+i)) := by
    rw [pay]
    exact mirrorRun i
  refine ⟨?_,?_,?_⟩
  · intro t inside
    by_cases h : t=0
    · subst t
      change seed.state≠2
      rw [start]
      decide
    · let i := t-1
      have time : 1+i=t := by dsimp [i]; omega
      have live : i<width := by dsimp [i]; omega
      have h := early i live
      rw [full i,time] at h
      change (run T seed t).state=1 at h
      rw [h]
      decide
  · have h := all width (Nat.le_refl _)
    rw [full width] at h head stop
    rw [se,show width-1+1=width by omega] at head
    have q : (run T seed (1+width)).state=2 := stop
    have a : (run T seed (1+width)).headA=seed.headA+Int.ofNat width := head
    have b : (run T seed (1+width)).headB=seed.headB := h.1
    have ta : (run T seed (1+width)).tapeA=seed.tapeA := h.2.2.1
    have tb : (run T seed (1+width)).tapeB=seed.tapeB := h.2.1
    change run T seed (1+width)=_
    cases r : run T seed (1+width)
    rw [r] at q a b ta tb
    cases q
    cases a
    cases b
    cases ta
    cases tb
    rfl
  · intro t fit
    by_cases h : t=0
    · subst t
      exact ⟨initialA,parked⟩
    · let i := t-1
      have time : 1+i=t := by dsimp [i]; omega
      have cap : i≤width := by dsimp [i]; omega
      have h := all i cap
      rw [full i,time] at h
      exact ⟨h.2.2.2.2,h.2.2.2.1⟩

end TwoTapes.Physical.Preparation
