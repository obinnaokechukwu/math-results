module
public import WindowPhysicalReadOnlyBankAppend
public import WindowTexActualEpochRecordLeftGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualSavedLeftSeekRows {a b r : Nat} (hg : 0<r) : Table 2 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>if q=0 then ⟨if texEpochRecordLeftRead hg y then 1 else 0,x,y,.stay,
    if texEpochRecordLeftRead hg y then .stay else .right⟩ else ⟨q,x,y,.stay,.stay⟩

/-- Actual W-high→current saved-strip left, read-only and preserving
the shared marker for every remaining logical lane. The final
lane/failure separately retires it with the actual erase bank.
No other recordLeft search traverses this named corridor. -/
theorem texOriginalActualSavedLeftSeekOnly {a b r : Nat} (hg : 0<r)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W : Int) (m : Nat) (atWall : c.headB=W+Int.ofNat (6*m))
    (chart : ∀ i≤m+1,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=m+1))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤m+1,ownsB (c.headB+Int.ofNat i)) :
    let seek := texOriginalActualSavedLeftSeekRows (a:=a) hg
    let n := m+2
    let S := W+Int.ofNat (7*m+1)
    ReadOnlyBankRun seek c n 1 c.headA S ownsA ownsB := by
  intro seek n S
  have echoA (z : Int) : overwrite c.tapeA z (c.tapeA z)=c.tapeA := by
    funext i
    by_cases eq : i=z
    · subst i; simp [overwrite]
    · simp [overwrite,eq]
  have echoB (z : Int) : overwrite c.tapeB z (c.tapeB z)=c.tapeB := by
    funext i
    by_cases eq : i=z
    · subst i; simp [overwrite]
    · simp [overwrite,eq]
  have pre (t : Nat) (ht : t≤m+1) :
      run seek c t=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat t⟩ := by
    induction t with
    | zero =>
      change c=_
      cases c
      simp_all
    | succ t ih =>
      have before : t<m+1 := by omega
      have mark : texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat t))=false :=
        (chart t before.le).trans (decide_eq_false_iff_not.mpr (Nat.ne_of_lt before))
      change step seek (run seek c t)=_
      rw [ih before.le]
      unfold step seek texOriginalActualSavedLeftSeekRows
      dsimp only
      rw [ite_eq_left rfl,mark]
      simp only [Bool.false_eq_true,ite_false,echoA,echoB,Motion.delta,Int.add_zero]
      congr 1
      change c.headB+(t:Int)+1=c.headB+((t+1:Nat):Int)
      omega
  have atLast : c.headB+Int.ofNat (m+1)=S := by
    rw [atWall]
    dsimp [S]
    omega
  have stopMark : texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat (m+1)))=true :=
    (chart (m+1) le_rfl).trans (decide_eq_true_eq.mpr rfl)
  have final : run seek c n=⟨1,c.tapeA,c.tapeB,c.headA,S⟩ := by
    change step seek (run seek c (m+1))=_
    rw [pre (m+1) le_rfl]
    unfold step seek texOriginalActualSavedLeftSeekRows
    dsimp only
    rw [ite_eq_left rfl,stopMark]
    simp only [echoA,echoB,Motion.delta,Int.add_zero]
    rw [atLast]
    simp
  refine ⟨?_,final,?_⟩
  · intro t ht
    rw [pre t (by dsimp [n] at ht; omega)]
    change (0:Fin 2)≠1
    decide
  · intro t ht
    by_cases before : t≤m+1
    · rw [pre t before]
      exact ⟨park,lease t before⟩
    · have eq : t=n := by dsimp [n] at ht ⊢; omega
      rw [eq,final]
      exact ⟨park,atLast ▸ lease (m+1) le_rfl⟩

end TwoTapes.Physical.Preparation
