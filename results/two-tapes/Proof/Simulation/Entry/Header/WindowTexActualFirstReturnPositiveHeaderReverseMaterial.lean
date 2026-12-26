module
public import WindowTexOriginalActualRetainedParkedBReverse
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A single real paid B-left row; no inspection of the record
body is used as a header marker. -/
def texActualFirstReturnOneLeftTableMaterial {a b : Nat} : Table 2 a b :=
  fun q x y=>if q=0 then ⟨1,x,y,.stay,.left⟩ else ⟨q,x,y,.stay,.stay⟩

theorem texActualFirstReturnOneLeftMeasuredMaterial {a b : Nat}
    (c : Configuration 2 a b) (entry : c.state=0)
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (here : ownsB c.headB) (left : ownsB (c.headB-1)) :
    ReadOnlyBankRun texActualFirstReturnOneLeftTableMaterial c 1 1 c.headA (c.headB-1) ownsA ownsB := by
  have echo {d : Nat} (w : Int→Fin d) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z
    · subst i
      simp [overwrite]
    · simp [overwrite,eq]
  have done : run texActualFirstReturnOneLeftTableMaterial c 1=⟨1,c.tapeA,c.tapeB,c.headA,c.headB-1⟩ := by
    change step texActualFirstReturnOneLeftTableMaterial c=_
    unfold step texActualFirstReturnOneLeftTableMaterial
    dsimp only
    rw [ite_eq_left entry,echo,echo]
    change (⟨1,c.tapeA,c.tapeB,c.headA+0,c.headB+(-1)⟩ : Configuration 2 a b)=_
    rw [Int.add_zero,Int.sub_eq_add_neg]
  refine ⟨?_,done,?_⟩
  · intro t ht
    have zero : t=0 := by omega
    subst t
    change c.state≠1
    rw [entry]
    decide
  · intro t ht
    have casesT : t=0 ∨ t=1 := by omega
    rcases casesT with rfl|rfl
    · exact ⟨park,here⟩
    · rw [done]
      exact ⟨park,left⟩

/-- The positive branch knows its actual token was read at Bc.
Only this compile-time branch rewinds a positive returned header.
The true first marker on that header stops the physical seek,
after e+1 paid ticks including the initial left row. -/
def texActualFirstReturnPositiveHeaderReverseTableMaterial {a b : Nat}
    (first : Fin b→Bool) : Table (2+2) a b :=
  phaseSpliceTable texActualFirstReturnOneLeftTableMaterial
    (taggedSeekTable .b .reverse (fun _ : Fin a=>false) first) 1 0

theorem texActualFirstReturnPositiveHeaderReverseMeasuredMaterial {a b : Nat}
    (first : Fin b→Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (Bc : Int) (e : Nat) (pos : 0<e) (pose : c.headB=Bc+Int.ofNat e)
    (chart : ∀ z,Bc≤z→z<c.headB→first (c.tapeB z)=decide (z=Bc))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ z,Bc≤z→z≤c.headB → ownsB z) :
    ReadOnlyBankRun (texActualFirstReturnPositiveHeaderReverseTableMaterial first)
      (phaseSpliceOldCfg 2 c) (1+e) (phaseSpliceNewMode 2 1) c.headA Bc ownsA ownsB := by
  simp only [Int.ofNat_eq_natCast] at pose
  have left : Bc≤c.headB-1 := by rw [pose]; omega
  have here : Bc≤c.headB := by rw [pose]; omega
  let mid : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB-1⟩
  have prior :=texActualFirstReturnOneLeftMeasuredMaterial c entry ownsA ownsB park
    (lease _ here le_rfl) (lease _ left (by omega))
  have later :=texOriginalActualRetainedParkedBReverse first mid rfl Bc left
    (fun z lo hi=>chart z lo (by change z≤c.headB-1 at hi; omega))
    ownsA ownsB park (fun z lo hi=>lease z lo (by change z≤c.headB-1 at hi; omega))
  have count : (mid.headB-Bc).toNat+1=e := by
    change (c.headB-1-Bc).toNat+1=e
    rw [pose]
    omega
  have measured : ReadOnlyBankRun (taggedSeekTable .b .reverse (fun _ : Fin a=>false) first)
      mid e 1 c.headA Bc ownsA ownsB := by
    rw [←count]
    exact later
  exact readOnlyBankAppend texActualFirstReturnOneLeftTableMaterial
    (taggedSeekTable .b .reverse (fun _ : Fin a=>false) first) c 1 e 1 0 1
    c.headA (c.headB-1) c.headA Bc ownsA ownsB prior measured pos

end TwoTapes.Physical.Preparation
