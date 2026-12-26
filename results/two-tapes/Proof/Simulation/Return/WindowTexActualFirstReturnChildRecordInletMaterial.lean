module
public import WindowUnaryBHeaderExit
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- First returned child header read at Bc. A positive original
token leaves the actual final header cell on its paid row; zero
token stays on the same first record cell, with one actual paid
read-only row. No exponent appears in this fixed two-mode table. -/
def texActualFirstReturnChildRecordInletTableMaterial {a b : Nat}
    (token last : Fin b→Bool) : Table 2 a b :=
  fun q x y=>if q=0 then
    if token y then ⟨if last y then 1 else 0,x,y,.stay,.right⟩
    else ⟨1,x,y,.stay,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texActualFirstReturnChildRecordInletMeasuredMaterial {a b : Nat}
    (token last : Fin b→Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (e : Nat)
    (header : ∀ i<e,token (c.tapeB (c.headB+Int.ofNat i))=true ∧
      last (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=e))
    (zeroToken : e=0→token (c.tapeB c.headB)=false)
    (ownsA ownsB : Int→Prop) (parked : ownsA c.headA)
    (lease : ∀ i≤e,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualFirstReturnChildRecordInletTableMaterial token last
    let paid:=if e=0 then 1 else e
    ReadOnlyBankRun T c paid 1 c.headA (c.headB+Int.ofNat e) ownsA ownsB := by
  intro T paid
  by_cases zero : e=0
  · subst e
    have tok:=zeroToken rfl
    have ownB : ownsB c.headB := by
      have h:=lease 0 (Nat.le_refl _)
      change ownsB (c.headB+0) at h
      simpa only [Int.add_zero] using h
    have echo {d : Nat} (w : Int→Fin d) (z : Int) : overwrite w z (w z)=w := by
      funext i
      by_cases eq:i=z
      · subst i
        simp [overwrite]
      · simp [overwrite,eq]
    have next : run T c 1=⟨1,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
      change step T c=_
      unfold step T texActualFirstReturnChildRecordInletTableMaterial
      dsimp only
      rw [ite_eq_left entry,tok]
      simp only [Bool.false_eq_true,ite_false,echo,Motion.delta,Int.add_zero]
    change ReadOnlyBankRun T c 1 1 c.headA (c.headB+0) ownsA ownsB
    rw [Int.add_zero]
    refine ⟨?_,next,?_⟩
    · intro t ht
      have h : t=0 := by omega
      subst t
      change c.state≠1
      rw [entry]
      decide
    · intro t ht
      have h : t=0 ∨ t=1 := by omega
      rcases h with rfl|rfl
      · exact ⟨parked,ownB⟩
      · rw [next]
        exact ⟨parked,ownB⟩
  · have pos : 0<e := Nat.pos_of_ne_zero zero
    let P:=unaryBHeaderExitTable (a:=a) last
    let R:=run P c
    obtain ⟨frames,early,done⟩:=unaryBHeaderExitMeasured last c e pos entry
      (fun i inside=>(header i inside).2) ownsA ownsB parked lease
    have same (t : Nat) (ht : t≤e) : run T c t=R t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        have inside : t<e := ht
        have fr:=frames t (Nat.le_of_lt inside)
        have here : token ((R t).tapeB ((R t).headB))=true := by
          rw [fr.2.2.2.2.1,fr.2.2.1]
          exact (header t inside).1
        have mode : (R t).state=0 := early t inside
        change step T (run T c t)=step P (R t)
        rw [ih (Nat.le_of_lt inside)]
        have row : T (R t).state ((R t).tapeA ((R t).headA)) ((R t).tapeB ((R t).headB))=
            P (R t).state ((R t).tapeA ((R t).headA)) ((R t).tapeB ((R t).headB)) := by
          simp only [T,P,texActualFirstReturnChildRecordInletTableMaterial,unaryBHeaderExitTable,mode,
            ite_true,here]
        unfold step
        rw [row]
    change ReadOnlyBankRun T c (if e=0 then 1 else e) 1 c.headA (c.headB+Int.ofNat e) ownsA ownsB
    rw [ite_eq_right zero]
    refine ⟨?_,?_,?_⟩
    · intro t ht
      rw [same t (Nat.le_of_lt ht),early t ht]
      decide
    · rw [same e (Nat.le_refl _)]
      obtain ⟨_,headA,headB,tapeA,tapeB,_,_⟩:=frames e (Nat.le_refl _)
      have cfg (x : Configuration 2 a b) : x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by cases x; rfl
      calc
        R e=⟨(R e).state,(R e).tapeA,(R e).tapeB,(R e).headA,(R e).headB⟩ := cfg _
        _=⟨1,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat e⟩ := by rw [done,headA,headB,tapeA,tapeB]
    · intro t ht
      rw [same t ht]
      exact (frames t ht).2.2.2.2.2

end TwoTapes.Physical.Preparation
