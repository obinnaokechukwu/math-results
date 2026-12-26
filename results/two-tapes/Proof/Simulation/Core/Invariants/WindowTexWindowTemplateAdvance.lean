module

public import TwoTapes.Physical
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

def texWindowTemplateBAddress (reverse : Bool) (W : Int) (i : Nat) : Int :=
  if reverse then W-Int.ofNat i else W+Int.ofNat i

def texWindowTemplateBMotion (reverse : Bool) : Motion := if reverse then .left else .right

/-- Move the B head by the actually installed unary prefix length,
never by a supplied coordinate. Source A need not have a blank
one-past cell. If all m cells belong to the prefix the last A
guide stops immediately after the m-th genuine B movement. -/
def texWindowTemplateAdvanceTable {a b : Nat}
    (prefixA finalA : Fin a → Bool) (reverse : Bool) : Table 2 a b :=
  fun q x y =>
    if q=0 then
      if prefixA x then
        if finalA x then ⟨1,x,y,.stay,texWindowTemplateBMotion reverse⟩
        else ⟨0,x,y,.right,texWindowTemplateBMotion reverse⟩
      else ⟨1,x,y,.stay,.stay⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Paid prefix advance preceding the endpoint-authoring stage
of the nonfinal fit test. The template must be the actual protected
saved a_i prefix at this cut. Writes remain separate. -/
theorem texWindowTemplateAdvanceMeasured {a b : Nat}
    (prefixA finalA : Fin a → Bool) (reverse : Bool)
    (c : Configuration 2 a b) (A W : Int) (m used : Nat)
    (positive : 0<m) (fits : used≤m) (entry : c.state=0)
    (startA : c.headA=A) (startB : c.headB=W)
    (chart : ∀ i<m, prefixA (c.tapeA (A+Int.ofNat i))=decide (i<used) ∧
      finalA (c.tapeA (A+Int.ofNat i))=decide (i+1=m))
    (ownsA ownsB : Int → Prop)
    (aGrant : ∀ i<m, ownsA (A+Int.ofNat i))
    (bGrant : ∀ i≤used, ownsB (texWindowTemplateBAddress reverse W i)) :
    let n := if used<m then used+1 else used
    let T := texWindowTemplateAdvanceTable (b := b) prefixA finalA reverse
    let R := run T c
    (∀ t≤n, (R t).headA=A+Int.ofNat (min t (min used (m-1))) ∧
      (R t).headB=texWindowTemplateBAddress reverse W (min t used) ∧
      (R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB ∧
      ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t<n, (R t).state=0) ∧
    (R n).state=1 ∧ (R n).headB=texWindowTemplateBAddress reverse W used := by
  intro n T R
  have inert {r : Nat} (w : Int → Fin r) (z : Int) : overwrite w z (w z)=w := by
    funext j
    by_cases h : j=z <;> simp [overwrite,h]
  have castOne (i : Nat) : Int.ofNat (i+1)=Int.ofNat i+1 := Int.natCast_add i 1
  have advanceB (i : Nat) : texWindowTemplateBAddress reverse W i+(texWindowTemplateBMotion reverse).delta=
      texWindowTemplateBAddress reverse W (i+1) := by
    cases reverse <;> simp [texWindowTemplateBAddress,texWindowTemplateBMotion,Motion.delta] <;> omega
  let state (t : Nat) : Configuration 2 a b :=
    ⟨if t=n then 1 else 0,c.tapeA,c.tapeB,A+Int.ofNat (min t (min used (m-1))),
      texWindowTemplateBAddress reverse W (min t used)⟩
  have live (t : Nat) (small : t≤used) (real : t<m) :
      R t=⟨0,c.tapeA,c.tapeB,A+Int.ofNat t,texWindowTemplateBAddress reverse W t⟩ := by
    induction t with
    | zero =>
      have baseB : texWindowTemplateBAddress reverse W 0=W := by
        cases reverse <;> simp [texWindowTemplateBAddress]
      change c=_
      cases c with
      | mk q ta tb ha hb =>
        change (⟨q,ta,tb,ha,hb⟩ : Configuration 2 a b)=
          ⟨0,ta,tb,A+0,texWindowTemplateBAddress reverse W 0⟩
        change q=0 at entry
        change ha=A at startA
        change hb=W at startB
        rw [entry,startA,startB,Int.add_zero,baseB]
    | succ t ih =>
      let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,A+Int.ofNat t,
        texWindowTemplateBAddress reverse W t⟩
      have old : R t=x := ih (by omega) (by omega)
      have usedBit : prefixA (x.tapeA x.headA)=true :=
        (chart t (by omega)).1.trans (decide_eq_true (show t<used by omega))
      have lastBit : finalA (x.tapeA x.headA)=false :=
        (chart t (by omega)).2.trans (decide_eq_false (show t+1≠m by omega))
      have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
          ⟨0,x.tapeA x.headA,x.tapeB x.headB,.right,texWindowTemplateBMotion reverse⟩ := by
        change texWindowTemplateAdvanceTable prefixA finalA reverse 0 (x.tapeA x.headA) (x.tapeB x.headB)=_
        simp [texWindowTemplateAdvanceTable,usedBit,lastBit]
      change step T (R t)=_
      rw [old]
      unfold step
      rw [row]
      dsimp only [x]
      simp only [inert]
      change (⟨0,c.tapeA,c.tapeB,(A+Int.ofNat t)+1,
        texWindowTemplateBAddress reverse W t+(texWindowTemplateBMotion reverse).delta⟩ :
        Configuration 2 a b)=_
      rw [advanceB t,castOne t,Int.add_assoc]
  have hPrev (t : Nat) (early : t<n) : t≤used ∧ t<m := by
    by_cases short : used<m
    · have h : n=used+1 := ite_eq_left short
      omega
    · have h : n=used := ite_eq_right short
      omega
  have complete :
      R n=⟨1,c.tapeA,c.tapeB,A+Int.ofNat (min used (m-1)),
        texWindowTemplateBAddress reverse W used⟩ := by
    by_cases short : used<m
    · have h : n=used+1 := ite_eq_left short
      have r : R used=⟨0,c.tapeA,c.tapeB,A+Int.ofNat used,
        texWindowTemplateBAddress reverse W used⟩ := live used (Nat.le_refl _) short
      rw [h]
      change step T (R used)=_
      let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,A+Int.ofNat used,
        texWindowTemplateBAddress reverse W used⟩
      have halt : prefixA (x.tapeA x.headA)=false :=
        (chart used short).1.trans (decide_eq_false (Nat.lt_irrefl _))
      have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
          ⟨1,x.tapeA x.headA,x.tapeB x.headB,.stay,.stay⟩ := by
        change texWindowTemplateAdvanceTable prefixA finalA reverse 0 (x.tapeA x.headA) (x.tapeB x.headB)=_
        simp [texWindowTemplateAdvanceTable,halt]
      change R used=x at r
      rw [r]
      unfold step
      rw [row]
      dsimp only [x]
      simp only [inert,Motion.delta,Int.add_zero,Nat.min_eq_left (show used≤m-1 by omega)]
    · have eqUsed : used=m := by omega
      have h : n=(m-1)+1 := by
        change (if used<m then used+1 else used)=(m-1)+1
        rw [ite_eq_right short]
        omega
      let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,A+Int.ofNat (m-1),
        texWindowTemplateBAddress reverse W (m-1)⟩
      have r : R (m-1)=x := live _ (by omega) (by omega)
      have usedBit : prefixA (x.tapeA x.headA)=true :=
        (chart (m-1) (by omega)).1.trans (decide_eq_true (show m-1<used by omega))
      have lastBit : finalA (x.tapeA x.headA)=true :=
        (chart (m-1) (by omega)).2.trans (decide_eq_true (show m-1+1=m by omega))
      have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
          ⟨1,x.tapeA x.headA,x.tapeB x.headB,.stay,texWindowTemplateBMotion reverse⟩ := by
        change texWindowTemplateAdvanceTable prefixA finalA reverse 0 (x.tapeA x.headA) (x.tapeB x.headB)=_
        simp [texWindowTemplateAdvanceTable,usedBit,lastBit]
      rw [h]
      change step T (R (m-1))=_
      rw [r]
      unfold step
      rw [row]
      dsimp only [x]
      simp only [inert]
      change (⟨1,c.tapeA,c.tapeB,A+Int.ofNat (m-1)+0,
        texWindowTemplateBAddress reverse W (m-1)+(texWindowTemplateBMotion reverse).delta⟩ :
        Configuration 2 a b)=_
      have index : m-1+1=m := by omega
      rw [Int.add_zero,advanceB (m-1),index,eqUsed,Nat.min_eq_right (Nat.sub_le _ _)]
  have all (t : Nat) (ht : t≤n) : R t=state t := by
    by_cases last : t=n
    · subst t
      have allUsed : used≤n := by
        dsimp only [n]
        split <;> omega
      rw [complete]
      unfold state
      rw [ite_eq_left rfl,Nat.min_eq_right allUsed,Nat.min_eq_right (le_trans (Nat.min_le_left _ _) allUsed)]
    · obtain ⟨iUsed,iReal⟩ := hPrev t (by omega)
      rw [live t iUsed iReal]
      unfold state
      rw [ite_eq_right last,Nat.min_eq_left iUsed,
        Nat.min_eq_left (le_min iUsed (show t≤m-1 by omega))]
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    rw [all t ht]
    refine ⟨rfl,rfl,rfl,rfl,aGrant _ ?_,bGrant _ (Nat.min_le_right _ _)⟩
    have v : min t (min used (m-1))≤m-1 :=
      le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    omega
  · intro t ht
    obtain ⟨iUsed,iReal⟩ := hPrev t ht
    rw [live t iUsed iReal]
  · rw [complete]
  · rw [complete]

end TwoTapes.Physical.Preparation
