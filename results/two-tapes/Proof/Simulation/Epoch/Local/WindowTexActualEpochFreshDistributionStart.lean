module
public import WindowTexActualEpochFreshSourceOffset
public import WindowTexActualEpochIncomingTemplateFields
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One actual inspected A2 cell decides whether any incoming
symbols exist. A last-child sentinel or a false first selected
prefRead bit takes the literal zero-motion bypass. The positive
branch enters the fixed signed three-ruler-plus-one bank. This
avoids the spurious q+sigma*(3m+1) visit when b=2 or a_i=0. -/
def texEpochFreshDistributionChoiceTable {a b : Nat} (sentinel pref : Fin a→Bool) : Table 3 a b :=
  fun q x y=>if q=0 then
    ⟨if sentinel x || !pref x then 2 else 1,x,y,.stay,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

def texEpochFreshDistributionStartTable {a b : Nat}
    (sentinel pref lo hi : Fin a→Bool) (reverse : Bool) : Table 17 a b :=
  phaseSpliceTable (texEpochFreshDistributionChoiceTable sentinel pref)
    (texEpochFreshSourceOffsetTable lo hi reverse) (1:Fin 3) ⟨0,by decide⟩

/-- Actual fixed-table empty-list bypass or true signed fresh
start. The current A2 sentinel and unary template bit, not the
ghost b or used length, decide the route. The zero route does
not move either physical head at all. -/
theorem texEpochActualFreshDistributionStart {p h b k g : Nat}
    (hp : 0<p) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (lo hi : Fin (2*TexOriginalDirectDonorA p h)→Bool) (reverse : Bool)
    (c : Configuration 3 (2*TexOriginalDirectDonorA p h) b)
    (N m used : Nat) (mp : 0<m) (entry : c.state=0)
    (sentinelChart : texEpochIncomingTemplateStop hp (c.tapeA c.headA)=decide (N=0))
    (prefChart : 0<N→texEpochIncomingTemplatePrefix hp E lane (c.tapeA c.headA)=decide (0<used))
    (shortChart : 0<N→0<used→∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m))
    (ownsA ownsB : Int→Prop) (parkA : ownsA c.headA) (parkB : ownsB c.headB)
    (leaseA : 0<N→0<used→∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : 0<N→0<used→∀ i≤3*m+1,ownsB (signedRulerAddress c.headB (texWindowTemplateBMotion reverse) i)) :
    let sentinel:=texEpochIncomingTemplateStop hp
    let pref:=texEpochIncomingTemplatePrefix hp E lane
    let T:=texEpochFreshDistributionStartTable (b:=b) sentinel pref lo hi reverse
    let empty:=N=0 ∨ used=0
    let paid:=if empty then 1 else 6*m+2
    let endMode : Fin 17:=if empty then 2 else 16
    let endB:=if empty then c.headB else signedRulerAddress c.headB (texWindowTemplateBMotion reverse) (3*m+1)
    ReadOnlyBankRun T (phaseSpliceOldCfg 14 c) paid endMode c.headA endB ownsA ownsB := by
  intro sentinel pref T empty paid endMode endB
  let choice:=texEpochFreshDistributionChoiceTable (b:=b) sentinel pref
  let offset:=texEpochFreshSourceOffsetTable (b:=b) lo hi reverse
  have cond : (sentinel (c.tapeA c.headA) || !pref (c.tapeA c.headA))=decide (empty) := by
    change (texEpochIncomingTemplateStop hp (c.tapeA c.headA) ||
      !texEpochIncomingTemplatePrefix hp E lane (c.tapeA c.headA))=decide (empty)
    rw [sentinelChart]
    by_cases zeroN : N=0
    · simp [zeroN,empty]
    · rw [prefChart (by omega)]
      by_cases zeroUsed : used=0
      · simp [zeroN,zeroUsed,empty]
      · have pos : 0<used := by omega
        simp [zeroN,zeroUsed,pos,empty]
  have choicePose : run choice c 1=⟨if empty then 2 else 1,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
    change step choice c=_
    have echo {n : Nat} (w : Int→Fin n) (z : Int) : overwrite w z (w z)=w := by
      funext i
      by_cases eq : i=z <;> simp [overwrite,eq]
    unfold step choice texEpochFreshDistributionChoiceTable
    rw [entry,ite_eq_left rfl,cond]
    dsimp only
    rw [echo,echo]
    by_cases zero : empty <;> simp [zero,Motion.delta]
  by_cases zero : empty
  · have exactPaid : paid=1 := ite_eq_left zero
    have exactMode : endMode=2 := ite_eq_left zero
    have exactB : endB=c.headB := ite_eq_left zero
    rw [exactPaid,exactMode,exactB]
    have oldRow : T (phaseSpliceOldMode 14 c.state) (c.tapeA c.headA) (c.tapeB c.headB)=
        ⟨phaseSpliceOldMode 14 (choice c.state (c.tapeA c.headA) (c.tapeB c.headB)).state,
          (choice c.state (c.tapeA c.headA) (c.tapeB c.headB)).writeA,
          (choice c.state (c.tapeA c.headA) (c.tapeB c.headB)).writeB,
          (choice c.state (c.tapeA c.headA) (c.tapeB c.headB)).moveA,
          (choice c.state (c.tapeA c.headA) (c.tapeB c.headB)).moveB⟩ := by
      rw [entry]
      unfold T texEpochFreshDistributionStartTable phaseSpliceTable
      rfl
    have stepPose : run T (phaseSpliceOldCfg 14 c) 1=phaseSpliceOldCfg 14 (run choice c 1) := by
      change step T (phaseSpliceOldCfg 14 c)=phaseSpliceOldCfg 14 (step choice c)
      unfold step phaseSpliceOldCfg
      dsimp only
      rw [oldRow]
    have pose : run T (phaseSpliceOldCfg 14 c) 1=⟨2,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
      rw [stepPose,choicePose,ite_eq_left zero]
      rfl
    refine ⟨?_,pose,?_⟩
    · intro t ht
      have eq : t=0 := by omega
      subst t
      change (phaseSpliceOldMode 14 c.state)≠2
      rw [entry]
      decide
    · intro t ht
      have h : t=0∨t=1 := by omega
      rcases h with z|z
      · subst t
        exact ⟨parkA,parkB⟩
      · subst t
        rw [pose]
        exact ⟨parkA,parkB⟩
  · have npos : 0<N := by
      by_contra no
      exact zero (Or.inl (by omega))
    have upos : 0<used := by
      by_contra no
      exact zero (Or.inr (by omega))
    have first : ReadOnlyBankRun choice c 1 1 c.headA c.headB ownsA ownsB := by
      refine ⟨?_,?_,?_⟩
      · intro t ht
        have eq : t=0 := by omega
        subst t
        change c.state≠1
        rw [entry]
        decide
      · rw [choicePose,ite_eq_right zero]
      · intro t ht
        have h : t=0∨t=1 := by omega
        rcases h with z|z
        · subst t
          exact ⟨parkA,parkB⟩
        · subst t
          rw [choicePose,ite_eq_right zero]
          exact ⟨parkA,parkB⟩
    let sub : Configuration 2 _ b:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
    have actual:=texEpochActualFreshSourceOffset lo hi reverse sub m mp rfl
      (shortChart npos upos) ownsA ownsB (leaseA npos upos) (leaseB npos upos)
    have hseed : phaseSpliceOldCfg 2 (texFixedForwardPairSeed 2 sub)=
        (⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩ : Configuration 14 _ b) := rfl
    rw [hseed] at actual
    have join:=readOnlyBankAppend choice offset c 1 (6*m+1) (1:Fin 3) (0:Fin 14) (13:Fin 14)
      c.headA c.headB c.headA (signedRulerAddress c.headB (texWindowTemplateBMotion reverse) (3*m+1))
      ownsA ownsB first actual (by omega)
    have clock : 1+(6*m+1)=6*m+2 := by omega
    rw [clock] at join
    rw [show paid=6*m+2 from ite_eq_right zero,show endMode=16 from ite_eq_right zero,
      show endB=signedRulerAddress c.headB (texWindowTemplateBMotion reverse) (3*m+1) from ite_eq_right zero]
    change ReadOnlyBankRun (phaseSpliceTable choice offset (1:Fin 3) (0:Fin 14))
      (phaseSpliceOldCfg 14 c) (6*m+2) (phaseSpliceNewMode 3 (13:Fin 14)) c.headA
      (signedRulerAddress c.headB (texWindowTemplateBMotion reverse) (3*m+1)) ownsA ownsB
    exact join

end TwoTapes.Physical.Preparation
