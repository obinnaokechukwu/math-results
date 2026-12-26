module
public import WindowTexActualEnlargedPlacementShortBankChronologyMaterial
public import WindowTexActualExpandedPlacementPrimitiveBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual local primitive placement: four original long
pairs and true separator reach W, then all literal n+1 short
pairs execute on that reached view. Every new outer guide
writer is therefore classified by its real produced mode
18+4*j or +1, not a clock counter. -/
theorem texActualEnlargedPlacementPrimitiveChronologyMaterial {a b : Nat}
    (n L m : Nat) (mp : 0<m) (fits : m≤L)
    (longLo longHi shortLo shortHi : Fin a→Bool)
    (ta : Int→Fin a) (tb : Int→Fin b) (A B : Int)
    (longGuide : ∀ i<L,let w:=ta (A+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L))
    (shortGuide : ∀ i<m,let w:=ta (A+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m)) :
    let T:=texActualExpandedPlacementPrimitiveBank n longLo longHi shortLo shortHi
    let c : Configuration (18+4*(n+1)) a b:=⟨⟨0,by omega⟩,ta,tb,A,B⟩
    let R:=run T c
    let start:=4*(L+L)+1
    let W:=B+Int.ofNat (4*L+1)
    (∀ t≤start,(R t).state.val<18) ∧
    (∀ j≤n,∀ i<m,let t:=start+j*(m+m)+i
      (R t).headA=A+Int.ofNat i ∧ (R t).headB=W+Int.ofNat (j*m+i) ∧
      shortLo ((R t).tapeA ((R t).headA))=decide (i=0) ∧
      (R (t+1)).state.val=18+4*j+(if i+1=m then 1 else 0)) ∧
    (∀ j≤n,∀ i<m,let v:=(R (start+j*(m+m)+m+i+1)).state.val
      18+4*j+2≤v ∧ v≤18+4*j+3) ∧
    (∀ t<start+(n+1)*(m+m),(R t).state.val≠18+4*(n+1)-1) := by
  intro T c R start W
  let own : Int→Prop:=fun _=>True
  let long : Table 16 a b:=texActualPlacementAdvancingPairsCandidate longLo longHi 3
  let separator : Table 2 a b:=signedRulerDriveTable (fun _ : Fin a=>true) .stay .right true
  let prior : Table 18 a b:=phaseSpliceTable long separator (15:Fin 16) (0:Fin 2)
  let short : Table (4*(n+1)) a b:=texActualPlacementShortPairsCandidate shortLo shortHi n
  let init : Configuration 16 a b:=⟨0,ta,tb,A,B⟩
  let seed:=phaseSpliceOldCfg 2 init
  let longEnd:=B+Int.ofNat (4*L)
  let sepEnd:=longEnd+1
  have first:=texActualPlacementAdvancingPairsCandidateRun longLo longHi ta tb A L (mp.trans_le fits) longGuide
    own own (fun _ _=>True.intro) 3 B (fun _ _=>True.intro)
  have second:=texActualPlacementMeasuredSeparatorRun ta tb A longEnd own own True.intro (fun _ _=>True.intro)
  have priorRun : TexActualPlacementMeasuredEcho prior seed (17:Fin 18) start sepEnd own own :=
    texActualPlacementMeasuredEchoAppend long separator 15 0 1 init (4*(L+L)) 1 (by decide) longEnd sepEnd own own first second
  have atW : sepEnd=W := by
    change B+Int.ofNat (4*L)+Int.ofNat 1=B+Int.ofNat (4*L+1)
    rw [Int.add_assoc]
    exact congrArg (fun z : Int=>B+z) (Int.natCast_add (4*L) 1).symm
  have firstHit : (run prior seed start).state=17 := congrArg Configuration.state priorRun.2.1
  have priorEnd : run prior seed start=⟨17,ta,tb,A,W⟩ := by
    rw [priorRun.2.1,atW]
    rfl
  let x : Configuration (4*(n+1)) a b:=⟨⟨0,by omega⟩,ta,tb,A,W⟩
  have xEq : phaseSpliceView (⟨0,by omega⟩ : Fin (4*(n+1))) (run prior seed start)=x := by
    rw [priorEnd]
    rfl
  have replay:=runPhaseSpliceAtFirst prior short 17 (⟨0,by omega⟩ : Fin (4*(n+1))) seed start firstHit priorRun.1
  have before (t : Nat) (ht : t≤start) : R t=phaseSpliceOldCfg (4*(n+1)) (run prior seed t) := replay.1 t ht
  have after (t : Nat) (ht : 0<t) : R (start+t)=phaseSpliceNewCfg 18 (run short x t) := by
    have h:=replay.2 (t-1)
    rw [show t-1+1=t by omega,xEq] at h
    exact h
  have actualShort:=texActualEnlargedPlacementShortBankChronologyMaterial shortLo shortHi ta tb A W m mp shortGuide n false
  have whole:=texActualExpandedPlacementPrimitiveBankRun n L m mp fits longLo longHi shortLo shortHi ta tb A B longGuide shortGuide
    own own (fun _ _=>True.intro) (fun _ _=>True.intro)
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    rw [before t ht]
    exact (run prior seed t).state.isLt
  · intro j hj i hi t
    let u:=j*(m+m)+i
    have eq : t=start+u := by dsimp [t,u]; omega
    have stepEq : t+1=start+(u+1) := by rw [eq,Nat.add_assoc]
    obtain ⟨ha,hb,low,st⟩:=actualShort.1 j hj i hi
    have frame : (R t).headA=A+Int.ofNat i ∧ (R t).headB=W+Int.ofNat (j*m+i) ∧
        shortLo ((R t).tapeA ((R t).headA))=decide (i=0) := by
      by_cases z : u=0
      · have iz : i=0 := by dsimp [u] at z; omega
        have jz : j=0 := by
          have h : j*(m+m)=0 := by dsimp [u] at z; omega
          exact (Nat.mul_eq_zero.mp h).resolve_right (by omega)
        have time0 : t=start := by omega
        rw [time0,before start le_rfl,priorEnd]
        change A=A+Int.ofNat i ∧ W=W+Int.ofNat (j*m+i) ∧ shortLo (ta A)=decide (i=0)
        exact ⟨by simp [iz],by simp [jz,iz],by simpa [iz] using (shortGuide 0 mp).1⟩
      · rw [eq,after u (Nat.pos_of_ne_zero z)]
        exact ⟨ha,hb,low⟩
    refine ⟨frame.1,frame.2.1,frame.2.2,?_⟩
    rw [stepEq,after (u+1) (by omega)]
    change 18+(run short x (u+1)).state.val=_
    have st' : (run short x (u+1)).state.val=4*j+(if i+1=m then 1 else 0) := st
    rw [st']
    omega
  · intro j hj i hi v
    have eq : start+j*(m+m)+m+i+1=start+(j*(m+m)+m+i+1) := by omega
    have h : 4*j+2≤(run short x (j*(m+m)+m+i+1)).state.val ∧
      (run short x (j*(m+m)+m+i+1)).state.val≤4*j+3 := actualShort.2 j hj i hi
    change 18+4*j+2≤(R (start+j*(m+m)+m+i+1)).state.val ∧
      (R (start+j*(m+m)+m+i+1)).state.val≤18+4*j+3
    rw [eq,after _ (by omega)]
    change 18+4*j+2≤18+(run short x (j*(m+m)+m+i+1)).state.val ∧
      18+(run short x (j*(m+m)+m+i+1)).state.val≤18+4*j+3
    exact ⟨by omega,by omega⟩
  · intro t ht bad
    apply whole.1 t ht
    exact Fin.ext bad

end TwoTapes.Physical.Preparation
