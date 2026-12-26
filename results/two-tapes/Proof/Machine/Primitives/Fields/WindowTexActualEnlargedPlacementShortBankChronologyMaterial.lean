module
public import WindowTexActualPlacementMeasuredPairBanksMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Measured literal placement pair chronology. Every forward
paid row writes the actual B cell B+i, its current A word has
the true low bit iff i=0, and its produced state is 0 or 1.
Every reverse-produced state is 2 or 3. Advancing/nonadvancing
last B move affects endpoint only, including the singleton. -/
theorem texActualEnlargedPlacementPairChronologyMaterial {a b : Nat}
    (lo hi : Fin a→Bool) (advance : Bool) (c : Configuration 2 a b)
    (m : Nat) (mp : 0<m) (entry : c.state=0)
    (guide : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m)) :
    let T:=signedRulerSweepPair lo hi .right .stay advance false
    let R:=run T (phaseSpliceOldCfg 2 c)
    let endB:=c.headB+Int.ofNat (if advance then m else m-1)
    (∀ i<m,(R i).headA=c.headA+Int.ofNat i ∧ (R i).headB=c.headB+Int.ofNat i ∧
      lo ((R i).tapeA ((R i).headA))=decide (i=0) ∧
      (R (i+1)).state=(if i+1=m then (1:Fin 4) else 0)) ∧
    (∀ i<m,2≤(R (m+i+1)).state.val) ∧
    (∀ t<m+m,(R t).state≠3) ∧
    R (m+m)=⟨3,c.tapeA,c.tapeB,c.headA,endB⟩ := by
  intro T R endB
  let old:=signedRulerDriveTable (b:=b) hi .right .right advance
  let next:=signedRulerDriveTable (b:=b) lo .left .stay false
  let x:=phaseSpliceView (0:Fin 2) (run old c m)
  let own : Int→Prop:=fun _=>True
  have right (z : Int) (i : Nat) : signedRulerAddress z .right i=z+Int.ofNat i := by
    simp only [signedRulerAddress,Motion.delta,Int.one_mul]
  obtain ⟨early,done,_⟩:=signedRulerDriveRun hi .right .right advance c m mp entry
    (fun i ht=>by rw [right]; exact (guide i ht).2) own own (fun _ _=>True.intro) (fun _ _=>True.intro)
  have hit : (run old c m).state=1 := congrArg Configuration.state done
  have no (t : Nat) (ht : t<m) : (run old c t).state≠1 := by
    have st : (run old c t).state=0 := congrArg Configuration.state (early t ht)
    rw [st]
    decide
  have joined:=runPhaseSpliceAtFirst old next 1 0 c m hit no
  have first (t : Nat) (ht : t≤m) : R t=phaseSpliceOldCfg 2 (run old c t) := joined.1 t ht
  have rest (i : Nat) : R (m+i+1)=phaseSpliceNewCfg 2 (run next x (i+1)) := by
    rw [Nat.add_assoc]
    exact joined.2 i
  have pair:=signedRulerSweepPairRun lo hi .right .stay advance false c m mp entry guide own own
    (fun _ _=>True.intro) (fun _ _=>True.intro) (fun _ _=>True.intro)
  refine ⟨?_,?_,pair.1,?_⟩
  · intro i ht
    have frame : R i=phaseSpliceOldCfg 2 ⟨0,c.tapeA,c.tapeB,signedRulerAddress c.headA .right i,
        signedRulerAddress c.headB .right i⟩ := (first i ht.le).trans (congrArg (phaseSpliceOldCfg 2) (early i ht))
    have out : (R (i+1)).state=(if i+1=m then (1:Fin 4) else 0) := by
      rw [first (i+1) (by omega)]
      by_cases eq : i+1=m
      · rw [eq,done,ite_eq_left rfl]
        rfl
      · rw [early (i+1) (by omega),ite_eq_right eq]
        rfl
    rw [frame,right,right]
    exact ⟨rfl,rfl,(guide i ht).1,out⟩
  · intro i _
    rw [rest i]
    change 2≤2+(run next x (i+1)).state.val
    omega
  · have exactEnd : R (m+m)=⟨3,c.tapeA,c.tapeB,c.headA,
        signedRulerAddress (signedRulerAddress c.headB .right (if advance then m else m-1)) .stay (m-1)⟩ := pair.2.1
    rw [exactEnd]
    simp only [signedRulerAddress,Motion.delta,Int.one_mul,Int.zero_mul,Int.add_zero,endB]

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Native actual n+1 short placement pairs: advancing except
possibly the last. Every true forward paid row at block j, i
has physical address W+j*m+i and true low iff i0, actual
produced finite mode 4*j or 4*j+1. Reverse rows only produce
4*j+2 or 4*j+3. This stronger measured-prefix statement
refines the existing actual endpoint receipt. -/
theorem texActualEnlargedPlacementShortBankChronologyMaterial {a b : Nat}
    (lo hi : Fin a→Bool) (ta : Int→Fin a) (tb : Int→Fin b) (A W : Int)
    (m : Nat) (mp : 0<m)
    (guide : ∀ i<m,lo (ta (A+Int.ofNat i))=decide (i=0) ∧ hi (ta (A+Int.ofNat i))=decide (i+1=m))
    (n : Nat) (advanceLast : Bool) :
    let T:=if advanceLast then texActualPlacementAdvancingPairsCandidate (b:=b) lo hi n
      else texActualPlacementShortPairsCandidate (b:=b) lo hi n
    let c : Configuration (4*(n+1)) a b:=⟨⟨0,by omega⟩,ta,tb,A,W⟩
    let R:=run T c
    (∀ j≤n,∀ i<m,
      let t:=j*(m+m)+i
      (R t).headA=A+Int.ofNat i ∧ (R t).headB=W+Int.ofNat (j*m+i) ∧
      lo ((R t).tapeA ((R t).headA))=decide (i=0) ∧
      (R (t+1)).state.val=4*j+(if i+1=m then 1 else 0)) ∧
    (∀ j≤n,∀ i<m,
      let v:=(R (j*(m+m)+m+i+1)).state.val
      4*j+2≤v ∧ v≤4*j+3) := by
  induction n generalizing advanceLast with
  | zero =>
    intro T c R
    let x : Configuration 2 a b:=⟨0,ta,tb,A,W⟩
    have pair:=texActualEnlargedPlacementPairChronologyMaterial lo hi advanceLast x m mp rfl guide
    have table : T=signedRulerSweepPair lo hi .right .stay advanceLast false := by
      cases advanceLast
      · rfl
      · rfl
    have seed : c=phaseSpliceOldCfg 2 x := rfl
    have same (t : Nat) : R t=run (signedRulerSweepPair lo hi .right .stay advanceLast false) (phaseSpliceOldCfg 2 x) t := by
      change run T c t=_
      rw [table,seed]
    refine ⟨?_,?_⟩
    · intro j hj i ht
      have eq : j=0 := by omega
      subst j
      dsimp only
      simp only [Nat.zero_mul,Nat.zero_add]
      rw [same i,same (i+1)]
      obtain ⟨ah,bh,low,st⟩:=pair.1 i ht
      refine ⟨ah,bh,low,?_⟩
      rw [st]
      by_cases yes : i+1=m
      · rw [ite_eq_left yes,ite_eq_left yes]
        rfl
      · rw [ite_eq_right yes,ite_eq_right yes]
        rfl
    · intro j hj i ht
      have eq : j=0 := by omega
      subst j
      dsimp only
      simp only [Nat.zero_mul,Nat.zero_add]
      rw [same (m+i+1)]
      have cap:=(run (signedRulerSweepPair lo hi .right .stay advanceLast false) (phaseSpliceOldCfg 2 x) (m+i+1)).state.isLt
      exact ⟨pair.2.1 i ht,by omega⟩
  | succ n ih =>
    intro T c R
    let old : Table (4*(n+1)) a b:=texActualPlacementAdvancingPairsCandidate lo hi n
    let next : Table 4 a b:=signedRulerSweepPair lo hi .right .stay advanceLast false
    let seed : Configuration (4*(n+1)) a b:=⟨⟨0,by omega⟩,ta,tb,A,W⟩
    let gate : Fin (4*(n+1)):=⟨4*(n+1)-1,by omega⟩
    let p:=(n+1)*(m+m)
    let B:=W+Int.ofNat ((n+1)*m)
    let x : Configuration 2 a b:=⟨0,ta,tb,A,B⟩
    let own : Int→Prop:=fun _=>True
    have oldReceipt:=texActualPlacementAdvancingPairsCandidateRun lo hi ta tb A m mp guide own own
      (fun _ _=>True.intro) n W (fun _ _=>True.intro)
    have oldBank : TexActualPlacementMeasuredEcho old seed gate p B own own := oldReceipt
    have hit : (run old seed p).state=gate := congrArg Configuration.state oldBank.2.1
    have actualSeed : phaseSpliceView (0:Fin 4) (run old seed p)=phaseSpliceOldCfg 2 x := by
      rw [oldBank.2.1]
      rfl
    have table : T=phaseSpliceTable old next gate (0:Fin 4) := by
      cases advanceLast
      · rfl
      · rfl
    have seedEq : c=phaseSpliceOldCfg 4 seed := rfl
    have replay:=runPhaseSpliceAtFirst old next gate 0 seed p hit oldBank.1
    have prior (t : Nat) (ht : t≤p) : R t=phaseSpliceOldCfg 4 (run old seed t) := by
      change run T c t=_
      rw [table,seedEq]
      exact replay.1 t ht
    have after (i : Nat) (pos : 0<i) : R (p+i)=phaseSpliceNewCfg (4*(n+1)) (run next (phaseSpliceOldCfg 2 x) i) := by
      change run T c (p+i)=_
      rw [table,seedEq]
      have h:=replay.2 (i-1)
      rw [show i-1+1=i by omega,actualSeed] at h
      exact h
    have endOld : R p=phaseSpliceOldCfg 4 ⟨gate,ta,tb,A,B⟩ := (prior p le_rfl).trans (congrArg (phaseSpliceOldCfg 4) oldBank.2.1)
    have oldChron:=ih true
    have pair:=texActualEnlargedPlacementPairChronologyMaterial lo hi advanceLast x m mp rfl guide
    have tile (i : Nat) : B+Int.ofNat i=W+Int.ofNat ((n+1)*m+i) := by
      change W+Int.ofNat ((n+1)*m)+Int.ofNat i=_
      rw [Int.add_assoc]
      exact congrArg (fun v : Int=>W+v) (Int.natCast_add ((n+1)*m) i).symm
    have oldLimit (j : Nat) (hj : j≤n) : j*(m+m)+(m+m)≤p := by
      have h:=Nat.mul_le_mul_right (m+m) (Nat.succ_le_succ hj)
      rw [Nat.succ_mul] at h
      exact h
    refine ⟨?_,?_⟩
    · intro j hj i ht t
      by_cases before : j≤n
      · have bound:=oldLimit j before
        have when : t≤p := by dsimp [t]; omega
        have nextWhen : t+1≤p := by dsimp [t]; omega
        have h:=oldChron.1 j before i ht
        change (R t).headA=_ ∧ _ ∧ _ ∧ _
        rw [prior t when,prior (t+1) nextWhen]
        exact h
      · have eq : j=n+1 := by omega
        subst j
        have time : t=p+i := rfl
        have newTime : t+1=p+(i+1) := by rw [time,Nat.add_assoc]
        obtain ⟨ha,hb,low,st⟩:=pair.1 i ht
        have currentA : (R t).headA=A+Int.ofNat i ∧ (R t).headB=W+Int.ofNat ((n+1)*m+i) ∧
            lo ((R t).tapeA ((R t).headA))=decide (i=0) := by
          by_cases z : i=0
          · have time0 : t=p := by rw [time,z,Nat.add_zero]
            rw [time0,endOld,z]
            change A=A+Int.ofNat 0 ∧ B=W+Int.ofNat ((n+1)*m+0) ∧ lo (ta A)=decide (0=0)
            exact ⟨(Int.add_zero A).symm,by rw [Nat.add_zero],by simpa using (guide 0 mp).1⟩
          · rw [time,after i (Nat.pos_of_ne_zero z)]
            exact ⟨ha,hb.trans (tile i),low⟩
        refine ⟨currentA.1,currentA.2.1,currentA.2.2,?_⟩
        rw [newTime,after (i+1) (by omega)]
        change 4*(n+1)+(run next (phaseSpliceOldCfg 2 x) (i+1)).state.val=_
        have eq : (run next (phaseSpliceOldCfg 2 x) (i+1)).state=(if i+1=m then (1:Fin 4) else 0) := st
        rw [eq]
        by_cases fin : i+1=m
        · rw [ite_eq_left fin,ite_eq_left fin]
          rfl
        · rw [ite_eq_right fin,ite_eq_right fin]
          rfl
    · intro j hj i ht
      dsimp only
      by_cases before : j≤n
      · have bound:=oldLimit j before
        have time : j*(m+m)+m+i+1≤p := by omega
        have h:=oldChron.2 j before i ht
        change 4*j+2≤(R (j*(m+m)+m+i+1)).state.val ∧ (R (j*(m+m)+m+i+1)).state.val≤4*j+3
        rw [prior _ time]
        exact h
      · have eq : j=n+1 := by omega
        subst j
        have time : (n+1)*(m+m)+m+i+1=p+(m+i+1) := by dsimp [p]; omega
        change 4*(n+1)+2≤(R ((n+1)*(m+m)+m+i+1)).state.val ∧ (R ((n+1)*(m+m)+m+i+1)).state.val≤4*(n+1)+3
        rw [time,after (m+i+1) (by omega)]
        have low : 2≤(run next (phaseSpliceOldCfg 2 x) (m+i+1)).state.val := pair.2.1 i ht
        have high := (run next (phaseSpliceOldCfg 2 x) (m+i+1)).state.isLt
        change 4*(n+1)+2≤4*(n+1)+(run next (phaseSpliceOldCfg 2 x) (m+i+1)).state.val ∧
          4*(n+1)+(run next (phaseSpliceOldCfg 2 x) (m+i+1)).state.val≤4*(n+1)+3
        exact ⟨Nat.add_le_add_left low _,Nat.add_le_add_left (Nat.le_of_lt_succ high) _⟩

end TwoTapes.Physical.Preparation
