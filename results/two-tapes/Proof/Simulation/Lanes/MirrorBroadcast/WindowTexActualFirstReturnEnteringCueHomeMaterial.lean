module
public import WindowTexActualFirstReturnEnteringCueWrittenPrefixMaterial
public import WindowTexOriginalActualRetainedParkedBReverse
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Write all entering cues during the real complete stationary
record sweep, then seek back to the newly authored entering cue
on lane zero. The returned logical marks have not yet overwritten
the old entering marks. This is a fixed four-state bank. -/
def texActualFirstReturnEnteringCueHomeTableMaterial {a b k r : Nat}
    (hk : 0<k) (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (mark : Fin b→Fin k→Bool) (recordEnd : Fin b→Bool) :
    Table 4 a (TexEpochRecordGuideSize r*b) :=
  phaseSpliceTable (texActualFirstReturnEnteringCueTableMaterial D hg mark recordEnd)
    (taggedSeekTable .b .reverse (fun _ : Fin a=>false)
      (fun w=>texEpochLaneGuideRead D hg w (Fin.castSucc (⟨0,hk⟩ : Fin k)))) 1 0

theorem texActualFirstReturnEnteringCueHomeMeasuredMaterial {a b k r : Nat}
    (hk : 0<k) (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (mark : Fin b→Fin k→Bool) (recordEnd : Fin b→Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (n center : Nat)
    (positive : 0<n) (centerFit : center<n) (entry : c.state=0)
    (endChart : ∀ i<n,recordEnd (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i)))=decide (i+1=n))
    (markChart : ∀ i<n,∀ j,mark (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i))) j=decide (i=center))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i<n,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let T:=texActualFirstReturnEnteringCueHomeTableMaterial hk D hg mark recordEnd
    let R:=run T (phaseSpliceOldCfg 2 c)
    let paid:=n+(n-center)
    let out:=R paid
    TexOriginalMeasuredWriteBank T (phaseSpliceOldCfg 2 c) paid out ownsA ownsB ∧
    out.state=phaseSpliceNewMode 2 (1:Fin 2) ∧
    out.headA=c.headA ∧ out.headB=c.headB+Int.ofNat center ∧ out.tapeA=c.tapeA ∧
    (∀ i<n,∀ j : Fin k,texEpochLaneGuideRead D hg (out.tapeB (c.headB+Int.ofNat i)) j.castSucc=decide (i=center)) ∧
    (∀ i<n,texEpochLaneGuideRead D hg (out.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=false) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z) ∧
      texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,¬writesB z → out.tapeB z=c.tapeB z) := by
  intro T R paid out
  let sweep:=texActualFirstReturnEnteringCueTableMaterial (a:=a) D hg mark recordEnd
  let cut:=run sweep c n
  let guide:=fun w : Fin (TexEpochRecordGuideSize r*b)=>texEpochLaneGuideRead D hg w (Fin.castSucc (⟨0,hk⟩ : Fin k))
  let rev:=taggedSeekTable .b .reverse (fun _ : Fin a=>false) guide
  let target:=c.headB+Int.ofNat center
  let revSeed:=phaseSpliceView (0:Fin 2) cut
  have raw:=texActualFirstReturnEnteringCueRawPrefixMaterial D hg mark recordEnd c n positive entry endChart
    ownsA ownsB park (fun i hi=>(lease i hi).1)
  obtain ⟨state,headA,headB,tapeA,rawB,ownA,_ownB⟩:=raw n le_rfl
  obtain ⟨leftHeld,cues,_outside,grants⟩:=texActualFirstReturnEnteringCueWrittenPrefixMaterial D hg mark recordEnd c n positive entry
    endChart ownsA ownsB writesB park lease n le_rfl
  have hit : cut.state=1 := by rw [ite_eq_left rfl] at state; exact state
  have high : cut.headB=c.headB+Int.ofNat (n-1) := by
    rw [Nat.min_eq_right (Nat.sub_le _ _)] at headB
    exact headB
  have atA : cut.headA=c.headA := headA
  have sweepBank : TexOriginalMeasuredWriteBank sweep c n cut ownsA ownsB := by
    refine ⟨?_,rfl,?_⟩
    · intro t ht eq
      have before : (run sweep c t).state=(if t=n then 1 else 0) := (raw t ht.le).1
      rw [ite_eq_right (Nat.ne_of_lt ht)] at before
      rw [before,hit] at eq
      exact (by decide : (0:Fin 2)≠1) eq
    · intro t ht
      have fr:=raw t ht
      exact fr.2.2.2.2.2
  have authored (i : Nat) (hi : i<n) (j : Fin k) :
      texEpochLaneGuideRead D hg (cut.tapeB (c.headB+Int.ofNat i)) j.castSucc=decide (i=center) := by
    have h:=cues i hi j.castSucc
    change texEpochLaneGuideRead D hg (cut.tapeB (c.headB+Int.ofNat i)) j.castSucc=
      texActualFirstReturnEnteringCueBitsMaterial mark (stationarySlotOld (texEpochRecordGuidePos hg)
        (c.tapeB (c.headB+Int.ofNat i))) j.castSucc at h
    unfold texActualFirstReturnEnteringCueBitsMaterial at h
    rw [dite_eq_left (show j.castSucc.val<k from j.isLt)] at h
    exact h.trans (markChart i hi j)
  have extra (i : Nat) (hi : i<n) :
      texEpochLaneGuideRead D hg (cut.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=false := by
    have h:=cues i hi (Fin.last k)
    unfold texActualFirstReturnEnteringCueBitsMaterial at h
    rw [dite_eq_right (show ¬(Fin.last k).val<k from Nat.lt_irrefl k)] at h
    exact h
  have targetLe : target≤cut.headB := by
    rw [high]
    exact Int.add_le_add_left (Int.ofNat_le.mpr (by omega : center≤n-1)) _
  have baseLe : c.headB≤target := by
    change c.headB≤c.headB+Int.ofNat center
    simp only [Int.ofNat_eq_natCast]
    omega
  have address (z : Int) (lo : target≤z) (hi : z≤cut.headB) :
      let i:=(z-c.headB).toNat
      c.headB+Int.ofNat i=z ∧ i<n := by
    intro i
    have cast : Int.ofNat i=z-c.headB := Int.toNat_of_nonneg (by omega)
    have bound : Int.ofNat i≤Int.ofNat (n-1) := by
      rw [cast]
      rw [high] at hi
      omega
    exact ⟨by omega,Nat.lt_of_le_of_lt (Int.ofNat_le.mp bound) (Nat.sub_lt positive (by decide))⟩
  have seekChart (z : Int) (lo : target≤z) (hi : z≤revSeed.headB) :
      guide (revSeed.tapeB z)=decide (z=target) := by
    let i:=(z-c.headB).toNat
    obtain ⟨coord,within⟩:=address z lo hi
    change c.headB+Int.ofNat i=z at coord
    have h:=authored i within ⟨0,hk⟩
    rw [coord] at h
    have eq : (i=center)↔z=target := by
      constructor
      · intro same
        rw [same] at coord
        exact coord.symm
      · intro same
        have equal : c.headB+Int.ofNat i=c.headB+Int.ofNat center := coord.trans same
        exact Int.ofNat_inj.mp (Int.add_left_cancel equal)
    exact h.trans (decide_eq_decide.mpr eq)
  have seekLease (z : Int) (lo : target≤z) (hi : z≤revSeed.headB) : ownsB z := by
    obtain ⟨coord,within⟩:=address z lo hi
    rw [←coord]
    exact (lease _ within).1
  have actual:=texOriginalActualRetainedParkedBReverse guide revSeed rfl target targetLe seekChart
    ownsA ownsB ownA seekLease
  have seekPaid : (revSeed.headB-target).toNat+1=n-center := by
    change (cut.headB-target).toNat+1=n-center
    rw [high]
    change (c.headB+Int.ofNat (n-1)-(c.headB+Int.ofNat center)).toNat+1=n-center
    simp only [Int.ofNat_eq_natCast]
    omega
  let final : Configuration 2 a (TexEpochRecordGuideSize r*b):=⟨1,cut.tapeA,cut.tapeB,c.headA,target⟩
  have reverseBank : TexOriginalMeasuredWriteBank rev revSeed (n-center) final ownsA ownsB := by
    have r : ReadOnlyBankRun rev revSeed (n-center) 1 c.headA target ownsA ownsB := by
      have h : ReadOnlyBankRun rev revSeed ((revSeed.headB-target).toNat+1) 1 revSeed.headA target ownsA ownsB := actual
      rw [seekPaid,show revSeed.headA=c.headA from atA] at h
      exact h
    exact ⟨r.1,r.2.1,r.2.2⟩
  have joined:=texOriginalMeasuredWriteBankAppend sweep rev c cut 0 final n (n-center)
    (Nat.sub_pos_of_lt centerFit) ownsA ownsB sweepBank reverseBank
  have joint : TexOriginalMeasuredWriteBank T (phaseSpliceOldCfg 2 c) paid (phaseSpliceNewCfg 2 final) ownsA ownsB := by
    rw [hit] at joined
    have tableEq : T=phaseSpliceTable sweep rev 1 0 := rfl
    have clockEq : paid=n+(n-center) := rfl
    rw [tableEq,clockEq]
    exact joined
  have endpoint : out=phaseSpliceNewCfg 2 final := joint.atStop
  refine ⟨endpoint.symm ▸ joint,congrArg Configuration.state endpoint,congrArg Configuration.headA endpoint,
    congrArg Configuration.headB endpoint,?_,?_,?_,?_,?_⟩
  · rw [endpoint]
    exact tapeA
  · intro i hi j
    rw [endpoint]
    exact authored i hi j
  · intro i hi
    rw [endpoint]
    exact extra i hi
  · intro z
    rw [endpoint]
    exact ⟨rawB z,leftHeld z⟩
  · intro z no
    rw [endpoint]
    exact grants z no

end TwoTapes.Physical.Preparation
