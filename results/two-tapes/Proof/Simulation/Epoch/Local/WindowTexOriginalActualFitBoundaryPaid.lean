module
public import WindowTexOriginalActualWindowFitPrefixWalk
public import WindowTexActualEpochLaneGuideLens
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Two original paid m-ruler pairs, no added physical scan or
new counter. A returns to the same actual owned short ruler low. -/
theorem texOriginalActualFitTwoShortPairs {a b : Nat} (lo hi : Fin a→Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (m : Nat) (mp : 0<m)
    (guide : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m))
    (ownsA ownsB : Int→Prop) (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤2*m,ownsB (c.headB+Int.ofNat i)) :
    let pair := signedRulerSweepPair (b:=b) lo hi .right .stay true false
    let T := phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4)
    ReadOnlyBankRun T (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)) (m+m+(m+m)) (phaseSpliceNewMode 4 (3:Fin 4))
      c.headA (c.headB+Int.ofNat (2*m)) ownsA ownsB := by
  intro pair T
  have first := texActualFixedForwardShortPair lo hi true c m mp entry guide ownsA ownsB leaseA
    (fun i hiI=>leaseB i (by simp at hiI; omega))
  let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat m⟩
  have second := texActualFixedForwardShortPair lo hi true x m mp rfl guide ownsA ownsB leaseA
    (fun i hiI=>by
      change ownsB (c.headB+Int.ofNat m+Int.ofNat i)
      have pose : c.headB+Int.ofNat m+Int.ofNat i=c.headB+Int.ofNat (m+i) := by
        change c.headB+(m:Int)+(i:Int)=c.headB+((m+i:Nat):Int)
        omega
      rw [pose]
      exact leaseB _ (by simp at hiI; omega))
  have out := readOnlyBankAppend pair pair (phaseSpliceOldCfg 2 c) (m+m) (m+m) (3:Fin 4) (0:Fin 4) (3:Fin 4)
    c.headA (c.headB+Int.ofNat m) c.headA (c.headB+Int.ofNat m+Int.ofNat m)
    ownsA ownsB first second (by omega)
  have pose : c.headB+Int.ofNat m+Int.ofNat m=c.headB+Int.ofNat (2*m) := by
    change c.headB+(m:Int)+(m:Int)=c.headB+((2*m:Nat):Int)
    omega
  rw [pose] at out
  exact out

/-- A selected comparison boundary is authored in its actual
logical guide plane, neither in the logical head mark nor the
nonlogical sign/high bit. The two endpoints share this one bit;
the subsequent scanner uses physical order to distinguish them. -/
def texOriginalActualFitBoundaryRows {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k) :
    Table 2 a (TexEpochRecordGuideSize r*b) :=
  fun q x y=>if q=0 then
    ⟨1,x,texEpochLaneGuidePut D hg y lane.castSucc true,.stay,.stay⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualFitBoundaryPaid {a b r k : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (ownsA ownsB writesB : Int→Prop) (oa : ownsA c.headA) (ob : ownsB c.headB) (grant : writesB c.headB) :
    let T := texOriginalActualFitBoundaryRows D hg lane
    let R := run T c
    let y := R 1
    TexOriginalMeasuredWriteBank T c 1 y ownsA ownsB ∧ y.state=1 ∧ y.headA=c.headA ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧
    texEpochLaneGuideRead D hg (y.tapeB c.headB) lane.castSucc=true ∧
    (∀ z,z≠c.headB→y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ j,j≠lane.castSucc→texEpochLaneGuideRead D hg (y.tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    writesB c.headB := by
  intro T R y
  let v := texEpochLaneGuidePut D hg (c.tapeB c.headB) lane.castSucc true
  have echo : overwrite c.tapeA c.headA (c.tapeA c.headA)=c.tapeA := by
    funext i
    by_cases eq : i=c.headA <;> simp [overwrite,eq]
  have endExact : y=⟨1,c.tapeA,overwrite c.tapeB c.headB v,c.headA,c.headB⟩ := by
    change step T c=_
    unfold step
    dsimp only [T,texOriginalActualFitBoundaryRows]
    rw [entry,ite_eq_left rfl,echo]
    simp only [Motion.delta,Int.add_zero]
    rfl
  have body : y.tapeB c.headB=v := by rw [endExact]; simp [overwrite]
  have outside (z : Int) (hz : z≠c.headB) : y.tapeB z=c.tapeB z := by rw [endExact]; simp [overwrite,hz]
  have fields := texEpochLaneGuidePutFields D hg (c.tapeB c.headB) lane.castSucc true
  refine ⟨?_,?_,?_,?_,?_,?_,outside,?_,?_,?_,grant⟩
  · refine ⟨?_,rfl,?_⟩
    · intro t ht
      have zero : t=0 := by omega
      subst t
      rw [endExact]
      change c.state≠(1:Fin 2)
      rw [entry]
      decide
    · intro t ht
      rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact ⟨oa,ob⟩
      · change ownsA y.headA ∧ ownsB y.headB
        rw [endExact]
        exact ⟨oa,ob⟩
  · rw [endExact]
  · rw [endExact]
  · rw [endExact]
  · rw [endExact]
  · rw [body]; exact fields.1
  · intro z j hj
    by_cases eq : z=c.headB
    · rw [eq,body]; exact fields.2.1 j hj
    · rw [outside z eq]
  · intro z
    by_cases eq : z=c.headB
    · rw [eq,body]; exact fields.2.2.1
    · rw [outside z eq]
  · intro z
    by_cases eq : z=c.headB
    · rw [eq,body]; exact fields.2.2.2
    · rw [outside z eq]

end TwoTapes.Physical.Preparation
