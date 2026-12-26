module
public import WindowTexActualEpochLaneGuideLens
public import WindowUnarySignedRulerDrive
public import WindowUnaryRulerAlternation
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texEpochActualBRightSeekTable {a b : Nat} (mark : Fin b→Bool) : Table 2 a b :=
  rulerSwapTable (signedRulerDriveTable (b:=a) mark .right .stay false)

theorem texEpochActualBRightSeek {a b : Nat} (mark : Fin b→Bool) (c : Configuration 2 a b)
    (n : Nat) (np : 0<n) (entry : c.state=0)
    (chart : ∀ i<n,mark (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=n))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i<n,ownsB (c.headB+Int.ofNat i)) :
    ReadOnlyBankRun (texEpochActualBRightSeekTable mark) c n 1 c.headA
      (c.headB+Int.ofNat (n-1)) ownsA ownsB := by
  let seed:=rulerSwapCfg c
  let raw:=signedRulerDriveTable (b:=a) mark .right .stay false
  obtain ⟨early,done,visit⟩:=signedRulerDriveRun mark .right .stay false seed n np entry
    (fun i h=>by simpa [seed,rulerSwapCfg,signedRulerAddress,Motion.delta] using chart i h)
    ownsB ownsA
    (fun i h=>by simpa [seed,rulerSwapCfg,signedRulerAddress,Motion.delta] using lease i h)
    (fun i _=>by simpa [seed,rulerSwapCfg,signedRulerAddress,Motion.delta] using park)
  have coupled (t : Nat) : run (texEpochActualBRightSeekTable mark) c t=rulerSwapCfg (run raw seed t) := by
    have eq : rulerSwapCfg seed=c := rfl
    simpa only [texEpochActualBRightSeekTable,eq] using rulerSwapRun raw seed t
  refine ⟨?_,?_,?_⟩
  · intro t ht bad
    rw [coupled t,early t ht] at bad
    exact (by decide : (0:Fin 2)≠1) bad
  · rw [coupled n,done]
    simp [seed,rulerSwapCfg,signedRulerAddress,Motion.delta]
  · intro t ht
    rw [coupled t]
    exact ⟨(visit t ht).2,(visit t ht).1⟩

/-- True current stationary high seek. The extra nonlogical
guide was actually authored on the last stationary exit, and
the proof only uses its true local stationary chart. Other
logical marks and W's own nonlogical guide do not matter. -/
theorem texEpochActualStationaryRightSeek {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b))
    (S : Int) (L j : Nat) (entry : c.state=0) (hj : j≤4*L)
    (atB : c.headB=S+Int.ofNat j)
    (chart : ∀ i≤4*L,texEpochLaneGuideRead D hg (c.tapeB (S+Int.ofNat i)) (Fin.last k)=decide (i=4*L))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤4*L,ownsB (S+Int.ofNat i)) :
    ReadOnlyBankRun (texEpochActualBRightSeekTable (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)))
      c (4*L-j+1) 1 c.headA (S+Int.ofNat (4*L)) ownsA ownsB := by
  let n:=4*L-j+1
  have address (i : Nat) : c.headB+Int.ofNat i=S+Int.ofNat (j+i) := by rw [atB]; simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
  have seen (i : Nat) (hi : i<n) :
      texEpochLaneGuideRead D hg (c.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i+1=n) := by
    rw [address]
    exact (chart _ (by dsimp [n] at hi; omega)).trans (decide_eq_decide.mpr (by dsimp [n] at hi ⊢; omega))
  have measured:=texEpochActualBRightSeek (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
    c n (by dsimp [n]; omega) entry seen ownsA ownsB park
    (fun i hi=>by rw [address]; exact lease _ (by dsimp [n] at hi; omega))
  have endB : c.headB+Int.ofNat (n-1)=S+Int.ofNat (4*L) := by
    rw [address]
    have eq : j+(n-1)=4*L := by dsimp [n]; omega
    rw [eq]
  rw [endB] at measured
  exact measured

/-- Once the current stationary right edge is reached, cross its
one real next address to the actual W low. Same selected carrier,
no search through local logical marks or synthetic reseed. -/
def texEpochActualStationaryToWindowLowTable {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) : Table 4 a (TexEpochRecordGuideSize r*b) :=
  phaseSpliceTable (texEpochActualBRightSeekTable (fun w=>texEpochLaneGuideRead D hg w (Fin.last k)))
    (signedRulerDriveTable (fun (_:Fin a)=>true) .stay .right true) (1:Fin 2) (0:Fin 2)

theorem texEpochActualStationaryToWindowLow {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b))
    (S : Int) (L j : Nat) (entry : c.state=0) (hj : j≤4*L)
    (atB : c.headB=S+Int.ofNat j)
    (chart : ∀ i≤4*L,texEpochLaneGuideRead D hg (c.tapeB (S+Int.ofNat i)) (Fin.last k)=decide (i=4*L))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤4*L+1,ownsB (S+Int.ofNat i)) :
    ReadOnlyBankRun (texEpochActualStationaryToWindowLowTable (a:=a) (b:=b) D hg)
      (phaseSpliceOldCfg 2 c) (4*L-j+2) 3 c.headA (S+Int.ofNat (4*L+1)) ownsA ownsB := by
  let seek:=texEpochActualBRightSeekTable (a:=a) (fun w : Fin (TexEpochRecordGuideSize r*b)=>texEpochLaneGuideRead D hg w (Fin.last k))
  let one:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*b) (fun (_:Fin a)=>true) .stay .right true
  let next : Configuration 2 a (TexEpochRecordGuideSize r*b):=⟨0,c.tapeA,c.tapeB,c.headA,S+Int.ofNat (4*L)⟩
  have first:=texEpochActualStationaryRightSeek D hg c S L j entry hj atB chart ownsA ownsB park
    (fun i hi=>lease i (by omega))
  have bLease (i : Nat) (hi : i≤(if true then 1 else 1-1)) :
      ownsB (signedRulerAddress next.headB .right i) := by
    have cap : 4*L+i≤4*L+1 := by simp only [ite_true] at hi; omega
    simpa [next,signedRulerAddress,Motion.delta,Int.natCast_add,Int.add_assoc] using lease _ cap
  obtain ⟨early,done,visit⟩:=signedRulerDriveRun (fun (_:Fin a)=>true) .stay .right true next 1
    (by decide) rfl (fun i hi=>by
      have z : i+1=1 := by omega
      exact (decide_eq_true z).symm)
    ownsA ownsB (fun i _=>by simpa [next,signedRulerAddress,Motion.delta] using park) bLease
  have second : ReadOnlyBankRun one next 1 1 c.headA (S+Int.ofNat (4*L+1)) ownsA ownsB := by
    refine ⟨?_,?_,visit⟩
    · intro t ht bad
      rw [early t ht] at bad
      exact (by decide : (0:Fin 2)≠1) bad
    · simpa [next,signedRulerAddress,Motion.delta,Int.natCast_add,Int.add_assoc] using done
  have joined:=readOnlyBankAppend seek one c (4*L-j+1) 1 (1:Fin 2) 0 1 c.headA
    (S+Int.ofNat (4*L)) c.headA (S+Int.ofNat (4*L+1)) ownsA ownsB first second (by decide)
  exact joined

end TwoTapes.Physical.Preparation
