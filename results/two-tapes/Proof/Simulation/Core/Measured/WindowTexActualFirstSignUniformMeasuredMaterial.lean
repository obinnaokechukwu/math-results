module
public import WindowTexActualFirstSignRawMeasuredMaterial
public import WindowTexActualFirstSignPadTerminalMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original uniform 19+k sign bank. Retag only the
raw measured terminal to the common uniform last mode.
Every live physical instruction and paid clock is original.
Logical selected lane j is a finite fixed-table parameter. -/
theorem texActualFirstSignUniformMeasuredMaterial {a b k r : Nat}
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) (negative : Bool)
    (lo hi : Fin a → Bool) (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W : Int) (m : Nat) (j : Fin k) (mp : 0<m) (fromMirror : W+Int.ofNat (6*m)<c.headB)
    (localChart : ∀ z,W≤z  →  z<c.headB  →  texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (wHigh : ∀ i≤6*m,texEpochLaneGuideRead D hg (c.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (guide : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m))
    (ownsA ownsB writesB : Int → Prop) (aLease : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ z,W≤z  →  z≤c.headB  →  ownsB z)
    (signLease : ∀ i≤2*m+j.val+1,ownsB (W+Int.ofNat (6*m)+Int.ofNat i))
    (grant : writesB (W+Int.ofNat (8*m+1+j.val))) :
    let T:=texActualFirstSignRawTableMaterial D hg negative lo hi j.val
    let seed:=phaseSpliceOldCfg 3 (phaseSpliceOldCfg (8+(j.val+2)) (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
    let d:=1+((c.headB-1)-W).toNat+1+(6*m+1)
    let e:=m+m+(m+m)+(j.val+1)
    let paid:=d+e+1
    let size:=6+(8+(j.val+2))+3
    let np : 0<size := by dsimp [size]; omega
    let bound : size≤19+k := by dsimp [size]; have _h:=j.isLt; omega
    let mode:=texActualFirstSignPadTerminalModeMaterial np bound
    let uniform:=texActualFirstSignPadTerminalTableMaterial np bound T
    let c0 : Configuration (19+k) a (TexEpochRecordGuideSize r*b):=
      ⟨mode seed.state,seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩
    let y:=run uniform c0 paid
    let stop : Fin (19+k):=⟨19+k-1,by omega⟩
    let S:=W+Int.ofNat (8*m+1+j.val)
    TexEpochMeasuredBankCut uniform c0 paid stop ownsA ownsB ∧
    c0.state=⟨0,by omega⟩ ∧
    y.headA=c.headA ∧ y.headB=S ∧ y.tapeA=c.tapeA ∧
    texEpochLaneGuideRead D hg (y.tapeB S) (Fin.last k)=negative ∧
    (∀ z,z≠S  →  y.tapeB z=c.tapeB z) ∧
    (∀ z,∀ i,i≠Fin.last k  →  texEpochLaneGuideRead D hg (y.tapeB z) i=texEpochLaneGuideRead D hg (c.tapeB z) i) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) := by
  intro T seed d e paid size np bound mode uniform c0 y stop S
  let rawStop:=phaseSpliceNewMode (6+(8+(j.val+2))) (2:Fin 3)
  obtain ⟨rawCut,atA,atB,sameA,sign,exterior,other,leftHeld,rawHeld⟩:=
    texActualFirstSignRawMeasuredMaterial D hg negative lo hi c entry W m j.val mp fromMirror localChart wHigh guide
      ownsA ownsB writesB aLease bLease signLease grant
  have cut : TexEpochMeasuredBankCut T seed paid rawStop ownsA ownsB := rawCut
  have lastRaw : rawStop.val+1=size := by dsimp [rawStop,size,phaseSpliceNewMode]
  have early (t : Nat) (ht : t<paid) : (run T seed t).state.val+1<size := by
    have cap:=(run T seed t).state.isLt
    by_contra bad
    have eq : (run T seed t).state.val=rawStop.val := by omega
    exact cut.first t ht (Fin.ext eq)
  have mappedStop : mode rawStop=stop := by
    unfold mode texActualFirstSignPadTerminalModeMaterial
    rw [ite_eq_left lastRaw]
  let embed:=fun v : Configuration size a (TexEpochRecordGuideSize r*b)=>
    (⟨mode v.state,v.tapeA,v.tapeB,v.headA,v.headB⟩ : Configuration (19+k) a (TexEpochRecordGuideSize r*b))
  have same (t : Nat) (ht:t≤paid) : run uniform c0 t=embed (run T seed t) :=
    texActualFirstSignPadTerminalReplayMaterial np bound T seed paid early t ht
  have final : y=embed (run T seed paid) := same paid le_rfl
  have init : c0.state=⟨0,by omega⟩ := by
    have eq : seed.state.val=0 := by
      change c.state.val=0
      exact congrArg Fin.val entry
    change mode seed.state=_
    unfold mode texActualFirstSignPadTerminalModeMaterial
    rw [ite_eq_right (show seed.state.val+1≠size by dsimp [size]; omega)]
    exact Fin.ext eq
  refine ⟨⟨?_,?_,?_⟩,init,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht bad
    rw [same t ht.le] at bad
    change mode (run T seed t).state=stop at bad
    have eq : mode (run T seed t).state=mode rawStop := bad.trans mappedStop.symm
    exact cut.first t ht (texActualFirstSignPadTerminalModeInjectiveMaterial np bound eq)
  · rw [same paid le_rfl]
    change mode (run T seed paid).state=stop
    rw [cut.hit]
    exact mappedStop
  · intro t ht
    rw [same t ht]
    exact cut.visited t ht
  · rw [final]; exact atA
  · rw [final]; exact atB
  · rw [final]; exact sameA
  · rw [final]; exact sign
  · intro z hz; rw [final]; exact exterior z hz
  · intro z i hi; rw [final]; exact other z i hi
  · intro z; rw [final]; exact leftHeld z
  · intro z; rw [final]; exact rawHeld z

end TwoTapes.Physical.Preparation
