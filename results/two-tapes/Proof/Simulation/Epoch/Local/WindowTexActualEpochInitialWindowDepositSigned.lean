module
public import WindowTexActualSuccessShiftFullWordDepositMaterial
public import WindowTexActualSuccessShiftCapPairMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Full-value signed physical deposit, including every glyph
whose head-mark bit is false. The old right-only initial W
bank is its false-direction literal specialization. -/
def texEpochInitialWindowDepositSignedTable {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r) (reverse : Bool) :
    Table 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) :=
  fun q x y=>
    if q=0 then
      let v:=texEpochIncomingSlotDatum
        (h:=ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) hp E x lane
      let stop:=texEpochSlotOneWindowCap x
      ⟨if stop then 1 else 0,x,texEpochInitialWindowDepositWord hp hd hh hr E lane hg y v,
        if stop then .stay else .right,if stop then .stay else texActualDetectorCaptureMotion reverse⟩
    else ⟨q,x,y,.stay,.stay⟩

private def texEpochSignedDepositPaint {b : Nat} (put : Nat→Fin b→Fin b) (initial : Int→Fin b) (addr : Nat→Int) :
    Nat→Int→Fin b
  | 0 => initial
  | t+1 => overwrite (texEpochSignedDepositPaint put initial addr t) (addr t) (put t (initial (addr t)))

private theorem texEpochSignedDepositPaintOutside {b : Nat} (put : Nat→Fin b→Fin b) (initial : Int→Fin b)
    (addr : Nat→Int) (z : Int) (t : Nat) (away : ∀ i<t,z≠addr i) :
    texEpochSignedDepositPaint put initial addr t z=initial z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [texEpochSignedDepositPaint,overwrite,ite_eq_right (away t (Nat.lt_succ_self t))]
    exact ih (fun i hi=>away i (Nat.lt_trans hi (Nat.lt_succ_self _)))

private theorem texEpochSignedDepositPaintInside {b : Nat} (put : Nat→Fin b→Fin b) (initial : Int→Fin b)
    (addr : Nat→Int) (inj : Function.Injective addr) (t i : Nat) (hi : i<t) :
    texEpochSignedDepositPaint put initial addr t (addr i)=put i (initial (addr i)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases eq : i=t
    · subst i
      simp [texEpochSignedDepositPaint,overwrite]
    · have ne : addr i≠addr t := fun e=>eq (inj e)
      rw [texEpochSignedDepositPaint,overwrite,ite_eq_right ne]
      exact ih (by omega)

private theorem texEpochSignedDepositBObserver {q a b : Nat} {α : Type}
    (T : Table q a b) (obs : Fin b→α)
    (rows : ∀ q x y,obs (T q x y).writeB=obs y) (c : Configuration q a b) :
    ∀ t z,obs ((run T c t).tapeB z)=obs (c.tapeB z) := by
  intro t
  induction t with
  | zero => intro z; rfl
  | succ t ih =>
    intro z
    let v:=run T c t
    change obs (overwrite v.tapeB v.headB (T v.state (v.tapeA v.headA) (v.tapeB v.headB)).writeB z)=_
    by_cases same : z=v.headB
    · rw [same,overwrite,ite_eq_left rfl]
      exact (rows v.state (v.tapeA v.headA) (v.tapeB v.headB)).trans (ih v.headB)
    · rw [overwrite,ite_eq_right same]
      exact ih z

theorem texEpochActualInitialWindowDepositSigned {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (hg : 0<r) (reverse : Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (m : Nat) (entry : c.state=0)
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=6*m))
    (ownsA ownsB writesB : Int→Prop)
    (leaseA : ∀ i≤6*m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤6*m,ownsB (texActualDetectorCaptureAddress reverse c.headB i) ∧ writesB (texActualDetectorCaptureAddress reverse c.headB i)) :
    let T:=texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg reverse
    let paid:=6*m+1
    let R:=run T c
    let y:=R paid
    (∀ t<paid,(R t).state=0) ∧ y.state=1 ∧
    y.headA=c.headA+Int.ofNat (6*m) ∧ y.headB=texActualDetectorCaptureAddress reverse c.headB (6*m) ∧ y.tapeA=c.tapeA ∧
    (∀ i≤6*m,texActualDetectorRawBLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (texActualDetectorCaptureAddress reverse c.headB i))) lane=
      texEpochIncomingSlotDatum
        (h:=ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) hp E
        (c.tapeA (c.headA+Int.ofNat i)) lane) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t z,stationarySlotPayload (texEpochRecordGuidePos hg) ((R t).tapeB z)=
      stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ t z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ j≠lane,∀ t z,texActualDetectorRawBLaneWord hp hd hh hr E
        (stationarySlotOld (texEpochRecordGuidePos hg) ((R t).tapeB z)) j=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) j) ∧
    (∀ t≤paid,∀ z,¬writesB z→(R t).tapeB z=c.tapeB z) := by
  intro T paid R y
  let val:=fun i=>texEpochIncomingSlotDatum
    (h:=ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) hp E (c.tapeA (c.headA+Int.ofNat i)) lane
  let put:=fun i w=>texEpochInitialWindowDepositWord hp hd hh hr E lane hg w (val i)
  let addr:=texActualDetectorCaptureAddress reverse c.headB
  let paint:=texEpochSignedDepositPaint put c.tapeB addr
  have inj : Function.Injective addr := by
    intro i j eq
    cases reverse
    · change c.headB+(i:Int)=c.headB+(j:Int) at eq
      omega
    · change c.headB-(i:Int)=c.headB-(j:Int) at eq
      omega
  have echo {q : Nat} (w : Int→Fin q) (z : Int) : overwrite w z (w z)=w := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have zeroB : addr 0=c.headB := by
    cases reverse <;> simp [addr,texActualDetectorCaptureAddress]
  have nextB (i : Nat) : addr i+(texActualDetectorCaptureMotion reverse).delta=addr (i+1) := by
    cases reverse
    · change c.headB+(i:Int)+1=c.headB+((i+1:Nat):Int)
      omega
    · change c.headB-(i:Int)-1=c.headB-((i+1:Nat):Int)
      omega
  have frame (t : Nat) (ht : t≤paid) :
      R t=⟨if t=paid then 1 else 0,c.tapeA,paint t,c.headA+Int.ofNat (min t (6*m)),addr (min t (6*m))⟩ := by
    induction t with
    | zero =>
      have nz : (0:Nat)≠paid := by dsimp [paid]; omega
      rw [ite_eq_right nz,Nat.zero_min,zeroB]
      change c=⟨0,c.tapeA,c.tapeB,c.headA+0,c.headB⟩
      simp only [Int.add_zero,←entry]
    | succ t ih =>
      have before : t<paid := by omega
      have bound : t≤6*m := by dsimp [paid] at before; omega
      have prior:=ih before.le
      rw [ite_eq_right (Nat.ne_of_lt before),Nat.min_eq_left bound] at prior
      have fresh : paint t (addr t)=c.tapeB (addr t) :=
        texEpochSignedDepositPaintOutside put c.tapeB addr _ t (fun i hi eq=> (Nat.ne_of_gt hi) (inj eq))
      have edge:=cap t bound
      change step T (R t)=_
      rw [prior]
      unfold step T texEpochInitialWindowDepositSignedTable
      dsimp only
      rw [ite_eq_left rfl,fresh,edge,echo]
      have paintNext : paint (t+1)=overwrite (paint t) (addr t) (put t (c.tapeB (addr t))) := rfl
      have ax : c.headA+Int.ofNat t+1=c.headA+Int.ofNat (t+1) := by
        change c.headA+(t:Int)+1=c.headA+((t+1:Nat):Int)
        omega
      by_cases final : t=6*m
      · have eq : t+1=paid := by dsimp [paid]; omega
        have mn : min (t+1) (6*m)=t := by omega
        have stop : decide (t=6*m)=true := decide_eq_true_eq.mpr final
        rw [stop,ite_eq_left eq,mn]
        change (⟨1,c.tapeA,overwrite (paint t) (addr t) (put t (c.tapeB (addr t))),
            c.headA+Int.ofNat t+0,addr t+0⟩ :
            Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) =
          ⟨1,c.tapeA,paint (t+1),c.headA+Int.ofNat t,addr t⟩
        rw [←paintNext]
        simp only [Int.add_zero]
      · have ne : t+1≠paid := by dsimp [paid]; omega
        have mn : min (t+1) (6*m)=t+1 := by omega
        have stop : decide (t=6*m)=false := decide_eq_false_iff_not.mpr final
        rw [stop,ite_eq_right ne,mn]
        change (⟨0,c.tapeA,overwrite (paint t) (addr t) (put t (c.tapeB (addr t))),
            c.headA+Int.ofNat t+1,addr t+(texActualDetectorCaptureMotion reverse).delta⟩ :
            Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) =
          ⟨0,c.tapeA,paint (t+1),c.headA+Int.ofNat (t+1),addr (t+1)⟩
        rw [←paintNext,ax,nextB]
  have final:=frame paid (Nat.le_refl _)
  rw [ite_eq_left rfl,Nat.min_eq_right (by dsimp [paid]; omega)] at final
  refine ⟨?_,congrArg Configuration.state final,congrArg Configuration.headA final,
     congrArg Configuration.headB final,(by change (R paid).tapeA=c.tapeA; rw [final]),?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [frame t ht.le,ite_eq_right (Nat.ne_of_lt ht)]
  · intro i hi
    change texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) ((R paid).tapeB (texActualDetectorCaptureAddress reverse c.headB i))) lane=_
    rw [final]
    change texActualDetectorRawBLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (paint paid (texActualDetectorCaptureAddress reverse c.headB i))) lane=_
    rw [show paint paid (texActualDetectorCaptureAddress reverse c.headB i)=put i (c.tapeB (texActualDetectorCaptureAddress reverse c.headB i)) from
      texEpochSignedDepositPaintInside put c.tapeB addr inj paid i (by dsimp [paid]; omega)]
    exact ((texEpochInitialWindowDepositWordFields hp hd hh hr E lane hg _ _).1 lane).trans (ite_eq_left rfl)
  · intro t ht
    rw [frame t ht]
    exact ⟨leaseA _ (Nat.min_le_right _ _),(leaseB _ (Nat.min_le_right _ _)).1⟩
  · apply texEpochSignedDepositBObserver T (stationarySlotPayload (texEpochRecordGuidePos hg)) _ c
    intro q x w
    unfold T texEpochInitialWindowDepositSignedTable
    split
    · exact (texEpochInitialWindowDepositWordFields hp hd hh hr E lane hg w _).2.2
    · rfl
  · apply texEpochSignedDepositBObserver T
      (fun w=>texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) w)) _ c
    intro q x w
    unfold T texEpochInitialWindowDepositSignedTable
    split
    · exact (texEpochInitialWindowDepositWordFields hp hd hh hr E lane hg w _).2.1
    · rfl
  · intro j ne
    apply texEpochSignedDepositBObserver T
      (fun w=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j) _ c
    intro q x w
    unfold T texEpochInitialWindowDepositSignedTable
    split
    · exact ((texEpochInitialWindowDepositWordFields hp hd hh hr E lane hg w _).1 j).trans (ite_eq_right ne)
    · rfl
  · intro t ht z no
    rw [frame t ht]
    exact texEpochSignedDepositPaintOutside put c.tapeB addr z t (fun i hi eq=>
      no (eq.symm ▸ (leaseB i (by dsimp [paid] at ht; omega)).2))


end TwoTapes.Physical.Preparation
