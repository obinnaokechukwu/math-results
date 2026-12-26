module
public import WindowTexFixedConcretePostPlacementDepositConsumer
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual paid selected deposit row chronology. At each paid
scan the physically reached B head is the next source column; the
produced mode is the real deposit mode or its final mode on the
last tick. The old finite prefix cannot produce either new mode. -/
theorem texActualSelectedDepositProducingModeRowsMaterial {q a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (old : Table q (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (c : Configuration q (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (gate : Fin q) (cut m : Nat) (Bc : Int) (positive : 0<m)
    (hit : (run old c cut).state=gate)
    (earlier : ∀ t<cut,(run old c t).state≠gate)
    (ownsA ownsB scratchB : Int→Prop) :
    let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
    let y := run old c cut
    y.headB+Int.ofNat (m+1)=Bc →
    (∀ i<m,let w:=P.readA (y.tapeA (y.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=m)) →
    (∀ i<m,ownsA (y.headA+Int.ofNat i)) →
    (∀ i<m,ownsB (y.headB+Int.ofNat i) ∧ scratchB (y.headB+Int.ofNat i)) →
    let dep := texFixedSecondLiftBank P
      (rulerSingleCopyTable (packedRulerDouble a (UnitRulerB b) ha0 (consumedInnerPositive b hb0)))
    let J := phaseSpliceTable old dep gate (0 : Fin 2)
    let M := run J (phaseSpliceOldCfg 2 c)
    (∀ t≤cut,(M t).state.val<q) ∧
    (∀ i<m,(M (cut+i)).headB=y.headB+Int.ofNat i ∧
      (M (cut+i+1)).state.val=(if i+1=m then q+1 else q)) ∧
    (M (cut+m)).headB=Bc-2 := by
  intro P y headRel chart ownA ownB dep J M
  let D := packedRulerDouble a (UnitRulerB b) ha0 (consumedInnerPositive b hb0)
  let raw := rulerSingleCopyTable D
  let z := phaseSpliceView (0 : Fin 2) y
  let cp := texFixedSecondBankProject P z
  let Q := run (texFixedSecondLiftBank P raw) z
  let S := run raw cp
  have project (t : Nat) : texFixedSecondBankProject P (Q t)=S t :=
    texFixedSecondBankProjectRun P raw z t
  have source : rulerSourceCertified D m cp :=
    ⟨fun i hi=>(chart i hi).1,fun i hi=>(chart i hi).2⟩
  obtain ⟨visits,firstRaw,doneRaw⟩ :=
    rulerSingleCopyMeasured D m cp positive rfl source ownsA ownsB scratchB ownA ownB
  have stateEq (t : Nat) : (Q t).state=(S t).state :=
    congrArg (fun v : Configuration 2 (ConsumedPackedA a) (ConsumedPackedB b)=>v.state) (project t)
  have firstQ (t : Nat) (ht : t<m) : (Q t).state=0 := (stateEq t).trans (firstRaw t ht)
  have doneQ : (Q m).state=(1 : Fin 2) := (stateEq m).trans doneRaw
  have headEqB (t : Nat) : (Q t).headB=(S t).headB :=
    congrArg (fun v : Configuration 2 (ConsumedPackedA a) (ConsumedPackedB b)=>v.headB) (project t)
  have headB (t : Nat) (ht : t≤m) : (Q t).headB=y.headB+Int.ofNat (min t (m-1)) :=
    (headEqB t).trans (visits t ht).1.atB
  have splice := runPhaseSpliceAtFirst old dep gate (0 : Fin 2) c cut hit earlier
  have oldPrefix (t : Nat) (ht : t≤cut) :
      M t=phaseSpliceOldCfg 2 (run old c t) := splice.1 t ht
  have suffix (i : Nat) :
      M (cut+(i+1))=phaseSpliceNewCfg q (Q (i+1)) := splice.2 i
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [oldPrefix t ht]
    exact (run old c t).state.isLt
  · intro i hi
    constructor
    · cases i with
      | zero =>
        change (M cut).headB=y.headB+0
        rw [oldPrefix cut (Nat.le_refl _)]
        change y.headB=y.headB+0
        rw [Int.add_zero]
      | succ i =>
        rw [suffix i]
        change (Q (i+1)).headB=y.headB+Int.ofNat (i+1)
        rw [headB (i+1) (by omega),Nat.min_eq_left (by omega)]
    · have same : cut+i+1=cut+(i+1) := by omega
      rw [same,suffix i]
      by_cases final : i+1=m
      · rw [ite_eq_left final,final]
        change q+(Q m).state.val=q+1
        have v : (Q m).state.val=1 := congrArg (fun x : Fin 2=>x.val) doneQ
        rw [v]
      · rw [ite_eq_right final]
        change q+(Q (i+1)).state.val=q
        have v : (Q (i+1)).state.val=0 := congrArg (fun x : Fin 2=>x.val) (firstQ (i+1) (by omega))
        rw [v,Nat.add_zero]
  · have reached:=suffix (m-1)
    rw [show m-1+1=m by omega] at reached
    rw [reached]
    change (Q m).headB=Bc-2
    rw [headB m (Nat.le_refl _),Nat.min_eq_right (Nat.sub_le _ _)]
    have cast : Int.ofNat (m+1)=Int.ofNat m+1 := Int.natCast_succ m
    have prev : Int.ofNat (m-1)=Int.ofNat m-1 := Int.natCast_sub (by omega)
    rw [cast] at headRel
    rw [prev]
    omega

end TwoTapes.Physical.Preparation
