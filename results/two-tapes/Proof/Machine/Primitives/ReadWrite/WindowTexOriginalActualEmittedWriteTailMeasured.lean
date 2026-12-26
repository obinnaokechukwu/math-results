module
public import WindowTexOriginalActualEmittedRuntimeGate
public import WindowTexOriginalActualEmittedOneSlotMeasured
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualEmittedWriteTailTable {p h b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (dir : Motion)
    (low shortHigh : Fin (2*TexOriginalDirectDonorA p h)→Bool) :
    Table 6 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b) :=
  let writer := texOriginalActualEmittedOneSlotTable hp hd hh hr gr E lane dir shortHigh
  let tail := phaseSpliceTable texOriginalActualEmittedLeaveShortHigh
    (taggedSeekTable .a .forward low (fun _=>false)) (1:Fin 2) (0:Fin 2)
  phaseSpliceTable writer tail (1:Fin 2) (phaseSpliceOldMode 2 (0:Fin 2))

def texOriginalActualEmittedWriteTailDone : Fin 6 :=
  phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))

/-- Join the actual physical writer and measured A-only tail at
the first writer terminal. Even an empty emitted prefix pays m
writer ticks and a real next-low seek. The actual full gate cycle
is therefore independent of the data's signed emitted length. -/
theorem texOriginalActualEmittedWriteTailMeasured {p h b r k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (gr : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (dir : Motion) (dirLive : dir≠.stay)
    (low shortHigh : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (A1 : Int) (slots j K m count : Nat) (mp : 0<m) (kp : 0<K)
    (next : j+1<slots) (countLe : count≤m)
    (atA : c.headA=A1+Int.ofNat (j*(K*m)))
    (chart : TexActualMovingPostParentLowChartMaterial A1 slots K m low c)
    (hChart : ∀ i<m,shortHigh (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m))
    (valid : ∀ i<m,(texEpochIncomingSlotDatum hp E (c.tapeA (c.headA+Int.ofNat i)) lane).2=decide (i<count))
    (ownsA ownsB writesB : Int→Prop)
    (lease : ∀ i<slots,∀ t<K*m,ownsA (A1+Int.ofNat (i*(K*m)+t)))
    (leaseB : ∀ i≤count,ownsB (signedRulerAddress c.headB dir i))
    (grant : ∀ i<count,writesB (signedRulerAddress c.headB dir i)) :
    let _writer := texOriginalActualEmittedOneSlotTable hp hd hh hr gr E lane dir shortHigh
    let T := texOriginalActualEmittedWriteTailTable hp hd hh hr gr E lane dir low shortHigh
    let seed := phaseSpliceOldCfg 4 c
    let paid := K*m+2
    let R := run T seed
    let y := R paid
    let B := signedRulerAddress c.headB dir
    (∀ t<paid,(R t).state≠texOriginalActualEmittedWriteTailDone) ∧
    y.state=texOriginalActualEmittedWriteTailDone ∧
    y.headA=A1+Int.ofNat ((j+1)*(K*m)) ∧ y.headB=B count ∧ y.tapeA=c.tapeA ∧
    (∀ i<count,y.tapeB (B i)=texOriginalActualEmittedStationaryLanePut hp hd hh hr gr E lane
      (texEpochIncomingSlotDatum hp E (c.tapeA (c.headA+Int.ofNat i)) lane).1 (c.tapeB (B i))) ∧
    (∀ z,(∀ i<count,z≠B i)→y.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro writer T seed paid R y B
  have enough : m≤K*m := by
    have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt kp)
    simpa using h
  have leaseA (i : Nat) (hi : i<m) : ownsA (c.headA+Int.ofNat i) := by
    have h : c.headA+Int.ofNat i=A1+Int.ofNat (j*(K*m)+i) := by
      rw [atA]
      have cast : Int.ofNat (j*(K*m)+i)=Int.ofNat (j*(K*m))+Int.ofNat i:=(Int.ofNat_add_ofNat _ _).symm
      rw [cast,Int.add_assoc]
    rw [h]
    exact lease j (by omega) i (lt_of_lt_of_le hi enough)
  have actual := texOriginalActualEmittedOneSlotMeasured hp hd hh hr gr E lane dir dirLive shortHigh
    c entry m count mp countLe hChart valid ownsA ownsB writesB leaseA leaseB grant
  obtain ⟨mode,ha,hb,held,_oa,ob,written,outside⟩ := actual m le_rfl
  rw [ite_eq_left rfl] at mode
  rw [Nat.min_eq_right (Nat.sub_le _ _)] at ha
  rw [Nat.min_eq_right countLe] at hb written outside
  have early (t : Nat) (ht : t<m) : (run writer c t).state≠1 := by
    rw [(actual t (Nat.le_of_lt ht)).1,ite_eq_right (Nat.ne_of_lt ht)]
    decide
  let tail : Table 4 (2*TexOriginalDirectDonorA p h) (r*TexOriginalSharedFrameB p b) := phaseSpliceTable texOriginalActualEmittedLeaveShortHigh
    (taggedSeekTable .a .forward low (fun _=>false)) (1:Fin 2) (0:Fin 2)
  let x := phaseSpliceView (0:Fin 2) (run writer c m)
  have atShortHigh : x.headA=A1+Int.ofNat (j*(K*m)+(m-1)) := by
    change (run writer c m).headA=_
    have pos : (run writer c m).headA=c.headA+Int.ofNat (m-1) := ha
    rw [pos,atA]
    have cast : Int.ofNat (j*(K*m)+(m-1))=Int.ofNat (j*(K*m))+Int.ofNat (m-1):=(Int.ofNat_add_ofNat _ _).symm
    rw [cast,Int.add_assoc]
  have chartNow : TexActualMovingPostParentLowChartMaterial A1 slots K m low x := by
    intro i hi t ht
    rw [show x.tapeA=c.tapeA from held]
    exact chart i hi t ht
  have tailExact := texActualMovingEmittedSlotTailAdvanceMaterial x rfl A1 slots j K m mp kp next low
    chartNow atShortHigh ownsA ownsB lease ob
  let d := 1+(K*m-m+1)
  have tailFirst : ∀ t<d,(run tail (phaseSpliceOldCfg 2 x) t).state≠phaseSpliceNewMode 2 (1:Fin 2) := tailExact.1
  have tailEnd : run tail (phaseSpliceOldCfg 2 x) d=
    ⟨phaseSpliceNewMode 2 (1:Fin 2),x.tapeA,x.tapeB,A1+Int.ofNat ((j+1)*(K*m)),x.headB⟩ := tailExact.2.1
  have tailVisits (t : Nat) (ht : t≤d) : ownsA (run tail (phaseSpliceOldCfg 2 x) t).headA ∧
    ownsB (run tail (phaseSpliceOldCfg 2 x) t).headB := tailExact.2.2 t ht
  obtain ⟨first,post⟩ := runPhaseSpliceAtFirst writer tail (1:Fin 2) (phaseSpliceOldMode 2 (0:Fin 2)) c m mode early
  have preR (t:Nat)(ht:t≤m):R t=phaseSpliceOldCfg 4 (run writer c t):=first t ht
  have postR (t:Nat):R (m+(t+1))=phaseSpliceNewCfg 2 (run tail (phaseSpliceOldCfg 2 x) (t+1)):=post t
  have clock : paid=m+d := by dsimp [paid,d]; omega
  have dPos : 0<d := by dsimp [d]; omega
  have final := post (d-1)
  rw [show d-1+1=d by omega] at final
  have reached : y=phaseSpliceNewCfg 2 (run tail (phaseSpliceOldCfg 2 x) d) := by
    change R paid=_
    rw [clock]
    exact final
  have endFields : y=⟨texOriginalActualEmittedWriteTailDone,c.tapeA,(run writer c m).tapeB,
      A1+Int.ofNat ((j+1)*(K*m)),B count⟩ := by
    rw [reached,tailEnd]
    rw [show x.tapeA=c.tapeA from held,show x.headB=B count from hb]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht bad
    by_cases earlier : t≤m
    · rw [preR t earlier] at bad
      have v := congrArg Fin.val bad
      change (run writer c t).state.val=2+2+1 at v
      have lim := (run writer c t).state.isLt
      omega
    · have split : t=m+((t-m-1)+1) := by omega
      rw [split,postR (t-m-1)] at bad
      have v := congrArg Fin.val bad
      change 2+(run tail (phaseSpliceOldCfg 2 x) (t-m-1+1)).state.val=2+2+1 at v
      have eq : (run tail (phaseSpliceOldCfg 2 x) (t-m-1+1)).state=phaseSpliceNewMode 2 (1:Fin 2) := by
        apply Fin.ext
        change _=2+1
        omega
      exact tailFirst _ (by rw [clock] at ht; omega) eq
  · rw [endFields]
  · rw [endFields]
  · rw [endFields]
  · rw [endFields]
  · rw [endFields]
    exact written
  · rw [endFields]
    exact outside
  · intro t ht
    by_cases earlier : t≤m
    · rw [preR t earlier]
      exact ⟨(actual t earlier).2.2.2.2.1,(actual t earlier).2.2.2.2.2.1⟩
    · have split : t=m+((t-m-1)+1) := by omega
      rw [split,postR (t-m-1)]
      exact tailVisits _ (by rw [clock] at ht; omega)

end TwoTapes.Physical.Preparation
