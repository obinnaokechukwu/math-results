module
public import WindowTexActualSuccessShiftCapPairMaterial
public import WindowTexActualFixedLocalPlacementMeasured
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A once-fixed number of reflected B short paint/rewind
pairs. Its finite control counts the actual fixed staging
stroking pattern, not the runtime branching arity or width. -/
def texEpochSlotOneWindowCapClearPairs {p a b : Nat} (highB lowB : Fin b→Bool) :
    (n : Nat)→Table (4*(n+1)) (TexActualSuccessShiftA p a) b
  | 0 => texEpochSlotOneWindowCapClearPair highB lowB
  | n+1 => phaseSpliceTable (texEpochSlotOneWindowCapClearPairs highB lowB n)
      (texEpochSlotOneWindowCapClearPair highB lowB)
      ⟨4*(n+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos n)) (by decide : 0<1)⟩ (0:Fin 4)

theorem texEpochActualSlotOneWindowCapClearPairs {p a b : Nat}
    (highB lowB : Fin b→Bool) (n : Nat)
    (c : Configuration 2 (TexActualSuccessShiftA p a) b)
    (m : Nat) (mp : 0<m) (entry : c.state=0)
    (chart : ∀ i<m,let y:=c.tapeB (signedRulerAddress c.headB .left i);
      highB y=decide (i=0) ∧ lowB y=decide (i+1=m))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i≤(n+1)*m,ownsA (c.headA+Int.ofNat i))
    (grant : ∀ i<(n+1)*m,writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress c.headB .left i)) :
    let T:=texEpochSlotOneWindowCapClearPairs (p:=p) (a:=a) highB lowB n
    let R:=run T (texFixedForwardPairSeed n c)
    let paid:=(n+1)*(m+m)
    let y:=R paid
    (∀ t<paid,(R t).state≠⟨4*(n+1)-1,by omega⟩) ∧
    y.state=⟨4*(n+1)-1,by omega⟩ ∧
    y.headA=c.headA+Int.ofNat ((n+1)*m) ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
    (∀ i<(n+1)*m,texEpochSlotOneWindowCap (y.tapeA (c.headA+Int.ofNat i))=false) ∧
    (∀ z,stationarySlotOld (by decide : 0<2) (y.tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,(∀ i<(n+1)*m,z≠c.headA+Int.ofNat i)→y.tapeA z=c.tapeA z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  induction n with
  | zero =>
    have seed : texFixedForwardPairSeed 0 c=phaseSpliceOldCfg 2 c := by
      cases c
      simp_all [texFixedForwardPairSeed,phaseSpliceOldCfg,phaseSpliceOldMode]
    have stop : (⟨4*1-1,by decide⟩ : Fin (4*1))=3 := by decide
    simpa only [texEpochSlotOneWindowCapClearPairs,seed,Nat.zero_add,Nat.one_mul,stop] using
      texEpochActualSlotOneWindowCapClearPair highB lowB c m mp entry chart ownsA ownsB writesA
        (fun i h=>leaseA i (by simpa using h)) (fun i h=>grant i (by simpa using h)) leaseB
  | succ n ih =>
    intro T R paid y
    let d:=(n+1)*m
    let old:=texEpochSlotOneWindowCapClearPairs (p:=p) (a:=a) highB lowB n
    let seed:=texFixedForwardPairSeed n c
    let oldPaid:=(n+1)*(m+m)
    let mid:=run old seed oldPaid
    have small (i : Nat) (h : i≤d) : ownsA (c.headA+Int.ofNat i) :=
      leaseA i (by rw [Nat.succ_mul (n+1) m]; omega)
    have smallW (i : Nat) (h : i<d) : writesA (c.headA+Int.ofNat i) :=
      grant i (by rw [Nat.succ_mul (n+1) m]; omega)
    obtain ⟨firstEarly,firstMode,firstA,firstB,firstTape,firstCap,firstRaw,firstOutside,firstVisits⟩:=ih small smallW
    let next:=phaseSpliceView (0:Fin 2) mid
    have nextA : next.headA=c.headA+Int.ofNat d := firstA
    have nextB : next.headB=c.headB := firstB
    have nextTape : next.tapeB=c.tapeB := firstTape
    have nextChart (i : Nat) (h : i<m) : let w:=next.tapeB (signedRulerAddress next.headB .left i);
        highB w=decide (i=0) ∧ lowB w=decide (i+1=m) := by
      dsimp only
      rw [nextTape,nextB]
      exact chart i h
    have nextLease (i : Nat) (h : i≤m) : ownsA (next.headA+Int.ofNat i) := by
      rw [nextA,show c.headA+Int.ofNat d+Int.ofNat i=c.headA+Int.ofNat (d+i) by
        change c.headA+(d:Int)+(i:Int)=c.headA+((d+i:Nat):Int)
        omega]
      exact leaseA _ (by rw [Nat.succ_mul (n+1) m]; omega)
    have nextGrant (i : Nat) (h : i<m) : writesA (next.headA+Int.ofNat i) := by
      rw [nextA,show c.headA+Int.ofNat d+Int.ofNat i=c.headA+Int.ofNat (d+i) by
        change c.headA+(d:Int)+(i:Int)=c.headA+((d+i:Nat):Int)
        omega]
      exact grant _ (by rw [Nat.succ_mul (n+1) m]; omega)
    have nextLeaseB (i : Nat) (h : i<m) : ownsB (signedRulerAddress next.headB .left i) := by
      rw [nextB]
      exact leaseB i h
    let pair:=texEpochSlotOneWindowCapClearPair (p:=p) (a:=a) highB lowB
    let secondSeed:=phaseSpliceOldCfg 2 next
    let final:=run pair secondSeed (m+m)
    obtain ⟨secondEarly,secondMode,secondA,secondB,secondTape,secondCap,secondRaw,secondOutside,secondVisits⟩:=
      texEpochActualSlotOneWindowCapClearPair highB lowB next m mp rfl nextChart ownsA ownsB writesA
        nextLease nextGrant nextLeaseB
    let gate : Fin (4*(n+1)):=⟨4*(n+1)-1,by omega⟩
    have join:=runPhaseSpliceAtFirst old pair gate (0:Fin 4) seed oldPaid firstMode firstEarly
    have sourceEq : phaseSpliceView (0:Fin 4) mid=secondSeed := rfl
    have clock : paid=oldPaid+(m+m) := by
      dsimp [paid,oldPaid]
      rw [Nat.succ_mul (n+1) (m+m)]
    have finalEq : y=phaseSpliceNewCfg (4*(n+1)) final := by
      have cut:=join.2 (m+m-1)
      rw [show m+m-1+1=m+m by omega,sourceEq] at cut
      change run (phaseSpliceTable old pair gate (0:Fin 4)) (phaseSpliceOldCfg 4 seed) paid=_
      rw [clock]
      exact cut
    have stopEq : phaseSpliceNewMode (4*(n+1)) (3:Fin 4)=
      (⟨4*(n+1+1)-1,by omega⟩ : Fin (4*(n+1+1))) := by
      apply Fin.ext
      change 4*(n+1)+3=4*(n+1+1)-1
      omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t ht bad
      by_cases early : t≤oldPaid
      · change (run (phaseSpliceTable old pair gate (0:Fin 4)) (phaseSpliceOldCfg 4 seed) t).state=_ at bad
        rw [join.1 t early] at bad
        have e:=congrArg Fin.val bad
        have cap:=(run old seed t).state.isLt
        change (run old seed t).state.val=4*(n+1+1)-1 at e
        omega
      · have localT : t-oldPaid-1+1<m+m := by omega
        have time : t=oldPaid+(t-oldPaid-1+1) := by omega
        change (run (phaseSpliceTable old pair gate (0:Fin 4)) (phaseSpliceOldCfg 4 seed) t).state=_ at bad
        rw [time,join.2 _,sourceEq] at bad
        have e:=congrArg Fin.val bad
        change 4*(n+1)+(run pair secondSeed (t-oldPaid-1+1)).state.val=4*(n+1+1)-1 at e
        have z : (run pair secondSeed (t-oldPaid-1+1)).state=3 := Fin.ext (by omega)
        exact secondEarly _ localT z
    · rw [finalEq]
      change phaseSpliceNewMode (4*(n+1)) final.state=_
      rw [secondMode,stopEq]
    · rw [finalEq]
      change final.headA=_
      rw [secondA,nextA]
      change c.headA+(d:Int)+(m:Int)=c.headA+(((n+1+1)*m:Nat):Int)
      have dd : d+m=(n+1+1)*m := by dsimp [d]; rw [Nat.succ_mul (n+1) m]
      omega
    · rw [finalEq]
      exact secondB.trans nextB
    · rw [finalEq]
      exact secondTape.trans nextTape
    · intro i hi
      rw [finalEq]
      change texEpochSlotOneWindowCap (final.tapeA (c.headA+Int.ofNat i))=false
      by_cases before : i<d
      · have away (j : Nat) (_ : j<m) : c.headA+Int.ofNat i≠next.headA+Int.ofNat j := by
          rw [nextA]
          change c.headA+(i:Int)≠c.headA+(d:Int)+(j:Int)
          omega
        rw [secondOutside _ away]
        exact firstCap i before
      · let j:=i-d
        have jlt : j<m := by dsimp [j]; rw [Nat.succ_mul (n+1) m] at hi; omega
        have addr : c.headA+Int.ofNat i=next.headA+Int.ofNat j := by
          rw [nextA]
          change c.headA+(i:Int)=c.headA+(d:Int)+(j:Int)
          dsimp [j]
          omega
        rw [addr]
        exact secondCap j jlt
    · intro z
      rw [finalEq]
      exact (secondRaw z).trans (firstRaw z)
    · intro z exterior
      rw [finalEq]
      have away (i : Nat) (h : i<m) : z≠next.headA+Int.ofNat i := by
        rw [nextA,show c.headA+Int.ofNat d+Int.ofNat i=c.headA+Int.ofNat (d+i) by
          change c.headA+(d:Int)+(i:Int)=c.headA+((d+i:Nat):Int)
          omega]
        exact exterior _ (by rw [Nat.succ_mul (n+1) m]; omega)
      change final.tapeA z=c.tapeA z
      rw [secondOutside _ away]
      exact firstOutside z (fun i h=>exterior i (by rw [Nat.succ_mul (n+1) m]; omega))
    · intro t ht
      by_cases early : t≤oldPaid
      · change ownsA (run (phaseSpliceTable old pair gate (0:Fin 4)) (phaseSpliceOldCfg 4 seed) t).headA ∧ ownsB (run (phaseSpliceTable old pair gate (0:Fin 4)) (phaseSpliceOldCfg 4 seed) t).headB
        rw [join.1 t early]
        exact firstVisits t early
      · have localT : t-oldPaid-1+1≤m+m := by omega
        have time : t=oldPaid+(t-oldPaid-1+1) := by omega
        change ownsA (run (phaseSpliceTable old pair gate (0:Fin 4)) (phaseSpliceOldCfg 4 seed) t).headA ∧ ownsB (run (phaseSpliceTable old pair gate (0:Fin 4)) (phaseSpliceOldCfg 4 seed) t).headB
        rw [time,join.2 _,sourceEq]
        exact secondVisits _ localT

end TwoTapes.Physical.Preparation
