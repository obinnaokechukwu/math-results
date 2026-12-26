module
public import WindowTexActualFixedLocalPlacementMeasured
public import WindowUnaryShortPlacementGeometry
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real replacement for the old five-long placement, still using
only the original measured copy/scan primitives. From the actual
header exit, cover exactly 4L+1 stationary columns, then make the
once-fixed number n+1 of short approach strokes. The final short
ruler can be deposited here. n is a finite-controller constant,
not branching arity or an input datum. -/
def texFixedExpandedLocalPlacementTable {a b : Nat}
    (n : Nat) (longLo longHi shortLo shortHi : Fin a→Bool) :
    Table (18+4*(n+1)) a b :=
  let four := texFixedForwardPairs longLo longHi 3
  let one := signedRulerDriveTable (fun (_ : Fin a)=>true) .stay .right true
  let stationary := phaseSpliceTable four one (15:Fin 16) (0:Fin 2)
  phaseSpliceTable stationary (texFixedLocalPlacementBank shortLo shortHi n)
    (17:Fin 18) ⟨0,by omega⟩

/-- Exact same physical starting configuration at the prior header
boundary. Both A and B are fully echoed during placement. All
visits are inherited from the real measured pair banks, including
the physical one-cell stationary-area exit. -/
theorem texFixedExpandedLocalPlacementMeasured {a b : Nat}
    (n L m : Nat) (longLo longHi shortLo shortHi : Fin a→Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (mp : 0<m) (fits : m≤L)
    (long : ∀ i<L,let w:=c.tapeA (c.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L))
    (short : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<L,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤4*L+1+((n+1)*m-1),ownsB (c.headB+Int.ofNat i)) :
    let seed : Configuration (18+4*(n+1)) a b :=
      ⟨⟨0,by omega⟩,c.tapeA,c.tapeB,c.headA,c.headB⟩
    let paid := 4*(L+L)+1+(n+1)*(m+m)
    ReadOnlyBankRun (texFixedExpandedLocalPlacementTable n longLo longHi shortLo shortHi)
      seed paid ⟨18+4*(n+1)-1,by omega⟩ c.headA
      (c.headB+Int.ofNat (4*L+1+((n+1)*m-1))) ownsA ownsB := by
  intro seed paid
  have Lpos : 0<L := by omega
  let four : Table 16 a b := texFixedForwardPairs longLo longHi 3
  let firstSeed := texFixedForwardPairSeed 3 c
  let one : Table 2 a b := signedRulerDriveTable (fun (_ : Fin a)=>true) .stay .right true
  let oneSeed : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat (4*L)⟩
  have grantFour (i : Nat) (hi : i≤4*L) : ownsB (c.headB+Int.ofNat i) :=
    leaseB i (by omega)
  have rawFour := texFixedForwardPairsMeasured 3 L longLo longHi c Lpos entry long ownsA ownsB
    leaseA grantFour
  have first : ReadOnlyBankRun four firstSeed (4*(L+L)) 15 c.headA
      (c.headB+Int.ofNat (4*L)) ownsA ownsB := rawFour
  have oneA (i : Nat) (_ : i<1) : ownsA (signedRulerAddress oneSeed.headA .stay i) := by
    simpa [oneSeed,signedRulerAddress,Motion.delta] using leaseA 0 Lpos
  have oneB (i : Nat) (hi : i≤(if true then 1 else 1-1)) :
      ownsB (signedRulerAddress oneSeed.headB .right i) := by
    change ownsB (signedRulerAddress (c.headB+Int.ofNat (4*L)) .right i)
    simp only [signedRulerAddress,Motion.delta,Int.one_mul,Int.add_assoc]
    exact leaseB _ (by simp at hi; omega)
  obtain ⟨oneEarly,oneStop,oneVisits⟩ := signedRulerDriveRun
    (fun (_ : Fin a)=>true) .stay .right true oneSeed 1 (by decide) rfl
    (fun i hi=> (decide_eq_true (by omega : i+1=1)).symm)
    ownsA ownsB oneA oneB
  let localStart := c.headB+Int.ofNat (4*L+1)
  have oneDone : ReadOnlyBankRun one oneSeed 1 1 c.headA localStart ownsA ownsB := by
    refine ⟨?_,?_,oneVisits⟩
    · intro t ht eq
      have h := oneEarly t ht
      rw [h] at eq
      exact (by decide : (0:Fin 2)≠1) eq
    · simpa [oneSeed,localStart,signedRulerAddress,Motion.delta,Int.natCast_add,Int.add_assoc] using oneStop
  let stationary := phaseSpliceTable four one (15:Fin 16) (0:Fin 2)
  let stationarySeed := phaseSpliceOldCfg 2 firstSeed
  have stationaryDone := readOnlyBankAppend four one firstSeed (4*(L+L)) 1
    (15:Fin 16) 0 1 c.headA (c.headB+Int.ofNat (4*L)) c.headA localStart
    ownsA ownsB first oneDone (by decide)
  let localSeed : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,localStart⟩
  have localB (i : Nat) (hi : i≤(n+1)*m-1) : ownsB (localSeed.headB+Int.ofNat i) := by
    change ownsB (c.headB+((4*L+1:Nat):Int)+(i:Int))
    rw [Int.add_assoc,←Int.natCast_add]
    exact leaseB _ (by omega)
  have subA (i : Nat) (hi : i<m) : ownsA (localSeed.headA+Int.ofNat i) :=
    leaseA i (Nat.lt_of_lt_of_le hi fits)
  have localDone := texFixedLocalPlacementMeasured n m shortLo shortHi localSeed mp rfl short
    ownsA ownsB subA localB
  have join := readOnlyBankAppend stationary (texFixedLocalPlacementBank shortLo shortHi n)
    stationarySeed (4*(L+L)+1) ((n+1)*(m+m))
    (17:Fin 18) ⟨0,by omega⟩ ⟨4*(n+1)-1,by omega⟩
    c.headA localStart c.headA (localStart+Int.ofNat ((n+1)*m-1))
    ownsA ownsB stationaryDone localDone (Nat.mul_pos (by omega) (by omega))
  have sameSeed : phaseSpliceOldCfg (4*(n+1)) stationarySeed=seed := rfl
  have sameStop : phaseSpliceNewMode 18 (⟨4*(n+1)-1,by omega⟩ : Fin (4*(n+1)))=
      (⟨18+4*(n+1)-1,by omega⟩ : Fin (18+4*(n+1))) := by
    apply Fin.ext
    change 18+(4*(n+1)-1)=18+4*(n+1)-1
    omega
  have sameDest : localStart+Int.ofNat ((n+1)*m-1)=c.headB+Int.ofNat (4*L+1+((n+1)*m-1)) := by
    change c.headB+((4*L+1:Nat):Int)+(((n+1)*m-1:Nat):Int)=
      c.headB+((4*L+1+((n+1)*m-1):Nat):Int)
    rw [Int.add_assoc,←Int.natCast_add]
  rw [sameSeed,sameStop,sameDest] at join
  exact join

end TwoTapes.Physical.Preparation
