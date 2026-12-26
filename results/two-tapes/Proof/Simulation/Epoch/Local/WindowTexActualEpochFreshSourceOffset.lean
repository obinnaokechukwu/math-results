module
public import WindowTexActualFixedLocalPlacementMeasured
public import WindowTexWindowTemplateAdvance
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exactly the existing fixed number of original ruler pairs,
with B's direction chosen by the physical first-child sign.
The logical distance is never supplied as a control parameter. -/
def texEpochFixedSignedPairs {a b : Nat} (lo hi : Fin a→Bool) (move : Motion) :
    (n : Nat)→Table (4*(n+1)) a b
  | 0 => signedRulerSweepPair lo hi move .stay true false
  | n+1 => phaseSpliceTable (texEpochFixedSignedPairs lo hi move n)
      (signedRulerSweepPair lo hi move .stay true false)
      ⟨4*(n+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos n)) (by decide : 0<1)⟩ (0:Fin 4)

private theorem texEpochSignedAddressAppend (base : Int) (move : Motion) (i j : Nat) :
    signedRulerAddress (signedRulerAddress base move i) move j=
      signedRulerAddress base move (i+j) := by
  simp only [signedRulerAddress,Int.ofNat_eq_natCast,Int.natCast_add,Int.mul_add,Int.add_assoc]

theorem texEpochFixedSignedPairsMeasured {a b : Nat}
    (n m : Nat) (lo hi : Fin a→Bool) (move : Motion) (c : Configuration 2 a b)
    (mp : 0<m) (entry : c.state=0)
    (chart : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤(n+1)*m,ownsB (signedRulerAddress c.headB move i)) :
    ReadOnlyBankRun (texEpochFixedSignedPairs lo hi move n) (texFixedForwardPairSeed n c)
      ((n+1)*(m+m)) ⟨4*(n+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos n)) (by decide : 0<1)⟩ c.headA
      (signedRulerAddress c.headB move ((n+1)*m)) ownsA ownsB := by
  have pair (x : Configuration 2 a b) (start : x.state=0)
      (guide : ∀ i<m,let w:=x.tapeA (x.headA+Int.ofNat i)
        lo w=decide (i=0) ∧ hi w=decide (i+1=m))
      (grantA : ∀ i<m,ownsA (x.headA+Int.ofNat i))
      (grantB : ∀ i≤m,ownsB (signedRulerAddress x.headB move i)) :
      ReadOnlyBankRun (signedRulerSweepPair lo hi move .stay true false)
        (phaseSpliceOldCfg 2 x) (m+m) 3 x.headA (signedRulerAddress x.headB move m)
        ownsA ownsB := by
    have rewind (i : Nat) (_ : i≤(if false then m else m-1)) :
        ownsB (signedRulerAddress (signedRulerAddress x.headB move (if true then m else m-1)) .stay i) := by
      simpa [signedRulerAddress,Motion.delta] using grantB m (Nat.le_refl _)
    obtain ⟨early,stop,visits⟩:=signedRulerSweepPairRun lo hi move .stay true false
      x m mp start guide ownsA ownsB grantA (fun i h=>grantB i (by simpa using h)) rewind
    refine ⟨early,?_,visits⟩
    change run (signedRulerSweepPair lo hi move .stay true false) (phaseSpliceOldCfg 2 x) (m+m)=
      ⟨3,x.tapeA,x.tapeB,x.headA,signedRulerAddress x.headB move m⟩
    simpa [signedRulerAddress,Motion.delta] using stop
  induction n with
  | zero =>
    have first:=pair c entry chart leaseA (fun i h=>leaseB i (by simpa using h))
    have seed : texFixedForwardPairSeed 0 c=phaseSpliceOldCfg 2 c := by
      cases c
      simp_all [texFixedForwardPairSeed,phaseSpliceOldCfg,phaseSpliceOldMode]
    rw [seed]
    change ReadOnlyBankRun (signedRulerSweepPair lo hi move .stay true false) (phaseSpliceOldCfg 2 c)
      ((0+1)*(m+m)) (3:Fin 4) c.headA (signedRulerAddress c.headB move ((0+1)*m)) ownsA ownsB
    simp only [Nat.zero_add,Nat.one_mul]
    exact first
  | succ n ih =>
    let d:=(n+1)*m
    have small (i : Nat) (hi : i≤d) : ownsB (signedRulerAddress c.headB move i) := by
      apply leaseB
      rw [Nat.succ_mul (n+1) m]
      omega
    have first:=ih small
    let next : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA,signedRulerAddress c.headB move d⟩
    have shifted (i : Nat) (hi : i≤m) : ownsB (signedRulerAddress next.headB move i) := by
      change ownsB (signedRulerAddress (signedRulerAddress c.headB move d) move i)
      rw [texEpochSignedAddressAppend]
      apply leaseB
      dsimp [d]
      rw [Nat.succ_mul (n+1) m]
      omega
    have second:=pair next rfl chart leaseA shifted
    have join:=readOnlyBankAppend (texEpochFixedSignedPairs lo hi move n)
      (signedRulerSweepPair lo hi move .stay true false)
      (texFixedForwardPairSeed n c) ((n+1)*(m+m)) (m+m)
      ⟨4*(n+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos n)) (by decide : 0<1)⟩ 0 3 c.headA (signedRulerAddress c.headB move d)
      c.headA (signedRulerAddress next.headB move m) ownsA ownsB
      first second (by omega)
    have seed : phaseSpliceOldCfg 4 (texFixedForwardPairSeed n c)=texFixedForwardPairSeed (n+1) c := rfl
    have stop : phaseSpliceNewMode (4*(n+1)) (3:Fin 4)=
        (⟨4*(n+1+1)-1,by omega⟩ : Fin (4*(n+1+1))) := by
      apply Fin.ext
      change 4*(n+1)+3=4*(n+1+1)-1
      omega
    have bill : (n+1)*(m+m)+(m+m)=(n+1+1)*(m+m) := (Nat.succ_mul (n+1) (m+m)).symm
    have dest : signedRulerAddress next.headB move m=signedRulerAddress c.headB move ((n+1+1)*m) := by
      change signedRulerAddress (signedRulerAddress c.headB move d) move m=_
      rw [texEpochSignedAddressAppend,Nat.succ_mul (n+1) m]
    rw [seed,stop,bill,dest] at join
    exact join

/-- Actual fixed three short-ruler strokes and one literal B
advance from the genuine returned mark. This is precisely the
first fresh-strip source q_i + sigma_i*(3m+1). For the initial
window trailing edge the first three strokes alone, in the
opposite fixed direction, suffice. -/
def texEpochFreshSourceOffsetTable {a b : Nat} (lo hi : Fin a→Bool) (reverse : Bool) : Table 14 a b :=
  let move:=texWindowTemplateBMotion reverse
  phaseSpliceTable (texEpochFixedSignedPairs lo hi move 2)
    (signedRulerDriveTable (fun (_:Fin a)=>true) .stay move true) (11:Fin 12) (0:Fin 2)

theorem texEpochActualFreshSourceOffset {a b : Nat}
    (lo hi : Fin a→Bool) (reverse : Bool) (c : Configuration 2 a b) (m : Nat)
    (mp : 0<m) (entry : c.state=0)
    (chart : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤3*m+1,ownsB (signedRulerAddress c.headB (texWindowTemplateBMotion reverse) i)) :
    ReadOnlyBankRun (texEpochFreshSourceOffsetTable lo hi reverse) (phaseSpliceOldCfg 2 (texFixedForwardPairSeed 2 c))
      (6*m+1) 13 c.headA (signedRulerAddress c.headB (texWindowTemplateBMotion reverse) (3*m+1))
      ownsA ownsB := by
  let move := texWindowTemplateBMotion reverse
  let first := texEpochFixedSignedPairs (b:=b) lo hi move 2
  let one := signedRulerDriveTable (b:=b) (fun (_:Fin a)=>true) .stay move true
  let next : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA,signedRulerAddress c.headB move (3*m)⟩
  have measured : ReadOnlyBankRun first (texFixedForwardPairSeed 2 c) (3*(m+m)) 11 c.headA next.headB ownsA ownsB :=
    texEpochFixedSignedPairsMeasured 2 m lo hi move c mp entry chart ownsA ownsB leaseA
      (fun i h=>leaseB i (by omega))
  have aRead (i : Nat) (_ : i<1) : ownsA (signedRulerAddress next.headA .stay i) := by
    simpa [next,signedRulerAddress,Motion.delta] using leaseA 0 mp
  have bRead (i : Nat) (hi : i≤(if true then 1 else 1-1)) :
      ownsB (signedRulerAddress next.headB move i) := by
    change ownsB (signedRulerAddress (signedRulerAddress c.headB move (3*m)) move i)
    rw [texEpochSignedAddressAppend]
    exact leaseB _ (by simp only [ite_true] at hi; omega)
  obtain ⟨early,finish,visits⟩:=signedRulerDriveRun (fun (_:Fin a)=>true) .stay move true
    next 1 (by decide) rfl (fun i hi=>(decide_eq_true (by omega : i+1=1)).symm)
    ownsA ownsB aRead bRead
  have last : ReadOnlyBankRun one next 1 1 c.headA
      (signedRulerAddress c.headB move (3*m+1)) ownsA ownsB := by
    refine ⟨?_,?_,visits⟩
    · intro t ht bad
      rw [early t ht] at bad
      exact (by decide : (0:Fin 2)≠1) bad
    · rw [finish]
      have dest : signedRulerAddress next.headB move 1=signedRulerAddress c.headB move (3*m+1) :=
        texEpochSignedAddressAppend c.headB move (3*m) 1
      change (⟨1,c.tapeA,c.tapeB,signedRulerAddress c.headA .stay 0,
        signedRulerAddress next.headB move 1⟩ : Configuration 2 a b)=_
      rw [dest]
      simp [next,signedRulerAddress,Motion.delta]
  have join:=readOnlyBankAppend first one (texFixedForwardPairSeed 2 c) (3*(m+m)) 1
    (11:Fin 12) 0 1 c.headA next.headB c.headA
    (signedRulerAddress c.headB move (3*m+1)) ownsA ownsB measured last (by decide)
  have clock : 3*(m+m)+1=6*m+1 := by omega
  rw [clock] at join
  exact join

end TwoTapes.Physical.Preparation
