module
public import WindowUnarySignedRulerDrive
public import WindowPhysicalConservativePhaseSplice

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Itinerary of two opposite scans of one true A ruler. Both
B motions and both final-cell B moves are part of the fixed table. -/
def signedRulerSweepPair {a b : Nat} (low high : Fin a → Bool)
    (b₁ b₂ : Motion) (last₁ last₂ : Bool) : Table 4 a b :=
  phaseSpliceTable (signedRulerDriveTable high .right b₁ last₁)
    (signedRulerDriveTable low .left b₂ last₂) 1 0

theorem signedRulerSweepPairRun {a b : Nat} (low high : Fin a → Bool)
    (b₁ b₂ : Motion) (last₁ last₂ : Bool) (c : Configuration 2 a b)
    (h : Nat) (positive : 0<h) (entry : c.state=0)
    (guide : ∀ i<h, let x := c.tapeA (c.headA+Int.ofNat i)
      low x=decide (i=0) ∧ high x=decide (i+1=h))
    (ownsA ownsB : Int → Prop)
    (leaseA : ∀ i<h, ownsA (c.headA+Int.ofNat i))
    (leaseB₁ : ∀ i≤(if last₁ then h else h-1), ownsB (signedRulerAddress c.headB b₁ i))
    (leaseB₂ : ∀ i≤(if last₂ then h else h-1), ownsB
      (signedRulerAddress (signedRulerAddress c.headB b₁ (if last₁ then h else h-1)) b₂ i)) :
    let T := signedRulerSweepPair low high b₁ b₂ last₁ last₂
    let R := run T (phaseSpliceOldCfg 2 c)
    let endB := signedRulerAddress (signedRulerAddress c.headB b₁ (if last₁ then h else h-1))
      b₂ (if last₂ then h else h-1)
    (∀ t<h+h, (R t).state≠3) ∧
    R (h+h)=⟨3,c.tapeA,c.tapeB,c.headA,endB⟩ ∧
    (∀ t≤h+h, ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T R endB
  let old : Table 2 a b := signedRulerDriveTable high .right b₁ last₁
  let next : Table 2 a b := signedRulerDriveTable low .left b₂ last₂
  let oldEnd := run old c h
  let seed := phaseSpliceView (0 : Fin 2) oldEnd
  have forward (i : Nat) : signedRulerAddress c.headA .right i=c.headA+Int.ofNat i := by
    simp [signedRulerAddress,Motion.delta]
  obtain ⟨oldLive,oldDone,oldOwned⟩ := signedRulerDriveRun high .right b₁ last₁ c h positive entry
    (fun i hi => by rw [forward]; exact (guide i hi).2)
    ownsA ownsB (fun i hi => by rw [forward]; exact leaseA i hi) leaseB₁
  have oldHit : oldEnd.state=1 := congrArg (fun q : Configuration 2 a b => q.state) oldDone
  have oldEarlier (t : Nat) (ht : t<h) : (run old c t).state≠1 := by
    have row : run old c t=⟨0,c.tapeA,c.tapeB,signedRulerAddress c.headA .right t,
      signedRulerAddress c.headB b₁ t⟩ := oldLive t ht
    rw [row]
    change (0 : Fin 2)≠1
    decide
  have oldA : seed.headA=c.headA+Int.ofNat (h-1) :=
    (congrArg (fun q : Configuration 2 a b => q.headA) oldDone).trans (forward (h-1))
  have oldB : seed.headB=signedRulerAddress c.headB b₁ (if last₁ then h else h-1) :=
    congrArg (fun q : Configuration 2 a b => q.headB) oldDone
  have oldTapeA : seed.tapeA=c.tapeA := by
    have held := congrArg (fun q : Configuration 2 a b => q.tapeA) oldDone
    exact held
  have oldTapeB : seed.tapeB=c.tapeB := by
    have held := congrArg (fun q : Configuration 2 a b => q.tapeB) oldDone
    exact held
  have back (i : Nat) (hi : i<h) : signedRulerAddress seed.headA .left i=c.headA+Int.ofNat (h-1-i) := by
    have cast : Int.ofNat (h-1-i)=Int.ofNat (h-1)-Int.ofNat i := Int.ofNat_sub (by omega)
    rw [oldA,cast]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul]
    omega
  obtain ⟨newLive,newDone,newOwned⟩ := signedRulerDriveRun low .left b₂ last₂ seed h positive rfl
    (fun i hi => by
      rw [oldTapeA,back i hi]
      have x := (guide (h-1-i) (by omega)).1
      have iffEq : (h-1-i=0) ↔ (i+1=h) := by omega
      exact x.trans (decide_eq_decide.mpr iffEq))
    ownsA ownsB (fun i hi => by rw [back i hi]; exact leaseA (h-1-i) (by omega))
    (fun i hi => by rw [oldB]; exact leaseB₂ i hi)
  have joined := runPhaseSpliceAtFirst old next 1 0 c h oldHit oldEarlier
  have before (t : Nat) (small : t≤h) : R t=phaseSpliceOldCfg 2 (run old c t) := joined.1 t small
  have after (j : Nat) (pos : 0<j) : R (h+j)=phaseSpliceNewCfg 2 (run next seed j) := by
    have eq := joined.2 (j-1)
    rw [show j-1+1=j by omega] at eq
    exact eq
  refine ⟨?_,?_,?_⟩
  · intro t ht
    by_cases pre : t≤h
    · have q := before t pre
      rw [q]
      intro eq
      have n := congrArg (fun q : Fin 4 => q.val) eq
      change (run old c t).state.val=3 at n
      have size := (run old c t).state.isLt
      omega
    · have tt : h+(t-h)=t := by omega
      have pos : 0<t-h := by omega
      have row : run next seed (t-h)=⟨0,seed.tapeA,seed.tapeB,signedRulerAddress seed.headA .left (t-h),
        signedRulerAddress seed.headB b₂ (t-h)⟩ := newLive (t-h) (by omega)
      rw [← tt,after _ pos,row]
      change (2 : Fin 4)≠3
      decide
  · have row : run next seed h=⟨1,seed.tapeA,seed.tapeB,signedRulerAddress seed.headA .left (h-1),
        signedRulerAddress seed.headB b₂ (if last₂ then h else h-1)⟩ := newDone
    rw [after h positive,row]
    change (⟨3,seed.tapeA,seed.tapeB,signedRulerAddress seed.headA .left (h-1),
      signedRulerAddress seed.headB b₂ (if last₂ then h else h-1)⟩ : Configuration 4 a b)=_
    rw [oldTapeA,oldTapeB,back (h-1) (by omega),oldB,Nat.sub_self]
    have zeroAddr : c.headA+Int.ofNat 0=c.headA := Int.add_zero _
    rw [zeroAddr]
  · intro t ht
    by_cases pre : t≤h
    · rw [before t pre]
      exact oldOwned t pre
    · have tt : h+(t-h)=t := by omega
      have pos : 0<t-h := by omega
      rw [← tt,after _ pos]
      exact newOwned (t-h) (by omega)

end TwoTapes.Physical.Preparation
