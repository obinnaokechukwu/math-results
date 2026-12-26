module
public import WindowTexOriginalActualCountdownWalkOne
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalFailedSuffixReturnedStationaryActuallyFindsArithmeticLow
public import WindowTexOriginalMeasuredWriteBankAppend
public import WindowTexActualR6ConcreteMovingPostBanksMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original manuscript countdown return: actual copied zero-
based ordinal j causes exactly j measured leftward slot walks.
Each consumes one genuine positive decrement; real zero overflow
terminates without moving A. A1 is physically reached, the
original ordinal's normalized raw word is preserved, and the
entire actual clock includes the final overflow scan. -/
theorem texOriginalActualCountdownWalkAll {a b raw : Nat}
    (G : TexSlotCounterLens b raw) (low : Fin a→Bool) (c : Configuration 6 a b) (entry : c.state=0)
    (A1 : Int) (u j width : Nat) (up : 0<u) (wp : 0<width)
    (atA : c.headA=A1+Int.ofNat (j*width))
    (index : texSlotCounterValue u (fun i=>G.digit (c.tapeB (c.headB+Int.ofNat i)))=j)
    (chart : ∀ i<u,let w:=c.tapeB (c.headB+Int.ofNat i); G.lo w=decide (i=0)∧G.hi w=decide (i+1=u))
    (slot : ∀ l≤j,∀ i<width,low (c.tapeA (A1+Int.ofNat (l*width+i)))=decide (i=0))
    (ownsA ownsB writesB : Int→Prop) (park : ownsA c.headA)
    (leaseA : ∀ l≤j,∀ i<width,ownsA (A1+Int.ofNat (l*width+i)))
    (lease : ∀ i<u,ownsB (c.headB+Int.ofNat i)∧writesB (c.headB+Int.ofNat i)) :
    let T:=texOriginalActualCountdownWalkTable G low
    let R:=run T (phaseSpliceOldCfg 1 c)
    let paid:=j*(2*u+1+width)+2*u
    let y:=R paid
    (∀ t<paid,(R t).state≠(5:Fin 7)) ∧ y.state=5 ∧
    y.headA=A1 ∧ y.headB=c.headB ∧ y.tapeA=c.tapeA ∧
    (∀ z,G.oldWord (y.tapeB z)=G.oldWord (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠c.headB+Int.ofNat i)→y.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) := by
  induction j generalizing c with
  | zero =>
    intro T R paid y
    obtain ⟨early,mode,aa,bb,ta,_,_,keep,off,visits⟩:=
      texOriginalActualCountdownDecrement G c entry u 0 up index chart ownsA ownsB writesB park lease
    let counted:=run (texSlotCounterAdvanceTable (texOriginalActualCountdownComplementLens G)) c (2*u)
    have countedMode:counted.state=(5:Fin 6):=mode.trans (ite_eq_left rfl)
    have replay : ∀ t≤2*u,R t=phaseSpliceOldCfg 1 (run (texSlotCounterAdvanceTable (texOriginalActualCountdownComplementLens G)) c t):=
      texOriginalActualCountdownWalkReplay G low c (2*u) (fun t ht=>(early t ht).1)
    have origin:c.headA=A1:=by
      rw [atA]
      simp
    have bill:paid=2*u:=by dsimp [paid]; omega
    have pose:y=phaseSpliceOldCfg 1 (run (texSlotCounterAdvanceTable (texOriginalActualCountdownComplementLens G)) c (2*u)):=by rw [show y=R paid from rfl,bill]; exact replay _ le_rfl
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t ht; rw [replay t (by rw [bill] at ht; omega)]
      intro eq
      have v:=congrArg (fun q:Fin 7=>q.val) eq
      change (run (texSlotCounterAdvanceTable (texOriginalActualCountdownComplementLens G)) c t).state.val=(5:Fin 6).val at v
      exact (early t (by rw [bill] at ht; exact ht)).2 (Fin.ext v)
    · rw [pose]
      exact congrArg (phaseSpliceOldMode 1) countedMode
    · rw [pose]
      exact aa.trans origin
    · rw [pose]; exact bb
    · rw [pose]; exact ta
    · intro z; rw [pose]; exact keep _ le_rfl z
    · intro z away; rw [pose]; exact off _ le_rfl z away
    · intro t ht; rw [replay t (by rw [bill] at ht; exact ht)]; exact visits t (by rw [bill] at ht; exact ht)
  | succ j ih =>
    intro T R paid y
    have coord(i : Nat)(hi:i≤width)(ip:0<i):c.headA-Int.ofNat i=A1+Int.ofNat (j*width+(width-i)):=by
      rw [atA,Nat.succ_mul]
      change A1+((j*width+width:Nat):Int)-(i:Int)=A1+((j*width+(width-i):Nat):Int)
      omega
    have left(i : Nat)(hi:i≤width)(ip:0<i):low (c.tapeA (c.headA-Int.ofNat i))=decide (i=width):=by
      rw [coord i hi ip]
      exact (slot j (by omega) (width-i) (by omega)).trans (decide_eq_decide.mpr (by omega))
    have leftLease(i : Nat)(hi:i≤width):ownsA (c.headA-Int.ofNat i):=by
      by_cases zero:i=0
      · subst i; simpa using park
      · rw [coord i hi (Nat.pos_of_ne_zero zero)]
        exact leaseA j (by omega) (width-i) (by omega)
    obtain ⟨early,mode,aa,bb,ta,dec,mark,keep,off,visits⟩:=
      texOriginalActualCountdownWalkOne G low c entry u (j+1) width up (Nat.succ_pos _) wp index chart left ownsA ownsB writesB park lease leftLease
    let d:=2*u+1+width
    let z:=R d
    let next:=phaseSpliceView (0:Fin 6) z
    have nextA:next.headA=A1+Int.ofNat (j*width):=by
      change z.headA=_
      rw [aa,atA,Nat.succ_mul]
      change A1+((j*width+width:Nat):Int)-(width:Int)=A1+((j*width:Nat):Int)
      omega
    have nextB:next.headB=c.headB:=bb
    have nextTape:next.tapeA=c.tapeA:=ta
    have nextIndex:texSlotCounterValue u (fun i=>G.digit (next.tapeB (next.headB+Int.ofNat i)))=j:=by
      rw [nextB]; exact dec
    have nextChart(i : Nat)(hi:i<u):let w:=next.tapeB (next.headB+Int.ofNat i); G.lo w=decide (i=0)∧G.hi w=decide (i+1=u):=by
      dsimp only; rw [nextB]; exact mark i hi
    have nextLease(i : Nat)(hi:i<u):ownsB (next.headB+Int.ofNat i)∧writesB (next.headB+Int.ofNat i):=by rw [nextB]; exact lease i hi
    have mounted:phaseSpliceOldCfg 1 next=z:=by
      have zMode:z.state=0:=mode
      have eta:z=⟨z.state,z.tapeA,z.tapeB,z.headA,z.headB⟩:=by cases z; rfl
      conv_rhs => rw [eta,zMode]
      rfl
    obtain ⟨later,lastMode,lastA,lastB,lastTape,lastKeep,lastOff,lastVisit⟩:=
      ih next rfl nextA nextIndex nextChart
        (fun l hl i hi=>by rw [nextTape]; exact slot l (by omega) i hi)
        (visits _ le_rfl).1 (fun l hl i hi=>leaseA l (by omega) i hi) nextLease
    let lateClock:=j*(2*u+1+width)+2*u
    have chain(t : Nat):R (d+t)=run T z t:=by
      induction t with
      | zero=>rfl
      | succ t ih=>change step T (R (d+t))=_; rw [ih]; rfl
    rw [mounted] at later lastMode lastA lastB lastTape lastKeep lastOff lastVisit
    have bill:paid=d+lateClock:=by dsimp [paid,d,lateClock]; rw [Nat.succ_mul]; omega
    have endExact:y=run T z lateClock:=by rw [show y=R paid from rfl,bill,chain]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro t ht
      by_cases before:t<d
      · exact early t before
      · have time:t=d+(t-d):=by omega
        rw [time,chain]
        exact later _ (by rw [bill] at ht; omega)
    · rw [endExact]; exact lastMode
    · rw [endExact]; exact lastA
    · rw [endExact]; exact lastB.trans nextB
    · rw [endExact]; exact lastTape.trans nextTape
    · intro v; rw [endExact]; exact (lastKeep v).trans (keep v)
    · intro v away; rw [endExact]; exact (lastOff v (by rw [nextB]; exact away)).trans (off v away)
    · intro t ht
      by_cases before:t≤d
      · exact visits t before
      · rw [show t=d+(t-d) by omega,chain]
        exact lastVisit _ (by rw [bill] at ht; omega)

/-- Exact linear parent reset bill for runtime arity and short
width, including the final zero overflow (u≤2m). -/
theorem texOriginalActualCountdownWalkCap (j b m u K L : Nat) (mp : 0<m) (uCap : u≤2*m)
    (jl : j<b) (product : b*m=L) :
    j*(2*u+1+K*m)+2*u≤(K+9)*L := by
  have bound : 2*u+1+K*m≤(K+5)*m:=by rw [Nat.add_mul]; omega
  have first:=Nat.mul_le_mul_left j bound
  have cap:=Nat.mul_le_mul_right ((K+5)*m) jl.le
  have mL:m≤L:=by rw [←product]; exact Nat.le_mul_of_pos_left m (by omega)
  rw [Nat.mul_left_comm b (K+5) m,product] at cap
  have total:=first.trans cap
  calc
    j*(2*u+1+K*m)+2*u ≤ (K+5)*L+4*L := by omega
    _ = ((K+5)+4)*L := (Nat.add_mul (K+5) 4 L).symm
    _ = (K+9)*L := congrArg (fun v=>v*L) (by omega)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual writeback reset: seek the original parent arithmetic,
pay the duplicate ordinal author, rewind the real arithmetic
ruler, and execute the fixed countdown loop. The original
arithmetic digit is retained independently of scratch. A1 is
physically reached after exactly j leftward slot walks. -/
theorem texOriginalActualWritebackCountdownReset {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (G : TexSlotCounterLens b b)
    (sameLo : ∀ w,G.lo w=F.lo w) (sameHi : ∀ w,G.hi w=F.hi w)
    (keepF : ∀ w v,F.digit (G.put w v)=F.digit w)
    (digitFactor : ∀ w,F.digit (G.oldWord w)=F.digit w)
    (loFactor : ∀ w,F.lo (G.oldWord w)=F.lo w) (hiFactor : ∀ w,F.hi (G.oldWord w)=F.hi w)
    (guide : Fin b → Bool) (low : Fin a → Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (A1 Bc ALo : Int)
    (u j width : Nat) (up : 0<u) (wp : 0<width)
    (atA : c.headA=A1+Int.ofNat (j*width)) (span:c.headB≤Bc-1)
    (high : ALo+Int.ofNat (u-1)=Bc-2)
    (rightChart : ∀ z,c.headB≤z → z≤Bc-1  → guide (c.tapeB z)=decide (z=Bc-1))
    (ruler : ∀ i<u,let w:=c.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (index : texSlotCounterValue u (fun i=>F.digit (c.tapeB (ALo+Int.ofNat i)))=j)
    (slot : ∀ l≤j,∀ i<width,low (c.tapeA (A1+Int.ofNat (l*width+i)))=decide (i=0))
    (ownsA ownsB writesB : Int → Prop) (park : ownsA c.headA)
    (corridor : ∀ z,c.headB≤z → z≤Bc-1  → ownsB z)
    (arith : ∀ i<u,ownsB (ALo+Int.ofNat i)∧writesB (ALo+Int.ofNat i))
    (leaseA : ∀ l≤j,∀ i<width,ownsA (A1+Int.ofNat (l*width+i))) :
    let near:=texOriginalRetainedSeekParentRight (a:=a) guide
    let goLow:=phaseSpliceTable (texOriginalRetainedLeaveRightGuide (a:=a) (b:=b))
      (texOriginalWritebackParkedBLeftTable F.lo) (1:Fin 2) (0:Fin 2)
    let route:=phaseSpliceTable near goLow (1:Fin 2) (0:Fin 4)
    let copy:=texOriginalActualCountdownCopyTable F G
    let rBack:=texOriginalWritebackParkedBLeftTable (a:=a) G.lo
    let first:=phaseSpliceTable route copy (5:Fin 6) (0:Fin 2)
    let second:=phaseSpliceTable first rBack (7:Fin 8) (0:Fin 2)
    let walk:=texOriginalActualCountdownWalkTable G low
    let T:=phaseSpliceTable second walk (9:Fin 10) (0:Fin 7)
    let d:=((Bc-1)-c.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)
    let paid:=d+u+u+(j*(2*u+1+width)+2*u)
    let seed:=phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 c)))
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=15 ∧ y.headA=A1 ∧ y.headB=ALo ∧ y.tapeA=c.tapeA ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=j ∧
    (∀ z,G.oldWord (y.tapeB z)=G.oldWord (c.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠ALo+Int.ofNat i) → y.tapeB z=c.tapeB z) ∧
    (∀ i<u,let w:=y.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) := by
  intro near goLow route copy rBack first second walk T d paid seed R y
  have found:=texOriginalFailedSuffixReturnedStationaryActuallyFindsArithmeticLow F guide c entry c.headA c.headB Bc ALo
    rfl rfl span u up high rightChart ruler ownsA ownsB park corridor (fun i hi=>(arith i hi).1)
  let routeSeed:=phaseSpliceOldCfg 4 c
  let r:=run route routeSeed d
  let x:=phaseSpliceView (0:Fin 2) r
  have rExact:r=⟨5,c.tapeA,c.tapeB,c.headA,ALo⟩:=found.2.1
  have rMode:r.state=(5:Fin 6):=congrArg Configuration.state rExact
  have xExact:x=⟨0,c.tapeA,c.tapeB,c.headA,ALo⟩:=by
    change phaseSpliceView (0:Fin 2) r=_
    rw [rExact]
    rfl
  have xB:x.headB=ALo:=congrArg Configuration.headB xExact
  have xTapeB:x.tapeB=c.tapeB:=by rw [xExact]
  obtain ⟨cEarly,cMode,cA,cB,cTape,cDigits,cValue,cKeepF,cKeep,cChart,cOff,cVisit⟩:=
    texOriginalActualCountdownCopyMeasured F G sameLo sameHi keepF x rfl u j up (by rw [xExact]; exact index)
      (by rw [xExact]; exact ruler) ownsA ownsB writesB (by rw [xExact]; exact park) (by rw [xExact]; exact arith)
  let copied:=run copy x u
  have mRoute:TexOriginalMeasuredWriteBank route routeSeed d r ownsA ownsB:=⟨by rw [rMode]; exact found.1,rfl,found.2.2⟩
  have mCopy:TexOriginalMeasuredWriteBank copy x u copied ownsA ownsB:=⟨by rw [cMode]; intro t ht; rw [cEarly t ht]; decide,rfl,cVisit⟩
  have j1:=texOriginalMeasuredWriteBankAppend route copy routeSeed r (0:Fin 2) copied d u up ownsA ownsB mRoute mCopy
  rw [rMode] at j1
  let z:=phaseSpliceView (0:Fin 2) (phaseSpliceNewCfg 6 copied)
  have zB:z.headB=Bc-2:=by change copied.headB=_; rw [cB,xExact]; exact high
  have zA:z.headA=c.headA:=by change copied.headA=_; rw [cA,xExact]
  have zTape:z.tapeA=c.tapeA:=by change copied.tapeA=_; rw [cTape,xExact]
  have nearChart(v : Int)(lo:ALo≤v)(hi:v≤Bc-2):G.lo (z.tapeB v)=decide (v=ALo):=by
    let i:=(v-ALo).toNat
    have cas:Int.ofNat i=v-ALo:=Int.toNat_of_nonneg (by omega)
    have top:v≤ALo+Int.ofNat (u-1):=by rw [high]; exact hi
    have bound:Int.ofNat i≤Int.ofNat (u-1):=by rw [cas]; omega
    have small:i<u:=Nat.lt_of_le_of_lt (Int.ofNat_le.mp bound) (by omega)
    have eq:v=ALo+Int.ofNat i:=by rw [cas]; omega
    rw [eq]
    have h:G.lo (z.tapeB (ALo+Int.ofNat i))=decide (i=0):=by
      change G.lo (copied.tapeB (ALo+Int.ofNat i))=_
      rw [←xB]
      exact (cChart i small).1
    exact h.trans (decide_eq_decide.mpr (by
      change i=0 ↔ ALo+(i:Int)=ALo
      omega))
  have BLease(v : Int)(lo:ALo≤v)(hi:v≤Bc-2):ownsB v:=by
    let i:=(v-ALo).toNat
    have cas:Int.ofNat i=v-ALo:=Int.toNat_of_nonneg (by omega)
    have top:v≤ALo+Int.ofNat (u-1):=by rw [high]; exact hi
    have bound:Int.ofNat i≤Int.ofNat (u-1):=by rw [cas]; omega
    have small:i<u:=Nat.lt_of_le_of_lt (Int.ofNat_le.mp bound) (by omega)
    have eq:v=ALo+Int.ofNat i:=by rw [cas]; omega
    rw [eq]; exact (arith i small).1
  have nearBound:ALo≤z.headB:=by
    rw [zB,←high]
    have nn:(0:Int)≤Int.ofNat (u-1):=Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  have back:=texOriginalWritebackActualParkedBHome G.lo z rfl ALo (Bc-2) nearBound (le_of_eq zB)
    nearChart ownsA ownsB (zA.symm ▸ park) BLease
  have time:(z.headB-ALo).toNat+1=u:=by
    rw [zB,←high]
    rw [show ALo+Int.ofNat (u-1)-ALo=Int.ofNat (u-1) by omega]
    change ((u-1:Nat):Int).toNat+1=u
    rw [Int.toNat_natCast]
    omega
  rw [time] at back
  let home : Configuration 2 a b:=⟨1,z.tapeA,z.tapeB,c.headA,ALo⟩
  have mBack:TexOriginalMeasuredWriteBank rBack z u home ownsA ownsB:=⟨back.1,by rw [back.2.1,zA],back.2.2⟩
  have j2:=texOriginalMeasuredWriteBankAppend first rBack (phaseSpliceOldCfg 2 routeSeed) (phaseSpliceNewCfg 6 copied) (0:Fin 2) home
    (d+u) u up ownsA ownsB j1 mBack
  rw [show (phaseSpliceNewCfg 6 copied).state=7 from congrArg (phaseSpliceNewMode 6) cMode] at j2
  let v:=phaseSpliceView (0:Fin 6) (phaseSpliceNewCfg 8 home)
  have vA:v.headA=A1+Int.ofNat (j*width):=atA
  have vB:v.headB=ALo:=rfl
  have vTape:v.tapeA=c.tapeA:=zTape
  have vIndex:texSlotCounterValue u (fun i=>G.digit (v.tapeB (v.headB+Int.ofNat i)))=j:=by
    change texSlotCounterValue u (fun i=>G.digit (copied.tapeB (ALo+Int.ofNat i)))=j
    rw [←xB]
    exact cValue
  have vChart(i : Nat)(hi:i<u):let w:=v.tapeB (v.headB+Int.ofNat i); G.lo w=decide (i=0)∧G.hi w=decide (i+1=u):=by
    change G.lo (copied.tapeB (ALo+Int.ofNat i))=decide (i=0)∧G.hi (copied.tapeB (ALo+Int.ofNat i))=decide (i+1=u)
    rw [←xB]
    exact cChart i hi
  obtain ⟨early,mode,aa,bb,ta,keep,off,visit⟩:=
    texOriginalActualCountdownWalkAll G low v rfl A1 u j width up wp vA vIndex vChart
      (by rw [vTape]; exact slot) ownsA ownsB writesB (by change ownsA c.headA; exact park) leaseA (by rw [vB]; exact arith)
  let runtime:=j*(2*u+1+width)+2*u
  let stop:=run walk (phaseSpliceView (0:Fin 7) (phaseSpliceNewCfg 8 home)) runtime
  have same:phaseSpliceOldCfg 1 v=phaseSpliceView (0:Fin 7) (phaseSpliceNewCfg 8 home):=rfl
  rw [same] at early mode aa bb ta keep off visit
  have mWalk:TexOriginalMeasuredWriteBank walk (phaseSpliceView (0:Fin 7) (phaseSpliceNewCfg 8 home)) runtime stop ownsA ownsB:=⟨by rw [mode]; exact early,rfl,visit⟩
  have full:=texOriginalMeasuredWriteBankAppend second walk (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 routeSeed))
    (phaseSpliceNewCfg 8 home) (0:Fin 7) stop (d+u+u) runtime (by dsimp [runtime]; omega) ownsA ownsB j2 mWalk
  rw [show (phaseSpliceNewCfg 8 home).state=(9:Fin 10) from rfl] at full
  have pose:y=phaseSpliceNewCfg 10 stop:=full.atStop
  have allKeep(z : Int):G.oldWord (y.tapeB z)=G.oldWord (c.tapeB z):=by
    rw [pose]
    have h:G.oldWord (v.tapeB z)=G.oldWord (c.tapeB z):=
      (cKeep u le_rfl z).trans (congrArg G.oldWord (congrFun xTapeB z))
    exact (keep z).trans h
  refine ⟨?_,?_,?_,?_,?_,?_,allKeep,?_,?_⟩
  · rw [pose]
    exact full
  · rw [pose]; exact congrArg (phaseSpliceNewMode 10) mode
  · rw [pose]; exact aa
  · rw [pose]; exact bb.trans vB
  · rw [pose]; exact ta.trans vTape
  · rw [←index]; apply texSlotCounterValueCongr
    intro i hi
    exact (digitFactor _).symm.trans ((congrArg F.digit (allKeep _)).trans (digitFactor _))
  · intro z away; rw [pose]
    have h:v.tapeB z=c.tapeB z:=
      (cOff u le_rfl z (by rw [xB]; exact away)).trans
        (congrFun xTapeB z)
    exact (off z (by rw [vB]; exact away)).trans h
  · intro i hi
    exact ⟨(loFactor _).symm.trans ((congrArg F.lo (allKeep _)).trans ((loFactor _).trans (ruler i hi).1)),
      (hiFactor _).symm.trans ((congrArg F.hi (allKeep _)).trans ((hiFactor _).trans (ruler i hi).2))⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual concrete fixed post countdown17. The native generic
measured countdown is instantiated by the physical allocator F and
selected lane0 scratch G and their proven concrete fields; original
Bp and A navigation observers are the actual chosen ones. -/
theorem texActualConcreteMovingPostCountdownMeasuredMaterial {p a b k g r : Nat} (hk:0<k)
    (h0:0<a) (hN:0<ConsumedPackedB a) (hw:0<UnitRulerB (ConsumedPackedB a))
    (ha:0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a))) (hA:0<TexActualDetectorDeepRawA a)
    (b0:0<2*b) (hc:0<TexFixedArithBase b) (hb:0<ConsumedPackedB (TexFixedArithBase b))
    (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh:0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hg:0<r) (D:(Fin (k+1) → Bool)≃Fin r) (E:Fin p≃TexOriginalLogicalRecord k g)
    (base:Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexFixedArithFullB p b))
    (entry:base.state=0) (A1 Bc ALo:Int) (u j width:Nat) (up:0<u) (wp:0<width)
    (atA:base.headA=A1+Int.ofNat (j*width)) (span:base.headB≤Bc-1)
    (high:ALo+Int.ofNat (u-1)=Bc-2)
    (rightChart:∀ v,base.headB≤v → v≤Bc-1 →
      decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr (base.tapeB v)=1)=decide (v=Bc-1))
    (ruler:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
      ∀ i<u,let w:=base.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u))
    (index:let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
      texSlotCounterValue u (fun i=>F.digit (base.tapeB (ALo+Int.ofNat i)))=j)
    (slot:∀ l≤j,∀ i<width,rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (base.tapeA (A1+Int.ofNat (l*width+i)))))=decide (i=0))
    (ownsA ownsB writesB:Int → Prop) (park:ownsA base.headA)
    (corridor:∀ v,base.headB≤v → v≤Bc-1 → ownsB v)
    (arith:∀ i<u,ownsB (ALo+Int.ofNat i)∧writesB (ALo+Int.ofNat i))
    (leaseA:∀ l≤j,∀ i<width,ownsA (A1+Int.ofNat (l*width+i))) :
    let F:=texActualOuterGuideSlotCounterLens (texEpochRecordGuidePos hg) (texFixedAllocatorLensWithAncestors b0 hc hb hp hB hd hr)
    let G:=texCanonicalActualCountdownLens hk hg b0 hc hb hp hB hd hh hr E
    let _guide:=fun w:Fin (TexEpochRecordGuideSize r*TexFixedArithFullB p b)=>decide (texRefinedActualFullBpRead hg b0 hc hb hp hB hd hr w=1)
    let _low:=fun w=>rulerLowBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
    let post:=texActualR6ConcreteMovingPostBanksMaterial hk h0 hN hw ha hA b0 hc hb hp hB hd hh hr hg D E
    let d:=((Bc-1)-base.headB).toNat+1+(1+((Bc-1)-1-ALo).toNat+1)
    let paid:=d+u+u+(j*(2*u+1+width)+2*u)
    let seed:=phaseSpliceOldCfg 7 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 base)))
    let y:=run post.countdown seed paid
    TexOriginalMeasuredWriteBank post.countdown seed paid y ownsA ownsB ∧ y.state=15 ∧ y.headA=A1 ∧ y.headB=ALo ∧ y.tapeA=base.tapeA ∧
    texSlotCounterValue u (fun i=>F.digit (y.tapeB (ALo+Int.ofNat i)))=j ∧
    (∀ v,G.oldWord (y.tapeB v)=G.oldWord (base.tapeB v)) ∧
    (∀ v,(∀ i<u,v≠ALo+Int.ofNat i) → y.tapeB v=base.tapeB v) ∧
    (∀ i<u,let w:=y.tapeB (ALo+Int.ofNat i); F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)) := by
  intro F G guide low post d paid seed y
  obtain ⟨sameLo,sameHi,keepF,digitFactor,loFactor,hiFactor,_,_,_,_,_,_,_⟩:=
    texCanonicalActualCountdownLensFields hk hg b0 hc hb hp hB hd hh hr E
  exact texOriginalActualWritebackCountdownReset F G sameLo sameHi keepF digitFactor loFactor hiFactor guide low base entry A1 Bc ALo
    u j width up wp atA span high rightChart ruler index slot ownsA ownsB writesB park corridor arith leaseA

end TwoTapes.Physical.Preparation
