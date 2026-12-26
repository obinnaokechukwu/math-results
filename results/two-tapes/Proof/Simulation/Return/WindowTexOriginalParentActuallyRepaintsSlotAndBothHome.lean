module
public import WindowTexFixedKSlotNavigationMeasuredSlot
public import WindowTexOriginalRetainedActualSlot1AndRightGuide
public import WindowTexActualSavedEntrySpliceEchoMaterial
import Lean.Elab.Tactic.Omega
@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Repaint an actual parent's active slot by its protectedFields B stripe,
then drive both heads to the original left/high pose. No A guide is
required on input: the A rewind reads the newly produced low tag.
The static finite K passes and quiet return write no parent B word. -/
theorem texOriginalParentActuallyRepaintsSlotAndBothHome {K a b raw : Nat}
    (put : Fin a→Bool→Bool→Fin a) (old : Fin a→Fin raw)
    (lowA highA : Fin a→Bool)
    (keep : ∀ w lo hi,old (put w lo hi)=old w)
    (readLow : ∀ w lo hi,lowA (put w lo hi)=lo)
    (readHigh : ∀ w lo hi,highA (put w lo hi)=hi)
    (loB hiB : Fin b→Bool)
    (c : Configuration (K+1) a b) (B0 : Int) (m : Nat)
    (kp : 0<K) (mp : 0<m) (entry : c.state=0)
    (atB : c.headB=B0+Int.ofNat (m-1))
    (chart : ∀ i<m,let w := c.tapeB (B0+Int.ofNat i)
      loB w=decide (i=0) ∧ hiB w=decide (i+1=m))
    (ownsA ownsB grant : Int→Prop)
    (leaseA : ∀ i<K*m,ownsA (c.headA+Int.ofNat i) ∧ grant (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i)) :
    let H := B0+Int.ofNat (m-1)
    let nav := texSlotKNavTable K put loB hiB
    let width := K*m
    let x := run nav c width
    let aHome := texOriginalWritebackParkedALeftTable (b:=b) lowA
    let bHome := texOriginalRetainedSeekParentRight (a:=a) hiB
    let homes := phaseSpliceTable aHome bHome (1:Fin 2) (0:Fin 2)
    let T := phaseSpliceTable nav homes (Fin.last K) (phaseSpliceOldMode 2 (0:Fin 2))
    let R := run T (phaseSpliceOldCfg 4 c)
    let shortPaid := if K%2=0 then 1 else m
    let paid := width+(width+shortPaid)
    let y := R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode (K+1) (phaseSpliceNewMode 2 (1:Fin 2))) ∧
    y=⟨phaseSpliceNewMode (K+1) (phaseSpliceNewMode 2 (1:Fin 2)),x.tapeA,c.tapeB,c.headA,H⟩ ∧
    (∀ t≤paid,(R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i<width,let z:=c.headA+Int.ofNat i
      y.tapeA z=put (c.tapeA z) (decide (i=0)) (decide (i+1=width))) ∧
    (∀ i<width,let w:=y.tapeA (c.headA+Int.ofNat i)
      lowA w=decide (i=0) ∧ highA w=decide (i+1=width)) ∧
    (∀ z,old (y.tapeA z)=old (c.tapeA z)) ∧
    (∀ z,(∀ i<width,z≠c.headA+Int.ofNat i)→y.tapeA z=c.tapeA z) ∧
    paid≤(2*K+1)*m := by
  intro H nav width x aHome bHome homes T R shortPaid paid y
  have wp : 0<width := Nat.mul_pos kp mp
  have at0 : c.headB=texSlotKNavAnchor B0 m 0 := by simpa [texSlotKNavAnchor] using atB
  obtain ⟨_,early,hit,atA,atHeadB,visits,paint,protectedFields,outside⟩ :=
    texSlotKNavMeasuredSlot put loB hiB old keep c B0 m kp mp entry at0 chart ownsA ownsB grant leaseA leaseB
  have wholeB : x.tapeB=c.tapeB := (visits width le_rfl).1
  have mode : x.state=Fin.last K := Fin.ext hit
  let next := phaseSpliceView (0:Fin 2) x
  have atNextA : next.headA=c.headA+Int.ofNat (width-1) := atA
  have atNextB : next.headB=texSlotKNavAnchor B0 m K := atHeadB
  have toA (z : Int) (lo : c.headA≤z) (hi : z≤c.headA+Int.ofNat (width-1)) :
      ∃ i<width,z=c.headA+Int.ofNat i := by
    let i := (z-c.headA).toNat
    have h : Int.ofNat i=z-c.headA := Int.toNat_of_nonneg (by omega)
    have hle : Int.ofNat i≤Int.ofNat (width-1) := by rw [h]; omega
    exact ⟨i,by have p:=Int.ofNat_le.mp hle; omega,by omega⟩
  have newLow (z : Int) (lo : c.headA≤z) (hi : z≤c.headA+Int.ofNat (width-1)) :
      lowA (next.tapeA z)=decide (z=c.headA) := by
    obtain ⟨i,inside,eq⟩ := toA z lo hi
    rw [eq]
    change lowA (x.tapeA (c.headA+Int.ofNat i))=_
    rw [paint i inside,readLow]
    apply decide_eq_decide.mpr
    have rawZero : c.headA+Int.ofNat 0=c.headA := by
      change c.headA+0=c.headA
      exact Int.add_zero _
    constructor
    · intro h
      rw [h]
      exact rawZero
    · intro h
      exact Int.ofNat_inj.mp (Int.add_left_cancel (h.trans rawZero.symm))
  have aLease (z : Int) (lo : c.headA≤z) (hi : z≤c.headA+Int.ofNat (width-1)) : ownsA z := by
    obtain ⟨i,inside,eq⟩ := toA z lo hi
    rw [eq]
    exact (leaseA i inside).1
  have bBounds : B0≤next.headB ∧ next.headB≤H := by
    rw [atNextB]
    unfold texSlotKNavAnchor H
    have h : 0≤Int.ofNat (m-1) := Int.natCast_nonneg _
    split <;> omega
  have toB (z : Int) (lo : next.headB≤z) (hi : z≤H) : ∃ i<m,z=B0+Int.ofNat i := by
    let i := (z-B0).toNat
    have h : Int.ofNat i=z-B0 := Int.toNat_of_nonneg (by have h:=bBounds.1; omega)
    have hi' : z≤B0+Int.ofNat (m-1) := hi
    have hle : Int.ofNat i≤Int.ofNat (m-1) := by rw [h]; omega
    exact ⟨i,by have p:=Int.ofNat_le.mp hle; omega,by omega⟩
  have newHigh (z : Int) (lo : next.headB≤z) (hi : z≤H) : hiB (next.tapeB z)=decide (z=H) := by
    obtain ⟨i,inside,eq⟩ := toB z lo hi
    rw [eq]
    change hiB (x.tapeB (B0+Int.ofNat i))=_
    rw [wholeB,(chart i inside).2]
    apply decide_eq_decide.mpr
    change (i+1=m)↔(B0+Int.ofNat i=B0+Int.ofNat (m-1))
    constructor
    · intro h
      have index : i=m-1 := by omega
      rw [index]
    · intro h
      have index : i=m-1 := Int.ofNat_inj.mp (Int.add_left_cancel h)
      omega
  have bLease (z : Int) (lo : next.headB≤z) (hi : z≤H) : ownsB z := by
    obtain ⟨i,inside,eq⟩ := toB z lo hi
    rw [eq]
    exact leaseB i inside
  have homesPaid := texOriginalRetainedActualSlot1AndRightGuide lowA hiB next rfl c.headA
    (c.headA+Int.ofNat (width-1)) H
    ⟨by
      rw [atNextA]
      have nn : (0:Int)≤Int.ofNat (width-1) := Int.ofNat_le.mpr (Nat.zero_le _)
      omega,le_of_eq atNextA⟩ bBounds.2 newLow newHigh ownsA ownsB aLease bLease
  have aTime : (next.headA-c.headA).toNat+1=width := by
    rw [atNextA]
    have eq : c.headA+Int.ofNat (width-1)-c.headA=Int.ofNat (width-1) := by omega
    rw [eq,show (Int.ofNat (width-1)).toNat=width-1 from Int.toNat_natCast (width-1)]
    omega
  have bTime : (H-next.headB).toNat+1=shortPaid := by
    rw [atNextB]
    unfold texSlotKNavAnchor H shortPaid
    split
    · simp
    · have eq : B0+Int.ofNat (m-1)-B0=Int.ofNat (m-1) := by omega
      rw [eq,show (Int.ofNat (m-1)).toNat=m-1 from Int.toNat_natCast (m-1)]
      omega
  rw [aTime,bTime] at homesPaid
  have no (t : Nat) (ht : t<width) : (run nav c t).state≠Fin.last K := by
    intro eq
    exact early t ht (congrArg Fin.val eq)
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst nav homes (Fin.last K) (phaseSpliceOldMode 2 (0:Fin 2)) c width mode no
  have beforeRun (t : Nat) (ht : t≤width) : R t=phaseSpliceOldCfg 4 (run nav c t) := pre t ht
  have aEcho : TexRepaintRowCustody (fun w : Fin a=>w) aHome := by
    intro i u v
    unfold aHome texOriginalWritebackParkedALeftTable nestedExchangeTable texOriginalWritebackParkedBLeftTable
    dsimp only
    split <;> exact ⟨rfl,rfl⟩
  have bEcho : TexRepaintRowCustody (fun w : Fin a=>w) bHome := by
    intro i u v
    unfold bHome texOriginalRetainedSeekParentRight
    split <;> exact ⟨rfl,rfl⟩
  have safeHomes : TexRepaintRowCustody (fun w : Fin a=>w) homes :=
    texRepaintSpliceRowCustody (fun w : Fin a=>w) aHome bHome 1 0 aEcho bEcho
  have rawHomes := texRepaintRunAllPrefixCustody (fun w : Fin a=>w) homes safeHomes (phaseSpliceOldCfg 2 next)
  have init : phaseSpliceView (phaseSpliceOldMode 2 (0:Fin 2)) x=phaseSpliceOldCfg 2 next := rfl
  have after (t : Nat) (ht : 0<t) : R (width+t)=phaseSpliceNewCfg (K+1)
      (run homes (phaseSpliceOldCfg 2 next) t) := by
    have h := post (t-1)
    rw [show t-1+1=t by omega,init] at h
    exact h
  have final : y=⟨phaseSpliceNewMode (K+1) (phaseSpliceNewMode 2 (1:Fin 2)),x.tapeA,c.tapeB,c.headA,H⟩ := by
    have h := after (width+shortPaid) (by omega)
    have stop := homesPaid.2.1
    change run homes (phaseSpliceOldCfg 2 next) (width+shortPaid)=_ at stop
    rw [stop] at h
    change y=⟨_,x.tapeA,x.tapeB,c.headA,H⟩ at h
    rw [wholeB] at h
    exact h
  refine ⟨?_,final,?_,?_,?_,?_,?_,?_⟩
  · intro t ht eq
    by_cases before : t≤width
    · rw [beforeRun t before] at eq
      have h := congrArg Fin.val eq
      have p := (run nav c t).state.isLt
      change (run nav c t).state.val=K+1+3 at h
      omega
    · let i:=t-width
      have clock : width+i=t := by dsimp [i]; omega
      have h := after i (by dsimp [i]; omega)
      rw [clock] at h
      rw [h] at eq
      have modeEq : (run homes (phaseSpliceOldCfg 2 next) i).state=phaseSpliceNewMode 2 (1:Fin 2) := by
        have hv:=congrArg Fin.val eq
        change (K+1)+(run homes (phaseSpliceOldCfg 2 next) i).state.val=(K+1)+(phaseSpliceNewMode 2 (1:Fin 2)).val at hv
        exact Fin.ext (Nat.add_left_cancel hv)
      exact homesPaid.1 i (by dsimp [i,paid] at *; omega) modeEq
  · intro t ht
    by_cases before : t≤width
    · rw [beforeRun t before]
      exact visits t before
    · let i:=t-width
      have clock : width+i=t := by dsimp [i]; omega
      have h := after i (by dsimp [i]; omega)
      rw [clock] at h
      rw [h]
      have cap : i≤width+shortPaid := by dsimp [i,paid] at *; omega
      have v := homesPaid.2.2 i cap
      exact ⟨(rawHomes i).2.trans wholeB,v.1,v.2⟩
  · intro i hi
    rw [final]
    exact paint i hi
  · intro i hi
    rw [final]
    change lowA (x.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      highA (x.tapeA (c.headA+Int.ofNat i))=decide (i+1=width)
    have hp : x.tapeA (c.headA+Int.ofNat i)=put (c.tapeA (c.headA+Int.ofNat i))
      (decide (i=0)) (decide (i+1=width)) := paint i hi
    rw [hp,readLow,readHigh]
    exact ⟨rfl,rfl⟩
  · intro z
    rw [final]
    exact protectedFields z
  · intro z away
    rw [final]
    exact outside z away
  · have cap : shortPaid≤m := by unfold shortPaid; split <;> omega
    change width+(width+shortPaid)≤(2*K+1)*m
    rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.two_mul]
    dsimp [width]
    omega

end TwoTapes.Physical.Preparation
