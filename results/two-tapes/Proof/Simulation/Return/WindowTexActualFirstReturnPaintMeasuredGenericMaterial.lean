module
public import WindowTexActualFirstReturnTwoLeftMaterial
public import WindowTexFixedKSlotNavigationMeasuredSlot
public import WindowTexActualDetectorRepaintCustodyCore
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The selected K-pass physical painter writes only its actual A
navigation component; the whole B word is echoed, at every row. -/
theorem texActualFirstReturnKPaintRowsKeepMaterial {K a b raw : Nat}
    (put : Fin a→Bool→Bool→Fin a) (lo hi : Fin b→Bool)
    (keep : Fin a→Fin raw) (law : ∀ w l h,keep (put w l h)=keep w) :
    TexRepaintRowCustody keep (texSlotKNavTable K put lo hi) := by
  intro q x y
  by_cases live : q.val<K
  · rw [texSlotKNavActiveRow K put lo hi q x y live]
    change keep (put x (decide (q.val=0)&&texSlotKNavBegin lo hi q.val y)
      (decide (q.val+1=K)&&texSlotKNavEnd lo hi q.val y))=keep x ∧ y=y
    exact ⟨law _ _ _,rfl⟩
  · have endMode : q.val=K := by have bound:=q.isLt; omega
    rw [texSlotKNavTerminalRow K put lo hi q x y endMode]
    exact ⟨rfl,rfl⟩

/-- Actual fixed local reset: two B-left read-only rows then the
original K-pass painter. The short ruler is physically present
in the caller's local B sleeve; no child-written navigation is
read. No exponent or runtime m appears in this finite table. -/
def texActualFirstReturnPaintBankMaterial {a b : Nat} (K : Nat)
    (put : Fin a→Bool→Bool→Fin a) (lo hi : Fin b→Bool) : Table (3+(K+1)) a b :=
  phaseSpliceTable texActualFirstReturnTwoLeftTableMaterial
    (texSlotKNavTable K put lo hi) (2:Fin 3) (0:Fin (K+1))

/-- Actual two-left and K-pass reset on a literal fixed table. The
physical proof is independent of the size and nesting of the selected
alphabets; the exact static field laws are supplied by the actual
selected writer, in the separate concrete specialization. -/
theorem texActualFirstReturnPaintMeasuredGenericMaterial {a b raw d : Nat}
    (put : Fin a→Bool→Bool→Fin a) (loB hiB : Fin b→Bool)
    (keep : Fin a→Fin raw) (deep : Fin a→Fin d)
    (lowA highA originA : Fin a→Bool) (edgeA : Fin a→Fin 2)
    (law : ∀ w l h,keep (put w l h)=keep w)
    (deepLaw : ∀ w l h,deep (put w l h)=deep w)
    (fields : ∀ w l h,lowA (put w l h)=l ∧ highA (put w l h)=h ∧
      originA (put w l h)=l ∧ edgeA (put w l h)=(if h then 1 else 0))
    (c : Configuration 3 a b) (entry : c.state=0)
    (K m : Nat) (kPos : 0<K) (mPos : 0<m)
    (B0 : Int) (poseB : c.headB=B0+Int.ofNat (m+1))
    (ownsA ownsB navA : Int→Prop)
    (approachLease : ∀ i≤2,ownsB (c.headB-Int.ofNat i))
    (leaseA : ∀ i<K*m,ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (B0+Int.ofNat i))
    (ruler : ∀ i<m,loB (c.tapeB (B0+Int.ofNat i))=decide (i=0) ∧
      hiB (c.tapeB (B0+Int.ofNat i))=decide (i+1=m)) :
    let bank:=texActualFirstReturnPaintBankMaterial K put loB hiB
    let R:=run bank (phaseSpliceOldCfg (K+1) c)
    let paid:=2+K*m
    let out:=R paid
    let stop:=phaseSpliceNewMode 3 (Fin.last K)
    (∀ t<paid,(R t).state≠stop) ∧ out.state=stop ∧
    out.headA=c.headA+Int.ofNat (K*m-1) ∧ out.headB=texSlotKNavAnchor B0 m K ∧
    (∀ t≤paid,(R t).tapeB=c.tapeB ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ t≤paid,∀ z,keep ((R t).tapeA z)=keep (c.tapeA z) ∧ deep ((R t).tapeA z)=deep (c.tapeA z)) ∧
    (∀ i<K*m,let w:=out.tapeA (c.headA+Int.ofNat i)
      lowA w=decide (i=0) ∧ highA w=decide (i+1=K*m) ∧
      originA w=decide (i=0) ∧ edgeA w=(if i+1=K*m then 1 else 0)) ∧
    (∀ z,(∀ i<K*m,z≠c.headA+Int.ofNat i) → out.tapeA z=c.tapeA z) := by
  intro bank R paid out stop
  have billPos : 0<K*m := Nat.mul_pos kPos mPos
  have ownStart : ownsA c.headA := by
    have h:=(leaseA 0 billPos).1
    change ownsA (c.headA+0) at h
    simpa only [Int.add_zero] using h
  have approach:=texActualFirstReturnTwoLeftMeasuredMaterial c entry ownsA ownsB ownStart approachLease
  let paint:=texSlotKNavTable K put loB hiB
  let mid : Configuration (K+1) a b:=
    ⟨0,c.tapeA,c.tapeB,c.headA,c.headB-2⟩
  have atHigh : mid.headB=texSlotKNavAnchor B0 m 0 := by
    change c.headB-2=B0+Int.ofNat (m-1)
    rw [poseB]
    have a : Int.ofNat (m+1)=Int.ofNat m+1 := Int.natCast_succ m
    have b : Int.ofNat (m-1)=Int.ofNat m-1 := Int.natCast_sub (by omega)
    rw [a,b]
    omega
  obtain ⟨_prefix,early,done,headA,headB,paintVisits,written,_endKeep,exterior⟩:=
    texSlotKNavMeasuredSlot put loB hiB keep law mid B0 m kPos mPos rfl atHigh ruler ownsA ownsB navA leaseA leaseB
  let P:=run paint mid
  have approachRows : TexRepaintRowCustody (fun w : Fin a=>w)
      (texActualFirstReturnTwoLeftTableMaterial (b:=b)) := by
    intro q x y
    unfold texActualFirstReturnTwoLeftTableMaterial
    by_cases atZero : q=0
    · rw [ite_eq_left atZero]
      exact ⟨rfl,rfl⟩
    · rw [ite_eq_right atZero]
      by_cases atOne : q=1
      · rw [ite_eq_left atOne]
        exact ⟨rfl,rfl⟩
      · rw [ite_eq_right atOne]
        exact ⟨rfl,rfl⟩
  have approachHeld:=texRepaintRunAllPrefixCustody _ _ approachRows c
  have paintHeld:=texRepaintRunAllPrefixCustody keep paint (texActualFirstReturnKPaintRowsKeepMaterial put loB hiB keep law) mid
  have deepHeld:=texRepaintRunAllPrefixCustody deep paint (texActualFirstReturnKPaintRowsKeepMaterial put loB hiB deep deepLaw) mid
  have hit : (run texActualFirstReturnTwoLeftTableMaterial c 2).state=(2:Fin 3) := congrArg Configuration.state approach.2.1
  have splice:=runPhaseSpliceAtFirst texActualFirstReturnTwoLeftTableMaterial paint (2:Fin 3) (0:Fin (K+1)) c 2 hit approach.1
  have seedEq : phaseSpliceView (0:Fin (K+1)) (run texActualFirstReturnTwoLeftTableMaterial c 2)=mid :=
    congrArg (phaseSpliceView (0:Fin (K+1))) approach.2.1
  have pre (t : Nat) (ht : t≤2) : R t=phaseSpliceOldCfg (K+1) (run texActualFirstReturnTwoLeftTableMaterial c t) := splice.1 t ht
  have post (i : Nat) (hi : 0<i) : R (2+i)=phaseSpliceNewCfg 3 (P i) := by
    have h:=splice.2 (i-1)
    rw [show i-1+1=i by omega,seedEq] at h
    exact h
  have endEq : out=phaseSpliceNewCfg 3 (P (K*m)) := post (K*m) billPos
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht bad
    by_cases earlyDate:t≤2
    · rw [pre t earlyDate] at bad
      have h:=congrArg Fin.val bad
      change (run texActualFirstReturnTwoLeftTableMaterial c t).state.val=3+K at h
      have cap:=(run texActualFirstReturnTwoLeftTableMaterial c t).state.isLt
      omega
    · let i:=t-2
      have date : 2+i=t := by dsimp [i]; omega
      have actual:=post i (by dsimp [i]; omega)
      rw [date] at actual
      rw [actual] at bad
      have h:=congrArg Fin.val bad
      change 3+(P i).state.val=3+K at h
      have loc : (P i).state.val=K := Nat.add_left_cancel h
      exact early i (by dsimp [i,paid] at *; omega) loc
  · rw [endEq]
    exact congrArg (phaseSpliceNewMode 3) (Fin.ext done)
  · rw [endEq]
    exact headA
  · rw [endEq]
    exact headB
  · intro t ht
    by_cases old:t≤2
    · have small:=approach.2.2 t old
      rw [pre t old]
      exact ⟨(approachHeld t).2,small⟩
    · let i:=t-2
      have date : 2+i=t := by dsimp [i]; omega
      have actual:=post i (by dsimp [i]; omega)
      rw [date] at actual
      rw [actual]
      exact paintVisits i (by dsimp [i,paid] at *; omega)
  · intro t ht z
    by_cases old:t≤2
    · rw [pre t old]
      exact ⟨congrArg keep ((approachHeld t).1 z),congrArg deep ((approachHeld t).1 z)⟩
    · let i:=t-2
      have date : 2+i=t := by dsimp [i]; omega
      have actual:=post i (by dsimp [i]; omega)
      rw [date] at actual
      rw [actual]
      exact ⟨(paintHeld i).1 z,(deepHeld i).1 z⟩
  · intro i hi
    rw [endEq]
    have writtenEq:=written i hi
    change (P (K*m)).tapeA (c.headA+Int.ofNat i)=
      put (c.tapeA (c.headA+Int.ofNat i)) (decide (i=0)) (decide (i+1=K*m)) at writtenEq
    change lowA ((P (K*m)).tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      highA ((P (K*m)).tapeA (c.headA+Int.ofNat i))=decide (i+1=K*m) ∧
      originA ((P (K*m)).tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      edgeA ((P (K*m)).tapeA (c.headA+Int.ofNat i))=(if i+1=K*m then 1 else 0)
    rw [writtenEq]
    obtain ⟨lo,hi',orig,edge⟩:=fields (c.tapeA (c.headA+Int.ofNat i)) (decide (i=0)) (decide (i+1=K*m))
    refine ⟨lo,hi',orig,?_⟩
    have edgeEq : (if decide (i+1=K*m) then (1:Fin 2) else 0)=(if i+1=K*m then 1 else 0) := by
      by_cases last:i+1=K*m <;> simp [last]
    exact edge.trans edgeEq
  · intro z outside
    rw [endEq]
    exact exterior z outside

end TwoTapes.Physical.Preparation
