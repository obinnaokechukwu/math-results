module
public import WindowUnarySignedRulerDrive
public import WindowUnaryRulerAlternation
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original two-mode short A rewind while B moves right (or
parks). The actual low stop holds both heads, so B moves m−1
and not m. Pure physical selected reader supplied. -/
theorem texActualSlotOneShortPairRewindMaterial {a b : Nat}
    (low : Fin a→Bool) (moveB : Motion) (c : Configuration 2 a b)
    (A1 : Int) (m : Nat) (mp : 0<m) (entry : c.state=0)
    (atHigh : c.headA=A1+Int.ofNat (m-1))
    (chart : ∀ i<m,low (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<m,ownsA (A1+Int.ofNat i))
    (leaseB : ∀ i≤m-1,ownsB (signedRulerAddress c.headB moveB i)) :
    ReadOnlyBankRun (signedRulerDriveTable (b:=b) low .left moveB false) c m 1 A1
      (signedRulerAddress c.headB moveB (m-1)) ownsA ownsB := by
  have address (i : Nat) (hi : i<m) :
      signedRulerAddress c.headA .left i=A1+Int.ofNat (m-1-i) := by
    have lim : i≤m-1 := by omega
    rw [atHigh]
    simp only [signedRulerAddress,Motion.delta,Int.neg_mul,Int.one_mul,Int.ofNat_eq_natCast,Int.natCast_sub lim]
    omega
  have actual (i : Nat) (hi : i<m) : low (c.tapeA (signedRulerAddress c.headA .left i))=decide (i+1=m) := by
    rw [address i hi]
    exact (chart _ (by omega)).trans (decide_eq_decide.mpr (by omega))
  have leftA (i : Nat) (hi : i<m) : ownsA (signedRulerAddress c.headA .left i) := by
    rw [address i hi]
    exact leaseA _ (by omega)
  obtain ⟨early,done,visited⟩:=signedRulerDriveRun low .left moveB false c m mp entry actual
    ownsA ownsB leftA (fun i hi=>leaseB i hi)
  refine ⟨?_,?_,visited⟩
  · intro t ht bad
    rw [early t ht] at bad
    exact (by decide : (0:Fin 2)≠1) bad
  · have endEq : run (signedRulerDriveTable low .left moveB false) c m=
      ⟨1,c.tapeA,c.tapeB,signedRulerAddress c.headA .left (m-1),signedRulerAddress c.headB moveB (m-1)⟩ := done
    rw [address (m-1) (by omega),Nat.sub_self] at endEq
    simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using endEq

/-- Original literal four-mode whole-slot high scan then one
real right step across the boundary. The stop row itself
holds the head and therefore cannot replace this extra row. -/
def texActualAdvanceFirstSlotTableMaterial {a b : Nat} (high : Fin a→Bool) : Table 4 a b :=
  phaseSpliceTable (signedRulerDriveTable (b:=b) high .right .stay false)
    (rulerSwapTable (signedRulerDriveTable (b:=a) (fun (_:Fin b)=>true) .stay .right true))
    (1:Fin 2) (0:Fin 2)

theorem texActualAdvanceFirstSlotMeasuredMaterial {a b : Nat}
    (high : Fin a→Bool) (c : Configuration 2 a b) (width : Nat)
    (wp : 0<width) (entry : c.state=0)
    (chart : ∀ i<width,high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=width))
    (ownsA ownsB : Int→Prop) (leaseA : ∀ i≤width,ownsA (c.headA+Int.ofNat i))
    (park : ownsB c.headB) :
    ReadOnlyBankRun (texActualAdvanceFirstSlotTableMaterial (b:=b) high) (phaseSpliceOldCfg 2 c)
      (width+1) 3 (c.headA+Int.ofNat width) c.headB ownsA ownsB := by
  let raw:=signedRulerDriveTable (b:=b) high .right .stay false
  have live (i : Nat) (hi : i<width) : high (c.tapeA (signedRulerAddress c.headA .right i))=decide (i+1=width) := by
    simpa only [signedRulerAddress,Motion.delta,Int.one_mul] using chart i hi
  have own (i : Nat) (hi : i<width) : ownsA (signedRulerAddress c.headA .right i) := by
    simpa only [signedRulerAddress,Motion.delta,Int.one_mul] using leaseA i hi.le
  have bPark (i : Nat) (_ : i≤(if false then width else width-1)) :
      ownsB (signedRulerAddress c.headB .stay i) := by
    simpa only [signedRulerAddress,Motion.delta,Int.zero_mul,Int.add_zero] using park
  obtain ⟨before,stop,visited⟩:=signedRulerDriveRun high .right .stay false c width wp entry live ownsA ownsB own bPark
  let next : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA+Int.ofNat (width-1),c.headB⟩
  have first : ReadOnlyBankRun raw c width 1 next.headA c.headB ownsA ownsB := by
    refine ⟨?_,?_,visited⟩
    · intro t ht bad
      have state : (run raw c t).state=0 := congrArg Configuration.state (before t ht)
      rw [state] at bad
      exact (by decide : (0:Fin 2)≠1) bad
    · have endEq : run raw c width=⟨1,c.tapeA,c.tapeB,signedRulerAddress c.headA .right (width-1),
        signedRulerAddress c.headB .stay (width-1)⟩ := stop
      simpa only [next,signedRulerAddress,Motion.delta,Int.one_mul,Int.zero_mul,Int.add_zero] using endEq
  let swap:=rulerSwapCfg next
  let one:=signedRulerDriveTable (b:=a) (fun (_:Fin b)=>true) .stay .right true
  let advance:=rulerSwapTable one
  have bLease (i : Nat) (h : i≤(if true then 1 else 1-1)) : ownsA (signedRulerAddress swap.headB .right i) := by
    have cap : width-1+i≤width := by change i≤1 at h; omega
    have hOwn:=leaseA (width-1+i) cap
    change ownsA (c.headA+Int.ofNat (width-1)+1*Int.ofNat i)
    simpa only [Int.ofNat_eq_natCast,Int.natCast_add,Int.one_mul,Int.add_assoc] using hOwn
  have aLease (i : Nat) (_ : i<1) : ownsB (signedRulerAddress swap.headA .stay i) := by
    change ownsB (c.headB+0*Int.ofNat i)
    simpa only [Int.zero_mul,Int.add_zero] using park
  obtain ⟨early,done,visit⟩:=signedRulerDriveRun (fun (_:Fin b)=>true) .stay .right true swap 1
    (by decide) rfl (fun i h=>(decide_eq_true (by omega : i+1=1)).symm) ownsB ownsA aLease bLease
  have coupled (t : Nat) : run advance next t=rulerSwapCfg (run one swap t) := rulerSwapRun one swap t
  have second : ReadOnlyBankRun advance next 1 1 (c.headA+Int.ofNat width) c.headB ownsA ownsB := by
    refine ⟨?_,?_,?_⟩
    · intro t ht bad
      rw [coupled t,early t ht] at bad
      exact (by decide : (0:Fin 2)≠1) bad
    · rw [coupled 1,done]
      have addr : c.headA+Int.ofNat (width-1)+1=c.headA+Int.ofNat width := by
        simp only [Int.ofNat_eq_natCast,Int.natCast_sub (by omega : 1≤width)]
        omega
      simp only [swap,rulerSwapCfg,next,signedRulerAddress,Motion.delta,Int.zero_mul,Int.one_mul,Int.add_zero]
      have actualAddr : c.headA+Int.ofNat (width-1)+Int.ofNat (if True then 1 else 1-1)=c.headA+Int.ofNat width := by
        have oneEq : Int.ofNat 1=(1:Int) := by decide
        rw [ite_true,oneEq]
        exact addr
      rw [actualAddr]
    · intro t ht
      rw [coupled t]
      exact ⟨(visit t ht).2,(visit t ht).1⟩
  have joined:=readOnlyBankAppend raw advance c width 1 1 0 1 next.headA c.headB
    (c.headA+Int.ofNat width) c.headB ownsA ownsB first second (by decide)
  have modeEq : phaseSpliceNewMode 2 (1:Fin 2)=(3:Fin 4) := by decide
  rw [modeEq] at joined
  exact joined

end TwoTapes.Physical.Preparation
