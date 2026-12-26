module
public import WindowTexActualSavedBandInletMeasured
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Fixed number of B-right echo rows. This parameter is the
logical lane index plus one, fixed once in the table (never a
runtime call-size counter). -/
def texOriginalSignReserveFixedWalk {a b : Nat} (j : Nat) : Table (j+2) a b :=
  fun q x y=>if h:q.val<j+1 then
    ⟨⟨q.val+1,by omega⟩,x,y,.stay,.right⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalSignReserveFixedWalkMeasured {a b : Nat} (j : Nat)
    (c : Configuration (j+2) a b) (entry : c.state=0)
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA) (lease : ∀ i≤j+1,ownsB (c.headB+Int.ofNat i)) :
    ReadOnlyBankRun (texOriginalSignReserveFixedWalk j) c (j+1) (Fin.last (j+1)) c.headA
      (c.headB+Int.ofNat (j+1)) ownsA ownsB := by
  let T := texOriginalSignReserveFixedWalk (a:=a) (b:=b) j
  let R := run T c
  have echo {d : Nat} (tape : Int→Fin d) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have actual (t : Nat) (ht : t≤j+1) : R t=⟨⟨t,by omega⟩,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat t⟩ := by
    induction t with
    | zero =>
      change c=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat 0⟩
      rw [show c.headB+Int.ofNat 0=c.headB from Int.add_zero _,←entry]
    | succ t ih =>
      change step T (R t)=_
      rw [ih (by omega)]
      unfold step
      dsimp only [T,texOriginalSignReserveFixedWalk]
      rw [dite_eq_left (by omega),echo,echo]
      simp only [Motion.delta,Int.add_zero,Int.add_assoc]
      have inc : Int.ofNat (t+1)=Int.ofNat t+1 := rfl
      rw [inc]
  refine ⟨?_,?_,?_⟩
  · intro t ht bad
    change (R t).state=Fin.last (j+1) at bad
    rw [actual t (by omega)] at bad
    have v := congrArg Fin.val bad
    change t=j+1 at v
    omega
  · exact actual _ le_rfl
  · intro t ht
    change ownsA (R t).headA ∧ ownsB (R t).headB
    rw [actual t ht]
    exact ⟨park,lease t ht⟩

/-- Exact original local short ruler, two true advancing pairs,
then a fixed lane-index echo chain, locate the dedicated sign
cell W+8m+1+j. No logical lane guide is changed or observed.
This is disjoint from W, saved band, arithmetic/short high
and descendant when the once-fixed expanded layout reserves
one cell per each fixed logical lane. -/
theorem texOriginalActualSignReserveInlet {a b : Nat}
    (lo hi : Fin a→Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (W : Int) (m j : Nat) (mp : 0<m) (atWall : c.headB=W+Int.ofNat (6*m))
    (guide : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m))
    (ownsA ownsB : Int→Prop) (aLease : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤2*m+j+1,ownsB (c.headB+Int.ofNat i)) :
    let pair := signedRulerSweepPair (b:=b) lo hi .right .stay true false
    let two := phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4)
    let last := texOriginalSignReserveFixedWalk (a:=a) (b:=b) j
    let T := phaseSpliceTable two last (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (j+2))
    let seed := phaseSpliceOldCfg (j+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c))
    ReadOnlyBankRun T seed (m+m+(m+m)+(j+1)) (phaseSpliceNewMode 8 (Fin.last (j+1))) c.headA
      (W+Int.ofNat (8*m+1+j)) ownsA ownsB := by
  intro pair two last T seed
  have one := texActualFixedForwardShortPair lo hi true c m mp entry guide ownsA ownsB aLease
    (fun i hiI=>bLease i (by simp at hiI; omega))
  let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat m⟩
  have second := texActualFixedForwardShortPair lo hi true x m mp rfl guide ownsA ownsB aLease
    (fun i hiI=>by
      change ownsB (c.headB+(m:Int)+(i:Int))
      rw [Int.add_assoc,←Int.natCast_add]
      exact bLease _ (by simp at hiI; omega))
  have both := readOnlyBankAppend pair pair (phaseSpliceOldCfg 2 c) (m+m) (m+m) (3:Fin 4) (0:Fin 4) (3:Fin 4)
    c.headA (c.headB+Int.ofNat m) c.headA (c.headB+Int.ofNat m+Int.ofNat m) ownsA ownsB one second (by omega)
  let z : Configuration (j+2) a b := ⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat m+Int.ofNat m⟩
  have finalWalk := texOriginalSignReserveFixedWalkMeasured j z rfl ownsA ownsB
    (by simpa [z] using aLease 0 mp) (fun i hiI=>by
      change ownsB (c.headB+(m:Int)+(m:Int)+(i:Int))
      rw [Int.add_assoc,Int.add_assoc,←Int.natCast_add,←Int.natCast_add]
      exact bLease _ (by omega))
  have finalPose : c.headB+Int.ofNat m+Int.ofNat m+Int.ofNat (j+1)=W+Int.ofNat (8*m+1+j) := by
    rw [atWall]
    change W+((6*m:Nat):Int)+(m:Int)+(m:Int)+((j+1:Nat):Int)=W+((8*m+1+j:Nat):Int)
    omega
  have walkFinal : ReadOnlyBankRun last z (j+1) (Fin.last (j+1)) c.headA (W+Int.ofNat (8*m+1+j)) ownsA ownsB := by
    rw [←finalPose]
    exact finalWalk
  exact readOnlyBankAppend two last (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)) (m+m+(m+m)) (j+1)
    (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (j+2)) (Fin.last (j+1))
    c.headA (c.headB+Int.ofNat m+Int.ofNat m) c.headA (W+Int.ofNat (8*m+1+j))
    ownsA ownsB both walkFinal (Nat.succ_pos _)

end TwoTapes.Physical.Preparation
