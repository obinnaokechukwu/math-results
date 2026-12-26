module
public import WindowTexOriginalActualSignReserveInlet
public import WindowTexOriginalActualSignAuthorRead
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual moving-lane sign read from the currently reached W-high.
The two physically measured short-ruler pairs and fixed lane walk
reach exactly the selected sign reserve. One real read-only row
then chooses the positive/negative terminal from that actual
stored bit. This is the literal current same physical bank, not
an assumed sign decision or a new runtime-address register. -/
theorem texActualMovingSignReadFromWHighMaterial {a b k r : Nat}
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (lo hi : Fin a→Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (W : Int) (m j : Nat) (mp : 0<m) (atWall : c.headB=W+Int.ofNat (6*m))
    (guide : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      lo w=decide (i=0) ∧ hi w=decide (i+1=m))
    (ownsA ownsB : Int→Prop) (aLease : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (bLease : ∀ i≤2*m+j+1,ownsB (c.headB+Int.ofNat i)) :
    let pair := signedRulerSweepPair (b:=TexEpochRecordGuideSize r*b) lo hi .right .stay true false
    let two := phaseSpliceTable pair pair (3:Fin 4) (0:Fin 4)
    let walk := texOriginalSignReserveFixedWalk (a:=a) (b:=TexEpochRecordGuideSize r*b) j
    let inlet := phaseSpliceTable two walk (phaseSpliceNewMode 4 (3:Fin 4)) (0:Fin (j+2))
    let read := texOriginalActualSignReadRows (a:=a) D hg
    let T := phaseSpliceTable inlet read (phaseSpliceNewMode 8 (Fin.last (j+1))) (0:Fin 3)
    let seed := phaseSpliceOldCfg 3 (phaseSpliceOldCfg (j+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c)))
    let firstPaid := m+m+(m+m)+(j+1)
    let paid := firstPaid+1
    let R := run T seed
    let S := W+Int.ofNat (8*m+1+j)
    let sign := texEpochLaneGuideRead D hg (c.tapeB S) (Fin.last k)
    let stop := phaseSpliceNewMode (8+(j+2)) (if sign then (2:Fin 3) else 1)
    (∀ t<paid,(R t).state≠phaseSpliceNewMode (8+(j+2)) (1:Fin 3) ∧
      (R t).state≠phaseSpliceNewMode (8+(j+2)) (2:Fin 3)) ∧
    R paid=⟨stop,c.tapeA,c.tapeB,c.headA,S⟩ ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro pair two walk inlet read T seed firstPaid paid R S sign stop
  have first := texOriginalActualSignReserveInlet lo hi c entry W m j mp atWall guide ownsA ownsB aLease bLease
  let input:=phaseSpliceOldCfg (j+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 c))
  let v:=run inlet input firstPaid
  have reached : v=⟨phaseSpliceNewMode 8 (Fin.last (j+1)),c.tapeA,c.tapeB,c.headA,S⟩ := first.2.1
  let x : Configuration 3 a (TexEpochRecordGuideSize r*b):=⟨0,c.tapeA,c.tapeB,c.headA,S⟩
  have xSeed : phaseSpliceView (0:Fin 3) v=x := by rw [reached]; rfl
  have reading := texOriginalActualSignReadPaid D hg x rfl W m j rfl
  have exactRead : run read x 1=⟨if sign then 2 else 1,c.tapeA,c.tapeB,c.headA,S⟩ := reading
  have hit : v.state=phaseSpliceNewMode 8 (Fin.last (j+1)) := congrArg Configuration.state reached
  have join:=runPhaseSpliceAtFirst inlet read (phaseSpliceNewMode 8 (Fin.last (j+1))) (0:Fin 3)
    input firstPaid hit first.1
  have out : R paid=⟨stop,c.tapeA,c.tapeB,c.headA,S⟩ := by
    have last:=join.2 0
    rw [show phaseSpliceView (0:Fin 3) (run inlet input firstPaid)=x from xSeed,exactRead] at last
    exact last
  refine ⟨?_,out,?_⟩
  · intro t ht
    have before : t≤firstPaid := by omega
    change (run T (phaseSpliceOldCfg 3 input) t).state≠_ ∧ (run T (phaseSpliceOldCfg 3 input) t).state≠_
    rw [join.1 t before]
    constructor
    · intro eq
      have h:=congrArg Fin.val eq
      have bnd:=(run inlet input t).state.isLt
      change (run inlet input t).state.val=8+(j+2)+1 at h
      omega
    · intro eq
      have h:=congrArg Fin.val eq
      have bnd:=(run inlet input t).state.isLt
      change (run inlet input t).state.val=8+(j+2)+2 at h
      omega
  · intro t ht
    by_cases before : t≤firstPaid
    · change ownsA (run T (phaseSpliceOldCfg 3 input) t).headA ∧ ownsB (run T (phaseSpliceOldCfg 3 input) t).headB
      rw [join.1 t before]
      exact first.2.2 t before
    · have eq : t=paid := by omega
      rw [eq,out]
      have own := first.2.2 firstPaid le_rfl
      change ownsA v.headA ∧ ownsB v.headB at own
      rw [reached] at own
      exact own

end TwoTapes.Physical.Preparation
