module
public import WindowTexActualEitherTerminalSpliceMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The fixed logical tape lanes are installed in a finite
sequence once. Each lane has two physical exit modes (the
chosen signed preparation bank); either actual exit launches
the next real lane's table. The runtime child arity is absent. -/
def texActualFixedLanePrefixTableMaterial {k q a b : Nat} (banks : Fin k→Table q a b)
    (g0 g1 launch : Fin q) : (n : Nat)→n<k→Table (q*(n+1)) a b
  | 0,h => fun i x y =>
      let j : Fin q := ⟨i.val,by
        have fit := i.isLt
        simpa only [Nat.zero_add,Nat.mul_one] using fit⟩
      let row := banks ⟨0,h⟩ j x y
      ⟨phaseSpliceNewMode (q*0) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
  | n+1,h => texActualEitherTerminalSpliceMaterial
      (texActualFixedLanePrefixTableMaterial banks g0 g1 launch n (by omega))
      (banks ⟨n+1,h⟩)
      (phaseSpliceNewMode (q*n) g0) (phaseSpliceNewMode (q*n) g1) launch

def texActualFixedLanePrefixSeedMaterial {q a b : Nat} (c : Configuration q a b) :
    (n : Nat)→Configuration (q*(n+1)) a b
  | 0 => phaseSpliceNewCfg (q*0) c
  | n+1 => phaseSpliceOldCfg q (texActualFixedLanePrefixSeedMaterial c n)

/-- This is the actual reached physical state at the beginning
of lane j, viewed at the next finite launch only. Its tapes and
heads are the actual old bank's output. The ghost clock function
comes from measured proofs and never occurs in fixed rows. -/
def texActualLaneStartMaterial {k q a b : Nat} (banks : Fin k→Table q a b)
    (launch : Fin q) (cost : Fin k→Nat) (c : Configuration q a b) : Nat→Configuration q a b
  | 0 => c
  | j+1 => if h : j<k then
      phaseSpliceView launch (run (banks ⟨j,h⟩) (texActualLaneStartMaterial banks launch cost c j) (cost ⟨j,h⟩))
    else texActualLaneStartMaterial banks launch cost c j

def texActualLaneClockMaterial {k : Nat} (cost : Fin k→Nat) : Nat→Nat
  | 0 => 0
  | j+1 => texActualLaneClockMaterial cost j+(if h : j<k then cost ⟨j,h⟩ else 0)

/-- Actual fixed-lane prefix induction. Every constituent lane
must have a measured genuine actual cut starting at precisely
the previous real reached image, and both exit modes must be
excluded earlier. The result is one literal finite table, not
a list of simulations or separately reset machines. -/
theorem texActualFixedLanePrefixMeasuredMaterial {k q a b : Nat}
    (banks : Fin k→Table q a b) (g0 g1 launch : Fin q)
    (cost : Fin k→Nat) (costPos : ∀ j,0<cost j)
    (c : Configuration q a b) (ownsA ownsB : Int→Prop)
    (measured : ∀ j : Fin k,
      let start:=texActualLaneStartMaterial banks launch cost c j.val
      let R:=run (banks j) start
      ((R (cost j)).state=g0∨(R (cost j)).state=g1) ∧
      (∀ t<cost j,(R t).state≠g0∧(R t).state≠g1) ∧
      (∀ t≤cost j,ownsA (R t).headA∧ownsB (R t).headB))
    (n : Nat) (hn : n<k) :
    let T:=texActualFixedLanePrefixTableMaterial banks g0 g1 launch n hn
    let seed:=texActualFixedLanePrefixSeedMaterial c n
    let paid:=texActualLaneClockMaterial cost (n+1)
    let R:=run T seed
    let final:=run (banks ⟨n,hn⟩) (texActualLaneStartMaterial banks launch cost c n) (cost ⟨n,hn⟩)
    R paid=phaseSpliceNewCfg (q*n) final ∧
    ((R paid).state=phaseSpliceNewMode (q*n) g0∨(R paid).state=phaseSpliceNewMode (q*n) g1) ∧
    (∀ t<paid,(R t).state≠phaseSpliceNewMode (q*n) g0 ∧ (R t).state≠phaseSpliceNewMode (q*n) g1) ∧
    (∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB) := by
  induction n with
  | zero =>
    intro T seed paid R final
    have h:=measured ⟨0,hn⟩
    have bill : paid=cost ⟨0,hn⟩ := by
      unfold paid texActualLaneClockMaterial
      rw [dite_eq_left hn]
      exact Nat.zero_add _
    rw [bill]
    have mapped (i : Fin q) (x : Fin a) (y : Fin b) :
        let row := banks ⟨0,hn⟩ i x y
        T (phaseSpliceNewMode (q*0) i) x y =
          ⟨phaseSpliceNewMode (q*0) row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
      have idx (fit : (phaseSpliceNewMode (q*0) i).val<q) :
          (⟨(phaseSpliceNewMode (q*0) i).val,fit⟩ : Fin q)=i := by
        apply Fin.ext
        change q*0+i.val=i.val
        simp only [Nat.mul_zero,Nat.zero_add]
      unfold T texActualFixedLanePrefixTableMaterial
      rw [idx]
    have base (t : Nat) : R t=phaseSpliceNewCfg (q*0) (run (banks ⟨0,hn⟩) c t) := by
      induction t with
      | zero => rfl
      | succ t ih =>
        change step T (R t)=_
        rw [ih]
        let x:=run (banks ⟨0,hn⟩) c t
        change step T (phaseSpliceNewCfg (q*0) x)=phaseSpliceNewCfg (q*0) (step (banks ⟨0,hn⟩) x)
        unfold step phaseSpliceNewCfg
        dsimp only
        rw [mapped]
    refine ⟨base _,?_,?_,?_⟩
    · rw [base]
      rcases h.1 with hit|hit
      · exact Or.inl (congrArg (phaseSpliceNewMode (q*0)) hit)
      · exact Or.inr (congrArg (phaseSpliceNewMode (q*0)) hit)
    · intro t ht
      rw [base]
      obtain ⟨no0,no1⟩:=h.2.1 t ht
      constructor
      · intro bad
        apply no0
        apply Fin.ext
        have eq:=congrArg Fin.val bad
        change q*0+(run (banks ⟨0,hn⟩) c t).state.val=q*0+g0.val at eq
        exact Nat.add_left_cancel eq
      · intro bad
        apply no1
        apply Fin.ext
        have eq:=congrArg Fin.val bad
        change q*0+(run (banks ⟨0,hn⟩) c t).state.val=q*0+g1.val at eq
        exact Nat.add_left_cancel eq
    · intro t ht
      rw [base]
      exact h.2.2 t ht
  | succ n ih =>
    intro T seed paid R final
    have hn0 : n<k := by omega
    let old:=texActualFixedLanePrefixTableMaterial banks g0 g1 launch n hn0
    let oldSeed:=texActualFixedLanePrefixSeedMaterial c n
    let oldPaid:=texActualLaneClockMaterial cost (n+1)
    let oldOut:=run old oldSeed oldPaid
    let oldFinal:=run (banks ⟨n,hn0⟩) (texActualLaneStartMaterial banks launch cost c n) (cost ⟨n,hn0⟩)
    let gate0:=phaseSpliceNewMode (q*n) g0
    let gate1:=phaseSpliceNewMode (q*n) g1
    obtain ⟨oldPose,oldHit,oldEarly,oldVisits⟩:=ih hn0
    have pose : oldOut=phaseSpliceNewCfg (q*n) oldFinal := oldPose
    let next:=banks ⟨n+1,hn⟩
    let nextPaid:=cost ⟨n+1,hn⟩
    let nextSeed:=texActualLaneStartMaterial banks launch cost c (n+1)
    have same : phaseSpliceView launch oldOut=nextSeed := by
      rw [pose]
      unfold nextSeed texActualLaneStartMaterial
      rw [dite_eq_left hn0]
      rfl
    have nextMeasured:=measured ⟨n+1,hn⟩
    have join:=texActualEitherTerminalSpliceAtFirstMaterial old next gate0 gate1 launch oldSeed oldPaid oldHit oldEarly
    have bill : paid=oldPaid+nextPaid := by
      unfold paid texActualLaneClockMaterial
      rw [dite_eq_left hn]
    have endPose : R paid=phaseSpliceNewCfg (q*(n+1)) final := by
      have h:=join.2 (nextPaid-1)
      rw [show nextPaid-1+1=nextPaid by have p:=costPos ⟨n+1,hn⟩; omega,same] at h
      change run (texActualEitherTerminalSpliceMaterial old next gate0 gate1 launch) (phaseSpliceOldCfg q oldSeed) paid=_
      rw [bill]
      exact h
    refine ⟨endPose,?_,?_,?_⟩
    · rw [endPose]
      rcases nextMeasured.1 with h|h
      · exact Or.inl (congrArg (phaseSpliceNewMode (q*(n+1))) h)
      · exact Or.inr (congrArg (phaseSpliceNewMode (q*(n+1))) h)
    · intro t ht
      by_cases before : t≤oldPaid
      · change (run (texActualEitherTerminalSpliceMaterial old next gate0 gate1 launch) (phaseSpliceOldCfg q oldSeed) t).state≠phaseSpliceNewMode (q*(n+1)) g0 ∧
          (run (texActualEitherTerminalSpliceMaterial old next gate0 gate1 launch) (phaseSpliceOldCfg q oldSeed) t).state≠phaseSpliceNewMode (q*(n+1)) g1
        rw [join.1 t before]
        constructor
        · intro bad
          have eq:=congrArg Fin.val bad
          have h:=(run old oldSeed t).state.isLt
          change (run old oldSeed t).state.val=q*(n+1)+g0.val at eq
          omega
        · intro bad
          have eq:=congrArg Fin.val bad
          have h:=(run old oldSeed t).state.isLt
          change (run old oldSeed t).state.val=q*(n+1)+g1.val at eq
          omega
      · have localT : t-oldPaid-1+1<nextPaid := by omega
        have eq : t=oldPaid+(t-oldPaid-1+1) := by omega
        change (run (texActualEitherTerminalSpliceMaterial old next gate0 gate1 launch) (phaseSpliceOldCfg q oldSeed) t).state≠phaseSpliceNewMode (q*(n+1)) g0 ∧
          (run (texActualEitherTerminalSpliceMaterial old next gate0 gate1 launch) (phaseSpliceOldCfg q oldSeed) t).state≠phaseSpliceNewMode (q*(n+1)) g1
        rw [eq,join.2 _,same]
        obtain ⟨no0,no1⟩:=nextMeasured.2.1 _ localT
        constructor
        · intro bad
          apply no0
          apply Fin.ext
          have e:=congrArg Fin.val bad
          change q*(n+1)+(run next nextSeed (t-oldPaid-1+1)).state.val=q*(n+1)+g0.val at e
          exact Nat.add_left_cancel e
        · intro bad
          apply no1
          apply Fin.ext
          have e:=congrArg Fin.val bad
          change q*(n+1)+(run next nextSeed (t-oldPaid-1+1)).state.val=q*(n+1)+g1.val at e
          exact Nat.add_left_cancel e
    · intro t ht
      by_cases before : t≤oldPaid
      · change ownsA (run (texActualEitherTerminalSpliceMaterial old next gate0 gate1 launch) (phaseSpliceOldCfg q oldSeed) t).headA ∧
          ownsB (run (texActualEitherTerminalSpliceMaterial old next gate0 gate1 launch) (phaseSpliceOldCfg q oldSeed) t).headB
        rw [join.1 t before]
        exact oldVisits t before
      · have localT : t-oldPaid-1+1≤nextPaid := by omega
        have eq : t=oldPaid+(t-oldPaid-1+1) := by omega
        change ownsA (run (texActualEitherTerminalSpliceMaterial old next gate0 gate1 launch) (phaseSpliceOldCfg q oldSeed) t).headA ∧
          ownsB (run (texActualEitherTerminalSpliceMaterial old next gate0 gate1 launch) (phaseSpliceOldCfg q oldSeed) t).headB
        rw [eq,join.2 _,same]
        exact nextMeasured.2.2 _ localT

end TwoTapes.Physical.Preparation
