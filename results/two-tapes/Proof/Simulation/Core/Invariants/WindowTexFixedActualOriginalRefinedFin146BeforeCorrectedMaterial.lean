module
public import WindowTexFixedActualOriginalRefinedFin146Material
public import WindowTexOriginalSecondDispatcherWordRefinementPrefixMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact old trace for any finite prefix on which the selected
physical predicate has not fired. This removes the unused future
hit from the actual runPhaseSpliceWhenAtFirst proof, without any
future trajectory assumption. -/
theorem texActualWidthNoFirePhysicalPrefixMaterial
    {n m a b : Nat} (old : Table n a b) (next : Table m a b)
    (fires : Fin n → Prop) [DecidablePred fires] (launch : Fin m)
    (source : Configuration n a b) (first : Nat)
    (earlier : ∀ t : Nat, t<first → ¬fires (run old source t).state) :
    ∀ t : Nat, t≤first →
      run (phaseSpliceWhenTable old next fires launch) (phaseSpliceOldCfg m source) t=
      phaseSpliceOldCfg m (run old source t) := by
  let T := phaseSpliceWhenTable old next fires launch
  let oldRun := run old source
  let r := run T (phaseSpliceOldCfg m source)
  have oldRow (q : Fin n) (x : Fin a) (y : Fin b) (other : ¬fires q) :
      let row := old q x y
      T (phaseSpliceOldMode m q) x y =
        ⟨phaseSpliceOldMode m row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    have lo : (phaseSpliceOldMode m q).val<n := q.isLt
    have index : (⟨(phaseSpliceOldMode m q).val,lo⟩ : Fin n)=q := Fin.ext rfl
    unfold T phaseSpliceWhenTable
    rw [dite_eq_left lo]
    dsimp only
    rw [index,ite_eq_right other]
  have oldStep (x : Configuration n a b) (other : ¬fires x.state) :
      step T (phaseSpliceOldCfg m x)=phaseSpliceOldCfg m (step old x) := by
    have row := oldRow x.state (x.tapeA x.headA) (x.tapeB x.headB) other
    dsimp only at row
    unfold step phaseSpliceOldCfg
    dsimp only
    rw [row]
  have before (t : Nat) (ht : t≤first) : r t=phaseSpliceOldCfg m (oldRun t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have pre : t<first := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht
      change step T (r t)=phaseSpliceOldCfg m (step old (oldRun t))
      rw [ih pre.le]
      exact oldStep (oldRun t) (earlier t pre)
  exact before

end TwoTapes.Physical.WindowReturnTransfer.CounterFallback

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texExpandedWidthBelowGatePrefix {q p a b : Nat}
    (old : Table q a b) (new : Table p a b) (gate : Fin q) (launch : Fin p)
    (seed : Configuration q a b) (stop bound : Nat) (gateHigh : bound≤gate.val)
    (safe : ∀ t≤stop,(run old seed t).state.val<bound) (t : Nat) (cap : t≤stop) :
    run (phaseSpliceTable old new gate launch) (phaseSpliceOldCfg p seed) t=
      phaseSpliceOldCfg p (run old seed t) := by
  apply texActualWidthNoFirePhysicalPrefixMaterial old new (fun q => q=gate) launch seed stop _ t cap
  intro j hj bad
  have h := safe j (Nat.le_of_lt hj)
  rw [bad] at h
  exact (Nat.not_lt_of_ge gateHigh) h

/-- Literal pre-placement part of the original corrected-cut trace:
the same Fin116 run is embedded through the actual dispatcher, copy,
reset and header-exit tables into the actual Fin146 table. No later
placement or deposit is needed before the first corrected cut. -/
theorem texFixedActualOriginalRefinedFin146BeforeCorrected {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (seed : Configuration 116 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (first : Nat)
    (earlier : ∀ t<first,(run base seed t).state≠114 ∧ (run base seed t).state≠115) :
    let T146 := texFixedActualOriginalRefinedFin146 ha0 hb0 ha hb hA hr hp hB hbody hret base
    ∀ t≤first,run T146 (texFixedActualOriginalRefinedFin146Seed seed) t=
      texFixedActualOriginalRefinedFin146Seed (run base seed t) := by
  intro T146' t ht
  let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let shortLoA := fun w=>rulerLowBit (unitRulerBits (P.readA w))
  let shortLoB := fun w=>rulerLowBit (unitRulerBits (P.readB w))
  let lastB := fun w : Fin (TexFixedSecondFullB p b)=>
    (texChildHeaderPackedWriter hbody).last (unitRulerOld hret w)
  let D := texFixedActualOriginalSecondDispatcher ha0 hb0 ha hb hA hr hp hB hbody hret base
  let U := texFixedActualSecondCountCodec ha0 hb0 ha hb hA hr hp hB hbody hret
  let M := texFixedActualSecondRulerMachine ha0 hb0 ha hb hA hr hp hB hbody hret
  let copy := texFixedSecondLiftBank P
    (unaryShortStageOnATable a (UnitRulerB b) ha0 (consumedInnerPositive b hb0))
  let T140 := phaseSpliceWhenTable D copy literalSecondCopyGate (0 : Fin 2)
  let reset := unaryShortTwoRewindTable shortLoA shortLoB
  let T144 := phaseSpliceTable T140 reset (phaseSpliceNewMode 138 (1 : Fin 2)) (0 : Fin 4)
  let exit := unaryBHeaderExitTable (a:=TexFixedSecondFullA r a) lastB
  let T146 := phaseSpliceTable T144 exit (phaseSpliceNewMode 140 (3 : Fin 4)) (0 : Fin 2)
  let v := literalSecondOldCfg seed
  let c := phaseSpliceOldCfg 2 v
  let f := phaseSpliceOldCfg 4 c
  let h := phaseSpliceOldCfg 2 f
  have Drow (i : Nat) (hi : i≤first) :
      run D v i=literalSecondOldCfg (run base seed i) :=
    texOriginalSecondDispatcherWordRefinementPrefix U.singleB base M seed first earlier i hi
  have Dbound (i : Nat) (hi : i≤first) : (run D v i).state.val<116 := by
    rw [Drow i hi]
    exact (run base seed i).state.isLt
  have noCopy (i : Nat) (hi : i<first) : ¬literalSecondCopyGate (run D v i).state := by
    intro hit
    rcases hit with z | z
    · have e := congrArg Fin.val z
      have b := Dbound i (Nat.le_of_lt hi)
      change (run D v i).state.val=116 at e
      omega
    · have e := congrArg Fin.val z
      have b := Dbound i (Nat.le_of_lt hi)
      change (run D v i).state.val=126 at e
      omega
  have C (i : Nat) (hi : i≤first) :
      run T140 c i=phaseSpliceOldCfg 2 (run D v i) :=
    texActualWidthNoFirePhysicalPrefixMaterial D copy literalSecondCopyGate (0 : Fin 2) v first noCopy i hi
  have Cbound (i : Nat) (hi : i≤first) : (run T140 c i).state.val<116 := by
    rw [C i hi]
    exact Dbound i hi
  have F (i : Nat) (hi : i≤first) :
      run T144 f i=phaseSpliceOldCfg 4 (run T140 c i) :=
    texExpandedWidthBelowGatePrefix T140 reset (phaseSpliceNewMode 138 (1 : Fin 2)) (0 : Fin 4)
      c first 116 (by decide) Cbound i hi
  have Fbound (i : Nat) (hi : i≤first) : (run T144 f i).state.val<116 := by
    rw [F i hi]
    exact Cbound i hi
  have H (i : Nat) (hi : i≤first) :
      run T146 h i=phaseSpliceOldCfg 2 (run T144 f i) :=
    texExpandedWidthBelowGatePrefix T144 exit (phaseSpliceNewMode 140 (3 : Fin 4)) (0 : Fin 2)
      f first 116 (by decide) Fbound i hi
  change run T146 h t=_
  rw [H t ht,F t ht,C t ht,Drow t ht]
  rfl

end TwoTapes.Physical.Preparation
