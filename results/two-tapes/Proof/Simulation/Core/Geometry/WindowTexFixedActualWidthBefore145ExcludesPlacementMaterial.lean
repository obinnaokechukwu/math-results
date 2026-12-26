module
public import WindowTexFixedActualOriginalExpandedWidthTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texStartupSpliceKeepsBelow {n m a b : Nat}
    (old : Table n a b) (bank : Table m a b) (gate : Fin n) (launch : Fin m)
    (bound excluded : Nat) (size : bound≤n) (j : Fin (n+m)) (x : Fin a) (y : Fin b)
    (low : j.val<bound) (away : j.val≠gate.val) (notEx : j.val≠excluded)
    (keep : ∀ i : Fin n, i.val<bound→i.val≠excluded→(old i x y).state.val<bound) :
    (phaseSpliceTable old bank gate launch j x y).state.val<bound := by
  have inOld : j.val<n := Nat.lt_of_lt_of_le low size
  have diff : (⟨j.val,inOld⟩ : Fin n)≠gate := by
    intro eq
    exact away (congrArg Fin.val eq)
  unfold phaseSpliceTable
  rw [dite_eq_left inOld]
  dsimp only
  rw [ite_eq_right diff]
  exact keep ⟨j.val,inOld⟩ low notEx

private theorem texStartupWidthKeepsOutsideMiddle {n m a b : Nat}
    (old : Table n a b) (bank : Table m a b) (gate : Fin n) (launch done : Fin m)
    (bound excluded : Nat) (gateLow : gate.val<bound)
    (gateAway : gate.val≠excluded)
    (j : Fin (n+1+m)) (x : Fin a) (y : Fin b)
    (safe : j.val<bound ∨ n≤j.val) (away : j.val≠excluded)
    (keep : ∀ i : Fin n, i.val<bound→i.val≠excluded→(old i x y).state.val<bound) :
    (texOriginalRepeatableWidthInterpose old bank gate launch done j x y).state.val<bound ∨
      n≤(texOriginalRepeatableWidthInterpose old bank gate launch done j x y).state.val := by
  let W := texOriginalRepeatableResumeDelegate old gate
  let raw := phaseSpliceTable W bank gate.castSucc launch j x y
  have delegate (i : Fin (n+1)) (hi : i.val<bound ∨ n≤i.val)
      (notEx : i.val≠excluded) : (W i x y).state.val<bound := by
    by_cases h : i.val<n
    · have low : i.val<bound := by
        rcases hi with h'|h'
        · exact h'
        · omega
      unfold W texOriginalRepeatableResumeDelegate
      simp only [dite_eq_left h]
      exact keep ⟨i.val,h⟩ low notEx
    · unfold W texOriginalRepeatableResumeDelegate
      simp only [dite_eq_right h]
      exact keep gate gateLow gateAway
  have rawSafe : raw.state.val<bound ∨ n≤raw.state.val := by
    by_cases h : j.val<n+1
    · let i : Fin (n+1) := ⟨j.val,h⟩
      by_cases hit : i=gate.castSucc
      · unfold raw phaseSpliceTable
        rw [dite_eq_left h]
        dsimp only
        rw [show (⟨j.val,h⟩ : Fin (n+1))=gate.castSucc from hit]
        rw [ite_eq_left rfl]
        right
        change n≤n+1+(bank launch x y).state.val
        omega
      · unfold raw phaseSpliceTable
        rw [dite_eq_left h]
        dsimp only
        rw [ite_eq_right (show (⟨j.val,h⟩ : Fin (n+1))≠gate.castSucc from hit)]
        left
        exact delegate i safe away
    · unfold raw phaseSpliceTable
      rw [dite_eq_right h]
      right
      change n≤n+1+(_ : Nat)
      omega
  unfold texOriginalRepeatableWidthInterpose texFixedReturningPhaseGraft
  change (if raw.state=phaseSpliceNewMode (n+1) done then
      {raw with state:=phaseSpliceOldMode m (Fin.last n)} else raw).state.val<bound ∨
    n≤(if raw.state=phaseSpliceNewMode (n+1) done then
      {raw with state:=phaseSpliceOldMode m (Fin.last n)} else raw).state.val
  by_cases doneNow : raw.state=phaseSpliceNewMode (n+1) done
  · rw [ite_eq_left doneNow]
    exact Or.inr (Nat.le_refl n)
  · rw [ite_eq_right doneNow]
    exact rawSafe

/-- Every actual chosen width-host prefix before its first original
145 stays either in original Fin146, or in the separate width/resume
region above the old expanded bank. Thus no original placement,
deposit, or rewind mode can have been reached yet. This is a literal
row barrier, not a conclusion inferred from the endpoint marker. -/
theorem texFixedActualWidthBefore145ExcludesPlacementMaterial {a b r p : Nat}
    (ha0 : 0<a) (hb0 : 0<b)
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r) (hp : 0<p)
    (hs : 0<UnaryShortShelfB (ConsumedPackedB b))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))))))
    (base : Table 116 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b)) (k : Nat)
    (seed : Configuration (146+(18+4*(k+1))+2+2+1+8) (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedSecondFullB p b))
    (seedLow : seed.state.val<146) (cut : Nat) :
    let T := texFixedActualOriginalExpandedWidthTableMaterial ha0 hb0 hw ha hb hA hr hp hs hinner hB hbody hret base k
    let R := run T seed
    let q := 146+(18+4*(k+1))+2+2
    (∀ t<cut,(R t).state.val≠145) →
    ∀ t≤cut,(R t).state.val<146 ∨ q≤(R t).state.val := by
  intro T R q earlier
  let F := texFixedActualOriginalRefinedFin146 hw hb0 ha hb hA hr hp hB hbody hret base
  let psize := 18+4*(k+1)
  let P := texFixedConcreteSecondBankLanes ha hb hA hr hp hB hbody hret
  let plac := texFixedActualExpandedPlacementBankMaterial (b:=b) (p:=p) ha hA hr k
  let Q := texFixedActualExpandedPlacementTableMaterial ha hA hr k F
  let stop := phaseSpliceNewMode 146 (⟨psize-1,by dsimp [psize]; omega⟩ : Fin psize)
  let dep := texFixedSecondLiftBank P
    (rulerSingleCopyTable (packedRulerDouble (UnitRulerB a) (UnitRulerB b) hw (consumedInnerPositive b hb0)))
  let J := phaseSpliceTable Q dep stop (0 : Fin 2)
  let rewind := signedRulerDriveTable (b:=TexFixedSecondFullB p b)
    (fun w=>rulerLowBit (unitRulerBits (P.readA w))) .left .stay false
  let old := texFixedActualOriginalExpandedAfter146MeasuredMaterial hw hb0 ha hb hA hr hp hB hbody hret F k
  let S := texPreparedChildInnerShortCopyFields ha hA hr hb hs hinner hB hp hbody hret
  let bank := texFixedActualPreparedWidthRoundTripBankMaterial ha0 hw ha hA hr S
  have keep (i : Fin q) (x : Fin (TexFixedSecondFullA r (UnitRulerB a)))
      (y : Fin (TexFixedSecondFullB p b)) (low : i.val<146) (away : i.val≠145) :
      (old i x y).state.val<146 := by
    change (phaseSpliceTable J rewind (phaseSpliceNewMode (146+psize) (1:Fin 2))
      (0:Fin 2) i x y).state.val<146
    apply texStartupSpliceKeepsBelow J rewind _ (0:Fin 2) 146 145 (by omega) i x y low
    · change i.val≠146+psize+1
      omega
    · exact away
    · intro j hj jAway
      apply texStartupSpliceKeepsBelow Q dep stop (0:Fin 2) 146 145 (by omega) j x y hj
      · change j.val≠146+(psize-1)
        omega
      · exact jAway
      · intro l hl lAway
        change (phaseSpliceTable F plac (145:Fin 146) ⟨0,by omega⟩ l x y).state.val<146
        exact texStartupSpliceKeepsBelow F plac (145:Fin 146) _ 146 145 (Nat.le_refl _) l x y hl lAway lAway
          (fun i _ _ => (F i x y).state.isLt)
  intro t ht
  induction t with
  | zero => exact Or.inl seedLow
  | succ t ih =>
    change (T (R t).state ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB)).state.val<146 ∨
      q≤(T (R t).state ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB)).state.val
    exact texStartupWidthKeepsOutsideMiddle old bank ⟨114,by omega⟩
      (phaseSpliceOldMode 4 (0:Fin 4)) (phaseSpliceNewMode 4 (3:Fin 4)) 146 145
      (by change 114<146; decide) (by change 114≠145; decide) (R t).state _ _
      (ih (by omega)) (earlier t (by omega))
      (fun i h h' => keep i _ _ h h')

end TwoTapes.Physical.Preparation
