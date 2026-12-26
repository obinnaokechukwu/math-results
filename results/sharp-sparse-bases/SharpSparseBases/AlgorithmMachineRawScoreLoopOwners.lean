module
public import SharpSparseBases.AlgorithmMachineRawScoreLoopLayout

/-! Exact source input and spent-owner inventory for a raw score packet.
Inverse slot maps are proof-only and never acted on as atomic operations. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawScoreLoop
set_option synthInstance.maxSize 1000

def fieldAt (k : RawScore.Bank) : Option (Fin 12) :=
  if k=fieldSlot 0 then some 0 else
  if k=fieldSlot 1 then some 1 else
  if k=fieldSlot 2 then some 2 else
  if k=fieldSlot 3 then some 3 else
  if k=fieldSlot 4 then some 4 else
  if k=fieldSlot 5 then some 5 else
  if k=fieldSlot 6 then some 6 else
  if k=fieldSlot 7 then some 7 else
  if k=fieldSlot 8 then some 8 else
  if k=fieldSlot 9 then some 9 else
  if k=fieldSlot 10 then some 10 else
  if k=fieldSlot 11 then some 11 else
  none

theorem fieldAt_slot (i : Fin 12) : fieldAt (fieldSlot i)=some i := by fin_cases i <;> rfl
set_option linter.unusedTactic false in
theorem fieldAt_some (k : RawScore.Bank) (i : Fin 12) (h : fieldAt k=some i) :
    fieldSlot i=k := by
  unfold fieldAt at h
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | contradiction

def retireAt (k : RawScore.Bank) : Option (Fin 10) :=
  if k=retireField 0 then some 0 else
  if k=retireField 1 then some 1 else
  if k=retireField 2 then some 2 else
  if k=retireField 3 then some 3 else
  if k=retireField 4 then some 4 else
  if k=retireField 5 then some 5 else
  if k=retireField 6 then some 6 else
  if k=retireField 7 then some 7 else
  if k=retireField 8 then some 8 else
  if k=retireField 9 then some 9 else
  none

theorem retireAt_slot (i : Fin 10) : retireAt (retireField i)=some i := by fin_cases i <;> rfl
set_option linter.unusedTactic false in
theorem retireAt_some (k : RawScore.Bank) (i : Fin 10) (h : retireAt k=some i) :
    retireField i=k := by
  unfold retireAt at h
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | skip
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | contradiction

def Job.startStacks (j : Job) (a : ℕ) (ds : List ℕ) : ∀ b,List (RawScore.Alphabet b) :=
  (RawScore.input j.b j.width j.pad a j.numerator j.index j.caps j.query j.factors ds).stk

def Job.retired (j : Job) : Fin 10→List Bool :=
  ![encodeRow j.width (coefficientDP j.caps j.factors),RowLoop.zeroWord j.width,bits j.accWidth j.value,
    CompactPrep.rawTable j.b j.caps,
    CompactRow.keysWire j.b (degrees j.caps),
    CompactFactor.factorsWire j.b j.width j.factors.reverse,
    AddressScan.encodeDegree j.b j.query,
    OdometerInit.capsWire j.caps,
    Odometer.wire (Odometer.initialDigits j.caps),
    bits j.b 0]

def Job.spentStacks (j : Job) (a : ℕ) (ds : List ℕ) : ∀ b,List (RawScore.Alphabet b) :=
  RawScore.owners (ScoreTerm.owners
    (CountCoefficient.output j.width (encodeRow j.width (coefficientDP j.caps j.factors)) []).stk
    (MulAdd.afterAdd j.accWidth (j.magnitude ds) j.value a) [] [])
    (RawCompactPrep.output j.b j.width j.caps j.factors j.query).stk
    (SelectedMultiplier.output j.accWidth (j.magnitude ds) ds).stk

theorem Job.startStacks_eq (j : Job) (a : ℕ) (ds : List ℕ) (k : RawScore.Bank) :
    j.startStacks a ds k =
      if k=runningBank then bits j.accWidth a else
      if k=denominatorBank then MultiplierProduct.wire j.accWidth ds else
      match fieldAt k with | none=>[] | some i=>j.fields i := by
  fin_cases k <;> rfl

theorem Job.spentStacks_eq (j : Job) (a : ℕ) (ds : List ℕ) (k : RawScore.Bank) :
    j.spentStacks a ds k =
      if k=resultBank then bits j.accWidth (j.contribution ds+a) else
      if k=denominatorBank then MultiplierProduct.wire j.accWidth ds else
      match retireAt k with | none=>[] | some i=>j.retired i := by
  fin_cases k <;> rfl

end SharpSparseBases.Algorithm.Binary.RawScoreLoop
