module
public import SharpSparseBases.AlgorithmMachineScoreLoopLayout

/-! Exact ownership inventory for loaded and spent score terms.
The inverse field map is proof-only, not an atomic machine operation. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ScoreLoop

def fieldAt (k : AddressScore.Bank) : Option (Fin 9) :=
  if k=fieldSlot 0 then some 0 else
  if k=fieldSlot 1 then some 1 else
  if k=fieldSlot 2 then some 2 else
  if k=fieldSlot 3 then some 3 else
  if k=fieldSlot 4 then some 4 else
  if k=fieldSlot 5 then some 5 else
  if k=fieldSlot 6 then some 6 else
  if k=fieldSlot 7 then some 7 else
  if k=fieldSlot 8 then some 8 else none

theorem fieldAt_slot (i : Fin 9) : fieldAt (fieldSlot i)=some i := by fin_cases i <;> rfl
set_option linter.unusedTactic false in
theorem fieldAt_some (k : AddressScore.Bank) (i : Fin 9) (h : fieldAt k=some i) :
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
  split at h <;> first | (simp at h;subst i;rename_i e;exact e.symm) | contradiction

def Job.startStacks (j : Job) (a : ℕ) : ∀ b,List (AddressScore.Alphabet b) :=
  (AddressScore.input j.D j.width j.offset j.pad j.magnitude a j.queue j.table).stk

theorem Job.startStacks_eq (j : Job) (a : ℕ) (k : AddressScore.Bank) :
    j.startStacks a k =
      if k=running then bits j.accWidth a else
      match fieldAt k with
      | none=>[] | some i=>j.fields i := by
  cases k with
  | inr k=>
    cases k with
    | none=>rfl
    | some k=>cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
  | inl k=>
    cases k with
    | inr k=>
      cases k with
      | inr k=>cases k <;> rfl
      | inl k=>
        cases k with
        | mul b=>cases b <;> first | rfl | (rename_i j;cases j <;> rfl)
        | _=>rfl
    | inl k=>
      cases k with
      | inr k=>cases k <;> rfl
      | inl k=>
        cases k with
        | inr k=>cases k <;> rfl
        | inl k=>
          cases k with
          | core k=>
            cases k with
            | stream=>rfl
            | core k=>
              cases k with
              | mulAdd b=>cases b <;> first | rfl | (rename_i j;cases j <;> rfl)
              | _=>rfl
          | _=>rfl

def Job.spentStacks (j : Job) (a : ℕ) : ∀ b,List (AddressScore.Alphabet b) :=
  AddressScore.owners (ScoreTerm.owners
    (CountCoefficient.output j.width (encodeRow j.width (coefficientDP j.caps j.factors)) []).stk
    (MulAdd.afterAdd j.accWidth j.magnitude j.value a) [] []) [] j.table

theorem Job.spentStacks_eq (j : Job) (a : ℕ) (k : AddressScore.Bank) :
    j.spentStacks a k =
      if k=row then encodeRow j.width (coefficientDP j.caps j.factors) else
      if k=zero then RowLoop.zeroWord j.width else
      if k=factor then bits j.accWidth j.value else
      if k=ScoreLoop.table then j.table else
      if k=result then bits j.accWidth (j.contribution+a) else [] := by
  cases k with
  | inr k=>
    cases k with
    | none=>rfl
    | some k=>cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
  | inl k=>
    cases k with
    | inr k=>
      cases k with
      | inr k=>cases k <;> rfl
      | inl k=>
        cases k with
        | mul b=>cases b <;> first | rfl | (rename_i j;cases j <;> rfl)
        | _=>rfl
    | inl k=>
      cases k with
      | inr k=>cases k <;> rfl
      | inl k=>
        cases k with
        | inr k=>cases k <;> rfl
        | inl k=>
          cases k with
          | core k=>
            cases k with
            | stream=>rfl
            | core k=>
              cases k with
              | mulAdd b=>cases b <;> first | rfl | (rename_i j;cases j <;> rfl)
              | _=>rfl
          | _=>rfl

end SharpSparseBases.Algorithm.Binary.ScoreLoop
