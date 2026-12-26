module
public import WindowTexOriginalHierarchyOrdinaryLanguageClassMaterial
public import WindowTexOriginalHierarchyPhysicalOriginAlphabetHierarchyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual fixed arbitrary-alphabet ready-clock diagonal
table as a standard finite ordinary multitape decider. -/
def texHierarchyPhysicalAlphabetOrdinaryDeciderMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [q:TexHierarchyPhysicalFiniteCodeMaterial Q] [a:TexHierarchyPhysicalFiniteCodeMaterial Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp):
    TexHierarchyOrdinaryDeciderMaterial where
  p:=p+14
  Q:=Fin 2⊕TexHierarchyPhysicalAlphabetPhaseControlMaterial Q
  Γ:=TexHierarchyPhysicalClockAlphabetMaterial Γ
  stateCode:=texHierarchyPhysicalAlphabetControllerFiniteMaterial Q (q:=q)
  symbolCode:=texHierarchyPhysicalAlphabetSymbolsFiniteMaterial Γ (a:=a)
  input:=texHierarchyPhysicalAlphabetInputSourceMaterial p
  table:=texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C
  entry:=.inl 0
  blank:=⟨C.blank,false,none⟩
  zero:=⟨C.blank,false,some false⟩
  one:=⟨C.blank,false,some true⟩
  zeroNeOne:=by intro eq;have bad:=congrArg (fun x=>x.2.2) eq;change some false=some true at bad;cases bad
  blankNeZero:=by intro eq;have bad:=congrArg (fun x=>x.2.2) eq;change (none:Option Bool)=some false at bad;cases bad
  blankNeOne:=by intro eq;have bad:=congrArg (fun x=>x.2.2) eq;change (none:Option Bool)=some true at bad;cases bad
  answer:=texHierarchyPhysicalAlphabetDiagonalAnswerMaterial

theorem texHierarchyPhysicalAlphabetOrdinaryColdMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [TexHierarchyPhysicalFiniteCodeMaterial Q] [TexHierarchyPhysicalFiniteCodeMaterial Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp) (bits : List Bool):
    texHierarchyOrdinaryDeciderColdMaterial (texHierarchyPhysicalAlphabetOrdinaryDeciderMaterial g gp C) bits=
      texHierarchyPhysicalAlphabetDiagonalColdMaterial C.blank p Q bits:=by
  apply texHierarchyOrdinaryConfigurationExtMaterial
  · rfl
  · rfl
  · funext z
    rcases z with ⟨i,z⟩
    change Fin (p+14) at i
    let source : Fin (p+14):=texHierarchyPhysicalAlphabetInputSourceMaterial p
    change ((if i=source∧0≤z then match bits[z.toNat]? with
      | none=>⟨C.blank,false,none⟩
      | some b=>if b then ⟨C.blank,false,some true⟩ else ⟨C.blank,false,some false⟩
      else ⟨C.blank,false,none⟩):TexHierarchyPhysicalClockAlphabetMaterial Γ)=
        ⟨C.blank,false,if i=source∧0≤z then bits[z.toNat]? else none⟩
    by_cases here : i=source∧0≤z
    · rw [ite_eq_left here,ite_eq_left here]
      cases bits[z.toNat]? with
      | none=>rfl
      | some b=>cases b <;> rfl
    · rw [ite_eq_right here,ite_eq_right here]

theorem texHierarchyPhysicalAlphabetOrdinaryFirstHaltMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [TexHierarchyPhysicalFiniteCodeMaterial Q] [TexHierarchyPhysicalFiniteCodeMaterial Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n) (bits : List Bool):
    ∃ t≤texHierarchyPhysicalAlphabetBudgetMaterial g gp C bits.length,
      TexHierarchyOrdinaryFirstHaltMaterial (texHierarchyPhysicalAlphabetOrdinaryDeciderMaterial g gp C) bits t
        (texHierarchyPhysicalAlphabetLanguageMaterial g gp C bits):=by
  let D:=texHierarchyPhysicalAlphabetOrdinaryDeciderMaterial g gp C
  have absorbing : ∀ (c : TexHierarchyOrdinaryConfigurationMaterial D.p D.Q D.Γ) b,D.answer c.state=some b →
      ∀ n,D.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table) n c).state=some b:=by
    intro c b answer n
    change texHierarchyPhysicalAlphabetDiagonalAnswerMaterial
      (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C)) n c).state=some b
    rw [texHierarchyPhysicalAlphabetDiagonalVerdictStableMaterial g gp C c b answer n]
    exact answer
  have reached : D.answer (texHierarchyPrimitiveRunMaterial (texHierarchyOrdinaryStepMaterial D.table)
      (texHierarchyPhysicalAlphabetBudgetMaterial g gp C bits.length) (texHierarchyOrdinaryDeciderColdMaterial D bits)).state=
        some (texHierarchyPhysicalAlphabetLanguageMaterial g gp C bits):=by
    change texHierarchyPhysicalAlphabetDiagonalAnswerMaterial (texHierarchyPrimitiveRunMaterial
      (texHierarchyOrdinaryStepMaterial (texHierarchyPhysicalAlphabetDiagonalTableMaterial g gp C))
      (texHierarchyPhysicalAlphabetBudgetMaterial g gp C bits.length)
      (texHierarchyOrdinaryDeciderColdMaterial (texHierarchyPhysicalAlphabetOrdinaryDeciderMaterial g gp C) bits)).state=_
    rw [texHierarchyPhysicalAlphabetOrdinaryColdMaterial]
    exact texHierarchyPhysicalAlphabetLanguageExactMaterial g gp C atLeast bits
  exact texHierarchyOrdinaryFirstHaltFromVerdictMaterial D absorbing bits
    (texHierarchyPhysicalAlphabetBudgetMaterial g gp C bits.length) (texHierarchyPhysicalAlphabetLanguageMaterial g gp C bits) reached

theorem texHierarchyPhysicalAlphabetOrdinaryDTMembershipMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [TexHierarchyPhysicalFiniteCodeMaterial Q] [TexHierarchyPhysicalFiniteCodeMaterial Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalReadyAlphabetClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n):
    TexHierarchyOrdinaryDTMaterial g (texHierarchyPhysicalAlphabetLanguageMaterial g gp C):=by
  refine ⟨texHierarchyPhysicalAlphabetOrdinaryDeciderMaterial g gp C,C.constant+17,1,?_,?_⟩
  · intro bits
    obtain ⟨t,_bound,first⟩:=texHierarchyPhysicalAlphabetOrdinaryFirstHaltMaterial g gp C atLeast bits
    exact ⟨t,first⟩
  · intro bits positive
    obtain ⟨t,bound,first⟩:=texHierarchyPhysicalAlphabetOrdinaryFirstHaltMaterial g gp C atLeast bits
    refine ⟨t,?_,first⟩
    have large : 1≤g bits.length:=positive.trans (atLeast _)
    unfold texHierarchyPhysicalAlphabetBudgetMaterial at bound
    rw [Nat.add_mul] at bound ⊢
    omega

theorem texHierarchyPhysicalOriginAlphabetOrdinaryDTMembershipMaterial {p : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
    [q:TexHierarchyPhysicalFiniteCodeMaterial Q] [a:TexHierarchyPhysicalFiniteCodeMaterial Γ]
    (g : Nat → Nat) (gp : 0<p) (C : TexHierarchyPhysicalOriginAlphabetClockConstructorMaterial p Q Γ g gp)
    (atLeast : ∀ n,n≤g n):
    TexHierarchyOrdinaryDTMaterial g (texHierarchyPhysicalOriginAlphabetLanguageMaterial g gp C atLeast):=by
  let normalCode : TexHierarchyPhysicalFiniteCodeMaterial (TexHierarchyPhysicalOriginNormalControlMaterial Q):=
    texHierarchyPhysicalOriginNormalControlFiniteMaterial Q (q:=q)
  let alphabetCode : TexHierarchyPhysicalFiniteCodeMaterial (Γ×Bool):=
    texHierarchyPhysicalProdCodeMaterial (a:=a) (b:=texHierarchyPhysicalBoolCodeMaterial)
  exact @texHierarchyPhysicalAlphabetOrdinaryDTMembershipMaterial p
    (TexHierarchyPhysicalOriginNormalControlMaterial Q) (Γ×Bool) _ _ normalCode alphabetCode g gp
    (texHierarchyPhysicalOriginNormalizeConstructorMaterial g gp C atLeast) atLeast

end TwoTapes.Physical.Preparation
