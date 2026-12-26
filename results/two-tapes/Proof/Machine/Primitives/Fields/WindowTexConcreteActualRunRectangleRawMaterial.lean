module
public import WindowTexActualPaidFieldFence
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The actual wrapped child Work cannot write a raw word outside
its two actual head rectangles. This is the native paid-field
fence with literal byte/word observation; unlike a mere final
position statement, it uses each genuinely executed read head.
No assumption about the eventual child contents is made. -/
theorem texConcreteActualRunRectangleRawMaterial {Q Cmd Sym Reply : Type}
    (D : TrailingMachine 2 Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (al ar bl br : Int) (paid : Nat)
    (start finish : TrailingState 2 Q Sym Cmd) (rows : List (TrailingReport 2 Cmd Reply))
    (actual : texUnitOriginalRunWork D source coins paid start=some (finish,rows))
    (visits : ∀ t<paid,∀ x rs,texUnitOriginalRunWork D source coins t start=some (x,rs) →
      al≤x.work.header.heads 0 ∧ x.work.header.heads 0<ar ∧
      bl≤x.work.header.heads 1 ∧ x.work.header.heads 1<br) :
    (∀ z,z<al ∨ ar≤z → finish.work.tape (0,z)=start.work.tape (0,z)) ∧
    (∀ z,z<bl ∨ br≤z → finish.work.tape (1,z)=start.work.tape (1,z)) := by
  let protect : Cell 2→Prop := fun z=>
    (z.1=0 ∧ (z.2<al ∨ ar≤z.2)) ∨ (z.1=1 ∧ (z.2<bl ∨ br≤z.2))
  let observe : Cell 2→Option Sym→Option Sym := fun _ w=>w
  have safe : ∀ t<paid,∀ x rs,texUnitOriginalRunWork D source coins t start=some (x,rs) →
      TexActualTrailingFieldSafe D source coins x protect observe := by
    intro t ht x rs run xs scan sample pick i _addr _action h
    have hProtect : (i=0 ∧ (x.work.header.heads i<al ∨ ar≤x.work.header.heads i)) ∨
        (i=1 ∧ (x.work.header.heads i<bl ∨ br≤x.work.header.heads i)) := h
    have rect:=visits t ht x rs run
    rcases hProtect with ⟨e,outside⟩|⟨e,outside⟩
    · rw [e] at outside
      rcases outside with lo|hi
      · exact False.elim ((not_lt_of_ge rect.1) lo)
      · exact False.elim ((not_le_of_gt rect.2.1) hi)
    · rw [e] at outside
      rcases outside with lo|hi
      · exact False.elim ((not_lt_of_ge rect.2.2.1) lo)
      · exact False.elim ((not_le_of_gt rect.2.2.2) hi)
  have held:=texActualPaidRunFieldFence D source coins protect observe paid start finish rows actual safe
  exact ⟨fun z hz=>held (0,z) (Or.inl ⟨rfl,hz⟩),fun z hz=>held (1,z) (Or.inr ⟨rfl,hz⟩)⟩

/-- The same raw exterior also holds on every actual reached
prefix of the paid child Work, not only its returned endpoint. -/
theorem texConcreteActualRunRectangleEveryPrefixMaterial {Q Cmd Sym Reply : Type}
    (D : TrailingMachine 2 Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (al ar bl br : Int) (paid : Nat) (start : TrailingState 2 Q Sym Cmd)
    (visits : ∀ t<paid,∀ x rs,texUnitOriginalRunWork D source coins t start=some (x,rs) →
      al≤x.work.header.heads 0 ∧ x.work.header.heads 0<ar ∧
      bl≤x.work.header.heads 1 ∧ x.work.header.heads 1<br) :
    ∀ t≤paid,∀ finish rows,texUnitOriginalRunWork D source coins t start=some (finish,rows) →
      (∀ z,z<al ∨ ar≤z → finish.work.tape (0,z)=start.work.tape (0,z)) ∧
      (∀ z,z<bl ∨ br≤z → finish.work.tape (1,z)=start.work.tape (1,z)) := by
  intro t ht finish rows actual
  exact texConcreteActualRunRectangleRawMaterial D source coins al ar bl br t start finish rows actual
    (fun i hi x rs run=>visits i (Nat.lt_of_lt_of_le hi ht) x rs run)

end TwoTapes.Physical.Preparation
