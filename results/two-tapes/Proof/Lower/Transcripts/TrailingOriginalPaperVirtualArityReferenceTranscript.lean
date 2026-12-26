module

public import TrailingOriginalPaperVirtualArityReference

@[expose] public section

/-! Actual wide and small virtual reference transcripts on the same
padded original word. Stationary extras never enter the first κ scan. -/

namespace TwoTapes.TrailingInput
open TwoTapes.StagedDecoder

private theorem paper_reference_decode_succ_map {p : Nat} {Q Cmd Sym Reply : Type}
    (M : Machine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (n : Nat) {old next : ReplayState p Q Sym} {a : Option Reply}
    (step : decodeStep M source coins old = some (next,a)) :
    decode M source coins (n+1) old =
      (decode M source coins n next).map (fun res => (res.1,a::res.2)) := by
  have opened := congrArg
    (fun result : Option (ReplayState p Q Sym × Option Reply) =>
      result.bind (fun (u,b) => (decode M source coins n u).bind
        (fun (v,rows) => some (v,b :: rows)))) step
  change decode M source coins (n+1) old =
      (decode M source coins n next).bind (fun (u,rows) => some (u,a::rows)) at opened
  exact opened.trans (by cases decode M source coins n next <;> rfl)

private theorem paper_reference_decode_succ_none {p : Nat} {Q Cmd Sym Reply : Type}
    (M : Machine p Q Cmd Sym Reply) (source : CommandSchedule Cmd) (coins : CoinTable)
    (n : Nat) {old : ReplayState p Q Sym} (step : decodeStep M source coins old = none) :
    decode M source coins (n+1) old = none :=
  congrArg
    (fun result : Option (ReplayState p Q Sym × Option Reply) =>
      result.bind (fun (u,b) => (decode M source coins n u).bind
        (fun (v,rows) => some (v,b :: rows)))) step

private theorem paper_reference_step_projected
    {κ extra : Nat} {Γ : Type} (encode : Bool → Γ) (blank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (coins : CoinTable)
    (wide : ReplayState (κ+extra) Unit Γ)
    (extraBlank : OriginalPaperExtraVirtualBlank (κ := κ) (extra := extra) blank wide)
    (total : ∀ c, (wide.tape c).isSome) :
    let W := originalVirtualStoreMachine (κ := κ+extra) encode blank
    let S := originalVirtualStoreMachine (κ := κ) encode blank
    let lid := originalPaperWidenStoreSchedule (extra := extra) source
    let left := originalPaperProjectWideVirtualState (extra := extra)
    ((decodeStep W lid coins wide).map (fun out => (left out.1,out.2)) =
      decodeStep S source coins (left wide)) ∧
    (∀ ⦃next a⦄, decodeStep W lid coins wide = some (next,a) →
      OriginalPaperExtraVirtualBlank (κ := κ) (extra := extra) blank next ∧
        ∀ c, (next.tape c).isSome) := by
  intro W S lid left
  have visible (i : Fin (κ+extra)) : (wide.tape (i,wide.header.heads i)).isSome := total _
  let report : Fin (κ+extra) → Γ := fun i => (wide.tape (i,wide.header.heads i)).get (visible i)
  have scan : scannedSymbols wide = some report := by
    unfold scannedSymbols
    exact dite_eq_left visible
  have under : scannedSymbols (left wide) =
      some (originalPaperProjectWideReport (extra := extra) report) :=
    (original_paper_wide_virtual_scan_projects wide total).symm.trans
      (congrArg (fun out => out.map (originalPaperProjectWideReport (extra := extra))) scan)
  have ord : (left wide).header.ordinal = wide.header.ordinal := rfl
  cases cmd : source wide.header.ordinal with
  | none =>
      have widened : lid wide.header.ordinal = none := by
        simp only [lid, originalPaperWidenStoreSchedule, cmd, Option.map_none]
      have restricted : source (left wide).header.ordinal = none :=
        (congrArg source ord).trans cmd
      have nextWide : decodeStep W lid coins wide = none := by
        simp only [decodeStep, widened]
        rfl
      have nextSmall : decodeStep S source coins (left wide) = none := by
        simp only [decodeStep, restricted]
        rfl
      constructor
      · rw [nextWide,nextSmall]
        rfl
      · intro _next _a proved
        have bad : (none : Option (ReplayState (κ+extra) Unit Γ × Option Unit)) =
            some (_next,_a) := nextWide.symm.trans proved
        cases bad
  | some actual =>
      have widened : lid wide.header.ordinal =
          some (originalPaperWidenStoreTuple (extra := extra) actual) := by
        simp only [lid, originalPaperWidenStoreSchedule, cmd, Option.map_some]
      have restricted : source (left wide).header.ordinal = some actual :=
        (congrArg source ord).trans cmd
      let next := advance W coins wide (originalPaperWidenStoreTuple (extra := extra) actual) report
      let small := advance S coins (left wide) actual (originalPaperProjectWideReport (extra := extra) report)
      have nextWide : decodeStep W lid coins wide = some next := by
        unfold decodeStep
        rw [widened, scan]
        rfl
      have nextSmall : decodeStep S source coins (left wide) = some small := by
        unfold decodeStep
        rw [restricted, under]
        rfl
      have commuting : (left next.1,next.2) = small :=
        original_paper_wide_virtual_advance_projects encode blank actual wide coins report
          (originalPaperProjectWideReport (extra := extra) report)
      constructor
      · rw [nextWide,nextSmall]
        exact congrArg some commuting
      · intro current a proved
        have event : (current,a) = next := Option.some.inj (proved.symm.trans nextWide)
        have state : current = next.1 := congrArg Prod.fst event
        rw [state]
        exact original_paper_wide_virtual_advance_extra_blank encode blank actual wide coins
          report extraBlank total

/-- The exact decode prefix of the literal wide reference reduces to
the exact old small decode prefix on the same canonical word, and the
extra true virtual tapes remain at their blank origin. -/
theorem original_paper_wide_virtual_reference_prefix
    {κ extra : Nat} {Γ : Type} (encode : Bool → Γ) (blank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (coins : CoinTable)
    (steps : Nat) (wide : ReplayState (κ+extra) Unit Γ)
    (extraBlank : OriginalPaperExtraVirtualBlank (κ := κ) (extra := extra) blank wide)
    (total : ∀ c, (wide.tape c).isSome) :
    let W := originalVirtualStoreMachine (κ := κ+extra) encode blank
    let S := originalVirtualStoreMachine (κ := κ) encode blank
    let lid := originalPaperWidenStoreSchedule (extra := extra) source
    let left := originalPaperProjectWideVirtualState (extra := extra)
    ((decode W lid coins steps wide).map (fun out => (left out.1,out.2)) =
      decode S source coins steps (left wide)) ∧
    (∀ ⦃final rows⦄, decode W lid coins steps wide = some (final,rows) →
      OriginalPaperExtraVirtualBlank (κ := κ) (extra := extra) blank final ∧
        ∀ c, (final.tape c).isSome) := by
  intro W S lid left
  induction steps generalizing wide with
  | zero =>
      constructor
      · rfl
      · intro final rows replay
        have equal : wide = final := congrArg Prod.fst (Option.some.inj replay)
        simpa only [← equal] using And.intro extraBlank total
  | succ n ih =>
      obtain ⟨projection,invariant⟩ :=
        paper_reference_step_projected encode blank source coins wide extraBlank total
      cases taken : decodeStep W lid coins wide with
      | none =>
          have shot : decodeStep S source coins (left wide) = none :=
            projection.symm.trans
              (congrArg (fun o => o.map (fun res => (left res.1,res.2))) taken)
          have noWide := paper_reference_decode_succ_none W lid coins n taken
          have noSmall := paper_reference_decode_succ_none S source coins n shot
          constructor
          · rw [noWide,noSmall]
            rfl
          · intro last rows bad
            have impossible := noWide.symm.trans bad
            cases impossible
      | some res =>
          obtain ⟨next,a⟩ := res
          have shot : decodeStep S source coins (left wide) = some (left next,a) :=
            projection.symm.trans
              (congrArg (fun o => o.map (fun reply => (left reply.1,reply.2))) taken)
          obtain ⟨isBlank,isTotal⟩ := invariant taken
          obtain ⟨later,fixed⟩ := ih next isBlank isTotal
          have thisWide := paper_reference_decode_succ_map W lid coins n taken
          have thisSmall := paper_reference_decode_succ_map S source coins n shot
          constructor
          · rw [thisWide, thisSmall, ← later]
            cases decode W lid coins n next <;> rfl
          · intro last rows got
            rw [thisWide] at got
            cases tail : decode W lid coins n next with
            | none =>
                have bad : (none : Option (ReplayState (κ+extra) Unit Γ × List (Option Unit))) =
                    some (last,rows) :=
                  (congrArg (fun out => out.map (fun value => (value.1,a::value.2))) tail).symm.trans got
                cases bad
            | some continued =>
                obtain ⟨final, laterRows⟩ := continued
                have same : final = last := congrArg Prod.fst (Option.some.inj
                  ((congrArg (fun out => out.map (fun value => (value.1,a::value.2))) tail).symm.trans got))
                rw [← same]
                exact fixed tail

/-- Exactly one genuine reference scan after the chosen padded word
prefix projects to the original true small scan. -/
theorem original_paper_wide_virtual_reference_scan
    {κ extra : Nat} {Γ : Type} (encode : Bool → Γ) (blank : Γ)
    (source : CommandSchedule (StoreTuple κ)) (coins : CoinTable) (steps : Nat) :
    let W := originalVirtualStoreMachine (κ := κ+extra) encode blank
    let S := originalVirtualStoreMachine (κ := κ) encode blank
    let lid := originalPaperWidenStoreSchedule (extra := extra) source
    ((decode W lid coins steps (originalVirtualStoreBlank (κ := κ+extra) blank)).bind
      (fun out => scannedSymbols out.1)).map (originalPaperProjectWideReport (extra := extra)) =
    (decode S source coins steps (originalVirtualStoreBlank (κ := κ) blank)).bind
      (fun out => scannedSymbols out.1) := by
  intro W S lid
  let wide := originalVirtualStoreBlank (κ := κ+extra) blank
  let small := originalVirtualStoreBlank (κ := κ) blank
  have start := original_paper_wide_virtual_blank_projects (κ := κ) (extra := extra) blank
  obtain ⟨decodeSmall,endTotal⟩ := original_paper_wide_virtual_reference_prefix
    encode blank source coins steps wide
    (original_paper_wide_virtual_starts_extra_blank (κ := κ) (extra := extra) blank)
    (fun _ => rfl)
  change ((decode W lid coins steps wide).bind (fun out => scannedSymbols out.1)).map
      (originalPaperProjectWideReport (extra := extra)) =
    (decode S source coins steps small).bind (fun out => scannedSymbols out.1)
  have aligned : (decode W lid coins steps wide).map
      (fun out => (originalPaperProjectWideVirtualState (extra := extra) out.1,out.2)) =
    decode S source coins steps small := by
    simpa only [wide,small,start] using decodeSmall
  rw [← aligned]
  cases reached : decode W lid coins steps wide with
  | none => rfl
  | some actual =>
      obtain ⟨last,rows⟩ := actual
      exact original_paper_wide_virtual_scan_projects last (endTotal reached).2

end TwoTapes.TrailingInput
