module

public import TrailingOriginalPaperVirtualCanonicalTranscript
public import TrailingOriginalSelectedActualWindowOffsets

@[expose] public section

/-! The genuine reference tape report at the original hard word's
designated selected ordinal gives the exact true selected store word.
Both source chronology and the actual replay are retained. -/

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.BalancedRateWindows TwoTapes.ReplyCutResource

/-- At the actual selected old ordinal, the post-move reference
scan of the whole original input converts to the exact selected truth,
using its selected real pop on every store. -/
theorem original_paper_virtual_canonical_selected_truth
    {κ half H r N : Nat} {Γ : Type} [DecidableEq Γ]
    (encode : Bool → Γ) (distinct : encode false ≠ encode true) (dummy blank : Γ)
    (T unit : Nat) (unitPos : 0 < unit) (hb : 0 < 2 * half) (swing : H * r ≤ 2 * half)
    (leafDiv : 64 ∣ 4 * ((2 * half) * unit))
    (queryWidth : (2 * half) ^ H * (4 * ((2 * half) * unit)) = N)
    (timeFits : N+N ≤ T)
    (sample : LabelTreeSample half (Fin κ → Fin r) H) (words : Fin κ → Fin N → Bool)
    (coins : CoinTable)
    (v : Parent (2 * half) H) (j : Fin (2 * half))
    (k : Fin (childWidth (2 * half) H (4 * ((2 * half) * unit)) v.1 / 64)) :
    let q := (2 * half) * unit
    let width := childWidth (2 * half) H (4 * q) v.1
    let lo := parentStart (2 * half) H (4 * q) N v + j.val * width
    let d := trailingSelectedAbsoluteOrdinal lo q (width / 64) k
    let query := sourceLeafCommand (samplePopTable unit sample) N (4 * q)
    let source := paperBinaryStoreCommands N T words query
    ∃ command : StoreTuple κ, ∃ report : Fin κ → Γ,
      source d = some command ∧
      (decode (originalVirtualStoreMachine encode dummy) source coins (d+1)
        (originalVirtualStoreBlank (κ := κ) blank)).bind (fun out => scannedSymbols out.1) =
          some report ∧
      originalVirtualStoreReportReply encode command report =
        sourceTrueSelectedTuple q (width / 64) query N lo (fun i => List.ofFn (words i)) k := by
  intro q width lo d query source
  let leaf := locationLeadingLeaves (actualRateParentLocation half H hb v) +
    j.val * (2 * half) ^ rateChildDepth v
  have qPos : 0 < q := Nat.mul_pos hb unitPos
  have extent : (4 * q) * (2 * half) ^ H = N :=
    (Nat.mul_comm _ _).trans queryWidth
  have leafPos : 0 < 4*q := Nat.mul_pos (by decide) qPos
  have Npos : 0 < N := by
    rw [← extent]
    exact Nat.mul_pos leafPos (Nat.pow_pos hb)
  have loBase : lo = N + leaf * (4*q) := by
    have relative := (actual_rate_parent_and_child_chronology half H (4*q) hb v j).2.1
    change leaf * (4*q) = parentStart (2*half) H (4*q) 0 v + j.val*width at relative
    rw [relative]
    simp only [lo, parentStart, Nat.zero_add, Nat.add_assoc]
  have relativeLo : lo - N = leaf * (4*q) := by rw [loBase, Nat.add_sub_cancel_left]
  have fits : lo - N + width ≤ N := by
    have good := actual_rate_child_end_fits_query (4*q) v j
    rw [queryWidth] at good
    have z := (actual_rate_parent_and_child_chronology half H (4*q) hb v j).2.1
    change leaf * (4*q) = parentStart (2*half) H (4*q) 0 v + j.val*width at z
    change parentStart (2*half) H (4*q) 0 v + j.val*width + width ≤ N at good
    rw [relativeLo, z]
    exact good
  let step := selectedStage q (width / 64) k
  have stepIn : step < width := by
    have strict := selectedStage_in_window q (width / 64) k
    have temporal := Nat.div_mul_le_self width 64
    change selectedStage q (width / 64) k < width
    omega
  have absolute : d = lo + step := rfl
  have loGe : N ≤ lo := by rw [loBase]; exact Nat.le_add_right _ _
  have dGe : N ≤ d := by omega
  have dIn : d < N+N := by omega
  have inside : d < T := Nat.lt_of_lt_of_le dIn timeFits
  have cut : d - N = lo - N + step := by omega
  have natMin : min (d-N) N = d-N := Nat.min_eq_left (by omega)
  have trueIndex : N + (lo - N + step) = d := by omega
  obtain ⟨old, next, command, report, rows, observedPrefix, commandAt, actualStep,
    observedNext, scan, converted⟩ :=
    original_paper_virtual_canonical_single_report encode distinct dummy blank T unit sample words coins
      Npos leafPos extent swing d inside
  have queryCommand : command = queryStoreTuple (query d) := by
    have chosen : source d = some (queryStoreTuple (query d)) := by
      simp only [source, paperBinaryStoreCommands, ite_eq_left inside,
        dite_eq_right (Nat.not_lt.mpr dGe), ite_eq_left dIn]
    exact Option.some.inj (commandAt.symm.trans chosen)
  refine ⟨command, report, commandAt, ?_, ?_⟩
  · rw [observedNext]
    exact scan
  · rw [converted]
    funext i
    obtain ⟨_, _, _offset, _, _, selected⟩ :=
      trailing_original_actual_selected_window_offsets unit unitPos hb swing leafDiv queryWidth
        sample words v j i
    obtain ⟨bit, _, realBit, selectedValue⟩ := selected k
    have popAbsolute : query d i = .pop := by
      by_cases doesPop : query d i = .pop
      · exact doesPop
      · have noneReply : trueStagePopBit query i N (List.ofFn (words i)) (lo-N+step) = none := by
          simp only [trueStagePopBit, trueIndex, ite_eq_right doesPop]
        have impossible : (none : Option Bool) = some bit := noneReply.symm.trans realBit
        cases impossible
    have realBitHere : trueStagePopBit query i N (List.ofFn (words i)) (lo-N+step) = some bit := realBit
    have tested : query (N + (lo-N+step)) i = .pop :=
      (congrArg (fun pos : Nat => query pos i) trueIndex).trans popAbsolute
    have popReadsHead :
        trueStagePopBit query i N (List.ofFn (words i)) (lo-N+step) =
          (logicalQueryStack query i N (List.ofFn (words i)) (lo-N+step)).head? := by
      unfold trueStagePopBit
      exact ite_eq_left tested
    have head : (logicalQueryStack query i N (List.ofFn (words i)) (lo-N+step)).head? = some bit :=
      popReadsHead.symm.trans realBitHere
    have actualStack : originalPaperWordStackAt words query i d =
        logicalQueryStack query i N (List.ofFn (words i)) (lo-N+step) := by
      simp only [originalPaperWordStackAt, ite_eq_right (Nat.not_lt.mpr dGe)]
      rw [natMin, cut]
    have isPop : command i = .pop := by
      rw [queryCommand]
      simp only [queryStoreTuple, popAbsolute, queryStoreOp]
    have actualHead : (originalPaperWordStackAt words query i d).head? = some bit :=
      (congrArg (fun xs : List Bool => xs.head?) actualStack).trans head
    have selectedHere : sourceTrueSelectedTuple q (width / 64) query N lo
        (fun a => List.ofFn (words a)) k i = bit := selectedValue
    change originalVirtualStoreLogicalReply (command i) (originalPaperWordStackAt words query i d) =
      sourceTrueSelectedTuple q (width / 64) query N lo (fun a => List.ofFn (words a)) k i
    calc
      _ = (originalPaperWordStackAt words query i d).head?.getD false :=
        congrArg (fun op : StoreOp => originalVirtualStoreLogicalReply op
          (originalPaperWordStackAt words query i d)) isPop
      _ = bit := congrArg (fun o : Option Bool => o.getD false) actualHead
      _ = _ := selectedHere.symm

end TwoTapes.TrailingInput
