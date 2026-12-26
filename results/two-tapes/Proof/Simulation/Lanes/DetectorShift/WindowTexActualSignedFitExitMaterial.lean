module
public import WindowTexActualVirtualExitRelationMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The original signed W record: coordinate i is relative to
the current predicted center, with physical orientation determined
by the lane's actual stored sign. The chart is a proposition
about the reached physical cells and a genuine virtual record. -/
def texActualSignedWindowColumnMaterial {k : Nat}
    (center : Fin k→Int) (reverse : Fin k→Bool) (m i : Nat) (j : Fin k) : Int :=
  if reverse j then center j+((3*m:Nat):Int)-(i:Int)
  else center j+(i:Int)-((3*m:Nat):Int)

def texActualSignedShiftedCenterMaterial {k : Nat}
    (center : Fin k→Int) (reverse : Fin k→Bool)
    (used : Fin k→Nat) (j : Fin k) : Int :=
  if reverse j then center j-(used j:Int) else center j+(used j:Int)

def TexActualSignedWindowChartMaterial {q a b k g : Nat}
    (W : Int) (m : Nat) (center : Fin k→Int) (reverse : Fin k→Bool)
    (readData : Fin b→Fin k→Fin g) (readMark : Fin b→Fin k→Bool)
    (cfg : Configuration q a b) (v : TexActualVirtualRecordMaterial k g) : Prop :=
  ∀ i≤6*m,∀ j : Fin k,
    readData (cfg.tapeB (W+Int.ofNat i)) j=v.data j (texActualSignedWindowColumnMaterial center reverse m i j) ∧
    readMark (cfg.tapeB (W+Int.ofNat i)) j=decide
      (texActualSignedWindowColumnMaterial center reverse m i j=v.head j)

/-- Within the actual twice-width head tube, a genuine virtual
head selects exactly one physical W column, in either sign. -/
theorem texActualSignedWindowHeadIndexMaterial {k : Nat}
    (center head : Fin k→Int) (reverse : Fin k→Bool)
    (m : Nat) (j : Fin k)
    (bound : center j-((2*m:Nat):Int)≤head j ∧ head j≤center j+((2*m:Nat):Int)) :
    ∃ i : Nat,i≤6*m ∧ texActualSignedWindowColumnMaterial center reverse m i j=head j ∧
      ∀ t : Nat,texActualSignedWindowColumnMaterial center reverse m t j=head j ↔ t=i := by
  let offset : Int := if reverse j then center j-head j+((3*m:Nat):Int)
    else head j-center j+((3*m:Nat):Int)
  have range : 0≤offset ∧ offset≤((6*m:Nat):Int) := by
    unfold offset
    cases sign : reverse j <;> simp <;> omega
  let i := offset.toNat
  have cast : (i:Int)=offset := Int.toNat_of_nonneg range.1
  have boundCast : (i:Int)≤((6*m:Nat):Int) := by
    rw [cast]
    exact range.2
  have cap : i≤6*m := Int.ofNat_le.mp boundCast
  have physical : texActualSignedWindowColumnMaterial center reverse m i j=head j := by
    unfold texActualSignedWindowColumnMaterial
    rw [cast]
    unfold offset
    cases sign : reverse j with
    | false =>
      simp
      omega
    | true => simp
  refine ⟨i,cap,physical,?_⟩
  intro t
  constructor
  · intro atHead
    have eq := atHead.trans physical.symm
    unfold texActualSignedWindowColumnMaterial at eq
    have castEq : (t:Int)=(i:Int) := by
      cases sign : reverse j <;> simp [sign] at eq <;> omega
    exact Int.ofNat_inj.mp castEq
  · intro same
    rw [same]
    exact physical

/-- The measured physical inclusive boundary interval is exactly
the true next-center fit, not a predicted head location. -/
theorem texActualSignedFitIntervalMaterial {k : Nat}
    (center head : Fin k→Int) (reverse : Fin k→Bool) (used : Fin k→Nat)
    (m index : Nat) (j : Fin k)
    (atHead : texActualSignedWindowColumnMaterial center reverse m index j=head j) :
    (2*m+used j≤index ∧ index≤4*m+used j) ↔
      (texActualSignedShiftedCenterMaterial center reverse used j-Int.ofNat m≤head j ∧
        head j≤texActualSignedShiftedCenterMaterial center reverse used j+Int.ofNat m) := by
  unfold texActualSignedShiftedCenterMaterial
  change (2*m+used j≤index ∧ index≤4*m+used j) ↔
    ((if reverse j then center j-(used j:Int) else center j+(used j:Int))-(m:Int)≤head j ∧
     head j≤(if reverse j then center j-(used j:Int) else center j+(used j:Int))+(m:Int))
  unfold texActualSignedWindowColumnMaterial at atHead
  cases sign : reverse j <;> simp [sign] at atHead ⊢ <;> omega

/-- Bind the physical W mark index to the actual strict child's
new native virtual exit. The *same* original source interval and
actual report events are supplied by that exit relation. The
restored chart must be established by the real physical return
and retained-window rows; it is not inferred from a ghost trace. -/
theorem texActualSignedFitIndicesOfExitMaterial {q a b k g : Nat}
    (source : CommandSchedule (OriginalPaperParallelAction k (Fin g)))
    (m cursor : Nat) (D0 W : Int) (center : Fin k→Int)
    (reverse : Fin k→Bool) (used : Fin k→Nat)
    (readData : Fin b→Fin k→Fin g) (readMark : Fin b→Fin k→Bool)
    (child finish restored : Configuration q a b)
    (entry out : TexActualVirtualRecordMaterial k g)
    (rows : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g)))
    (exit : TexActualVirtualExitMaterial source m cursor D0 readData readMark child finish entry out rows)
    (oldFit : ∀ j,center j-Int.ofNat m≤entry.head j ∧ entry.head j≤center j+Int.ofNat m)
    (chart : TexActualSignedWindowChartMaterial W m center reverse readData readMark restored out) :
    ∃ head : Fin k→Nat,(∀ j,head j≤6*m) ∧
      (∀ j i,i ≤ 6*m → readMark (restored.tapeB (W+Int.ofNat i)) j=decide (i=head j)) ∧
      (∀ j,(2*m+used j≤head j ∧ head j≤4*m+used j) ↔
        (texActualSignedShiftedCenterMaterial center reverse used j-Int.ofNat m≤out.head j ∧
          out.head j≤texActualSignedShiftedCenterMaterial center reverse used j+Int.ofNat m)) := by
  classical
  obtain ⟨reports,actual,_events,_entryChart,_exitChart⟩ := exit
  have moves := (texActualVirtualRunLengthAndHeadEnvelope source m cursor entry out reports actual).2
  have tube (j : Fin k) : center j-((2*m:Nat):Int)≤out.head j ∧
      out.head j≤center j+((2*m:Nat):Int) := by
    have a := oldFit j
    have b := moves j
    change center j-(m:Int)≤entry.head j ∧ entry.head j≤center j+(m:Int) at a
    change entry.head j-(m:Int)≤out.head j ∧ out.head j≤entry.head j+(m:Int) at b
    omega
  have index (j : Fin k) := texActualSignedWindowHeadIndexMaterial center out.head reverse m j (tube j)
  let head : Fin k→Nat := fun j=>Classical.choose (index j)
  have cap (j : Fin k) : head j≤6*m := (Classical.choose_spec (index j)).1
  have atHead (j : Fin k) : texActualSignedWindowColumnMaterial center reverse m (head j) j=out.head j :=
    (Classical.choose_spec (index j)).2.1
  have unique (j : Fin k) (i : Nat) : texActualSignedWindowColumnMaterial center reverse m i j=out.head j ↔ i=head j :=
    (Classical.choose_spec (index j)).2.2 i
  refine ⟨head,cap,?_,?_⟩
  · intro j i hi
    exact (chart i hi j).2.trans (decide_eq_decide.mpr (unique j i))
  · intro j
    exact texActualSignedFitIntervalMaterial center out.head reverse used m (head j) j (atHead j)

end TwoTapes.Physical.Preparation
