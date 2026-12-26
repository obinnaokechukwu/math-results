module
public import SharpSparseBases.AlgorithmMachineDenseRowSource
public import SharpSparseBases.AlgorithmMachineWordNonzero
public import SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic

/-! Exact good-row guard from the actual trimmed dense incidence, with
all original bits preserved by the physical nonzero scan. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridGoodRowsGuard
open Turing ConditionalTM2
variable {d R N:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
  {b:Fin d→ℕ} {F:Finset (GridCell (Fin R) (Fin N) Z)} {g:GridDraw Z b}

theorem dense_any (I:Fin R→Finset (Fin N)):
    (DenseRowRead.dense I).any id=true ↔ ∃ x,(I x).Nonempty:=by
  rw [List.any_eq_true]
  simp only [id_eq]
  constructor
  · rintro ⟨a,ha,ha'⟩
    subst a
    obtain ⟨row,hr,hy⟩:=List.mem_flatten.mp ha
    obtain ⟨x,rfl⟩:=List.mem_ofFn.mp hr
    obtain ⟨y,hy⟩:=List.mem_ofFn.mp hy
    exact ⟨x,y,of_decide_eq_true hy⟩
  · rintro ⟨x,y,hy⟩
    refine ⟨true,List.mem_flatten.mpr ⟨DenseRowRead.rowBits (I x),List.mem_ofFn.mpr ⟨x,rfl⟩,?_⟩,rfl⟩
    exact List.mem_ofFn.mpr ⟨y,by simp [hy]⟩

omit [∀i,Fintype (Z i)] in
theorem trimmed_row (S:RetainedGrid F g) (T0:ℕ) (hT:0<T0) (x:Fin R):
    (GridRowColumns (trimGrid S (siteOrder b N) T0) x).Nonempty ↔ x∈goodRows S T0:=by
  have ht:=trimGrid_exact S (siteOrder b N) (siteOrder_complete b N) (siteOrder_nodup b N) T0
  unfold GridRowColumns
  rw [Finset.image_nonempty]
  constructor
  · intro h
    by_contra hx
    rw [ht.2 x hx] at h
    simp at h
  · intro hx
    apply Finset.card_pos.mp
    rw [ht.1 x hx]
    exact hT

omit [∀i,Fintype (Z i)] in
theorem exact_guard (S:RetainedGrid F g) (T0:ℕ) (hT:0<T0):
    (DenseRowRead.dense (GridRowColumns (trimGrid S (siteOrder b N) T0))).any id=
      decide (goodRows S T0).Nonempty:=by
  apply Bool.eq_iff_iff.mpr
  rw [dense_any,decide_eq_true_eq]
  exact exists_congr fun x=>trimmed_row S T0 hT x

omit [∀i,Fintype (Z i)] in
theorem encoded_source (S:RetainedGrid F g) (T0:ℕ) (hT:0<T0) (r:WordNonzero.Register):
    let I:=DenseRowRead.dense (GridRowColumns (trimGrid S (siteOrder b N) T0))
    Ticks (TM2.step WordNonzero.machine) (2*I.length+3)
      (WordNonzero.cfg (some (.scan false)) r I [])
      (WordNonzero.cfg none (some (decide (goodRows S T0).Nonempty)) I []) :=by
  dsimp only
  simpa only [exact_guard S T0 hT] using WordNonzero.encoded (DenseRowRead.dense (GridRowColumns (trimGrid S (siteOrder b N) T0))) r

end SharpSparseBases.Algorithm.Binary.GridGoodRowsGuard
