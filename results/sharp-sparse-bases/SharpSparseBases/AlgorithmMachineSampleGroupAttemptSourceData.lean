module
public import SharpSparseBases.AlgorithmMachineSampleGroupAttemptGroupView
public import SharpSparseBases.AlgorithmMachineSampleClassParkTape
public import SharpSparseBases.AlgorithmMachineGridNumericSourceBounds
public import SharpSparseBases.AlgorithmMachineGridClassAlias
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
open scoped BigOperators
open Turing StackLinker CountedStackCompiler
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
noncomputable section
variable {d R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def sourceData (Lims:GridCandidateMaster.Limits b z R N (a d)) (rz:∀i,Z i≃Fin (z i))
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C)) (globalN A v:ℕ):Data d:=
  ⟨LocalGridLookup.rad d R N z,b,Lims.w,globalN,A,v,C,remaining.card,rawRequests rz inc,Bitmap.mask remaining⟩
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem source_reverse_rad (rz:∀i,Z i≃Fin (z i)):
    reverseRad (LocalGridLookup.rad d R N z)=ClassGridDenseAxes.rad R N z:=by
  rw [class_rad_eq rz,GridChosenProvision.size_rad rz];rfl
omit [∀i,Fintype (Z i)] in
theorem source_address_valid (rz:∀i,Z i≃Fin (z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)):
    ∀q∈rawRequests rz inc,∀c∈q,∀j∈c,j<(List.ofFn (reverseRad (LocalGridLookup.rad d R N z))).sum:=by
  have hw:CellAddressRecount.width (by omega : 0<d+2) (sizes rz (R:=R) (N:=N))=
      (List.ofFn (reverseRad (LocalGridLookup.rad d R N z))).sum:=by
    unfold CellAddressRecount.width
    rw [CellAddressWriter.totalWidth]
    simp only [List.drop_zero,Nat.zero_add]
    unfold reverseRad
    rw [GridChosenProvision.size_rad rz,ClassGridDenseAxes.ofFn_rev,List.sum_reverse]
  rw [←hw]
  exact rawRequests_valid rz inc
theorem class_data_exact (rz:∀i,Z i≃Fin (z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C)) (v:ℕ)
    (hinc:∀c x,x∈inc c↔x∈E c) (hr:∀i,0<LocalGridLookup.rad d R N z i):
    ClassDense.denseTable (reverseRad (LocalGridLookup.rad d R N z)) (Bitmap.mask remaining) (rawRequests rz inc) v=
      LocalDense.table (classPredicate rz (dyadicClass (restrictRemaining E remaining) v)) (List.ofFn (sizes rz (R:=R) (N:=N))):=by
  rw [source_reverse_rad rz]
  apply class_dense_word rz _ E inc hinc remaining v
  rw [←source_reverse_rad rz]
  exact fun i=>hr i.rev
theorem class_flag_exact (rz:∀i,Z i≃Fin (z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C)) (v:ℕ)
    (hinc:∀c x,x∈inc c↔x∈E c) (hr:∀i,0<LocalGridLookup.rad d R N z i):
    (ClassDense.denseTable (reverseRad (LocalGridLookup.rad d R N z)) (Bitmap.mask remaining) (rawRequests rz inc) v).any id=
      decide (dyadicClass (restrictRemaining E remaining) v).Nonempty:=by
  rw [class_data_exact rz E inc remaining v hinc hr,GridChosenProvision.size_rad rz,LocalGridLookup.rad_list]
  exact SampleClassGuard.dense_nonempty rz _
theorem source_shape_bound (D:Data d) (W:ℕ) (hrad:∀i,D.rad i≤W) (hb:∀i,D.b i≤W) (hr:D.r≤W):
    ∀j,(D.shape j).length≤W:=by
  intro j;cases j <;> simpa [Data.shape,Data.src,rawWords] using (by first | exact hrad _ | exact hb _ | exact hr)
theorem actual_group_words (Lims:GridCandidateMaster.Limits b z R N (a d)) (rz:∀i,Z i≃Fin (z i))
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (remaining:Finset (Fin C)) (globalN A v:ℕ) (hinc:∀c x,x∈inc c↔x∈E c)
    (hrad:∀i,0<LocalGridLookup.rad d R N z i)
    (hB:Lims.B=GridPrep.sampleB b remaining.card globalN)
    (hRT:Lims.RT=GridPrep.sampleRT b R remaining.card):
    let D:=sourceData Lims rz inc remaining globalN A v
    let inc':=PivotRestrictRequests.restrictIncidence inc remaining
    groupWords D (Recount.recountWire (rawRequests rz inc'))=
      WeightedGroupProvision.rawSource Lims rz (dyadicClass (restrictRemaining E remaining) v) inc'
        (WeightedGroup.quota b remaining.card A v) remaining.card (2^v):=by
  intro D inc'
  funext j
  cases j with
  | B=>rw [groupWords,WeightedGroupProvision.rawSource,hB];rfl
  | RT=>rw [groupWords,WeightedGroupProvision.rawSource,hRT];rfl
  | dense=>exact class_data_exact rz E inc remaining v hinc hrad
  | _=>rfl
end
end SharpSparseBases.Algorithm.Binary.SampleGroupAttempt
