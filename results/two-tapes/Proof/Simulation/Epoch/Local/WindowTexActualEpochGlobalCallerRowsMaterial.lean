module
public import WindowTexActualEpochGlobalEightBanksMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- A fallback row is used only outside every mounted bank. This is
the actual disjoint range test, not an assumption about active states. -/
theorem texActualEpochStaticBankListFutureOutsideMaterial {q extra a b : Nat}
    (banks : List (TexActualEpochStaticBankMaterial q extra a b))
    (fallback : Fin extra→Fin a→Fin b→Instruction (q+extra) a b)
    (z : Fin extra) (x : Fin a) (y : Fin b)
    (outside : ∀ D∈banks,¬(D.offset≤z.val ∧ z.val<D.offset+D.size)) :
    texActualEpochStaticBankListFutureMaterial banks fallback z x y=fallback z x y := by
  induction banks with
  | nil => rfl
  | cons D ds ih =>
    unfold texActualEpochStaticBankListFutureMaterial texActualEpochStaticBankFutureMaterial
    rw [dite_eq_right (outside D (List.mem_cons_self))]
    exact ih (fun E h=>outside E (List.mem_cons_of_mem _ h))

def texActualEpochGlobalCloseModeMaterial (q opening closing : Nat) : Fin (q+texActualEpochGlobalExtraMaterial opening closing) :=
  phaseSpliceNewMode q ⟨24+opening+closing+12+4+2+3,by unfold texActualEpochGlobalExtraMaterial; omega⟩

def texActualEpochGlobalLaunchModeMaterial (q opening closing : Nat) : Fin (q+texActualEpochGlobalExtraMaterial opening closing) :=
  phaseSpliceNewMode q ⟨24+opening+closing+12+4+2+3+1,by unfold texActualEpochGlobalExtraMaterial; omega⟩

def texActualEpochGlobalHeaderForwardModeMaterial (q opening closing : Nat) : Fin (q+texActualEpochGlobalExtraMaterial opening closing) :=
  phaseSpliceNewMode q ⟨24+opening+closing+12+4,by unfold texActualEpochGlobalExtraMaterial; omega⟩

def texActualEpochGlobalUnitCloseModeMaterial (q opening closing : Nat) : Fin (q+texActualEpochGlobalExtraMaterial opening closing) :=
  phaseSpliceNewMode q ⟨12,by unfold texActualEpochGlobalExtraMaterial; omega⟩

/-- Generic raw carrier form of the one fixed epoch extension.
The caller projection is a literal decoded field of the already
chosen physical carrier. Banks/ranges are unchanged, and no raw
alphabet or old control is rewrapped at child depth. -/
def texActualEpochGlobalCallerTableMaterial {q a b opening closing : Nat}
    (old : Table q a b) (caller : Fin b→Fin 4) (token : Fin b→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial a b opening closing)
    (oldPeek oldRootEntry oldZero : Fin q) :
    Table (q+texActualEpochGlobalExtraMaterial opening closing) a b :=
  let E := texActualEpochGlobalExtraMaterial opening closing
  let close := texActualEpochGlobalCloseModeMaterial q opening closing
  let fallback (z : Fin E) (x : Fin a) (y : Fin b) : Instruction (q+E) a b :=
    if z.val=24+opening+closing+12+4+2+3 then
      ⟨if token y then texActualEpochGlobalHeaderForwardModeMaterial q opening closing
        else texActualEpochGlobalUnitCloseModeMaterial q opening closing,x,y,.stay,.stay⟩
    else ⟨if token y then phaseSpliceOldMode E oldRootEntry
          else phaseSpliceOldMode E oldZero,x,y,.stay,.stay⟩
  let expanded := texActualStaticContinuationMaterial old
    (texActualEpochStaticBankListFutureMaterial (texActualEpochGlobalBanksMaterial (q:=q) T) fallback)
  fun mode x y=> if mode=phaseSpliceOldMode E oldPeek ∧ caller y=0 then
    ⟨close,x,y,.stay,.right⟩ else expanded mode x y

/-- All genuine old frame instructions are unchanged except the
actual explicit root-return row at its shared old peek. -/
theorem texActualEpochGlobalCallerOldRowMaterial {q a b opening closing : Nat}
    (old : Table q a b) (caller : Fin b→Fin 4) (token : Fin b→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial a b opening closing)
    (oldPeek oldRootEntry oldZero i : Fin q) (x : Fin a) (y : Fin b)
    (safe : i≠oldPeek ∨ caller y≠0) :
    let E := texActualEpochGlobalExtraMaterial opening closing
    let row := old i x y
    texActualEpochGlobalCallerTableMaterial old caller token T oldPeek oldRootEntry oldZero
      (phaseSpliceOldMode E i) x y=
      ⟨phaseSpliceOldMode E row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro E row
  have safe' : ¬ (phaseSpliceOldMode E i = phaseSpliceOldMode E oldPeek ∧ caller y=0) := by
    intro h
    rcases safe with ne|ne
    · have v := congrArg (fun z : Fin (q+E)=>z.val) h.1
      exact ne (Fin.ext v)
    · exact ne h.2
  unfold texActualEpochGlobalCallerTableMaterial
  rw [ite_eq_right safe']
  exact texActualStaticContinuationOldRowMaterial old _ i x y

theorem texActualEpochGlobalCallerActualSelectorRowsMaterial {q a b opening closing : Nat}
    (old : Table q a b) (caller : Fin b→Fin 4) (token : Fin b→Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial a b opening closing)
    (oldPeek oldRootEntry oldZero : Fin q)
    (x : Fin a) (y : Fin b) :
    let E := texActualEpochGlobalExtraMaterial opening closing
    let S := texActualEpochGlobalCallerTableMaterial old caller token T oldPeek oldRootEntry oldZero
    S (texActualEpochGlobalCloseModeMaterial q opening closing) x y=
      ⟨if token y then texActualEpochGlobalHeaderForwardModeMaterial q opening closing
        else texActualEpochGlobalUnitCloseModeMaterial q opening closing,x,y,.stay,.stay⟩ ∧
    S (texActualEpochGlobalLaunchModeMaterial q opening closing) x y=
      ⟨if token y then phaseSpliceOldMode E oldRootEntry
        else phaseSpliceOldMode E oldZero,x,y,.stay,.stay⟩ := by
  intro E S
  let z0 : Fin E := ⟨24+opening+closing+12+4+2+3,by unfold E texActualEpochGlobalExtraMaterial; omega⟩
  let z1 : Fin E := ⟨24+opening+closing+12+4+2+3+1,by unfold E texActualEpochGlobalExtraMaterial; omega⟩
  have outside (z : Fin E) (hz : 24+opening+closing+12+4+2+3≤z.val) :
      ∀ D∈texActualEpochGlobalBanksMaterial (q:=q) T,¬(D.offset≤z.val ∧ z.val<D.offset+D.size) := by
    intro D hd
    unfold texActualEpochGlobalBanksMaterial at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with h|h|h|h|h|h|h|h <;> subst D <;> dsimp only <;> omega
  have away (z : Fin E) : phaseSpliceNewMode q z≠phaseSpliceOldMode E oldPeek := by
    intro eq
    have val := congrArg Fin.val eq
    change q+z.val=oldPeek.val at val
    have bound := oldPeek.isLt
    omega
  constructor
  · change S (phaseSpliceNewMode q z0) x y=_
    unfold S texActualEpochGlobalCallerTableMaterial
    rw [ite_eq_right (fun h=>away z0 h.1)]
    rw [texActualStaticContinuationNewRowMaterial]
    rw [texActualEpochStaticBankListFutureOutsideMaterial _ _ z0 x y (outside z0 (by dsimp [z0]; omega))]
    dsimp [z0,texActualEpochGlobalHeaderForwardModeMaterial,texActualEpochGlobalUnitCloseModeMaterial]
    rw [ite_eq_left rfl]
  · change S (phaseSpliceNewMode q z1) x y=_
    unfold S texActualEpochGlobalCallerTableMaterial
    rw [ite_eq_right (fun h=>away z1 h.1)]
    rw [texActualStaticContinuationNewRowMaterial]
    rw [texActualEpochStaticBankListFutureOutsideMaterial _ _ z1 x y (outside z1 (by dsimp [z1]; omega))]
    dsimp [z1]
    rw [ite_eq_right (by omega : ¬(24+opening+closing+12+4+2+3+1=24+opening+closing+12+4+2+3))]


/-- Exact literal root interception: only the old peek with authored code
zero enters the actual close selector, moving the B head right. -/
theorem texActualEpochGlobalCallerRootCodeZeroRowMaterial {q a b opening closing : Nat}
    (old : Table q a b) (caller : Fin b → Fin 4) (token : Fin b → Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial a b opening closing)
    (oldPeek oldRootEntry oldZero : Fin q) (x : Fin a) (y : Fin b)
    (h : caller y = 0) :
    texActualEpochGlobalCallerTableMaterial old caller token T oldPeek oldRootEntry oldZero
      (phaseSpliceOldMode (texActualEpochGlobalExtraMaterial opening closing) oldPeek) x y =
       ⟨texActualEpochGlobalCloseModeMaterial q opening closing,x,y,.stay,.right⟩ := by
  unfold texActualEpochGlobalCallerTableMaterial
  rw [ite_eq_left ⟨rfl,h⟩]

/-- No supplied trace: every actual phase bank row is selected by its
literal finite address, and its terminal is a real paid stationary row. -/
theorem texActualEpochGlobalCallerBankRawRowsMaterial {q a b opening closing : Nat}
    (old : Table q a b) (caller : Fin b → Fin 4) (token : Fin b → Bool)
    (T : TexActualEpochGlobalPhaseTablesMaterial a b opening closing)
    (oldPeek oldRootEntry oldZero : Fin q)
    (D : TexActualEpochStaticBankMaterial q (texActualEpochGlobalExtraMaterial opening closing) a b)
    (present : D ∈ texActualEpochGlobalBanksMaterial T) :
    let E := texActualEpochGlobalExtraMaterial opening closing
    let S := texActualEpochGlobalCallerTableMaterial old caller token T oldPeek oldRootEntry oldZero
    Function.Injective (texActualEpochStaticBankModeMaterial D) ∧
    (∀ i,texActualEpochStaticBankModeMaterial D i ≠ phaseSpliceOldMode E oldZero) ∧
    (∀ i x y,S (texActualEpochStaticBankModeMaterial D i) x y = texActualEpochStaticBankRowMaterial D i x y) ∧
    (∀ x y,S (texActualEpochStaticBankModeMaterial D D.terminal) x y = ⟨D.next,x,y,.stay,.stay⟩) := by
  intro E S
  have outside (i : Fin D.size) (j : Fin q) :
      texActualEpochStaticBankModeMaterial D i ≠ phaseSpliceOldMode E j := by
    intro eq
    have val := congrArg Fin.val eq
    rw [texActualEpochStaticBankModeValMaterial] at val
    change q+D.offset+i.val=j.val at val
    have bound := j.isLt
    omega
  have row (i : Fin D.size) (x : Fin a) (y : Fin b) :
      S (texActualEpochStaticBankModeMaterial D i) x y=texActualEpochStaticBankRowMaterial D i x y := by
    unfold S texActualEpochGlobalCallerTableMaterial
    rw [ite_eq_right (fun h=>outside i oldPeek h.1)]
    exact texActualEpochStaticBankGlobalExactRowMaterial old (texActualEpochGlobalBanksMaterial T) _
      (texActualEpochGlobalBanksDisjointMaterial T) D present i x y
  refine ⟨texActualEpochStaticBankModeInjectiveMaterial D,fun i=>outside i oldZero,row,?_⟩
  intro x y
  rw [row]
  exact ite_eq_left rfl

end TwoTapes.Physical.Preparation
