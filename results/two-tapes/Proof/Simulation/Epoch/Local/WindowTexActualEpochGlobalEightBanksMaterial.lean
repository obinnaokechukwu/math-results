module

public import WindowTexActualEpochStaticBankRangesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texActualEpochGlobalExtraMaterial (opening closing : Nat) : Nat :=
  24+opening+closing+12+4+2+3+2

/-- Actual local phase tables, each typed on the same fixed full
physical carrier and sharing the real logical record field. -/
structure TexActualEpochGlobalPhaseTablesMaterial (a b opening closing : Nat) where
  unitOpen : Table 12 a b
  unitClose : Table 12 a b
  positiveOpen : Table opening a b
  positiveOpenEntry : Fin opening
  positiveOpenExit : Fin opening
  positiveClose : Table closing a b
  positiveCloseEntry : Fin closing
  positiveCloseExit : Fin closing
  growRuler : Table 12 a b
  growHeader : Table 4 a b
  headerForward : Table 2 a b
  author : Table 3 a b

/-- Allocate each epoch bank exactly once. Both selectors are
the final two numeric modes. All terminal interbank edges are
literal paid stationary rows. -/
def texActualEpochGlobalBanksMaterial {q a b opening closing : Nat}
    (T : TexActualEpochGlobalPhaseTablesMaterial a b opening closing) :
    List (TexActualEpochStaticBankMaterial q (texActualEpochGlobalExtraMaterial opening closing) a b) :=
  let E := texActualEpochGlobalExtraMaterial opening closing
  let addr (n : Nat) (h : n<E) : Fin (q+E) := phaseSpliceNewMode q ⟨n,h⟩
  [⟨12,0,by dsimp [E,texActualEpochGlobalExtraMaterial]; omega,T.unitOpen,0,11,
      addr (24+opening+closing+12+4+2) (by dsimp [E,texActualEpochGlobalExtraMaterial]; omega)⟩,
   ⟨12,12,by dsimp [E,texActualEpochGlobalExtraMaterial]; omega,T.unitClose,0,11,
      addr (24+opening+closing) (by dsimp [E,texActualEpochGlobalExtraMaterial]; omega)⟩,
   ⟨opening,24,by dsimp [E,texActualEpochGlobalExtraMaterial]; omega,T.positiveOpen,T.positiveOpenEntry,T.positiveOpenExit,
      addr (24+opening+closing+12) (by dsimp [E,texActualEpochGlobalExtraMaterial]; omega)⟩,
   ⟨closing,24+opening,by dsimp [E,texActualEpochGlobalExtraMaterial]; omega,T.positiveClose,T.positiveCloseEntry,T.positiveCloseExit,
      addr (24+opening+closing) (by dsimp [E,texActualEpochGlobalExtraMaterial]; omega)⟩,
   ⟨12,24+opening+closing,by dsimp [E,texActualEpochGlobalExtraMaterial]; omega,T.growRuler,0,11,
      addr (24+T.positiveOpenEntry.val) (by have := T.positiveOpenEntry.isLt; dsimp [E,texActualEpochGlobalExtraMaterial]; omega)⟩,
   ⟨4,24+opening+closing+12,by dsimp [E,texActualEpochGlobalExtraMaterial]; omega,T.growHeader,0,3,
      addr (24+opening+closing+12+4+2) (by dsimp [E,texActualEpochGlobalExtraMaterial]; omega)⟩,
   ⟨2,24+opening+closing+12+4,by dsimp [E,texActualEpochGlobalExtraMaterial]; omega,T.headerForward,0,1,
      addr (24+opening+T.positiveCloseEntry.val) (by have := T.positiveCloseEntry.isLt; dsimp [E,texActualEpochGlobalExtraMaterial]; omega)⟩,
   ⟨3,24+opening+closing+12+4+2,by dsimp [E,texActualEpochGlobalExtraMaterial]; omega,T.author,0,2,
      addr (24+opening+closing+12+4+2+3+1) (by dsimp [E,texActualEpochGlobalExtraMaterial]; omega)⟩]

theorem texActualEpochGlobalBanksDisjointMaterial {q a b opening closing : Nat}
    (T : TexActualEpochGlobalPhaseTablesMaterial a b opening closing) :
    TexActualEpochBankRangesDisjointMaterial (texActualEpochGlobalBanksMaterial (q := q) T) := by
  unfold TexActualEpochBankRangesDisjointMaterial texActualEpochGlobalBanksMaterial
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)))))))
  · intro D mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h <;> subst D <;> left <;> dsimp only <;> omega
  · intro D mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h <;> subst D <;> left <;> dsimp only <;> omega
  · intro D mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h <;> subst D <;> left <;> dsimp only <;> omega
  · intro D mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h <;> subst D <;> left <;> dsimp only <;> omega
  · intro D mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h <;> subst D <;> left <;> dsimp only <;> omega
  · intro D mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h <;> subst D <;> left <;> dsimp only <;> omega
  · intro D mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    subst D
    left
    dsimp only
    omega
  · intro D mem
    cases mem

/-- Every numeric address in the added region is in one fixed bank
or is precisely one of the two actual selector modes. Thus the
selector fallback cannot be used at any other epoch address. -/
theorem texActualEpochGlobalAddressCoveredMaterial {q a b opening closing : Nat}
    (T : TexActualEpochGlobalPhaseTablesMaterial a b opening closing)
    (z : Fin (texActualEpochGlobalExtraMaterial opening closing)) :
    (∃ D∈texActualEpochGlobalBanksMaterial (q := q) T,D.offset≤z.val ∧ z.val<D.offset+D.size) ∨
    z.val=24+opening+closing+12+4+2+3 ∨
    z.val=24+opening+closing+12+4+2+3+1 := by
  let banks := texActualEpochGlobalBanksMaterial (q := q) T
  have len : banks.length=8 := rfl
  have range := z.isLt
  unfold texActualEpochGlobalExtraMaterial at range
  by_cases h0 : z.val<12
  · left; exact ⟨banks[0]'(by omega),List.getElem_mem (l := banks) (n := 0) (by omega),by change 0≤z.val ∧ z.val<12; omega⟩
  · by_cases h1 : z.val<24
    · left; exact ⟨banks[1]'(by omega),List.getElem_mem (l := banks) (n := 1) (by omega),by change 12≤z.val ∧ z.val<12+12; omega⟩
    · by_cases h2 : z.val<24+opening
      · left; exact ⟨banks[2]'(by omega),List.getElem_mem (l := banks) (n := 2) (by omega),by change 24≤z.val ∧ z.val<24+opening; omega⟩
      · by_cases h3 : z.val<24+opening+closing
        · left; exact ⟨banks[3]'(by omega),List.getElem_mem (l := banks) (n := 3) (by omega),by change 24+opening≤z.val ∧ z.val<24+opening+closing; omega⟩
        · by_cases h4 : z.val<24+opening+closing+12
          · left; exact ⟨banks[4]'(by omega),List.getElem_mem (l := banks) (n := 4) (by omega),by change 24+opening+closing≤z.val ∧ z.val<24+opening+closing+12; omega⟩
          · by_cases h5 : z.val<24+opening+closing+12+4
            · left; exact ⟨banks[5]'(by omega),List.getElem_mem (l := banks) (n := 5) (by omega),by change 24+opening+closing+12≤z.val ∧ z.val<24+opening+closing+12+4; omega⟩
            · by_cases h6 : z.val<24+opening+closing+12+4+2
              · left; exact ⟨banks[6]'(by omega),List.getElem_mem (l := banks) (n := 6) (by omega),by change 24+opening+closing+12+4≤z.val ∧ z.val<24+opening+closing+12+4+2; omega⟩
              · by_cases h7 : z.val<24+opening+closing+12+4+2+3
                · left; exact ⟨banks[7]'(by omega),List.getElem_mem (l := banks) (n := 7) (by omega),by change 24+opening+closing+12+4+2≤z.val ∧ z.val<24+opening+closing+12+4+2+3; omega⟩
                · right; omega

end TwoTapes.Physical.Preparation
