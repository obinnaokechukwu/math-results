module

public import DoubleCriticalV2.Cube.OccurrenceLayout
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Bool.Basic

@[expose] public section
namespace DoubleCritical.V2.Parity

open scoped BigOperators
open DoubleCritical.Cube

def bitXor (a b : Bool) : Bool := Bool.xor a b

theorem xor_right_cancel (a b : Bool) : bitXor (bitXor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem xor_left_cancel (a b c : Bool) (h : bitXor a c = bitXor b c) : a = b := by
  exact (xor_right_cancel a c).symm.trans ((congrArg (fun x => bitXor x c) h).trans
    (xor_right_cancel b c))

theorem xor_not_left (a b : Bool) : bitXor (!a) b = !(bitXor a b) := by
  cases a <;> cases b <;> rfl

theorem xor_not_right (a b : Bool) : bitXor a (!b) = !(bitXor a b) := by
  cases a <;> cases b <;> rfl

theorem bool_ne_eq_not (a b : Bool) (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

def flip {I : Type*} [DecidableEq I] (y : I → Bool) (q : I) : I → Bool :=
  fun i => if i=q then !y i else y i

def parity {I : Type*} [Fintype I] (y : I → Bool) : Bool :=
  decide ((∑ i, if y i then (1 : ℕ) else 0) % 2 = 1)

theorem parity_flip {I : Type*} [Fintype I] [DecidableEq I] (y : I → Bool) (q : I) :
    parity (flip y q) = !parity y := by
  let s : ℕ := ∑ i ∈ (Finset.univ : Finset I).erase q, if y i then (1 : ℕ) else 0
  have hs : (∑ i, if y i then (1 : ℕ) else 0) = s + (if y q then 1 else 0) :=
    (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ q)).symm
  have hsum : (∑ i, if flip y q i then (1 : ℕ) else 0) =
      s + (if !y q then 1 else 0) := by
    calc
      _ = (∑ i ∈ (Finset.univ : Finset I).erase q,
          if flip y q i then (1 : ℕ) else 0) + (if flip y q q then 1 else 0) :=
        (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ q)).symm
      _ = _ := by
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          simp [flip,(Finset.mem_erase.mp hi).1]
        · simp [flip]
  unfold parity
  rw [hs,hsum]
  cases y q
  · change decide ((s+1)%2 = 1) = !decide (s%2 = 1)
    have h : (s+1)%2 = 1 ↔ ¬ s%2 = 1 := by omega
    simp only [h,decide_not]
  · change decide (s%2 = 1) = !decide ((s+1)%2 = 1)
    have h : s%2 = 1 ↔ ¬ (s+1)%2 = 1 := by omega
    simp only [h,decide_not]

abbrev YIndex (j : ℕ) := Option (Fin j)
abbrev YWord (j : ℕ) := YIndex j → Bool

def colorOf {j : ℕ} (y : YWord j) : Bool :=
  bitXor (y none) (parity (fun i : Fin j => y (some i)))

theorem color_flip {j : ℕ} (y : YWord j) (q : YIndex j) :
    colorOf (flip y q) = !colorOf y := by
  cases q with
  | none =>
    have h : (fun i : Fin j => flip y none (some i)) = fun i => y (some i) := by
      funext i
      simp [flip]
    unfold colorOf
    rw [h]
    change bitXor (flip y none none) (parity (fun i : Fin j => y (some i))) = _
    simp only [flip]
    exact xor_not_left _ _
  | some q =>
    have h : (fun i : Fin j => flip y (some q) (some i)) =
        flip (fun i : Fin j => y (some i)) q := by
      funext i
      by_cases hi : i=q <;> simp [flip,hi]
    unfold colorOf
    rw [h,parity_flip]
    simpa [flip] using xor_not_right (y none) (parity (fun i : Fin j => y (some i)))

def cornerTail {j : ℕ} (code : Cell j) (z : Word j)
    (tail : {i : Fin j // code i = none} → Bool) : Word j :=
  fun i => if h : code i = none then tail ⟨i,h⟩
    else bitXor ((code i).getD false) (z i)

def forbiddenCorner {j : ℕ} (code : Cell j) (c : Bool) (z : Word j)
    (tail : {i : Fin j // code i = none} → Bool) : YWord j
  | none => bitXor c (parity (cornerTail code z tail))
  | some i => cornerTail code z tail i

theorem corner_color {j : ℕ} (code : Cell j) (c : Bool) (z : Word j)
    (tail : {i : Fin j // code i = none} → Bool) :
    colorOf (forbiddenCorner code c z tail) = c :=
  xor_right_cancel c (parity (cornerTail code z tail))

theorem corner_matches {j : ℕ} (code : Cell j) (c : Bool) (z : Word j)
    (tail : {i : Fin j // code i = none} → Bool) :
    Matches code (fun i => bitXor (forbiddenCorner code c z tail (some i)) (z i)) := by
  intro i b hb
  change bitXor (cornerTail code z tail i) (z i) = b
  simpa [cornerTail,hb] using xor_right_cancel b (z i)

theorem corner_tail {j : ℕ} (code : Cell j) (c : Bool) (z : Word j)
    (tail : {i : Fin j // code i = none} → Bool) (i : Fin j) (hi : code i = none) :
    forbiddenCorner code c z tail (some i) = tail ⟨i,hi⟩ := by
  simp [forbiddenCorner,cornerTail,hi]

/-- The frozen tail and z^c fix the unique forbidden y-corner. This is
a slice argument for any subcube code, in particular a prefix class. -/
theorem forbidden_corner_unique {j : ℕ} (code : Cell j) (c : Bool) (z : Word j)
    (tail : {i : Fin j // code i = none} → Bool) (y : YWord j)
    (ht : ∀ i hi, y (some i) = tail ⟨i,hi⟩) :
    (colorOf y = c ∧ Matches code (fun i => bitXor (y (some i)) (z i))) ↔
      y = forbiddenCorner code c z tail := by
  constructor
  · rintro ⟨hc,hm⟩
    have hy : (fun i : Fin j => y (some i)) = cornerTail code z tail := by
      funext i
      cases hi : code i with
      | none => simpa [cornerTail,hi] using ht i hi
      | some b =>
        have hh := hm i b hi
        have hbit : y (some i) = bitXor b (z i) :=
          (xor_right_cancel (y (some i)) (z i)).symm.trans
            (congrArg (fun a => bitXor a (z i)) hh)
        simpa [cornerTail,hi] using hbit
    have hzero : y none = bitXor c (parity (cornerTail code z tail)) := by
      unfold colorOf at hc
      rw [hy] at hc
      exact (xor_right_cancel (y none) (parity (cornerTail code z tail))).symm.trans
        (congrArg (fun a => bitXor a (parity (cornerTail code z tail))) hc)
    funext i
    cases i with
    | none => exact hzero
    | some i => exact congrFun hy i
  · rintro rfl
    exact ⟨corner_color code c z tail,corner_matches code c z tail⟩

/-- Frozen y slice: none (the leading parity bit) and the positions
fixed by the prefix code are free; all others are frozen. -/
def sliceFree {j : ℕ} (code : Cell j) : YIndex j → Prop
  | none => True
  | some i => code i ≠ none

noncomputable def cornerBox {j : ℕ} (code : Cell j) (corner : YWord j)
    (q : YIndex j) : YIndex j → Option Bool := by
  classical
  exact fun i => if i=q then some (!corner i) else
    if sliceFree code i then none else some (corner i)

def YMatches {j : ℕ} (box : YIndex j → Option Bool) (y : YWord j) : Prop :=
  ∀ i b, box i = some b → y i = b

theorem cornerBox_flip {j : ℕ} (code : Cell j) (corner : YWord j)
    (q : YIndex j) :
    YMatches (cornerBox code corner q) (flip corner q) := by
  classical
  intro i b hb
  by_cases hi : i=q
  · subst i
    have hbox : cornerBox code corner q q = some (!corner q) := by simp [cornerBox]
    rw [hbox] at hb
    have hf : flip corner q q = !corner q := by simp [flip]
    exact hf.trans (Option.some.inj hb)
  · by_cases hf : sliceFree code i
    · simp [cornerBox,hi,hf] at hb
    · have he : corner i = b := by simpa [cornerBox,hi,hf] using hb
      simpa [flip,hi] using he

theorem cornerBox_disagreement {j : ℕ} (code : Cell j) (corner : YWord j)
    (q : YIndex j) (y : YWord j) (h : YMatches (cornerBox code corner q) y) :
    y q = !corner q :=
  h q (!corner q) (by simp [cornerBox])

theorem cornerBox_private {j : ℕ} (code : Cell j) (corner : YWord j)
    (q p : YIndex j) (hne : p ≠ q) :
    ¬ YMatches (cornerBox code corner p) (flip corner q) := by
  intro h
  have he := cornerBox_disagreement code corner p (flip corner q) h
  have hflip : flip corner q p = corner p := by simp [flip,hne]
  rw [hflip] at he
  cases hval : corner p <;> simp [hval] at he

theorem cornerBoxes_cover_slice {j : ℕ} (code : Cell j) (corner y : YWord j)
    (ht : ∀ i, ¬ sliceFree code i → y i = corner i) :
    y ≠ corner ↔ ∃ q, sliceFree code q ∧ YMatches (cornerBox code corner q) y := by
  classical
  constructor
  · intro h
    have he : ∃ q, y q ≠ corner q := by
      by_contra hn
      apply h
      funext q
      by_contra hq
      exact hn ⟨q,hq⟩
    obtain ⟨q,hq⟩ := he
    have hf : sliceFree code q := by
      by_contra hn
      exact hq (ht q hn)
    refine ⟨q,hf,?_⟩
    intro i b hb
    by_cases hi : i=q
    · subst i
      exact (bool_ne_eq_not _ _ hq).trans (by simpa [cornerBox] using hb)
    · by_cases hfi : sliceFree code i
      · simp [cornerBox,hi,hfi] at hb
      · exact (ht i hfi).trans (by simpa [cornerBox,hi,hfi] using hb)
  · rintro ⟨q,_,hq⟩ h
    have he := cornerBox_disagreement code corner q y hq
    rw [h] at he
    cases corner q <;> simp_all

end DoubleCritical.V2.Parity
