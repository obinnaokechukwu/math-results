module

public import DoubleCriticalV2.Cube.FreeCellSchedule

@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.Cube

def freeDisjoint {n : ℕ} (s t : FreeCellSpec n) : Prop :=
  Disjoint (freeCell s.1 s.2) (freeCell t.1 t.2)

theorem freeDisjoint_symm {n : ℕ} {s t : FreeCellSpec n}
    (h : freeDisjoint s t) : freeDisjoint t s := by
  rintro ⟨x,hx,hy⟩
  exact h ⟨x,hy,hx⟩

theorem reserve_freeCells_aux {n r : ℕ} (dirs : List (Directions n))
    (old : List (FreeCellSpec n))
    (hd : ∀ F ∈ dirs, F.card = r)
    (ho : ∀ s ∈ old, s.1.card = r)
    (hbound : 2^r * (old.length + dirs.length) < 2^(n-r)) :
    ∃ new : List (FreeCellSpec n),
      List.Forall₂ (fun F s => s.1 = F) dirs new ∧
      new.Pairwise freeDisjoint ∧
      ∀ s ∈ new, ∀ t ∈ old, freeDisjoint s t := by
  induction dirs generalizing old with
  | nil => exact ⟨[],List.Forall₂.nil,List.Pairwise.nil,by simp⟩
  | cons F dirs ih =>
    have hF : F.card = r := hd F (by simp)
    have hds : ∀ K ∈ dirs, K.card = r :=
      fun K hK => hd K (List.mem_cons_of_mem _ hK)
    have hb : 2^r * old.length < 2^(n-r) :=
      (Nat.mul_le_mul_left _ (Nat.le_add_right old.length (F::dirs).length)).trans_lt hbound
    obtain ⟨x,hx⟩ := exists_fresh_freeCell F old hF ho hb
    let s : FreeCellSpec n := (F,x)
    have hos : ∀ t ∈ s::old, t.1.card = r := by
      intro t ht
      rcases List.mem_cons.mp ht with ht|ht
      · subst t
        exact hF
      · exact ho t ht
    have hl : (s::old).length + dirs.length = old.length + (F::dirs).length := by
      simp only [List.length_cons]
      omega
    have hn : 2^r * ((s::old).length + dirs.length) < 2^(n-r) := by
      rw [hl]
      exact hbound
    obtain ⟨rest,hrest,hpair,hold⟩ := ih (s::old) hds hos hn
    refine ⟨s::rest,List.Forall₂.cons rfl hrest,?_,?_⟩
    · apply List.Pairwise.cons
      · intro t ht
        exact freeDisjoint_symm (hold t ht s (by simp))
      · exact hpair
    · intro t ht a ha
      rcases List.mem_cons.mp ht with ht|ht
      · subst t
        exact hx a ha
      · exact hold t ht a (List.mem_cons_of_mem _ ha)

theorem reserve_freeCells {n r : ℕ} (dirs : List (Directions n))
    (hd : ∀ F ∈ dirs, F.card = r)
    (hbound : 2^r * dirs.length < 2^(n-r)) :
    ∃ reserved : List (FreeCellSpec n),
      List.Forall₂ (fun F s => s.1 = F) dirs reserved ∧
      reserved.Pairwise freeDisjoint := by
  obtain ⟨rs,hr,hp,_⟩ := reserve_freeCells_aux dirs [] hd (by simp) (by simpa using hbound)
  exact ⟨rs,hr,hp⟩

theorem manuscript_freeCell_budget {n r L : ℕ}
    (hn : 2*r ≤ n) (hL : L < 2^(n-2*r)) :
    2^r * L < 2^(n-r) := by
  have ha : r + (n-2*r) = n-r := by omega
  calc
    2^r * L < 2^r * 2^(n-2*r) :=
      Nat.mul_lt_mul_of_pos_left hL (Nat.pow_pos (by decide))
    _ = 2^(n-r) := by rw [← pow_add,ha]

theorem reserve_freeCells_manuscript {n r : ℕ} (dirs : List (Directions n))
    (hd : ∀ F ∈ dirs, F.card = r)
    (hn : 2*r ≤ n) (hbound : dirs.length < 2^(n-2*r)) :
    ∃ reserved : List (FreeCellSpec n),
      List.Forall₂ (fun F s => s.1 = F) dirs reserved ∧
      reserved.Pairwise freeDisjoint :=
  reserve_freeCells dirs hd (manuscript_freeCell_budget hn hbound)

end DoubleCritical.V2
