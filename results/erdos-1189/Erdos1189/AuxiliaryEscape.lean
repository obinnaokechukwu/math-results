module
public import Erdos1189.DigitModel
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

/-- Actual ordered auxiliary digits and their ending row groups. -/
structure AuxiliarySchedule (p : ι → ℕ) (support : ρ → Finset ι) (m : ℕ) where
  digit : Fin m → ι
  injective : Function.Injective digit
  rows : Fin m → Finset ρ
  card_rows : ∀ j, (rows j).card = p (digit j) - 1
  last_mem : ∀ j r, r ∈ rows j → digit j ∈ support r
  earlier : ∀ j r, r ∈ rows j → ∀ x ∈ support r,
    ∃ k : Fin m, k.val ≤ j.val ∧ digit k = x

def AuxiliaryEscapes {p : ι → ℕ} {support : ρ → Finset ι} {m : ℕ}
    (A : AuxiliarySchedule p support m) (T : Finset ρ) (a : ρ → Word p)
    (n : ℕ) (w : Word p) : Prop :=
  ∀ j : Fin m, j.val < n → ∀ r∈A.rows j, r∈T → ¬ RowHits support a r w

omit [DecidableEq ρ] in
/-- A surviving prefix can be extended by one digit, preserving all earlier digits. -/
theorem auxiliary_escape_step {p : ι → ℕ} {support : ρ → Finset ι} {m : ℕ}
    (A : AuxiliarySchedule p support m) (hp : ∀ i,2≤p i)
    (T : Finset ρ) (a : ρ → Word p) (j : Fin m) (w : Word p)
    (hw : AuxiliaryEscapes A T a j.val w) :
    ∃ v : Word p, AuxiliaryEscapes A T a (j.val+1) v ∧
      ∀ k : Fin m, k.val<j.val → v (A.digit k)=w (A.digit k) := by
  classical
  let F := (A.rows j).image (fun r => a r (A.digit j))
  have hF : F.card < (Finset.univ : Finset (Fin (p (A.digit j)))).card := by
    have hc : F.card ≤ (A.rows j).card := Finset.card_image_le
    rw [A.card_rows j] at hc
    have := hp (A.digit j)
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hF
  let v := Function.update w (A.digit j) z
  have hv : ∀ k : Fin m, k.val<j.val → v (A.digit k)=w (A.digit k) := by
    intro k hk
    have hne : A.digit k ≠ A.digit j := fun h => (Nat.ne_of_lt hk) (congrArg Fin.val (A.injective h))
    exact Function.update_of_ne hne _ _
  refine ⟨v,?_,hv⟩
  intro k hk r hr hT hh
  by_cases hkj : k=j
  · subst k
    apply hz
    exact Finset.mem_image.mpr ⟨r,hr,by simpa [v] using (hh _ (A.last_mem j r hr)).symm⟩
  · have hlt : k.val<j.val := by have hne : k.val≠j.val := fun h => hkj (Fin.ext h); omega
    apply hw k hlt r hr hT
    intro x hx
    obtain ⟨l,hl,rfl⟩ := A.earlier k r hr x hx
    exact (hv l (lt_of_le_of_lt hl hlt)).symm.trans (hh _ hx)

omit [DecidableEq ρ] in
/-- Repeated extension keeps every initial prefix digit fixed. -/
theorem auxiliary_escape_extend {p : ι → ℕ} {support : ρ → Finset ι} {m : ℕ}
    (A : AuxiliarySchedule p support m) (hp : ∀ i,2≤p i)
    (T : Finset ρ) (a : ρ → Word p) (n : ℕ) (hn : n≤m) (w : Word p)
    (hw : AuxiliaryEscapes A T a n w) :
    ∃ v : Word p, AuxiliaryEscapes A T a m v ∧
      ∀ k : Fin m, k.val<n → v (A.digit k)=w (A.digit k) := by
  have h : ∀ t : ℕ, n≤t → t≤m → ∃ v : Word p,
      AuxiliaryEscapes A T a t v ∧ ∀ k : Fin m,k.val<n → v (A.digit k)=w (A.digit k) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨w,hw,fun _ _=>rfl⟩
    | succ t ht ih =>
      intro htm
      obtain ⟨v,hv,hagree⟩ := ih (by omega)
      let j : Fin m := ⟨t,by omega⟩
      obtain ⟨z,hz,hzagree⟩ := auxiliary_escape_step A hp T a j v hv
      exact ⟨z,hz,fun k hk => (hzagree k (lt_of_lt_of_le hk ht)).trans (hagree k hk)⟩
  exact h m hn le_rfl

end Erdos1189
