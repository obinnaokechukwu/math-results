module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! §4: the shared padding labels and numerical range for each report alphabet.
The original graph/coloring incidence conditions are external to these purely
finite lemmas. No coloring or extension theorem is asserted here. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

abbrev PaddedLabel (L : Type*) := L ⊕ (Fin 2 × L)

def padBlock {L : Type*} [Fintype L] (B : Finset L) : Finset (PaddedLabel L) :=
  B.disjSum Finset.univ

theorem card_padBlock {L : Type*} [Fintype L] (B : Finset L) :
    (padBlock B).card = B.card + 2 * Fintype.card L := by
  simp [padBlock]

theorem padBlock_bounds {L : Type*} [Fintype L] (B : Finset L) :
    2 * Fintype.card L ≤ (padBlock B).card ∧
      (padBlock B).card ≤ 3 * Fintype.card L := by
  have h := B.card_le_univ
  rw [card_padBlock]
  omega

def Transversal {I L : Type*} (B : I → Finset L) (D : Set L) : Prop :=
  ∀ i, ∃ l ∈ B i, l ∈ D

def liftLabels {L : Type*} (D : Set L) : Set (PaddedLabel L) :=
  Set.ofPred (fun l => match l with
    | Sum.inl x => x ∈ D
    | Sum.inr _ => False)

def padServed {L : Type*} (served : L → Prop) : PaddedLabel L → Prop
  | Sum.inl l => served l
  | Sum.inr _ => False

theorem lift_transversal {I L : Type*} [Fintype L]
    {B : I → Finset L} {D : Set L} (h : Transversal B D) :
    Transversal (fun i => padBlock (B i)) (liftLabels D) := by
  intro i
  obtain ⟨l,hl,hd⟩ := h i
  exact ⟨Sum.inl l, by simpa [padBlock] using hl,
    by simpa only [liftLabels, Set.mem_ofPred_eq] using hd⟩

theorem dummy_singleton_transversal {I L : Type*} [Fintype L]
    (B : I → Finset L) (d : Fin 2 × L) :
    Transversal (fun i => padBlock (B i)) {Sum.inr d} := by
  intro i
  exact ⟨Sum.inr d, by simp [padBlock], by simp⟩

theorem pad_block_obstruction {L : Type*} [Fintype L] {B : Finset L}
    {served : L → Prop} (h : ∀ l∈B, ¬ served l) :
    ∀ l∈padBlock B, ¬ padServed served l := by
  intro l hl
  cases l with
  | inl x => exact h x (by simpa [padBlock] using hl)
  | inr x => simp [padServed]

theorem lift_served_except {L : Type*} {D : Set L} {l : L} {served : L → Prop}
    (h : ∀ x∈D, x≠l → served x) :
    ∀ y∈liftLabels D, y≠Sum.inl l → padServed served y := by
  intro y hy hne
  cases y with
  | inl x =>
    exact h x (by simpa only [liftLabels, Set.mem_ofPred_eq] using hy)
      (fun e => hne (congrArg Sum.inl e))
  | inr x => simp only [liftLabels, Set.mem_ofPred_eq] at hy

theorem dummy_served_except {L : Type*} (d : Fin 2 × L) (served : L → Prop) :
    ∀ y∈({Sum.inr d} : Set (PaddedLabel L)), y≠Sum.inr d → padServed served y := by
  intro y hy hne
  exact False.elim (hne (by simpa using hy))

/-- Least odd exponent (not merely an arbitrary sufficiently large power).
The upper bound is from the immediately preceding odd exponent. -/
theorem exists_least_odd_power (N : ℕ) (hN : 2 < N) :
    ∃ j : ℕ, 3 ≤ j ∧ j % 2 = 1 ∧ N ≤ 2^j ∧ 2^j < 4*N ∧
      ∀ k : ℕ, k%2=1 → N≤2^k → j≤k := by
  classical
  let q := fun j : ℕ => j%2=1 ∧ N≤2^j
  have hex : ∃ j, q j := by
    refine ⟨2*N+1, ?_, ?_⟩
    · omega
    · exact le_of_lt (lt_of_le_of_lt (by omega : N≤2*N+1) Nat.lt_two_pow_self)
  let j := Nat.find hex
  have hj : q j := Nat.find_spec hex
  have h3 : 3≤j := by
    by_contra hn
    have hk : j=1 := by have := hj.1; omega
    have hsmall : N≤2 := by simpa [hk] using hj.2
    omega
  have prev : ¬ q (j-2) := Nat.find_min hex (by omega)
  have hprev : 2^(j-2)<N := by
    exact lt_of_not_ge (fun h => prev ⟨by have := hj.1; omega,h⟩)
  have he : 2^j = 4*2^(j-2) := by
    conv_lhs => rw [show j=(j-2)+2 by omega, pow_add]
    simp [Nat.mul_comm]
  have hu : 2^j<4*N := by rw [he]; omega
  exact ⟨j,h3,hj.1,hj.2,hu,fun k hk h => Nat.find_min' hex ⟨hk,h⟩⟩

/-- §4, with ell=floor(Q/(3*s0)), each padded block alphabet B×Fin ell
has size between Q/2 and Q. The hypotheses are the exact positive label
count, nonempty obstruction list, and least-power lower bound. -/
theorem padded_alphabet_arithmetic (s b Q c : ℕ) (hs : 0<s) (hb : 0<b)
    (hQ : 3*s*(b+3)≤Q) (hc : 2*s≤c ∧ c≤3*s) :
    let ell := Q/(3*s)
    b+3≤ell ∧ Q/2≤2*s*ell ∧ 2*s*ell≤c*ell ∧ c*ell≤3*s*ell ∧ 3*s*ell≤Q := by
  dsimp only
  let ell := Q/(3*s)
  have hd : 0<3*s := by omega
  have hlow : b+3≤ell := by
    apply (Nat.le_div_iff_mul_le hd).2
    simpa [Nat.mul_comm] using hQ
  have hm : Q%(3*s)<3*s := Nat.mod_lt _ hd
  have hl3 : 3≤ell := by omega
  have hr : Q%(3*s)≤s*ell := by
    exact (le_of_lt hm).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left s hl3)
  have hdiv : Q%(3*s)+(3*s)*ell=Q := Nat.mod_add_div Q (3*s)
  have hupper : 3*s*ell≤Q := by omega
  have hhalf : Q≤4*s*ell := by nlinarith only [hr,hdiv]
  have hhalf' : Q/2≤2*s*ell := by
    have he : 4*s*ell = 2*(2*s*ell) := by ring
    rw [he] at hhalf
    omega
  exact ⟨hlow,hhalf',Nat.mul_le_mul_right ell hc.1,Nat.mul_le_mul_right ell hc.2,hupper⟩

end DoubleCritical.ProductIsolation
