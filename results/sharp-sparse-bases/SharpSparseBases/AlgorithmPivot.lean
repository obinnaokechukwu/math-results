module
public import SharpSparseBases.AlgorithmGreedy
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Exact conditional ratio for the pivot branch
Each decision selects one distinct physical column, with its full set
of marked targets. The finite list of columns is supplied by the actual
pivot intersection computation. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

abbrev PivotColumn (C : ℕ) := ℚ × Finset (Fin C)

def pivotCost {C : ℕ} (p c : ℚ) (cs : List (PivotColumn C)) : ℚ :=
  c+p*(cs.map Prod.fst).sum

def missProb {C : ℕ} (p : ℚ) (cs : List (PivotColumn C)) (a : Fin C) : ℚ :=
  (cs.map fun x=>if a∈x.2 then 1-p else 1).prod

def pivotCoverage {C : ℕ} (p : ℚ) (U : Finset (Fin C)) (cs : List (PivotColumn C)) : ℚ :=
  ∑ a : Fin C,if a∈U then 1 else 1-missProb p cs a

theorem missProb_range {C : ℕ} (p : ℚ) (hp : 0≤p) (hp1 : p≤1)
    (cs : List (PivotColumn C)) (a : Fin C) : 0≤missProb p cs a ∧ missProb p cs a≤1 := by
  induction cs with
  | nil=>simp [missProb]
  | cons x xs ih=>
    change 0≤(if a∈x.2 then 1-p else 1)*missProb p xs a ∧
      (if a∈x.2 then 1-p else 1)*missProb p xs a≤1
    split <;> constructor <;> nlinarith [ih.1,ih.2,mul_nonneg hp ih.1,mul_nonneg (sub_nonneg.mpr hp1) ih.1]

theorem pivotCoverage_nonneg {C : ℕ} (p : ℚ) (hp : 0≤p) (hp1 : p≤1)
    (U : Finset (Fin C)) (cs : List (PivotColumn C)) : 0≤pivotCoverage p U cs := by
  unfold pivotCoverage
  exact Finset.sum_nonneg fun a _=>by split <;> linarith [(missProb_range p hp hp1 cs a).2]

theorem pivotCost_nonneg {C : ℕ} (p c : ℚ) (hp : 0≤p) (hc : 0≤c)
    (cs : List (PivotColumn C)) (hcs : ∀ x∈cs,0≤x.1) : 0≤pivotCost p c cs := by
  have h : 0≤(cs.map Prod.fst).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact hcs a ha
  unfold pivotCost
  positivity

theorem pivotCost_branch {C : ℕ} (p c : ℚ) (x : PivotColumn C) (xs : List (PivotColumn C)) :
    pivotCost p c (x::xs) = p*pivotCost p (c+x.1) xs+(1-p)*pivotCost p c xs := by
  simp [pivotCost]
  ring

theorem pivotCoverage_branch {C : ℕ} (p : ℚ) (U : Finset (Fin C))
    (x : PivotColumn C) (xs : List (PivotColumn C)) :
    pivotCoverage p U (x::xs) = p*pivotCoverage p (U∪x.2) xs+(1-p)*pivotCoverage p U xs := by
  unfold pivotCoverage
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a∈U
  · simp [h]
  · by_cases hx : a∈x.2
    · simp [h,hx,missProb]
      ring
    · simp [h,hx,missProb]
      ring

theorem ratio_branch (p c₁ c₀ u₁ u₀ : ℚ) (hp : 0≤p) (hp1 : p≤1)
    (hc₁ : 0≤c₁) (hc₀ : 0≤c₀) (hu₁ : 0≤u₁) (hu₀ : 0≤u₀)
    (hu : 0<p*u₁+(1-p)*u₀) :
    (0<u₁ ∧ c₁*(p*u₁+(1-p)*u₀)≤(p*c₁+(1-p)*c₀)*u₁) ∨
    (0<u₀ ∧ c₀*(p*u₁+(1-p)*u₀)≤(p*c₁+(1-p)*c₀)*u₀) := by
  by_contra! hn
  have h₁ : 0≤c₁*(p*u₁+(1-p)*u₀)-(p*c₁+(1-p)*c₀)*u₁ := by
    by_cases h : 0<u₁
    · linarith [hn.1 h]
    · have he : u₁=0 := le_antisymm (le_of_not_gt h) hu₁
      rw [he] at hu ⊢
      simp only [mul_zero,zero_add,sub_zero] at hu ⊢
      exact mul_nonneg hc₁ hu.le
  have h₀ : 0≤c₀*(p*u₁+(1-p)*u₀)-(p*c₁+(1-p)*c₀)*u₀ := by
    by_cases h : 0<u₀
    · linarith [hn.2 h]
    · have he : u₀=0 := le_antisymm (le_of_not_gt h) hu₀
      rw [he] at hu ⊢
      simp only [mul_zero,add_zero,sub_zero] at hu ⊢
      exact mul_nonneg hc₀ hu.le
  have hz : p*(c₁*(p*u₁+(1-p)*u₀)-(p*c₁+(1-p)*c₀)*u₁)+
      (1-p)*(c₀*(p*u₁+(1-p)*u₀)-(p*c₁+(1-p)*c₀)*u₀)=0 := by ring
  have hcase : 0<p ∧ 0<u₁ ∨ 0<1-p ∧ 0<u₀ := by
    by_contra! h
    have h1 : p*u₁=0 := by
      by_cases hp' : 0<p
      · have he : u₁=0 := le_antisymm (h.1 hp') hu₁
        simp [he]
      · have he : p=0 := le_antisymm (le_of_not_gt hp') hp
        simp [he]
    have h0 : (1-p)*u₀=0 := by
      by_cases hp' : 0<1-p
      · have he : u₀=0 := le_antisymm (h.2 hp') hu₀
        simp [he]
      · have he : 1-p=0 := le_antisymm (le_of_not_gt hp') (sub_nonneg.mpr hp1)
        simp [he]
    linarith
  rcases hcase with ⟨hp',hu'⟩ | ⟨hp',hu'⟩
  · have hpos := mul_pos hp' (sub_pos.mpr (hn.1 hu'))
    linarith [mul_nonneg (sub_nonneg.mpr hp1) h₀]
  · have hpos := mul_pos hp' (sub_pos.mpr (hn.2 hu'))
    linarith [mul_nonneg hp h₁]

def pivotSelect {C : ℕ} (p : ℚ) : ℚ → Finset (Fin C) → List (PivotColumn C) → List Bool
  | _,_,[] => []
  | c,U,x::xs =>
    if 0<pivotCoverage p (U∪x.2) xs ∧
      pivotCost p (c+x.1) xs*pivotCoverage p U (x::xs) ≤
        pivotCost p c (x::xs)*pivotCoverage p (U∪x.2) xs
    then true :: pivotSelect p (c+x.1) (U∪x.2) xs
    else false :: pivotSelect p c U xs

def pivotRealized {C : ℕ} : ℚ → Finset (Fin C) → List (PivotColumn C) → List Bool →
    ℚ × Finset (Fin C)
  | c,U,x::xs,true::ds=>pivotRealized (c+x.1) (U∪x.2) xs ds
  | c,U,_::xs,false::ds=>pivotRealized c U xs ds
  | c,U,_,_=> (c,U)

theorem pivotSelect_length {C : ℕ} (p c : ℚ) (U : Finset (Fin C)) (cs : List (PivotColumn C)) :
    (pivotSelect p c U cs).length=cs.length := by
  induction cs generalizing c U with
  | nil=>rfl
  | cons x xs ih=>simp only [pivotSelect]; split <;> simp [ih]

theorem pivotCoverage_nil {C : ℕ} (p : ℚ) (U : Finset (Fin C)) :
    pivotCoverage p U []=U.card := by
  unfold pivotCoverage
  simp only [missProb,List.map_nil,List.prod_nil,sub_self,←Finset.sum_filter]
  simp

theorem pivotSelect_correct {C : ℕ} (p c : ℚ) (hp : 0≤p) (hp1 : p≤1) (hc : 0≤c)
    (U : Finset (Fin C)) (cs : List (PivotColumn C)) (hcs : ∀ x∈cs,0≤x.1)
    (hU : 0<pivotCoverage p U cs) :
    let out:=pivotRealized c U cs (pivotSelect p c U cs)
    0<(out.2.card:ℚ) ∧ out.1/(out.2.card:ℚ)≤pivotCost p c cs/pivotCoverage p U cs := by
  induction cs generalizing c U with
  | nil=>
    simp only [pivotRealized,pivotCoverage_nil,pivotCost,List.map_nil,List.sum_nil,mul_zero,add_zero] at *
    exact ⟨hU,le_rfl⟩
  | cons x xs ih=>
    have hx:=hcs x (by simp)
    have hs : ∀ y∈xs,0≤y.1 := fun y hy=>hcs y (by simp [hy])
    have h1:=pivotCoverage_nonneg p hp hp1 (U∪x.2) xs
    have h0:=pivotCoverage_nonneg p hp hp1 U xs
    have hc1:=pivotCost_nonneg p (c+x.1) hp (add_nonneg hc hx) xs hs
    have hc0:=pivotCost_nonneg p c hp hc xs hs
    have hb := ratio_branch p (pivotCost p (c+x.1) xs) (pivotCost p c xs)
      (pivotCoverage p (U∪x.2) xs) (pivotCoverage p U xs) hp hp1 hc1 hc0 h1 h0
      (by rw [←pivotCoverage_branch]; exact hU)
    rw [←pivotCost_branch,←pivotCoverage_branch] at hb
    simp only [pivotSelect]
    split
    · rename_i h
      have hr := ih (c+x.1) (add_nonneg hc hx) (U∪x.2) hs h.1
      exact ⟨hr.1,hr.2.trans ((div_le_div_iff₀ h.1 hU).mpr h.2)⟩
    · rename_i hn
      have h := hb.resolve_left hn
      have hr := ih c hc U hs h.1
      exact ⟨hr.1,hr.2.trans ((div_le_div_iff₀ h.1 hU).mpr h.2)⟩

/-- Exhaustive recursive Bernoulli expectation for proof only. -/
def pivotExpected {C : ℕ} (p : ℚ) : ℚ → Finset (Fin C) → List (PivotColumn C) → ℚ×ℚ
  | c,U,[] => (c,U.card)
  | c,U,x::xs =>
    let a := pivotExpected p (c+x.1) (U∪x.2) xs
    let b := pivotExpected p c U xs
    (p*a.1+(1-p)*b.1,p*a.2+(1-p)*b.2)

theorem pivotExpected_exact {C : ℕ} (p c : ℚ) (U : Finset (Fin C)) (cs : List (PivotColumn C)) :
    pivotExpected p c U cs = (pivotCost p c cs,pivotCoverage p U cs) := by
  induction cs generalizing c U with
  | nil=>simp [pivotExpected,pivotCost,pivotCoverage_nil]
  | cons x xs ih=>
    simp only [pivotExpected,ih]
    rw [←pivotCost_branch,←pivotCoverage_branch]

end SharpSparseBases.Algorithm
