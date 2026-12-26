module
public import SharpSparseBases.AlgorithmGridWidth
public import SharpSparseBases.AlgorithmPivotCandidate
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators

theorem RationalFits_one : RationalFits 0 1 := by
  exact ⟨⟨1,1,by decide⟩,by simp [Fraction.value],by simp [Fraction.Fits]⟩

theorem RationalFits_sub {u v:ℕ} {x y:ℚ} (hx:RationalFits u x) (hy:RationalFits v y):
    RationalFits (u+v+1) (x-y) := by
  simpa [sub_eq_add_neg] using RationalFits_add hx (RationalFits_neg hy)

theorem RationalFits_prod (xs:List ℚ) (w:ℕ) (h:∀x∈xs,RationalFits w x):
    RationalFits (xs.length*w) xs.prod := by
  induction xs with
  | nil=>simpa using RationalFits_one
  | cons x xs ih=>
    have hh:=RationalFits_mul (h x (by simp)) (ih (fun y hy=>h y (by simp [hy])))
    simpa [Nat.add_mul,Nat.add_comm] using hh

theorem pivotCost_width {C:ℕ} (p c:ℚ) (cs:List (PivotColumn C)) (w u v:ℕ)
    (hp:RationalFits w p) (hc:RationalFits u c) (hcs:∀x∈cs,RationalFits v x.1):
    RationalFits (u+w+cs.length*(v+1)+1) (pivotCost p c cs) := by
  have hh:=RationalFits_sum (cs.map Prod.fst) v (fun q hq=>by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hq;exact hcs x hx)
  have hz:=RationalFits_mul hp hh
  simpa [pivotCost,Nat.add_assoc] using RationalFits_add hc hz

theorem missProb_width {C:ℕ} (p:ℚ) (cs:List (PivotColumn C)) (a:Fin C) (w:ℕ)
    (hp:RationalFits w p):RationalFits (cs.length*(w+1)) (missProb p cs a) := by
  have hh:=RationalFits_prod (cs.map fun x=>if a∈x.2 then 1-p else 1) (w+1) (fun q hq=>by
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp hq
    split
    · simpa using RationalFits_sub RationalFits_one hp
    · exact RationalFits_mono (Nat.zero_le _) RationalFits_one)
  simpa [missProb] using hh

theorem pivotCoverage_width {C:ℕ} (p:ℚ) (U:Finset (Fin C)) (cs:List (PivotColumn C)) (w:ℕ)
    (hp:RationalFits w p):RationalFits (C*(cs.length*(w+1)+2)) (pivotCoverage p U cs) := by
  unfold pivotCoverage
  have ha (a:Fin C):RationalFits (cs.length*(w+1)+1) (if a∈U then 1 else 1-missProb p cs a):=by
    split
    · exact RationalFits_mono (Nat.zero_le _) RationalFits_one
    · simpa using RationalFits_sub RationalFits_one (missProb_width p cs a w hp)
  have hh:=RationalFits_finset_sum (Finset.univ:Finset (Fin C)) _ _ (fun a _=>ha a)
  simpa [Nat.add_assoc] using hh

theorem pivotCompare_width {C:ℕ} (p c:ℚ) (U:Finset (Fin C)) (x:PivotColumn C) (xs:List (PivotColumn C))
    (w u v:ℕ) (hp:RationalFits w p) (hc:RationalFits u c) (hcs:∀y∈x::xs,RationalFits v y.1) :
    RationalFits (u+w+(xs.length+1)*(v+1)+1+C*((xs.length+1)*(w+1)+2))
      (pivotCost p (c+x.1) xs*pivotCoverage p U (x::xs)) ∧
    RationalFits (u+w+(xs.length+1)*(v+1)+1+C*((xs.length+1)*(w+1)+2))
      (pivotCost p c (x::xs)*pivotCoverage p (U∪x.2) xs) := by
  have hx:=RationalFits_add hc (hcs x (by simp))
  have hs:∀y∈xs,RationalFits v y.1:=fun y hy=>hcs y (by simp [hy])
  have h1:=RationalFits_mul (pivotCost_width p (c+x.1) xs w (u+v+1) v hp hx hs)
    (pivotCoverage_width p U (x::xs) w hp)
  have h2:=RationalFits_mul (pivotCost_width p c (x::xs) w u v hp hc hcs)
    (pivotCoverage_width p (U∪x.2) xs w hp)
  constructor
  · simpa [List.length_cons,Nat.add_mul,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using h1
  · apply RationalFits_mono _ h2
    simp only [List.length_cons]
    gcongr
    omega

/-- Exact incurred cost register for a partially realized pivot path. -/
theorem pivotRealized_cost_width {C:ℕ} (c:ℚ) (U:Finset (Fin C)) (cs:List (PivotColumn C))
    (ds:List Bool) (u v:ℕ) (hc:RationalFits u c) (hcs:∀x∈cs,RationalFits v x.1):
    RationalFits (u+cs.length*(v+1)) (pivotRealized c U cs ds).1 := by
  induction cs generalizing c U ds u with
  | nil=>simpa [pivotRealized] using hc
  | cons x xs ih=>
    cases ds with
    | nil=>exact RationalFits_mono (by omega) hc
    | cons b bs=>
      cases b
      · have hh:=ih c U bs u hc (fun y hy=>hcs y (by simp [hy]))
        exact RationalFits_mono (by simp [Nat.add_mul]) hh
      · have hh:=ih (c+x.1) (U∪x.2) bs (u+v+1) (RationalFits_add hc (hcs x (by simp)))
          (fun y hy=>hcs y (by simp [hy]))
        simpa [pivotRealized,Nat.add_mul,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hh

end SharpSparseBases.Algorithm
