module
public import SharpSparseBases.SparseFullUpperBridge
public import SharpSparseBases.SparseCritical
public import SharpSparseBases.SparseBalancedScale
public import SharpSparseBases.IntegerApplications

/-! # Actual full-table upper and group sharp consequences. -/
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
universe u

theorem fullLatin_upper_actual (e : ℕ)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)]
    (m : ℕ→ℕ) (T : ∀ n,LatinTable (fun _ : Fin (e+2)=>G n) (G n))
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange (e+2) (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    FullSparseUpper (e+2) G m (fun n=>(T n).map) :=
  fullLatins_of_solved_upper (solvedBoxUpper_actual e) G m T hm H

theorem fullLatin_sharp_actual (e : ℕ)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)]
    (m : ℕ→ℕ) (T : ∀ n,LatinTable (fun _ : Fin (e+2)=>G n) (G n))
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange (e+2) (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    let V : ℕ→ℝ := fun n=>sparseValue (e+2) (Fintype.card (G n)) (m n)
    ∀ c : Bool,
      let cost : ∀ n,Finset (G n)→ℕ := fun n S=>if c then commonMin (T n).map S else boxMin (T n).map S
      Tendsto (fun n=>(worstCosts (m n) (cost n):ℝ)/V n) atTop (𝓝 1) ∧
      ∀ ε : ℝ,0<ε→Tendsto (fun n=>uniformProbability (G n) (m n)
        (fun S=>1-ε≤(cost n S:ℝ)/V n ∧ (cost n S:ℝ)/V n≤1+ε)) atTop (𝓝 1) :=
  fullLatin_sharp_of_upper (by omega) G m T hm H (fullLatin_upper_actual e G m T hm H)

theorem group_critical_worst_actual (e : ℕ)
    (G : ℕ→Type u) [∀ n,Group (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) :
    Tendsto (fun n=>(worstCostsAtMost (criticalTargets (e+2) (Fintype.card (G n)))
      (groupBasisMin (G:=G n) (e+2)):ℝ)/criticalScale (e+2) (Fintype.card (G n))) atTop
      (𝓝 (((e+2:ℕ):ℝ)^2/(e+2-1:ℕ))) := by
  have hm : ∀ᶠ n in atTop,criticalTargets (e+2) (Fintype.card (G n))≤Fintype.card (G n) := by
    filter_upwards [criticalTargets_eventually_le (by omega : 2≤e+2) (fun n=>(Fintype.card (G n):ℝ)) hN] with n hn
    exact_mod_cast hn
  have H := criticalTargets_range (by omega : 2≤e+2) (fun n=>(Fintype.card (G n):ℝ)) hN
  exact group_critical_worst_of_upper (by omega) G hN (fullLatin_upper_actual e G _ (fun n=>groupLatinTable (G n) (e+2)) hm H)

theorem fullLatin_balanced_actual (e : ℕ)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)]
    (m : ℕ→ℕ) (T : ∀ n,LatinTable (fun _ : Fin (e+2)=>G n) (G n))
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange (e+2) (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    ∀ ε : ℝ,0<ε→∀ᶠ n in atTop,∀ S : Finset (G n),S.card=m n→
      ∃ B : Box (fun _ : Fin (e+2)=>G n),Covers (T n).map B S ∧
        ∀ i,((B i).card:ℝ)≤(1+ε)*sparseValue (e+2) (Fintype.card (G n)) (m n)/(e+2:ℕ) := by
  let p (n : ℕ) := balancedCount (e+2) (m n)
  have Hp := (balanced_count_range (by omega : 2≤e+2) (fun n=>(Fintype.card (G n):ℝ)) m H).1
  have hp : ∀ᶠ n in atTop,p n≤Fintype.card (G n) := by
    filter_upwards [hm] with n hn
    apply le_trans _ hn
    apply Nat.ceil_le.mpr
    exact div_le_self (by positivity) (by exact_mod_cast (show 1≤e+2 by omega))
  exact balanced_upper_of_class_upper (by omega) G m (fun n=>(T n).map) hm H
    (fullLatin_upper_actual e G p T hp Hp)

end SharpSparseBases
