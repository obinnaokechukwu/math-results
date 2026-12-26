module
public import SharpSparseBases.AlgorithmSourceBudget
public import SharpSparseBases.AlgorithmTrialDomains
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)]

omit [∀ i,DecidableEq (Z i)] in
theorem restrictRemaining_partialLatin (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (r:Finset (Fin C)) (h:PartialGridLatin E) : PartialGridLatin (restrictRemaining E r) := by
  have hsub (a:Fin C):restrictRemaining E r a⊆E a:=by
    by_cases ha:a∈r <;> simp [restrictRemaining,ha]
  exact ⟨fun c x z y y' h1 h2=>h.last_unique c x z y y' (hsub c h1) (hsub c h2),
    fun c x x' z y h1 h2=>h.row_unique c x x' z y (hsub c h1) (hsub c h2),
    fun c x y z z' i h1 h2 hj=>h.middle_unique c x y z z' i (hsub c h1) (hsub c h2) hj⟩

omit [∀ i,DecidableEq (Z i)] in
theorem residual_partialLatin (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (r:Finset (Fin C)) (h:PartialGridLatin E) : PartialGridLatin (fun c:↥r=>E c.val) :=
  ⟨fun c=>h.last_unique c.val,fun c=>h.row_unique c.val,fun c=>h.middle_unique c.val⟩

theorem sourceCurrentClass (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (r:Finset (Fin C)) (hr:0<r.card) (V A:ℝ) (hV:0<V) (hA:0<A)
    (hcard:∀a,V/A≤(E a).card) :
    ∃ v:ℕ,8*V*r.card/((2:ℝ)^v*(32*A*((v:ℝ)+1)^2))≤(dyadicClass (restrictRemaining E r) v).card := by
  let Ec := fun a:↥r=>E a.val
  have hinc : V*(r.card:ℝ)/A≤∑ a:↥r,((Ec a).card:ℝ) := by
    calc
      _ = ∑ _a:↥r,V/A := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun a _=>hcard a.val)
  obtain ⟨v,hclass⟩:=dyadicClass_cell_count Ec _ (by positivity) hinc
  refine ⟨v,?_⟩
  rw [restrictClass_exact]
  convert hclass using 1
  field_simp
  ring

section LargeCell
variable [∀ i,Fintype (Z i)]

theorem sourceLargeCell (order:∀i,List (Z i)) (horder:∀i a,a∈order i) (seed:∀i,Z i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (globalN A:ℕ) (hN:0<N)
    (costMid:Fin d→ℚ) (costLast:ℚ) (hm:∀i,0≤costMid i) (hl:0≤costLast)
    (r:Finset (Fin C)) (p:GridCell (Fin R) (Fin N) Z)
    (W L:ℝ) (hW:1≤W) (hL:0<L)
    (hmW:∀i,(costMid i:ℝ)≤W) (hlW:(costLast:ℝ)≤W)
    (hlarge:(d+2:ℕ)*W*L^2<(Marks (restrictRemaining E r) p).card) :
    ∃ t∈allSourceTrials order horder seed E globalN A hN costMid costLast r,
      0<(newlyServed r t).card ∧ (ratio r t:ℝ)≤1/L^2 := by
  let E':=restrictRemaining E r
  let q:=singleTrial E' costMid costLast p
  have hpos:0<(Marks E' p).card := by
    exact_mod_cast (show 0<((Marks E' p).card:ℝ) from (by positivity : 0<((d+2:ℕ):ℝ)*W*L^2).trans hlarge)
  have hp:p∈MarkedCells E' := (mem_MarkedCells_iff E' p).mpr (Finset.card_pos.mp hpos)
  have hmem:=singleTrials_complete order horder E r costMid costLast p hp
  have hsound:=singleTrials_sound order E r costMid costLast q hmem
  have he:newlyServed r q=q.marks := Finset.inter_eq_right.mpr hsound.2.1
  have hqp:0<(newlyServed r q).card := by rw [he]; exact hpos
  have hcost : 0≤q.cost := by rw [hsound.1]; exact sourceTrial_cost_nonneg costMid costLast hm hl _
  obtain ⟨t,ht,htp,hqr⟩:=allSourceTrials_includes_ratio order horder seed E globalN A hN costMid costLast r q
    (Or.inr (Or.inr hmem)) hsound.1 hcost hsound.2.2.2 hqp
  refine ⟨t,ht,htp,(Rat.cast_mono (K:=ℝ) hqr).trans ?_⟩
  have hmid : ∑ i,(costMid i:ℝ)≤(d:ℝ)*W := by simpa using
    (Finset.sum_le_sum (s:=Finset.univ) (f:=fun i=>(costMid i:ℝ)) (g:=fun _=>W) fun i _=>hmW i)
  have hq : (q.cost:ℝ)≤(d+2:ℕ)*W := by
    dsimp [q]; rw [singleTrial_cost]; push_cast
    nlinarith [hmid,hlW]
  unfold ratio
  rw [he]
  push_cast
  apply (div_le_iff₀ (by exact_mod_cast hpos)).mpr
  -- Direct monotonic comparison with the strict large-cell threshold.
  have hh : (q.cost:ℝ)*L^2≤(q.marks.card:ℝ) :=
    (mul_le_mul_of_nonneg_right hq (sq_nonneg L)).trans hlarge.le
  have hh' := (le_div_iff₀ (by positivity : 0<L^2)).mpr hh
  simpa [one_div,div_eq_mul_inv,mul_comm] using hh'

end LargeCell
end SharpSparseBases.Algorithm
