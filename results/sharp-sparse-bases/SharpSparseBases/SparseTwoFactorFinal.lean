module
public import SharpSparseBases.SparsePermutations
public import SharpSparseBases.SparseFinalCorollaries
public import Mathlib.Data.ZMod.Basic
/-! # Source constant four and hard permutations for every order. -/
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
universe u

/-- Literal two-factor critical maximum and leading constant four. -/
theorem group_two_worst_actual (G : ℕ→Type u) [∀ n,Group (G n)]
    [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) :
    Tendsto (fun n=>(worstCostsAtMost ⌊sqrt (Fintype.card (G n):ℝ)⌋₊
      (groupBasisMin (G:=G n) 2):ℝ)/
      (sqrt (Fintype.card (G n):ℝ)*log (log (Fintype.card (G n):ℝ))/log (Fintype.card (G n):ℝ)))
      atTop (𝓝 4) := by
  have h := group_critical_worst_actual 0 G hN
  norm_num [criticalScale,criticalTargets,sqrt_eq_rpow] at h ⊢
  exact h

/-- Literal critical typical group basis with coefficient four. -/
theorem group_two_typical_actual (G : ℕ→Type u) [∀ n,Group (G n)]
    [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) :
    ∀ ε : ℝ,0<ε→Tendsto (fun n=>uniformProbability (G n) ⌊sqrt (Fintype.card (G n):ℝ)⌋₊
      (fun S=> (1-ε)*4≤(groupBasisMin 2 S:ℝ)/
          (sqrt (Fintype.card (G n):ℝ)*log (log (Fintype.card (G n):ℝ))/log (Fintype.card (G n):ℝ)) ∧
        (groupBasisMin 2 S:ℝ)/
          (sqrt (Fintype.card (G n):ℝ)*log (log (Fintype.card (G n):ℝ))/log (Fintype.card (G n):ℝ))≤(1+ε)*4)) atTop (𝓝 1) := by
  have h := group_critical_typical_actual 0 G hN
  norm_num [criticalScale,criticalTargets,sqrt_eq_rpow] at h ⊢
  exact h

/-- Actual hard permutation family on Fin N for arbitrary varying orders:
cyclic group product table supplies the hard requests, no assumption of
distinct arbitrary permutations needed. -/
theorem permutations_critical_lower {ε : ℝ} (he0 : 0<ε) (he1 : ε<1)
    (N : ℕ→ℕ) (hNp : ∀ n,0<N n)
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) :
    ∀ᶠ n in atTop,∃ perms : Fin (criticalTargets 2 (N n))→Equiv.Perm (Fin (N n)),
      ∀ R C : Finset (Fin (N n)), (∀ a,∃ x∈R,perms a x∈C)→
        lowerBudget 2 ε (N n) (criticalTargets 2 (N n)) 1<R.card+C.card := by
  classical
  let _ : ∀ n,NeZero (N n) := fun n=>⟨Nat.ne_of_gt (hNp n)⟩
  let G (n : ℕ) := Multiplicative (ZMod (N n))
  let _ : ∀ n,Group (G n) := fun _=>inferInstance
  let _ : ∀ n,Fintype (G n) := fun _=>inferInstance
  let _ : ∀ n,DecidableEq (G n) := fun _=>inferInstance
  have hc (n : ℕ) : Fintype.card (G n)=N n := by
    exact (Fintype.card_congr (show G n≃ZMod (N n) from Equiv.refl _)).trans (ZMod.card _)
  have hGc : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop := by simpa only [hc] using hN
  have hhard := permutations_critical_lower_of_groups he0 he1 G hGc
  filter_upwards [hhard] with n hn
  rw [hc] at hn
  obtain ⟨p,hp⟩ := hn
  let f : G n≃Fin (N n) := (Fintype.equivFin _).trans (finCongr (hc n))
  let perms (a : Fin (criticalTargets 2 (N n))) : Equiv.Perm (Fin (N n)) :=
    (f.symm.trans (p a)).trans f
  refine ⟨perms,?_⟩
  intro R C hcov
  let R' := R.map f.symm.toEmbedding
  let C' := C.map f.symm.toEmbedding
  have hcover : ∀ a : Fin (criticalTargets 2 (N n)),∃ x∈R',p a x∈C' := by
    intro a
    obtain ⟨x,hx,hy⟩ := hcov a
    refine ⟨f.symm x,Finset.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
    exact Finset.mem_map.mpr ⟨perms a x,hy,by simp [perms]⟩
  simpa [R',C',Finset.card_map] using hp R' C' hcover

/-- Lower leading constant 4 for actual permutation families of floor sqrt N
requests; at each sufficiently large N choose a genuine hard family. -/
theorem permutations_hard_leading (N : ℕ→ℕ) (hNp : ∀ n,0<N n)
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) :
    ∀ ε : ℝ,0<ε→∀ᶠ n in atTop,
      ∃ perms : Fin (criticalTargets 2 (N n))→Equiv.Perm (Fin (N n)),
      ∀ R C : Finset (Fin (N n)), (∀ a,∃ x∈R,perms a x∈C)→
        (4-ε)*criticalScale 2 (N n)<(R.card:ℝ)+C.card := by
  intro ε he
  let δ := min (ε/8) (1/2)
  have hd : 0<δ := by unfold δ;positivity
  have hd1 : δ<1 := (min_le_right _ _).trans_lt (by norm_num)
  have ha : 4-ε<4*(1-δ) := by
    have h := min_le_left (ε/8) (1/2)
    unfold δ;linarith
  have hr := critical_two_lower_constant (ε:=δ) hd1 (fun n=>(N n:ℝ)) hN
  filter_upwards [permutations_critical_lower hd hd1 N hNp hN,
    hr.eventually (lt_mem_nhds ha),hN.eventually_gt_atTop (exp 1)] with n hn hratio hNn
  obtain ⟨p,hp⟩ := hn
  refine ⟨p,?_⟩
  intro R C hcov
  have hNpos : 0<(N n:ℝ) := by exact_mod_cast hNp n
  have hL : 1<log (N n:ℝ) := (lt_log_iff_exp_lt hNpos).mpr hNn
  have hs : 0<criticalScale 2 (N n) := by
    unfold criticalScale
    exact div_pos (mul_pos (rpow_pos_of_pos hNpos _) (log_pos hL)) (by linarith)
  change 4-ε<(lowerBudget 2 δ (N n) (criticalTargets 2 (N n)) 1:ℝ)/criticalScale 2 (N n) at hratio
  exact ((lt_div_iff₀ hs).mp hratio).trans (by exact_mod_cast hp R C hcov)

end SharpSparseBases
