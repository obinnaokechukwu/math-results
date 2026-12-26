module
public import SharpSparseBases.FiniteFiftyMomentBridge
public import SharpSparseBases.UnweightedOrdinaryPair
public import SharpSparseBases.UnweightedDiagonal

/-! # Literal finite-50 theorem from the actual ordinary and diagonal estimates. -/
@[expose] public section
namespace SharpSparseBases
namespace FiniteFifty
open Real
open scoped Pointwise
universe u
variable {X A Y : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype A] [DecidableEq A]

omit [Fintype A] in
theorem lowOverlapMoment_verified (T : SolvedTable X A EmptyMiddle Y)
    (N : ℕ) (hN : 3≤N) (hlarge : 250≤log (N:ℝ)) (hX : Fintype.card X=N) (hY : Fintype.card Y=N) :
    LowOverlapMoment T (log N) := by
  classical
  intro S hrlo hrhi hbad a
  let r := S.card
  let L := log (N:ℝ)
  let b := bParam L r
  let k := kParam L
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hc : Fintype.card {a // a∈S}=r := Fintype.card_coe _
  have hL : 250≤L := hlarge
  have hrlo' : exp (L/2)/L<(r:ℝ) := hrlo
  have hrhi' : (r:ℝ)≤exp (L/2) := hrhi
  obtain ⟨hk3,_,_,hkb,hbr,_⟩ := parameters_legal hL hrlo' hrhi'
  have hkr := hkb.trans hbr
  have hXp : (Fintype.card X:ℝ)=exp L := by rw [hX,show L=log (N:ℝ) by rfl,exp_log hNp]
  have hYp : (Fintype.card Y:ℝ)=exp L := by rw [hY,show L=log (N:ℝ) by rfl,exp_log hNp]
  have hh := finite50_moment_of_pairs (restrictTargets T S) L hL hXp hYp
    (by rw [hc];exact hrlo') (by rw [hc];exact hrhi') (by simpa only [hc] using hbad) a
  -- use actual ordinary and diagonal estimates at d=0; all intermediate axis
  -- size constraints are vacuous, and overlapLoss 0 is exactly one.
  change _≤momentCParam L r*(muParam L r)^2
  rw [←hc]
  have hkb' : k≤bParam L (Fintype.card {a // a∈S}) := by rwa [hc]
  apply hh
  · intro x y hxy hH
    have ho := unweighted_ordinary_pair (restrictTargets T S) x y hxy a
      (show 0<k by omega) hkb' (by rw [hc];exact hkr) (by rw [hc];omega)
      1 (HParam L (Fintype.card {a // a∈S})) (by norm_num) (fun i=>Fin.elim0 i) hH
    simp only [overlapLoss,ite_true,Nat.zero_add,pow_one,mul_one] at ho
    -- exact scalar τ and θ; normalize B=b-k+1.
    simpa only [k,tauParam,thetaParam,BParam,hYp] using ho
  · intro x
    have hd := unweighted_diagonal_bound (restrictTargets T S) x a
      (show 0<k by omega) hkb' 1 (by norm_num) (fun i=>Fin.elim0 i)
    simp only [overlapLoss,ite_true,Nat.zero_add,pow_one,mul_one] at hd
    simpa only [k,MParam,hYp,mul_div_assoc] using hd
/-- Actual finite constant with no low-overlap premise. -/
theorem pair_finite_fifty_verified (T : SolvedTable X A EmptyMiddle Y)
    (N : ℕ) (hN : 3≤N) (hX : Fintype.card X=N) (hY : Fintype.card Y=N)
    (S : Finset A) (hS : (S.card:ℝ)≤sqrt N) :
    ∃ R : Finset X, ∃ C : Finset Y, S⊆pairCover T R C ∧
      ((R.card:ℝ)+C.card)≤50*sqrt N*log (log N)/log N := by
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  by_cases h : (N:ℝ)≤exp 250
  · obtain ⟨R,C,hcov,hcost⟩ := finish_pair T S
    refine ⟨R,C,hcov,?_⟩
    have hb := small_order_bound (by exact_mod_cast hN) h
    have hrootp : 0<sqrt (N:ℝ) := sqrt_pos.2 hNp
    have hm := mul_le_mul_of_nonneg_right hb hrootp.le
    have he : (1+1/sqrt (N:ℝ))*sqrt N=1+sqrt N := by field_simp; ring
    rw [he] at hm
    have hcost' : ((R.card:ℝ)+C.card)≤1+S.card := by exact_mod_cast hcost
    exact hcost'.trans ((add_le_add_right hS 1).trans (by convert hm using 1; ring))
  · have hL : 250≤log (N:ℝ) := (le_log_iff_exp_le hNp).mpr (le_of_not_ge h)
    exact pair_finite_fifty_of_moment T N hN hX hY S hS (lowOverlapMoment_verified T N hN hL hX hY)

theorem latin_finite_fifty_verified {G A : Type u} [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] [Nonempty G]
    (T : LatinTable (fun _ : Fin 2 => G) A) (hN : 3≤Fintype.card G)
    (S : Finset A) (hS : (S.card:ℝ)≤sqrt (Fintype.card G)) :
    ∃ B : Box (fun _ : Fin 2 => G), Covers T.map B S ∧
      (unitCost B:ℝ)≤50*sqrt (Fintype.card G)*log (log (Fintype.card G))/log (Fintype.card G) := by
  obtain ⟨R,C,hcov,hcost⟩ := pair_finite_fifty_verified (latinPairSolved T) (Fintype.card G) hN rfl rfl S hS
  exact ⟨pairBox R C,hcov.trans (latin_pair_covered T R C),by simpa [pairBox_cost] using hcost⟩

theorem group_finite_fifty_verified {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (hN : 3≤Fintype.card G) (S : Finset G) (hS : (S.card:ℝ)≤sqrt (Fintype.card G)) :
    ∃ B : Finset G, S⊆B^2 ∧
      (B.card:ℝ)≤50*sqrt (Fintype.card G)*log (log (Fintype.card G))/log (Fintype.card G) := by
  classical
  obtain ⟨B,hcov,hcost⟩ := latin_finite_fifty_verified (groupLatinTable G 2) hN S hS
  let C := B 0 ∪ B 1
  refine ⟨C,?_,?_⟩
  · intro a ha
    obtain ⟨t,ht,he⟩ := (mem_outputs groupProduct B a).mp (hcov ha)
    rw [←common_group_outputs_eq_pow C 2]
    refine (mem_outputs groupProduct (commonBox C) a).mpr ⟨t,?_,he⟩
    intro i
    fin_cases i
    · exact Finset.mem_union_left _ (ht 0)
    · exact Finset.mem_union_right _ (ht 1)
  · have hc : (C.card:ℝ)≤(B 0).card+(B 1).card := by exact_mod_cast Finset.card_union_le (B 0) (B 1)
    exact hc.trans (by simpa [unitCost,Fin.sum_univ_two] using hcost)

end FiniteFifty
end SharpSparseBases
