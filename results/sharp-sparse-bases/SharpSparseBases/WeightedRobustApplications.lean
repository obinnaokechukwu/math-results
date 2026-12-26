module
public import SharpSparseBases.WordGridBridge
public import SharpSparseBases.SolvedGridParameters
public import SharpSparseBases.WeightedUpper

/-! Actual robust weighted applications with deletion and bounded
completion, including literal input word families. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases
open WeightedAsymptotic

/-- Fixed-weight, fixed-spread genuine relation upper: source theorem
specialized to actual finite alphabet cardinalities and scalar range. -/
theorem robust_relation_upper {d : ℕ}
    (N : ℕ→ℕ) (X C : ℕ→Type) (Z : ℕ→Fin d→Type)
    [∀ n,Fintype (X n)] [∀ n,Fintype (C n)] [∀ n i,Fintype (Z n i)]
    [∀ n,DecidableEq (X n)] [∀ n,DecidableEq (C n)] [∀ n i,DecidableEq (Z n i)]
    [∀ n,Nonempty (X n)] [∀ n i,Nonempty (Z n i)]
    (E : ∀ n,C n→Finset (GridCell (X n) (Fin (N n)) (Z n)))
    (μ : ∀ n,C n→GridCell (X n) (Fin (N n)) (Z n)→ℝ)
    (hNpos : ∀ n,0<N n) (hcard : ∀ n,Fintype.card (X n)≤N n ∧ ∀ i,Fintype.card (Z n i)≤N n)
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (hx : Tendsto (fun n=>log (Fintype.card (X n):ℝ)/log (N n:ℝ)) atTop (𝓝 1))
    (hz : ∀ i,Tendsto (fun n=>log (Fintype.card (Z n i):ℝ)/log (N n:ℝ)) atTop (𝓝 1))
    (hm : ∀ᶠ n in atTop,0<Fintype.card (C n))
    (hu : Tendsto (fun n=>primeSparseU (d+2) (N n) (Fintype.card (C n))) atTop atTop)
    (hus : Tendsto (fun n=>primeSparseU (d+2) (N n) (Fintype.card (C n))/log (N n:ℝ)) atTop (𝓝 0))
    (Δ : ℝ) (hΔ : 1≤Δ)
    (hμ : ∀ n a,RequestMass (E n a) (μ n a))
    (hcoll : ∀ᶠ n in atTop,∀ a i,collisionProbability
       (fun j=>gridDelete (X:=X n) (Y:=Fin (N n)) (Z:=Z n) j) (E n a) (μ n a) i≤
       Δ/((Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n)))) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ B : GridBox (X n) (Fin (N n)) (Z n),
      B.covers (E n) Finset.univ ∧
      B.cost (fun _=>1)≤(1+δ)*sparseScale (d+2) (N n) (Fintype.card (C n)) := by
  classical
  let m (n : ℕ) := Fintype.card (C n)
  let P := solvedFixedParameters d N m 1
  let Amax : ℕ→ℝ := fun _=>(⌈((d+2:ℕ):ℝ)^2*Δ⌉₊:ℝ)
  let R (n : ℕ) : ℝ := Fintype.card (X n)
  let Q := solvedAxisCap N Z
  have H := sparse_range_lower (by omega : 2≤d+2) N m hN hm hu hus
  have hFixed : P.FixedRange Amax := solvedFixedParameters_range N m 1 Δ le_rfl hΔ H
  have hR : LogScale P.N R 1 := ⟨Eventually.of_forall fun n=>by
    change 0<(Fintype.card (X n):ℝ)
    exact_mod_cast Fintype.card_pos (α:=X n),hx⟩
  have hQ : LogScale P.N Q 0 := solvedAxisCap_scale N Z hN hz
  intro δ hδ
  have hOut := P.weighted_cover_upper Amax R Q (fun _=>Δ) hFixed hR hQ N X C Z E μ
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
    (Eventually.of_forall fun n=>by change (Fintype.card (X n):ℝ)≤(N n:ℝ); exact_mod_cast (hcard n).1)
    (Eventually.of_forall fun n=>solvedAxisCap_bound N Z n (hNpos n) (hcard n).2)
    (Eventually.of_forall fun _=>⟨hΔ,le_rfl⟩) hμ hcoll δ hδ
  filter_upwards [hOut,hN.eventually_gt_atTop 1,hm] with n hn hNn hmn
  obtain ⟨B,hcov,hcost⟩ := hn
  refine ⟨B,hcov,?_⟩
  have hPi : P.Pi n=1 := by simp [P,solvedFixedParameters,Parameters.Pi]
  unfold Parameters.J Parameters.L at hcost
  rw [hPi] at hcost
  have hJ := sparseU_lowerJ (h:=d+2) (N:=N n) (m:=m n) (by omega) (by exact_mod_cast hNn) hmn
  change B.cost (fun _=>1)≤(1+δ)*((d+2:ℕ):ℝ)/(d+1:ℕ)*(m n:ℝ)*
    lowerJ (d+2) (N n) (m n) 1/log (N n:ℝ) at hcost
  rw [hJ] at hcost
  apply hcost.trans_eq
  unfold sparseScale m
  have he : d+2-1=d+1 := by omega
  rw [he]
  ring

/-- Fixed-fraction deletion of actual solved representations preserves
the source upper constant, uniformly over all surviving relation choices. -/
theorem deleted_solved_representations_upper {d : ℕ}
    (N : ℕ→ℕ) (X C : ℕ→Type) (Z : ℕ→Fin d→Type)
    [∀ n,Fintype (X n)] [∀ n,Fintype (C n)] [∀ n i,Fintype (Z n i)]
    [∀ n,DecidableEq (X n)] [∀ n,DecidableEq (C n)] [∀ n i,DecidableEq (Z n i)]
    [∀ n,Nonempty (X n)] [∀ n i,Nonempty (Z n i)]
    (T : ∀ n,SolvedTable (X n) (C n) (Z n) (Fin (N n)))
    (E : ∀ n,C n→Finset (GridCell (X n) (Fin (N n)) (Z n)))
    (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (hsub : ∀ n a,E n a⊆solvedGrid (T n) a)
    (hsize : ∀ n a,c*((Fintype.card (X n):ℝ)*∏ j,Fintype.card (Z n j))≤(E n a).card)
    (hNpos : ∀ n,0<N n) (hcard : ∀ n,Fintype.card (X n)≤N n ∧ ∀ i,Fintype.card (Z n i)≤N n)
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (hx : Tendsto (fun n=>log (Fintype.card (X n):ℝ)/log (N n:ℝ)) atTop (𝓝 1))
    (hz : ∀ i,Tendsto (fun n=>log (Fintype.card (Z n i):ℝ)/log (N n:ℝ)) atTop (𝓝 1))
    (hm : ∀ᶠ n in atTop,0<Fintype.card (C n))
    (hu : Tendsto (fun n=>primeSparseU (d+2) (N n) (Fintype.card (C n))) atTop atTop)
    (hus : Tendsto (fun n=>primeSparseU (d+2) (N n) (Fintype.card (C n))/log (N n:ℝ)) atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ B : GridBox (X n) (Fin (N n)) (Z n),
      B.covers (E n) Finset.univ ∧
      B.cost (fun _=>1)≤(1+δ)*sparseScale (d+2) (N n) (Fintype.card (C n)) := by
  classical
  let μ (n : ℕ) (a : C n) := Classical.choose
    (solved_grid_deleted_collision (T n) a (E n a) (hsub n a) c hc (hsize n a))
  have hμ (n : ℕ) (a : C n) : RequestMass (E n a) (μ n a) :=
    (Classical.choose_spec (solved_grid_deleted_collision (T n) a (E n a) (hsub n a) c hc (hsize n a))).1
  have hcoll : ∀ᶠ n in atTop,∀ a i,collisionProbability
    (fun j=>gridDelete (X:=X n) (Y:=Fin (N n)) (Z:=Z n) j) (E n a) (μ n a) i≤
      (1/c)/((Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n))) := by
    filter_upwards [] with n a i
    simpa [μ,GridTuple,Fintype.card_pi] using
      (Classical.choose_spec (solved_grid_deleted_collision (T n) a (E n a) (hsub n a) c hc (hsize n a))).2 i
  exact robust_relation_upper N X C Z E μ hNpos hcard hN hx hz hm hu hus (1/c)
    ((le_div_iff₀ hc).mpr (by simpa using hc1)) hμ hcoll

/-- Literal full-word families with at most C completions of every
h−1 letters, regardless of intersections between different families. -/
theorem bounded_word_families_upper {d : ℕ} (N : ℕ→ℕ) (C : ℕ→Type)
    [∀ n,Fintype (C n)] [∀ n,DecidableEq (C n)]
    (E : ∀ n,C n→Finset (Fin (d+2)→Fin (N n)))
    (c : ℝ) (hc : 0<c) (K : ℕ)
    (hNpos : ∀ n,0<N n)
    (hsize : ∀ n a,c*(N n:ℝ)^(d+1)≤(E n a).card)
    (hK : ∀ n a (i : Fin (d+2)) (p : {j : Fin (d+2) // j≠i}→Fin (N n)),
      ((E n a).filter (fun w=>deleteCoordinate (α:=fun _ : Fin (d+2)=>Fin (N n)) i w=p)).card≤K)
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (hm : ∀ᶠ n in atTop,0<Fintype.card (C n))
    (hu : Tendsto (fun n=>primeSparseU (d+2) (N n) (Fintype.card (C n))) atTop atTop)
    (hus : Tendsto (fun n=>primeSparseU (d+2) (N n) (Fintype.card (C n))/log (N n:ℝ)) atTop (𝓝 0)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ B : GridBox (Fin (N n)) (Fin (N n)) (fun _ : Fin d=>Fin (N n)),
      (∀ a : C n,∃ w∈E n a,w 0∈B.rows ∧ (∀ i,w i.castSucc.succ∈B.middle i) ∧
        w (Fin.last (d+1))∈B.last) ∧
      B.cost (fun _=>1)≤(1+δ)*sparseScale (d+2) (N n) (Fintype.card (C n)) := by
  classical
  let X (n : ℕ) := Fin (N n)
  let Z (n : ℕ) (_ : Fin d) := Fin (N n)
  let _ : ∀ n,Nonempty (X n) := fun n=>⟨⟨0,hNpos n⟩⟩
  let _ : ∀ n i,Nonempty (Z n i) := fun n _=>⟨⟨0,hNpos n⟩⟩
  let G (n : ℕ) (a : C n) := (E n a).image wordFullGrid
  let μ (n : ℕ) (a : C n) := Classical.choose
    (wordFamily_grid_collision (hNpos n) (E n a) c hc K (hsize n a) (hK n a))
  have hμ (n : ℕ) (a : C n) : RequestMass (G n a) (μ n a) :=
    (Classical.choose_spec (wordFamily_grid_collision (hNpos n) (E n a) c hc K (hsize n a) (hK n a))).1
  have hcoll : ∀ᶠ n in atTop,∀ a i,collisionProbability
    (fun j=>gridDelete (X:=X n) (Y:=Fin (N n)) (Z:=Z n) j) (G n a) (μ n a) i≤
      max 1 ((K:ℝ)/c)/((Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n))) := by
    filter_upwards [] with n a i
    have hh := (Classical.choose_spec (wordFamily_grid_collision (hNpos n) (E n a) c hc K (hsize n a) (hK n a))).2 i
    simpa [G,μ,X,Z,GridTuple,Fintype.card_pi,pow_succ',Nat.cast_pow] using hh
  have hx : Tendsto (fun n=>log (Fintype.card (X n):ℝ)/log (N n:ℝ)) atTop (𝓝 1) := by
    simpa [X] using (LogScale.self hN).2
  have hz (i : Fin d) : Tendsto (fun n=>log (Fintype.card (Z n i):ℝ)/log (N n:ℝ)) atTop (𝓝 1) := hx
  have hcard (n : ℕ) : Fintype.card (X n)≤N n ∧ ∀ i,Fintype.card (Z n i)≤N n := by simp [X,Z]
  intro δ hδ
  filter_upwards [robust_relation_upper N X C Z G μ hNpos hcard hN hx hz hm hu hus
    (max 1 ((K:ℝ)/c)) (le_max_left _ _) hμ hcoll δ hδ] with n hn
  obtain ⟨B,hcov,hcost⟩ := hn
  refine ⟨B,?_,hcost⟩
  intro a
  obtain ⟨p,hp,hm⟩ := hcov a (Finset.mem_univ _)
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨w,hw,(gridWord_meets_iff B w).mp hm⟩

end SharpSparseBases
