module
public import SharpSparseBases.UnweightedMomentVerified
public import SharpSparseBases.UnweightedPivot
public import SharpSparseBases.SolvedGridUpper
import all SharpSparseBases.WitnessGreedy
import all SharpSparseBases.UnweightedWitness

/-! # Actual source unweighted local row-or-pivot covering step -/
@[expose] public section
namespace SharpSparseBases
open Real
universe u
variable {X A Y : Type u} {d b k : ℕ} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [DecidableEq A] [Nonempty A]
  [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] [∀ i,DecidableEq (Z i)]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]

noncomputable def unweightedMomentC (R r N d b k S : ℕ) (Q H : ℝ) : ℝ :=
  let τ := (N:ℝ)/((b-k+1:ℕ):ℝ)^(d+1)
  let θ := ((k-1:ℕ):ℝ)/((r-1:ℕ):ℝ)
  let D := overlapLoss d b k N Q
  let M := min (exp ((k:ℝ)*r*((b:ℝ)^(d+1)/N)))
    (exp (2*sqrt ((k:ℝ)*r*((b:ℝ)^(d+1)/N))))
  let μ := (R:ℝ)*(((r-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)^(d+1)/(N:ℝ)^k)
  D*(exp (τ*θ^2*H)*(1+(r:ℝ)/R*(2*τ*θ+τ^2*θ^2))+((S:ℝ)+1)*M/μ)

omit [Nonempty X] [Nonempty A] [∀ i,Nonempty (Z i)] [Fintype Y] [Nonempty Y] in
/-- The actual greedy row cover and sampled columns form a physical box. -/
theorem unweighted_sample_box (T : SolvedTable X A Z Y) (s : UnweightedSample Z Y b)
    (rows : Finset X) (W : ℝ) (hW : 0≤W) :
    ∃ B : GridBox X Y Z,B.covers (solvedGrid T) (coveredRows (fun x=>sampleRowCover T x s) rows) ∧
      B.cost (fun _=>W) ≤ (rows.card:ℝ)+W*(d+1:ℕ)*b := by
  classical
  let B : GridBox X Y Z := ⟨rows,fun i=>Finset.univ.image (s.1 i),Finset.univ.image s.2⟩
  refine ⟨B,?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp ha
    unfold sampleRowCover at h
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at h
    obtain ⟨z,hz,hy⟩ := h
    refine ⟨(x,z,T.F x a z),(mem_solvedGrid _ _ _ _ _).mpr rfl,⟨hx,?_,?_⟩⟩
    · intro i
      obtain ⟨j,hj⟩ := hz i
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
    · obtain ⟨j,hj⟩ := hy
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  · unfold GridBox.cost B
    have hmid : (∑ i : Fin d,W*((Finset.univ.image (s.1 i)).card:ℝ)) ≤ (d:ℝ)*W*b := by
      calc
        _ ≤ ∑ _i : Fin d,W*(b:ℝ) := Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_fin b))) hW)
        _ = _ := by simp; ring
    have hlast : W*((Finset.univ.image s.2).card:ℝ)≤W*b :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_fin b))) hW
    push_cast
    nlinarith

omit [Nonempty X] [DecidableEq A] [Nonempty A] [∀ i,Nonempty (Z i)] [Fintype Y] [Nonempty Y] in
/-- The actual common-row column subset and fixed tuple form a physical box. -/
theorem unweighted_pivot_box (T : SolvedTable X A Z Y) (x : X) (z : Tuple Z)
    (rows : Finset X) (cols : Finset {y // y∈rowOutputs T x z}) (W : ℝ) :
    ∃ B : GridBox X Y Z,B.covers (solvedGrid T) (pivotCovered T x z rows cols) ∧
      B.cost (fun _=>W) = (rows.card:ℝ)+W*(d+(cols.card:ℝ)) := by
  classical
  let B : GridBox X Y Z := ⟨rows,fun i=>{z i},cols.image Subtype.val⟩
  refine ⟨B,?_,?_⟩
  · intro a ha
    obtain ⟨y,hy,l,hl,he⟩ := (pivotCovered_mem T x z rows cols a).mp ha
    exact ⟨(y,z,l.val),(mem_solvedGrid _ _ _ _ _).mpr he.symm,⟨hy,fun i=>Finset.mem_singleton_self _,Finset.mem_image.mpr ⟨l,hl,rfl⟩⟩⟩
  · unfold GridBox.cost B
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    simp
    ring

/-- Every residual symbol set in the finite parameter envelope has a
nonempty actual local covered set and source cost per symbol. The branch is
decided on actual overlapTotal, not assumed probabilistic success. -/
theorem unweighted_local_step (T : SolvedTable X A Z Y) (hk : 0<k) (hkb:k≤b)
    (hkr:k≤Fintype.card A) (hr:2≤Fintype.card A)
    (Q H W δ budget : ℝ) (S s : ℕ)
    (hQ:1≤Q) (hH:0<H) (hW:1≤W) (hδ:0<δ) (hδ':δ<1)
    (hsize:∀ i,1/(Fintype.card (Z i):ℝ)≤Q/(Fintype.card Y:ℝ))
    (hC:0<unweightedMomentC (Fintype.card X) (Fintype.card A) (Fintype.card Y) d b k S Q H)
    (hC2:unweightedMomentC (Fintype.card X) (Fintype.card A) (Fintype.card Y) d b k S Q H≤2)
    (hs:0<s) (hsS:(s:ℝ)≤(S:ℝ)*H/(2*Fintype.card A))
    (hpivot:4/H*((s:ℝ)+W*(d+(Fintype.card A:ℝ)/s))≤budget)
    (hgreedy:1/((1-δ)*k)+W*(d+1:ℕ)*b/(δ^2*(Fintype.card A:ℝ)/2)≤budget) :
    ∃ B : GridBox X Y Z,∃ U : Finset A,
      U.Nonempty ∧ B.covers (solvedGrid T) U ∧ B.cost (fun _=>W)≤(U.card:ℝ)*budget := by
  classical
  let C := unweightedMomentC (Fintype.card X) (Fintype.card A) (Fintype.card Y) d b k S Q H
  let Ns (x : X) := (Finset.univ : Finset X).filter (fun y=>y≠x ∧ H<overlapTotal T x y)
  by_cases hlarge : ∃ x,S≤(Ns x).card
  · obtain ⟨x,hx⟩ := hlarge
    obtain ⟨neighbors,hsub,hn⟩ := Finset.exists_subset_card_eq hx
    obtain ⟨z,rows,cols,_,hrc,hpos,hcost⟩ := commonRow_pivot T x neighbors H W hH hW
      (fun y hy=>(Finset.mem_filter.mp (hsub hy)).2.2) hs (hn.symm ▸ hsS)
    let U := pivotCovered T x z rows cols
    obtain ⟨B,hB,hBc⟩ := unweighted_pivot_box T x z rows cols W
    rw [hrc] at hBc
    exact ⟨B,U,Finset.card_pos.mp hpos,hB,hBc.le.trans (hcost.trans (by
      rw [mul_comm (U.card:ℝ) budget]
      exact mul_le_mul_of_nonneg_right hpivot (by positivity)))⟩
  · push Not at hlarge
    have hm (a : A) : uniformMean (fun s : UnweightedSample Z Y b => (totalMarkedCount (k:=k) T a s)^2) ≤
        C*((Fintype.card X:ℝ)*(((Fintype.card A-1).choose (k-1):ℝ)*(b.descFactorial k:ℝ)^(d+1)/(Fintype.card Y:ℝ)^k))^2 := by
      have h := markedSecondMoment_verified T a hk hkb hkr hr Q H S hQ hsize hlarge
      exact h
    obtain ⟨sample,rows,hu,hrow⟩ := unweightedGreedy T hk hkb hkr δ C hδ hδ' hC hm
    let U := coveredRows (fun x=>sampleRowCover T x sample) rows
    have hlow : δ^2*(Fintype.card A:ℝ)/2≤(U.card:ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) hC hC2).trans hu
    have hpos : 0<(U.card:ℝ) := lt_of_lt_of_le (by positivity) hlow
    obtain ⟨B,hB,hBc⟩ := unweighted_sample_box T sample rows W (zero_le_one.trans hW)
    refine ⟨B,U,Finset.card_pos.mp (by exact_mod_cast hpos),hB,hBc.trans ?_⟩
    have ht : 0<(1-δ)*(k:ℝ) := by positivity
    have hrows : (rows.card:ℝ)≤(U.card:ℝ)/((1-δ)*k) := (le_div_iff₀ ht).mpr hrow
    have hsamp : W*(d+1:ℕ)*b ≤ (U.card:ℝ)*(W*(d+1:ℕ)*b/(δ^2*(Fintype.card A:ℝ)/2)) := by
      have hd : 0<δ^2*(Fintype.card A:ℝ)/2 := by positivity
      have h := mul_le_mul_of_nonneg_right hlow (show 0≤W*(d+1:ℕ)*b/(δ^2*(Fintype.card A:ℝ)/2) by positivity)
      have he : (δ^2*(Fintype.card A:ℝ)/2)*(W*(d+1:ℕ)*b/(δ^2*(Fintype.card A:ℝ)/2))=W*(d+1:ℕ)*b := by field_simp [hd.ne']
      rwa [he] at h
    calc
      _ ≤ U.card*(1/((1-δ)*k)+W*(d+1:ℕ)*b/(δ^2*(Fintype.card A:ℝ)/2)) := by
        rw [mul_add]; simpa [div_eq_mul_inv,mul_assoc] using add_le_add hrows hsamp
      _ ≤ _ := mul_le_mul_of_nonneg_left hgreedy (by positivity)

end SharpSparseBases
