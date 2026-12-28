module

public import DoubleCritical.CoverageActualMasks

/-! # Match the unrestricted actual draw event to the finite product tail.
Transpose the independent name draws, restrict to exactly the representative
word positions, and match the uncovered indicator point by point. This
proves the exponential factor in (12) for the actual count event. -/

@[expose] public section
namespace DoubleCritical.SpecialForms
open IncidencePlane FiniteExposure
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d : ℕ}
local notation "P" => Phases (Block E m) d
local notation "B" => BinName (3^(d-1))
local notation "J" => P×Fin m
local notation "Z" => Fin m×TernaryWord d
local notation "X" => Fin m×B
-- The dimension bound and list are explicit in the declaration heads below.

def drawTranspose : (J→B→B) ≃ (X→P→B) where
  toFun f := fun x π=>f (π,x.1) x.2
  invFun g := fun j b=>g (j.2,b) j.1
  left_inv f:=by funext j b; cases j; rfl
  right_inv g:=by funext x π; cases x; rfl

noncomputable def coveragePosEmbedding (hd : 1≤d) : Z↪X :=
  ⟨fun z=>(z.1,wordPosition (d:=d) hd z.2),fun _x _y he=>
    Prod.ext (congrArg (fun v : X => v.1) he)
      ((wordPosition (d:=d) hd).injective (congrArg (fun v : X => v.2) he))⟩

noncomputable def coverageIndex (hd : 1≤d) : Fin (Fintype.card Z) ↪ X :=
  (Fintype.equivFin Z).symm.toEmbedding.trans (coveragePosEmbedding hd)

omit [Field E] [DecidableEq E] in
/-- The sum in the tail lemma is literally the number of uncovered
representative positions in the full independent draw sample. -/
theorem draw_uncovered_number (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (g : J→B→B) :
    uncoveredNumber (uncoveredVectors (selectedNames I))
      (restrictFunction (coverageIndex hd) (drawTranspose g))=
      ((uncoveredMasks hd (drawMaskFamily (selectedFamily I) g)).card:ℝ) := by
  classical
  rw [uncoveredNumber,uncoveredMasks,Finset.natCast_card_filter]
  apply Fintype.sum_equiv (Fintype.equivFin Z).symm
  intro i
  unfold exposedIndicator
  have he : restrictFunction (coverageIndex hd) (drawTranspose g) i∈uncoveredVectors (selectedNames I) ↔
      ∀ π : P,wordPosition (d:=d) hd ((Fintype.equivFin Z).symm i).2∉
        drawMaskFamily (selectedFamily I) g (π,((Fintype.equivFin Z).symm i).1) := by
    rw [uncovered_vector_mem]
    simp only [restrictFunction,coverageIndex,coveragePosEmbedding,Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk,drawTranspose,drawMaskFamily,mem_drawMask,selectedFamily]
    rfl
  simp [he]

omit [Field E] in
theorem actual_draw_tail (hd : 1≤d) (I : Finset (Phases (Block E m) d × BinName (3^(d-1)))) (hI : I.card≤10*3^(d-1))
    (hphase : ∀ π,4*(I.filter (fun i=>i.1=π)).card+3^(d-1)≤4*(9*3^(d-1))) :
    ((coverageDrawBad hd I).card:ℝ)≤
      (@Fintype.card (J→B→B)
        (@Pi.instFintype (Phases (Block E m) d × Fin m)
          (fun _ => BinName (3^(d-1)) → BinName (3^(d-1))) (Classical.decEq (Phases (Block E m) d × Fin m)) inferInstance
          (fun _ => @Pi.instFintype (BinName (3^(d-1))) (fun _ => BinName (3^(d-1)))
            inferInstance inferInstance (fun _ => inferInstance))) : ℝ)*Real.exp (((2000*3^(d-1):ℕ):ℝ)-
        ((3*3^(d-1)*m:ℕ):ℝ)/200) := by
  classical
  let drawVectorF : Fintype (P→B) := @Pi.instFintype (Phases (Block E m) d)
    (fun _ => BinName (3^(d-1))) inferInstance inferInstance (fun _ => inferInstance)
  let T : Finset (Fin (Fintype.card Z) → P → B) :=
    coverageFailure (N:=Fintype.card Z) (uncoveredVectors (selectedNames I)) (2000*3^(d-1):ℕ)
  have hsub : (coverageDrawBad hd I).map (drawTranspose (E:=E) (m:=m) (d:=d)).toEmbedding⊆
      restrictionEvent (coverageIndex hd) T := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hf
    change drawTranspose g∈restrictionEvent (coverageIndex hd) T
    have hT : restrictFunction (coverageIndex hd) (drawTranspose g)∈T := by
      change _∈coverageFailure (N:=Fintype.card Z) (uncoveredVectors (selectedNames I)) (2000*3^(d-1):ℕ)
      simp only [coverageFailure,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [draw_uncovered_number]
      simp only [coverageDrawBad,Finset.mem_filter,Finset.mem_univ,true_and] at hg
      exact_mod_cast hg
    simp only [restrictionEvent,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hT
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map] at hcard
  have htail := restricted_coverage_tail (selectedNames I) (show Fin (Fintype.card Z) ↪ X from coverageIndex (m:=m) hd)
    (2000*3^(d-1):ℕ) (actual_name_fraction I hI hphase)
  have hN : Fintype.card Z=3*3^(d-1)*m := by
    rw [Fintype.card_prod,Fintype.card_fin,ternary_word_card (d:=d) hd,Nat.mul_comm]
  calc
    _ ≤ ((restrictionEvent (coverageIndex hd) T).card:ℝ) := by exact_mod_cast hcard
    _ ≤ (Fintype.card (X→P→B):ℝ)*Real.exp
        (((2000*3^(d-1):ℕ):ℝ)-(Fintype.card Z:ℝ)/200) := htail
    _ = _ := by rw [hN,←Fintype.card_congr (drawTranspose (E:=E) (m:=m) (d:=d))]

end DoubleCritical.SpecialForms
