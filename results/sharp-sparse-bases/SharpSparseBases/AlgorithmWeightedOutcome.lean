module
public import SharpSparseBases.AlgorithmWeightedChoice
public import SharpSparseBases.AlgorithmRows
import all SharpSparseBases.WeightedGreedy
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm
open WeightedGreedy WeightedMarked

def decodeWord {N b : ℕ} (hN : 0<N) (word : List (ColumnToken b N)) :
    WeightedMarked.Sample N b :=
  fun i => (word[i.val]?.map Prod.snd).getD ⟨0,hN⟩

theorem decodeTokenWord {b N : ℕ} (hN : 0<N) (Y : WeightedMarked.Sample N b) :
    decodeWord hN (tokenWord Y) = Y := by
  funext i
  simp [decodeWord,tokenWord,i.isLt]

def weightedOutcome {R C N : ℕ} (hN : 0<N) (ε : ℚ) (b g k : ℕ)
    (I : Fin R→Finset (Fin N)) (marks : Fin R→Fin N→Finset (Fin C)) :
    Option (WeightedMarked.Sample N b × Finset (Fin R)) :=
  (weightedChoice b g k I marks).map fun word =>
    let Y := decodeWord hN word
    (Y,selectRows (fun x=>rowCover (I x) (marks x) Y) ((1-ε)*(g:ℚ)*k))

theorem weightedOutcome_correct {R C N : ℕ} (hN : 0<N) (ε : ℚ) (hε0 : 0<ε) (hε1 : ε<1)
    (b g k : ℕ) (hg : 0<g) (hk : 0<k) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (hm : ∀ x y,y∈I x→g≤(marks x y).card)
    (hA : 0<average (fun Y : WeightedMarked.Sample N b=>Jprime g k I marks Y))
    (hC : 0<average (fun Y : WeightedMarked.Sample N b=>K k I marks Y)) :
    ∃ Y rows,weightedOutcome hN ε b g k I marks=some (Y,rows) ∧
      (rows.card:ℝ)*((1-(ε:ℝ))*(g:ℝ)*k)≤
        (coveredRows (fun x=>rowCover (I x) (marks x) Y) rows).card ∧
      (ε:ℝ)^2*(average (fun Y : WeightedMarked.Sample N b=>Jprime g k I marks Y))^2/
        average (fun Y : WeightedMarked.Sample N b=>K k I marks Y)≤
        (coveredRows (fun x=>rowCover (I x) (marks x) Y) rows).card := by
  classical
  obtain ⟨Y,hY,hs⟩ := weightedChoice_score hN b g k I marks
  let A := average (fun Y : WeightedMarked.Sample N b=>Jprime g k I marks Y)
  let B := average (fun Y : WeightedMarked.Sample N b=>K k I marks Y)
  let J := Jprime g k I marks Y
  let V := K k I marks Y
  let cover := fun x=>rowCover (I x) (marks x) Y
  let t := (1-ε)*(g:ℚ)*k
  let rows := selectRows cover t
  let U := coveredRows cover rows
  have ht : 0<t := by unfold t; positivity
  obtain ⟨hc,hstop⟩ := selectRows_correct cover t ht
  have hc' : (rows.card:ℝ)*((1-(ε:ℝ))*(g:ℝ)*k)≤U.card := by exact_mod_cast hc
  have hstop' : ∀ x,((cover x \ U).card:ℝ)<(1-(ε:ℝ))*(g:ℝ)*k := by
    intro x
    exact_mod_cast hstop x
  refine ⟨Y,rows,?_,hc',?_⟩
  · simp [weightedOutcome,hY,decodeTokenWord,rows,t,cover]
  change A*B≤2*B*J-A*V at hs
  have hV0 : 0≤V := K_nonneg I marks Y
  have hA' : 0<A := hA
  have hB' : 0<B := hC
  have hJ : 0<J := by
    by_contra! h
    nlinarith [mul_nonneg hA'.le hV0,mul_nonpos_of_nonneg_of_nonpos hB'.le h,mul_pos hA' hB']
  have hratio : A^2*V≤B*J^2 := by
    have h1 := mul_le_mul_of_nonneg_left hs hA'.le
    have h2 := mul_nonneg hB'.le (sq_nonneg (J-A))
    nlinarith
  have hε : 0<(ε:ℝ) := by exact_mod_cast hε0
  have hmass : (ε:ℝ)*J≤∑ c∈U,Z k I marks Y c :=
    penalty_total_mass I marks Y U hm hε.le hstop'
  have hsq := (pow_le_pow_left₀ (mul_nonneg hε.le hJ.le) hmass 2).trans
    (served_mass_square I marks Y U)
  change ((ε:ℝ)*J)^2≤(U.card:ℝ)*V at hsq
  have hV : 0<V := by
    by_contra! h
    have he : V=0 := le_antisymm h hV0
    rw [he,mul_zero] at hsq
    nlinarith [mul_pos hε hJ]
  change (ε:ℝ)^2*A^2/B≤(U.card:ℝ)
  apply (div_le_iff₀ hB').mpr
  apply le_of_mul_le_mul_right _ hV
  calc
    _ = (ε:ℝ)^2*(A^2*V) := by ring
    _ ≤ (ε:ℝ)^2*(B*J^2) := mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
    _ = B*((ε:ℝ)*J)^2 := by ring
    _ ≤ B*((U.card:ℝ)*V) := mul_le_mul_of_nonneg_left hsq hB'.le
    _ = _ := by ring

end SharpSparseBases.Algorithm
