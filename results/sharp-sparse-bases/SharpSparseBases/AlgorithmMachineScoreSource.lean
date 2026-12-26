module
public import SharpSparseBases.AlgorithmMachineScoreLoopTape
public import SharpSparseBases.AlgorithmClearedScore

/-! Exact source mapping from every cleared rational coefficient term
to the actual physical signed-score job. A raw degree index is computed
from degree keys only, never the future numeric coefficient. This
module connects the ordinary score machine to source score semantics;
construction of the raw packet itself remains a separate phase. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ScoreLoop
set_option synthInstance.maxSize 1000
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

def jobOf {α : Type} (b T W M V : ℕ) (pre : List α) (ss : List (List α))
    (t : ℤ×CoefficientTerm α) : Job :=
  let fs:=aggregate (sampleOf t.2.factors pre ss)
  let w:=FactorLoop.commonWidth fs T W
  ⟨t.2.caps,fs,b,T,W,M,t.2.query,
    (CoeffLoop.degreeOffset t.2.query (degrees t.2.caps)).getD 0,V-w,t.1.natAbs,decide (0≤t.1)⟩

theorem jobOf_value {α : Type} (b T W M V : ℕ) (pre : List α) (ss : List (List α))
    (t : ℤ×CoefficientTerm α) :
    (jobOf b T W M V pre ss t).value=coefficientCount t.2 pre ss := rfl

theorem jobOf_valid {α : Type} (b T W M V : ℕ) (pre : List α) (ss : List (List α))
    (t : ℤ×CoefficientTerm α)
    (hcap : ∀ x∈t.2.caps,x<2^b)
    (hquery : BoundedDegree t.2.caps t.2.query)
    (hmon : ∀ f∈aggregate (sampleOf t.2.factors pre ss),∀ m∈f,
        m.1.length=t.2.caps.length ∧ ∀ x∈m.1,x<2^b)
    (hT : ∀ f∈aggregate (sampleOf t.2.factors pre ss),f.length≤2^T)
    (hW : ∀ f∈aggregate (sampleOf t.2.factors pre ss),∀ m∈f,m.2≤2^W)
    (hM : ∀ f∈aggregate (sampleOf t.2.factors pre ss),f.length≤M)
    (hw : FactorLoop.commonWidth (aggregate (sampleOf t.2.factors pre ss)) T W≤V)
    (hc : t.1.natAbs<2^V) :
    (jobOf b T W M V pre ss t).Valid ∧ (jobOf b T W M V pre ss t).accWidth=V := by
  have ha : (jobOf b T W M V pre ss t).accWidth=V := by
    change FactorLoop.commonWidth (aggregate (sampleOf t.2.factors pre ss)) T W+
      (V-FactorLoop.commonWidth (aggregate (sampleOf t.2.factors pre ss)) T W)=V
    omega
  obtain ⟨i,hi⟩:=CountCoefficient.offset_exists t.2.query (degrees t.2.caps)
    ((mem_degrees _ _).mpr hquery)
  refine ⟨⟨hcap,hmon,hT,hW,hM,?_,?_⟩,ha⟩
  · change CoeffLoop.degreeOffset t.2.query (degrees t.2.caps)=some
      ((CoeffLoop.degreeOffset t.2.query (degrees t.2.caps)).getD 0)
    rw [hi]
    rfl
  · rw [ha]
    exact hc

theorem jobs_sumPos {α : Type} (b T W M V : ℕ) (pre : List α) (ss : List (List α))
    (ts : List (ℤ×CoefficientTerm α)) :
    sumPos (ts.map (jobOf b T W M V pre ss))=(scoreParts ts pre ss).1 := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    change (if decide (0≤t.1) then t.1.natAbs*coefficientCount t.2 pre ss else 0)+
      sumPos (ts.map (jobOf b T W M V pre ss))=_
    rw [ih]
    by_cases h:0≤t.1 <;> simp [scoreParts,h]

theorem jobs_sumNeg {α : Type} (b T W M V : ℕ) (pre : List α) (ss : List (List α))
    (ts : List (ℤ×CoefficientTerm α)) :
    sumNeg (ts.map (jobOf b T W M V pre ss))=(scoreParts ts pre ss).2 := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    change (if decide (0≤t.1) then 0 else t.1.natAbs*coefficientCount t.2 pre ss)+
      sumNeg (ts.map (jobOf b T W M V pre ss))=_
    rw [ih]
    by_cases h:0≤t.1 <;> simp [scoreParts,h]

theorem actual_score_one_tape {α : Type} (b T W M V : ℕ) (pre : List α) (ss : List (List α))
    (ts : List (CoefficientTerm α)) :
    let terms:=clearedTerms ts
    let js:=terms.map (jobOf b T W M V pre ss)
    let parts:=scoreParts terms pre ss
    (∀ j∈js,j.Valid ∧ j.accWidth=V)→ parts.1<2^V→parts.2<2^V→
    ∃ z : TapeCfg Alphabet Phase Register,∃ t≤clock V js,
      TrCfg (output V parts.1 parts.2) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputLength V js) (input V 0 0 js)) z := by
  intro terms js parts hj hp hn
  have hP:sumPos js=parts.1:=jobs_sumPos b T W M V pre ss terms
  have hN:sumNeg js=parts.2:=jobs_sumNeg b T W M V pre ss terms
  obtain ⟨z,t,ht,hr,hs⟩:=encoded_one_tape V 0 0 js hj (by simpa [hP] using hp) (by simpa [hN] using hn)
  rw [hP,hN] at hr
  exact ⟨z,t,ht,by simpa using hr,hs⟩

end SharpSparseBases.Algorithm.Binary.ScoreLoop
