module
public import Erdos1189.DigitModel
public import Erdos1189.CodeWordCount

@[expose] public section
namespace Erdos1189

/-- With actual two-coordinate support, a surviving code digit and a
surviving prime symbol avoid exactly the retained pair rows. -/
theorem codePair_survivor_iff {ι ρ:Type*} [DecidableEq ι] [DecidableEq ρ]
    {p:ι → ℕ} (support:ρ → Finset ι) (a:ρ → Word p)
    {h:ℕ} (C:Fin h → ι) (q:ι) (B:Fin h → Finset ρ) (R:Finset ρ)
    (hB:∀ v r,r∈B v → support r={C v,q})
    (w:Word p) :
    w q∈codeSurvivors R B (fun r v=>a r (C v)) (fun r=>a r q) (fun v=>w (C v)) ↔
      ∀ v r,r∈R → r∈B v → ¬RowHits support a r w := by
  classical
  constructor
  · intro hw v r hr hbr hh
    have hC:w (C v)=a r (C v):=hh _ (by rw [hB v r hbr];simp)
    have hq:w q=a r q:=hh _ (by rw [hB v r hbr];simp)
    have hn: w q∉codeExcluded R B (fun r v=>a r (C v)) (fun r=>a r q) (fun v=>w (C v)):=
      (Finset.mem_sdiff.mp hw).2
    apply hn
    unfold codeExcluded
    refine Finset.mem_image.mpr ⟨r,?_,hq.symm⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨v,Finset.mem_univ v,?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hr,hbr⟩,hC.symm⟩
  · intro hw
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hn
    obtain ⟨r,hr,hq⟩:=Finset.mem_image.mp hn
    obtain ⟨v,_,hv⟩:=Finset.mem_biUnion.mp hr
    have ha:=Finset.mem_filter.mp hv
    have hrr:=Finset.mem_inter.mp ha.1
    apply hw v r hrr.1 hrr.2
    intro i hi
    rw [hB v r hrr.2] at hi
    rcases Finset.mem_insert.mp hi with hi|hi
    · subst i
      exact ha.2.symm
    · have he:i=q:=Finset.mem_singleton.mp hi
      subst i
      exact hq.symm

end Erdos1189
