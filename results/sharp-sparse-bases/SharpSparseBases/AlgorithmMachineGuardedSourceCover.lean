module
public import SharpSparseBases.AlgorithmMachineGuardedSourceUpper
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm
open scoped BigOperators
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem guardedProgram_covers
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (seed:∀i,Z i)
    (input:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hN:0<N) (hE:∀c,input c≠[])
    (costMid:Fin d→ℚ) (costLast:ℚ) (hm:∀i,0≤costMid i) (hl:0≤costLast):
    ∃B,Binary.AdaptiveFamilyCompose.guardedRationalProgram order ho seed input hN costMid costLast=some B ∧
      ∀a,boxCovers (fun c=>(input c).toFinset) B a:=by
  by_cases hlarge:N>C^(2*(d+2))
  · obtain ⟨B,hB,hcov,_⟩:=individualRepresentatives_correct (List.ofFn input)
      (by intro s hs;obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hs;exact hE a) costMid costLast hm hl
    refine ⟨B,by simpa [Binary.AdaptiveFamilyCompose.guardedRationalProgram,hlarge] using hB,?_⟩
    intro a
    obtain ⟨p,hp,hx,hz,hy⟩:=hcov (input a) (List.mem_ofFn.mpr ⟨a,rfl⟩)
    exact ⟨p.1,hx,p.2.1,hz,p.2.2,hy,List.mem_toFinset.mpr hp⟩
  · obtain ⟨B,hB,hcov⟩:=sourceProgram_covers order ho seed input
      (by intro a;obtain ⟨p,ps,h⟩:=List.exists_cons_of_ne_nil (hE a);rw [h];exact ⟨p,by simp⟩)
      N hN costMid costLast
    exact ⟨B,by simpa [Binary.AdaptiveFamilyCompose.guardedRationalProgram,hlarge] using hB,hcov⟩

theorem guardedProgram_output_covers
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (seed:∀i,Z i)
    (input:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hN:0<N) (hE:∀c,input c≠[])
    (costMid:Fin d→ℚ) (costLast:ℚ) (hm:∀i,0≤costMid i) (hl:0≤costLast)
    (B:GridBox R N Z)
    (h:Binary.AdaptiveFamilyCompose.guardedRationalProgram order ho seed input hN costMid costLast=some B):
    ∀a,boxCovers (fun c=>(input c).toFinset) B a:=by
  obtain ⟨A,hA,hcov⟩:=guardedProgram_covers order ho seed input hN hE costMid costLast hm hl
  rw [h] at hA
  have he:=Option.some.inj hA
  subst A
  exact hcov
end SharpSparseBases.Algorithm
