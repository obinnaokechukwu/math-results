module
public import SharpSparseBases.AlgorithmMachineGridPreparedScorePair
public import SharpSparseBases.AlgorithmMachineGridScoreFit
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
open Turing ConditionalTM2
universe u
variable {d:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

omit [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem encoded_source_score_pair (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT:ℚ) (a p c:ℕ)
    (hS:∀s,(S s).card≤2^p)
    (hnum:∀q:Job X Y b a,(coefficient B RT q).num.natAbs≤2^c)
    (hden:∀q:Job X Y b a,(coefficient B RT q).den≤2^c):
    let w:=scoreWidth (Fintype.card (Job X Y b a)) (p*(2*(a+1)*d)+c)
    let ts:=termList F S base B RT a
    ∃ t≤GridScoreLoop.price w ts+4*w+13,
      Ticks (TM2.step GridPreparedScorePair.machine) t
        (GridPreparedScorePair.cfg (some (.score (.head (false,false)))) none w 0 0 (false,false)
          (GridScoreLoop.stream w ts) false false)
        (GridPreparedScorePair.cfg none none w (positivePart F S base B RT a) (negativePart F S base B RT a)
          (GridScoreLoop.finalFlags (false,false) ts) [] true true) ∧
      ((positivePart F S base B RT a:ℚ)-(negativePart F S base B RT a:ℚ))/
        commonDen (X:=X) (Y:=Y) S B RT a=gridEvaluate F S base a B RT :=by
  dsimp only
  let w:=scoreWidth (Fintype.card (Job X Y b a)) (p*(2*(a+1)*d)+c)
  let ts:=termList F S base B RT a
  have hw:0<w:=by unfold w scoreWidth;omega
  have hv:=source_width_valid F S base B RT a p c hS hnum hden
  obtain ⟨t,ht,h⟩:=GridPreparedScorePair.encoded w ts hv hw
  rw [(termList_parts F S base B RT a).1,(termList_parts F S base B RT a).2] at h
  exact ⟨t,ht,h,cleared_grid_score F S base B RT a⟩

end SharpSparseBases.Algorithm.Binary.GridJobs
