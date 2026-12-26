module
public import WindowTexActualCausalMeasuredFrameSlotFoldMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Extract the precise moving-prefix tariff accepted by the actual
parent endpoint. Earlier moving edges have a live destination because
the very next attained moving child has that live inlet. Only the last
edge may carry terminal/failure work, with the actual stop tag deciding
its tariff. This is a projection of an attained prefix, not a premise
about any hypothetical future execution. -/
theorem texActualCausalMovingCutoffTariffMaterial {X Report Reply:Type}
    (slots cut L m startupConstant first moving ending late:Nat) (failed:Bool)
    (Live:Nat→X→Prop)
    (E:Nat→X→X→TexActualCausalFrameSlotDatumMaterial Report Reply→Prop)
    (path:Nat→X) (data:Nat→TexActualCausalFrameSlotDatumMaterial Report Reply)
    (cutPos:0<cut) (cutLe:cut≤slots) (width:m≤L)
    (successCut:failed=false→cut=slots)
    (edges:∀j<cut,E j (path j) (path (j+1)) (data j))
    (sourceLive:∀ j x y d,E j x y d→0<j→Live j x)
    (firstPaid:∀ x y d,E 0 x y d→d.prePaid+2+d.postPaid≤(startupConstant+first)*L)
    (livePaid:∀ j x y d,E j x y d→0<j→Live (j+1) y→d.prePaid+2+d.postPaid≤moving*m)
    (stopPaid:0<cut-1→(data (cut-1)).prePaid+2+(data (cut-1)).postPaid≤
      if failed then (moving+ending+late)*L else moving*m+ending*L):
    (data 0).prePaid+2+(data 0).postPaid≤(startupConstant+first)*L ∧
    (∀ j,0<j→j<cut→(data j).prePaid+2+(data j).postPaid≤
      if failed then (moving+ending+late)*L
      else moving*m+(if j+1=slots then ending*L else 0)) :=by
  refine ⟨firstPaid _ _ _ (edges 0 cutPos),?_⟩
  intro j jPos jLt
  by_cases last:j+1=cut
  · have idx:j=cut-1:=by omega
    have h:=stopPaid (by omega)
    rw [←idx] at h
    cases failed with
    | false =>
      have whole:=successCut rfl
      have final:j+1=slots:=last.trans whole
      change (data j).prePaid+2+(data j).postPaid≤moving*m+ending*L at h
      change (data j).prePaid+2+(data j).postPaid≤moving*m+(if j+1=slots then ending*L else 0)
      rw [ite_eq_left final]
      exact h
    | true =>
      exact h
  · have next:j+1<cut:=by omega
    have live:Live (j+1) (path (j+1)):=sourceLive _ _ _ _ (edges (j+1) next) (by omega)
    have paid:=livePaid _ _ _ _ (edges j jLt) jPos live
    cases failed with
    | false =>
      have notFinal:j+1≠slots:=by omega
      change (data j).prePaid+2+(data j).postPaid≤moving*m+(if j+1=slots then ending*L else 0)
      rw [ite_eq_right notFinal,Nat.add_zero]
      exact paid
    | true =>
      exact paid.trans (Nat.mul_le_mul (by omega) width)

end TwoTapes.Physical.Preparation
