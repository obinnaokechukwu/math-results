module
public import SharpSparseBases.AlgorithmMachineGridRawWidth
public import SharpSparseBases.AlgorithmMachineRawPadding
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobs
theorem raw_mark_bound (G m:ℕ) (sizes:Fin h→ℕ) (qs:List Recount.Request) (hm:qs.length=m):
    m≤RawPadding.compactSize G m sizes qs:=by
  have hh:=RawSmallPrep.request_count_le (RawPadding.compactRequests qs)
  have hl:(RawPadding.compactRequests qs).length=m:=by simp [RawPadding.compactRequests,hm]
  rw [hl] at hh
  unfold RawPadding.compactSize
  exact hh.trans (Nat.le_add_left _ _)


theorem chooseWidth_grid (P:ℕ→ℕ) (d G m:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request)
    (hP:gridRawWord d (8*(d+2)) (RawPadding.compactSize G m sizes qs)≤
      P (RawPadding.compactSize G m sizes qs)):
    gridRawWord d (8*(d+2)) (RawPadding.compactSize G m sizes qs)≤
      RawPadding.chooseWidth P G m sizes qs:=
  hP.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem grid_width_padding_polynomial (d G m:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request):
    let S:=RawPadding.compactSize G m sizes qs
    let h:=d+2
    let a:=8*h
    let C:=(d+3)*(2*(a+1)*d+1)+d+6
    let e:=(2*h+d+1)*(4*a+7)
    RawPadding.chooseWidth (gridRawWord d a) G m sizes qs≤
      C*(S+1)^e+(2*h+4)*S+h+3 :=by
  dsimp only
  have h:=RawPadding.chooseWidth_bound (gridRawWord d (8*(d+2))) G m sizes qs
  have h' := gridRawWord_monomial d (8*(d+2)) (RawPadding.compactSize G m sizes qs)
  omega


theorem score_valid_mono {w W p n:ℕ} (hw:w≤W) (ts:List GridScoreLoop.Term)
    (ht:GridScoreLoop.valid w p n ts):GridScoreLoop.valid W p n ts:=by
  have hpow:2^w≤2^W:=Nat.pow_le_pow_right (by decide) hw
  induction ts generalizing p n with
  | nil=>trivial
  | cons t ts ih=>
    exact ⟨ht.1.trans_le hpow,fun y hy=>⟨(ht.2.1 y hy).1,(ht.2.1 y hy).2.trans_le hpow⟩,
      ht.2.2.1.trans_le hpow,ih ht.2.2.2⟩

theorem grid_input_score_fit_at_shared_width {P:ℕ→ℕ} {d G m w:ℕ} (sizes:Fin (d+2)→ℕ)
    (qs:List Recount.Request) (ts:List GridScoreLoop.Term)
    (hP:gridRawWord d (8*(d+2)) (RawPadding.compactSize G m sizes qs)≤
      P (RawPadding.compactSize G m sizes qs))
    (hw:w+2≤gridRawWord d (8*(d+2)) (RawPadding.compactSize G m sizes qs))
    (hv:GridScoreLoop.valid w 0 0 ts):
    GridScoreLoop.valid (RawPadding.chooseWidth P G m sizes qs) 0 0 ts ∧
      w+1≤RawPadding.chooseWidth P G m sizes qs:=by
  have h:=hw.trans (chooseWidth_grid P d G m sizes qs hP)
  exact ⟨score_valid_mono (by omega) ts hv,by omega⟩

end SharpSparseBases.Algorithm.Binary.GridJobs
