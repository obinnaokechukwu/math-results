module
public import SharpSparseBases.AlgorithmMachineAuxiliaryCompactPost
public import SharpSparseBases.AlgorithmMachineCompactIngressClock
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
open Turing StackLinker CountedStackCompiler ConditionalTM2
open AdaptiveFamilyCompose AdaptiveRationalHost CompactWidthHorner SampleGroupAttempt
noncomputable section
instance (d:ℕ):Inhabited (MainPhase d):=⟨.done⟩
def mainCallMax (d:ℕ):ℕ:=Finset.univ.sup (fun q:MainPhase d=>stackCalls (mainMachine d q))
theorem main_calls (d:ℕ) (q:MainPhase d):stackCalls (mainMachine d q)≤mainCallMax d:=
  Finset.le_sup (f:=fun q:MainPhase d=>stackCalls (mainMachine d q)) (Finset.mem_univ q)
private theorem main_stmt_support {d:ℕ} (q:MainStmt d):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem main_finite_support (d:ℕ):∃S,TM1.Supports (Turing.TM2to1.tr (mainMachine d)) S:=by
  have H:TM2.Supports (mainMachine d) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>main_stmt_support _⟩
  exact ⟨_,Turing.TM2to1.tr_supports _ H⟩
theorem main_input_bound (d:ℕ) (raw:List Bool):Bounded (mainInput d raw).stk raw.length:=by
  intro k
  cases k with
  | boot j=>cases j <;> simp [mainInput,bootInput]
  | _=>exact Nat.zero_le _
set_option maxHeartbeats 3500000 in
theorem post_price_poly (d:ℕ):
    ∃M k:ℕ,∀ S0 S ell w n,
      S≤AuxiliaryHeader.augmentedBudget (d+2) S0→
      ell≤AuxiliaryHeader.logBudget (d+2) S0→w≤AuxiliaryHeader.widthBudget d S0→
      n≤AuxiliaryIngress.auxRawClock d S0 (pivotParkP d S) (sampleParkP d S)→
      postPrice d S0 S ell w n≤M*(S0+1)^k:=by
  let p:=CompactIngress.widthPoly (d+2)
  obtain ⟨C,k,hC⟩:=CompactIngressClock.width_price_poly p
  obtain ⟨B,l,hB⟩:=actual_auxiliary_raw_clock_poly d
  let bound:=fun S0:ℕ=>2*(d+1)*(2*AuxiliaryHeader.logBudget (d+2) S0+3)+2+
    (FinalL d+C*(AuxiliaryHeader.augmentedBudget (d+2) S0+1)^k+1)+
    CompactPad.sourceClock (AuxiliaryHeader.widthBudget d S0) S0+B*(S0+1)^l+1
  have hp:Poly1 bound:=by
    dsimp [bound]
    sample_poly
  obtain ⟨M,j,hM⟩:=hp
  refine ⟨M,j,fun S0 S ell w n hS hEll hw hn=>?_⟩
  have h1:=hC S
  have h1':UnaryHornerCircuit.priceFrom gates 0 (CompactWidthHorner.seed p (FinalL d) S)≤
      C*(AuxiliaryHeader.augmentedBudget (d+2) S0+1)^k:=
    h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  change UnaryHornerCircuit.priceFrom gates 0 (CompactWidthHorner.seed (CompactIngress.widthPoly (d+2)) (FinalL d) S)≤_ at h1'
  have h2:=hn.trans (hB S0 S hS)
  have h3:CompactPad.sourceClock w S0≤CompactPad.sourceClock (AuxiliaryHeader.widthBudget d S0) S0:=by
    unfold CompactPad.sourceClock CompactPad.unitClock RawPadding.factor
    gcongr
  apply (show postPrice d S0 S ell w n≤bound S0 from ?_).trans (hM S0)
  unfold postPrice bound
  have H:=Nat.mul_le_mul_left (2*(d+1)) (show 2*ell+3≤2*AuxiliaryHeader.logBudget (d+2) S0+3 by omega)
  omega
end
end SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
