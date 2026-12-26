module
public import SharpSparseBases.AlgorithmMachineGridRankRouteJoin
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRankRouteJoin
open Turing ConditionalTM2 GridJobs GridDynamicOwners GridLocalPlan
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem key_cell (q:Job (Fin R) (Fin N) b a) (c:Fin (arity q*K d)):
    keyValue (slots q) (GridDynamicJob.rowLastValues q (Equiv.refl _) (Equiv.refl _))
      (destKey d (arity q) c)=cellRank q c:=by
  unfold destKey cellRank
  let z:Fin (arity q)×Fin (d+2):=finProdFinEquiv.symm c
  change keyValue (slots q) (GridDynamicJob.rowLastValues q (Equiv.refl _) (Equiv.refl _))
    (Fin.cases (.inr (z.1,0)) (Fin.lastCases (.inr (z.1,1))
      (fun i=>.inl (finProdFinEquiv (z.1,i)))) z.2)=_
  have H (j:Fin (arity q)) (t:Fin (d+2)):
      keyValue (slots q) (GridDynamicJob.rowLastValues q (Equiv.refl _) (Equiv.refl _))
        (Fin.cases (.inr (j,0)) (Fin.lastCases (.inr (j,1))
          (fun i=>.inl (finProdFinEquiv (j,i)))) t)=
      Fin.cases (cells q j).1.val (Fin.lastCases (cells q j).2.2.val
        (fun i=>((cells q j).2.1 i).val)) t:=by
    refine Fin.cases ?_ (fun i=>?_) t
    · simp [keyValue,GridDynamicJob.rowLastValues]
    · refine Fin.lastCases ?_ (fun k=>?_) i
      · rw [Fin.cases_succ,Fin.cases_succ,Fin.lastCases_last,Fin.lastCases_last];simp [keyValue,GridDynamicJob.rowLastValues]
      · rw [Fin.cases_succ,Fin.cases_succ,Fin.lastCases_castSucc,Fin.lastCases_castSucc];change ((cells q (finProdFinEquiv.symm (finProdFinEquiv (j,k))).1).2.1 (finProdFinEquiv.symm (finProdFinEquiv (j,k))).2).val = _;rw [Equiv.symm_apply_apply]
  exact H z.1 z.2

theorem encoded_ranked_job {M:ℕ} (F:Finset (GridCell (Fin R) (Fin N) Z))
    (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (q:Job (Fin R) (Fin N) b a) (h:FullOrSingleton S)
    (hj:0<arity q) (rt:Fin (arity q*K d)→Fin M) (src:Fin M→ℕ)
    (hsrc:∀i,src (rt i)=cellRank q i)
    (U w:ℕ) (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U) (hraw:∀i,src i≤U)
    (hw:U^(2*(a+1)*d)<2^w):
    let p:=sourceOccPlan S alphabet base q h
    let J:=arity q
    let L':=J*d
    let P:=Fintype.card (OccPair q)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let cost:=GridSupportInitLoop.onePrice (occAxis q) sizes support (occIndex q) (source_idx q alphabet base)
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState (occRadix p))
    ∃ t≤J*K d*(2*U+4)+1+(List.ofFn cost).sum+2*L'+5+
      U^L'*GridOccurrenceLoop.stepBound L' P J (d+2) U+2*U^(2*(a+1)*d)*(2*w+3)+7,
      Ticks (TM2.step (machine rt hj (geometry q) (pairs q))) t
        (cfg (some (.route (LocalRouteCopy.firstPhase (J*K d)))) none
          (combined (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) rad data w support []) src)
        (cfg none none
          (GridDynamicOwners.owners (GridOccurrenceBinary.owners
            (LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap) (slots q)
            (occConstants p (Equiv.refl _) (Equiv.refl _)) rad data 0 0 w
              (num F S base q) (den S q)) support []) src):=by
  dsimp only
  let rl:=GridDynamicJob.rowLastValues q (Equiv.refl _) (Equiv.refl _)
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  let support:=GridSupportLookup.supportCodes S alphabet base
  have hv:∀i,keyValue (slots q) rl (destKey d (arity q) i)=src (rt i):=by
    intro i;rw [hsrc];exact key_cell q i
  obtain ⟨t,ht,h₁⟩:=route_run rt hj (geometry q) (pairs q) (slots q) rl rad data w support src none U hraw hv
  obtain ⟨t',ht',hc⟩:=GridDynamicJob.encoded_dynamic_source_job F S alphabet base q h (Equiv.refl _) (Equiv.refl _)
    hj U w hU hsize hspos hslots hR hN hw
  have h₂:=job_run rt hj (geometry q) (pairs q) _ _ src t' hc
  let p:=sourceOccPlan S alphabet base q h
  let cap:=LocalOdometer.capacity (LocalOdometer.initialState (occRadix p))
  let out:=GridDynamicOwners.owners (GridOccurrenceBinary.owners (LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap) (slots q) (occConstants p (Equiv.refl _) (Equiv.refl _)) rad data 0 0 w (num F S base q) (den S q)) support []
  have h₃:TM2.step (machine rt hj (geometry q) (pairs q)) (cfg (some .done) none out src)=some (cfg none none out src):=rfl
  exact ⟨t+t'+1,by dsimp [K] at *;omega,ticks_join (ticks_join h₁ h₂) (ticks_one h₃)⟩

end SharpSparseBases.Algorithm.Binary.GridRankRouteJoin
