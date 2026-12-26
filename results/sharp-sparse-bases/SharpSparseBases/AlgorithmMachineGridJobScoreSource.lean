module
public import SharpSparseBases.AlgorithmMachineGridJobScoreJoin
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobScoreJoin
open Turing ConditionalTM2 GridDynamicOwners GridJobs GridLocalPlan GridOnline
variable {d a R N M:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

theorem encoded_source_step (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (q:Job (Fin R) (Fin N) b a) (h:FullOrSingleton S) (hj:0<arity q)
    (rt:Fin (arity q*K d)→Fin M) (src:Fin M→ℕ) (hsrc:∀i,src (rt i)=cellRank q i)
    (U w B RT:ℕ) (s:State)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U) (hraw:∀i,src i≤U)
    (hw:U^(2*(a+1)*d)<2^w)
    (hn:num F S base q<2^w) (hd:den S q<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hD:s.den<2^w) (hP:s.pos<2^w) (hNeg:s.neg<2^w)
    (hp:(rawAtom F S base B RT q).num<2^w) (hq:(rawAtom F S base B RT q).den<2^w)
    (hterm:s.den*(rawAtom F S base B RT q).num<2^w)
    (hD':(step s (rawAtom F S base B RT q)).den<2^w)
    (hP':(step s (rawAtom F S base B RT q)).pos<2^w)
    (hN':(step s (rawAtom F S base B RT q)).neg<2^w):
    let p:=sourceOccPlan S alphabet base q h
    let J:=arity q
    let L':=J*d
    let P:=Fintype.card (OccPair q)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let cost:=GridSupportInitLoop.onePrice (occAxis q) sizes support (occIndex q) (source_idx q alphabet base)
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState (occRadix p))
    let z:=rawAtom F S base B RT q
    let mode:=GridAtomScale.sourceMode B q
    let a0:=GridRankRouteJoin.owners (combined (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) rad data w support []) src
    let a1:=GridRankRouteJoin.owners
      (GridDynamicOwners.owners (GridOccurrenceBinary.owners
        (LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap) (slots q)
        (occConstants p (Equiv.refl _) (Equiv.refl _)) rad data 0 0 w (num F S base q) (den S q)) support []) src
    let b0:=GridScaleOnlineJoin.separate (GridAtomScale.initial w (num F S base q) (den S q) B RT) (GridOnlineStep.inputWords w s z)
    let b1:=GridScaleOnlineJoin.separate (GridScaleOnlineJoin.clearedScale w B RT) (GridOnlineRetire.retireWords (GridOnlineStep.outputWords w s z))
    ∃ t≤J*K d*(2*U+4)+1+(List.ofFn cost).sum+2*L'+5+
      U^L'*GridOccurrenceLoop.stepBound L' P J (d+2) U+
      2*U^(2*(a+1)*d)*(2*w+3)+7+40*w^2+58*w+37+GridOnlineStep.price w+2*w+5,
      Ticks (TM2.step (machine rt hj (geometry q) (pairs q) mode z.positive)) t
        (cfg (some (.job (.route (LocalRouteCopy.firstPhase (J*K d))))) none a0 b0)
        (cfg none none (retireCount a1) b1):=by
  dsimp only
  let z:=rawAtom F S base B RT q
  let mode:=GridAtomScale.sourceMode B q
  let b0:=GridScaleOnlineJoin.separate (GridAtomScale.initial w (num F S base q) (den S q) B RT) (GridOnlineStep.inputWords w s z)
  let b1:=GridScaleOnlineJoin.separate (GridScaleOnlineJoin.clearedScale w B RT) (GridOnlineRetire.retireWords (GridOnlineStep.outputWords w s z))
  obtain ⟨t,ht,hc⟩:=GridRankRouteJoin.encoded_ranked_job F S alphabet base q h hj rt src hsrc U w hU hsize hspos hslots hR hN hraw hw
  have h₁:=job_run rt hj (geometry q) (pairs q) mode z.positive _ _ b0 _ none t hc
  obtain ⟨u,hu,hs⟩:=GridScaleOnlineJoin.encoded_source F S base B RT w q s none hn hd hB hRT h1 hD hP hNeg hp hq hterm hD' hP' hN'
  let p:=sourceOccPlan S alphabet base q h
  let support:=GridSupportLookup.supportCodes S alphabet base
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  let cap:=LocalOdometer.capacity (LocalOdometer.initialState (occRadix p))
  let out:=GridRankRouteJoin.owners
      (GridDynamicOwners.owners (GridOccurrenceBinary.owners
        (LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap) (slots q)
        (occConstants p (Equiv.refl _) (Equiv.refl _)) rad data 0 0 w (num F S base q) (den S q)) support []) src
  have h₂:=score_run rt hj (geometry q) (pairs q) mode z.positive out b0 b1 none u rfl rfl rfl rfl hs
  have h₃:TM2.step (machine rt hj (geometry q) (pairs q) mode z.positive) (cfg (some .done) none (retireCount out) b1)=
      some (cfg none none (retireCount out) b1):=rfl
  exact ⟨_,by omega,ticks_join (ticks_join h₁ h₂) (ticks_one h₃)⟩

end SharpSparseBases.Algorithm.Binary.GridJobScoreJoin
