module
public import SharpSparseBases.AlgorithmMachineGridRawAllSource
public import SharpSparseBases.AlgorithmMachineGridIterationRunActive
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open Turing ConditionalTM2 GridDynamicOwners GridJobs GridLocalPlan GridOnline
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem encoded_raw_active (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (hr:∀i,0<blockRadix b R N 1 1 i) (q0:RawIndex (Fin R) (Fin N) b)
    (U V w B RT W:ℕ) (s:State)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U) (hraw:∀j,blockRadix b R N 1 1 j≤U)
    (hw:U^(2*(a+1)*d)<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hcap:0<LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 1)))
    (hfit:∀ i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 1))),
      let q:Job (Fin R) (Fin N) b a:=.inl (rawCursor b R N hr i)
      CycleFits F S base q B RT w (rawState (a:=a) F S base B RT hr s i.val))
    (hframe:∀ i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 1))),
      let q:Job (Fin R) (Fin N) b a:=.inl (rawCursor b R N hr i)
      let src:=fun j=>((LocalOdometer.iterate (LocalOdometer.initialState (blockRadix b R N 1 1)) i.val).1 j).length
      ∀k,(cycleFrame F S alphabet base q h src w B RT (rawState (a:=a) F S base B RT hr s i.val) (.inl k)).length≤V)
    (hprice:∀ i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 1))),
      cyclePrice (a:=a) (.inl (rawCursor b R N hr i)) S alphabet base (1+1*(d+1)) U V w≤W):
    let r:=blockRadix b R N 1 1
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState r)
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let P:=Fintype.card (OccPair (a:=a) (.inl q0))
    ∃ t≤cap*W,
      Ticks (TM2.step (rawMachine (a:=a) q0)) t
        (cfg (some (.job false (jobStart d 1 P))) none false
          (cycleOwners (J:=1) w B RT s rad data support r 0) (LocalOdometer.initialState r).2)
        (cfg (some (.done (parityAt cap))) none (parityAt cap)
          (cycleOwners (J:=1) w B RT (((rawJobs b R N a hr).map (rawAtom F S base B RT)).foldl step s) rad data support r cap)
          (LocalOdometer.iterate (LocalOdometer.initialState r) cap).2):=by
  dsimp only
  let r:=blockRadix b R N 1 1
  let cap:=LocalOdometer.capacity (LocalOdometer.initialState r)
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  let support:=GridSupportLookup.supportCodes S alphabet base
  let frame:=fun i=>cycleOwners (J:=1) w B RT (rawState (a:=a) F S base B RT hr s i) rad data support r i
  let high:=fun i=>(LocalOdometer.iterate (LocalOdometer.initialState r) i).2
  have hCycle (i:ℕ) (hi:i<cap):∃ t≤ W,
      Ticks (TM2.step (rawMachine (a:=a) q0)) t
        (cfg (some (.job (parityAt i) (jobStart d 1 (Fintype.card (OccPair (a:=a) (.inl q0)))))) none (parityAt i) (frame i) (high i))
        (cfg (some (if i+1=cap then .done (parityAt (i+1)) else .job (parityAt (i+1)) (jobStart d 1 (Fintype.card (OccPair (a:=a) (.inl q0)))))) none (parityAt (i+1)) (frame (i+1)) (high (i+1))):=by
    let j:Fin cap:=⟨i,hi⟩
    let q:Job (Fin R) (Fin N) b a:=.inl (rawCursor b R N hr j)
    have fit:=hfit j
    obtain ⟨t,ht,hc⟩:=encoded_source_cycle F S alphabet base q h (by change 0<1;decide) (rawRoute d) r hr i hi
      (rawCursor_route (a:=a) hr j) U V w B RT (rawState (a:=a) F S base B RT hr s i) (parityAt i)
      hU hsize hspos hslots hR hN hraw hw fit.num fit.den hB hRT h1 fit.oldD fit.oldP fit.oldN fit.scaledNum fit.scaledDen fit.term fit.newD fit.newP fit.newN (hframe j)
    have ht':t≤W:=ht.trans (hprice j)
    have hs:=rawState_next (a:=a) F S base B RT hr s j
    change step (rawState (a:=a) F S base B RT hr s i) (rawAtom F S base B RT q)=rawState (a:=a) F S base B RT hr s (i+1) at hs
    rw [hs] at hc
    exact ⟨t,ht',hc⟩
  obtain ⟨t,ht,hc⟩:=run_all_active (rawRoute d) (by decide) true (pairs (a:=a) (.inl q0)) .unit true frame high cap W hcap hCycle
  have hf:rawState (a:=a) F S base B RT hr s cap=((rawJobs b R N a hr).map (rawAtom F S base B RT)).foldl step s:=by
    unfold rawState
    rw [List.take_of_length_le (by rw [rawJobs_length])]
  have h0:rawState (a:=a) F S base B RT hr s 0=s:=rfl
  unfold frame at hc
  rw [h0,hf] at hc
  exact ⟨t,ht,hc⟩

end SharpSparseBases.Algorithm.Binary.GridJobIteration
