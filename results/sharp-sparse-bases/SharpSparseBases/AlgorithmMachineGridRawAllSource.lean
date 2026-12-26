module
public import SharpSparseBases.AlgorithmMachineGridRawRun
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open Turing ConditionalTM2 GridDynamicOwners GridJobs GridLocalPlan GridOnline
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

def cyclePrice (q:Job (Fin R) (Fin N) b a) (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i))
    (base:SupportAssignment S) (M U V w:ℕ):ℕ:=
  let J:=arity q
  let L':=J*d
  let P:=Fintype.card (OccPair q)
  let support:=GridSupportLookup.supportCodes S alphabet base
  let cost:=GridSupportInitLoop.onePrice (occAxis q) sizes support (occIndex q) (source_idx q alphabet base)
  J*K d*(2*U+4)+1+(List.ofFn cost).sum+2*L'+5+
      U^L'*GridOccurrenceLoop.stepBound L' P J (d+2) U+
      2*U^(2*(a+1)*d)*(2*w+3)+7+40*w^2+58*w+37+GridOnlineStep.price w+2*w+5+
      Fintype.card (RouteBank d J M)*(V+1)+4*w+8+M*(U+2)+2

structure CycleFits (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (q:Job (Fin R) (Fin N) b a) (B RT w:ℕ) (s:State):Prop where
  num:num F S base q<2^w
  den:den S q<2^w
  oldD:s.den<2^w
  oldP:s.pos<2^w
  oldN:s.neg<2^w
  scaledNum:(rawAtom F S base B RT q).num<2^w
  scaledDen:(rawAtom F S base B RT q).den<2^w
  term:s.den*(rawAtom F S base B RT q).num<2^w
  newD:(step s (rawAtom F S base B RT q)).den<2^w
  newP:(step s (rawAtom F S base B RT q)).pos<2^w
  newN:(step s (rawAtom F S base B RT q)).neg<2^w

def cycleFrame {M:ℕ} (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (q:Job (Fin R) (Fin N) b a) (h:FullOrSingleton S)
    (src:Fin M→ℕ) (w B RT:ℕ) (s:State):GridJobScoreJoin.Bank d (arity q) M→List Bool:=
  let p:=sourceOccPlan S alphabet base q h
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  let support:=GridSupportLookup.supportCodes S alphabet base
  let cap:=LocalOdometer.capacity (LocalOdometer.initialState (occRadix p))
  outputFrame w B RT s (rawAtom F S base B RT q) rad data support src (slots q)
        (occConstants p (Equiv.refl _) (Equiv.refl _))
        (LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap) (num F S base q) (den S q)

noncomputable def rawMachine (q:RawIndex (Fin R) (Fin N) b):
    Phase d 1 (Fintype.card (OccPair (a:=a) (.inl q))) (1+1*(d+1))→
      Stmt d 1 (Fintype.card (OccPair (a:=a) (.inl q))) (1+1*(d+1)):=
  machine (rawRoute d) (by decide) true (pairs (a:=a) (.inl q)) .unit true

theorem encoded_raw_all (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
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
    ∃ t≤cap*W+1,
      Ticks (TM2.step (rawMachine (a:=a) q0)) t
        (cfg (some (.job false (jobStart d 1 P))) none false
          (cycleOwners (J:=1) w B RT s rad data support r 0) (LocalOdometer.initialState r).2)
        (cfg none none (parityAt cap)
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
  obtain ⟨t,ht,hc⟩:=run_all (rawRoute d) (by decide) true (pairs (a:=a) (.inl q0)) .unit true frame high cap W hcap hCycle
  have hf:rawState (a:=a) F S base B RT hr s cap=((rawJobs b R N a hr).map (rawAtom F S base B RT)).foldl step s:=by
    unfold rawState
    rw [List.take_of_length_le (by rw [rawJobs_length])]
  have h0:rawState (a:=a) F S base B RT hr s 0=s:=rfl
  unfold frame at hc
  rw [h0,hf] at hc
  exact ⟨t,ht,hc⟩

end SharpSparseBases.Algorithm.Binary.GridJobIteration
