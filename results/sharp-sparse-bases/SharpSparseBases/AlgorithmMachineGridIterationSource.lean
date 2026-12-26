module
public import SharpSparseBases.AlgorithmMachineGridIterationFrame
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open Turing ConditionalTM2 GridDynamicOwners GridJobs GridLocalPlan GridOnline
variable {d a R N M:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

def cycleOwners {d J M:ℕ} (w B RT:ℕ) (s:State) (rad:Fin (K d)→ℕ) (data:List Bool)
    (support:Fin d→List ℕ) (r:Fin M→ℕ) (i:ℕ):GridJobScoreJoin.Bank d J M→List Bool:=
  inputFrame (J:=J) w B RT s rad data support (fun j=>((LocalOdometer.iterate (LocalOdometer.initialState r) i).1 j).length)

theorem encoded_source_cycle (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (q:Job (Fin R) (Fin N) b a) (h:FullOrSingleton S) (hj:0<arity q)
    (rt:Fin (arity q*K d)→Fin M) (r:Fin M→ℕ) (hr:∀j,0<r j) (i:ℕ) (hi:i<LocalOdometer.capacity (LocalOdometer.initialState r))
    (hsrc:∀j,((LocalOdometer.iterate (LocalOdometer.initialState r) i).1 (rt j)).length=cellRank q j)
    (U V w B RT:ℕ) (s:State) (parity:Bool)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U) (hraw:∀j,r j≤U)
    (hw:U^(2*(a+1)*d)<2^w)
    (hn:num F S base q<2^w) (hd:den S q<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hD:s.den<2^w) (hP:s.pos<2^w) (hNeg:s.neg<2^w)
    (hp:(rawAtom F S base B RT q).num<2^w) (hq:(rawAtom F S base B RT q).den<2^w)
    (hterm:s.den*(rawAtom F S base B RT q).num<2^w)
    (hD':(step s (rawAtom F S base B RT q)).den<2^w)
    (hP':(step s (rawAtom F S base B RT q)).pos<2^w)
    (hN':(step s (rawAtom F S base B RT q)).neg<2^w)
    (hframe:
      let p:=sourceOccPlan S alphabet base q h
      let rad:=LocalGridLookup.rad d R N sizes
      let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
      let support:=GridSupportLookup.supportCodes S alphabet base
      let cap:=LocalOdometer.capacity (LocalOdometer.initialState (occRadix p))
      let out:=outputFrame w B RT s (rawAtom F S base B RT q) rad data support
        (fun j=>((LocalOdometer.iterate (LocalOdometer.initialState r) i).1 j).length) (slots q)
        (occConstants p (Equiv.refl _) (Equiv.refl _))
        (LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap) (num F S base q) (den S q)
      ∀k,(out (.inl k)).length≤V):
    let J:=arity q
    let L':=J*d
    let P:=Fintype.card (OccPair q)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let cost:=GridSupportInitLoop.onePrice (occAxis q) sizes support (occIndex q) (source_idx q alphabet base)
    let z:=rawAtom F S base B RT q
    let mode:=GridAtomScale.sourceMode B q
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState r)
    ∃ t≤J*K d*(2*U+4)+1+(List.ofFn cost).sum+2*L'+5+
      U^L'*GridOccurrenceLoop.stepBound L' P J (d+2) U+
      2*U^(2*(a+1)*d)*(2*w+3)+7+40*w^2+58*w+37+GridOnlineStep.price w+2*w+5+
      Fintype.card (RouteBank d J M)*(V+1)+4*w+8+M*(U+2)+2,
      Ticks (TM2.step (machine rt hj (geometry q) (pairs q) mode z.positive)) t
        (cfg (some (.job parity (jobStart d J P))) none parity (cycleOwners (J:=J) w B RT s rad data support r i)
          (LocalOdometer.iterate (LocalOdometer.initialState r) i).2)
        (cfg (some (if i+1=cap then .done (!parity) else .job (!parity) (jobStart d J P))) none (!parity)
          (cycleOwners (J:=J) w B RT (step s z) rad data support r (i+1))
          (LocalOdometer.iterate (LocalOdometer.initialState r) (i+1)).2):=by
  dsimp only
  let p:=sourceOccPlan S alphabet base q h
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  let support:=GridSupportLookup.supportCodes S alphabet base
  let cap:=LocalOdometer.capacity (LocalOdometer.initialState (occRadix p))
  let low0:Fin M→List Bool:=(LocalOdometer.iterate (LocalOdometer.initialState r) i).1
  let low1:Fin M→List Bool:=(LocalOdometer.iterate (LocalOdometer.initialState r) (i+1)).1
  let src:=fun j=>(low0 j).length
  let dst:=fun j=>(low1 j).length
  let z:=rawAtom F S base B RT q
  let mode:=GridAtomScale.sourceMode B q
  let a0:=inputFrame (J:=arity q) w B RT s rad data support src
  let out:=outputFrame w B RT s z rad data support src (slots q)
        (occConstants p (Equiv.refl _) (Equiv.refl _))
        (LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap) (num F S base q) (den S q)
  have hsrcBound:∀j,src j≤U:=by
    intro j
    have e:=LocalOdometer.iterate_radix (LocalOdometer.initialState r) i j
    rw [LocalOdometer.initial_radix r hr] at e
    unfold LocalOdometer.radix at e
    have hh:=hraw j
    dsimp [src,low0];omega
  obtain ⟨t,ht,hc⟩:=GridJobScoreJoin.encoded_source_step F S alphabet base q h hj rt src hsrc U w B RT s hU hsize hspos hslots hR hN hsrcBound hw hn hd hB hRT h1 hD hP hNeg hp hq hterm hD' hP' hN'
  change Ticks (TM2.step (GridJobScoreJoin.machine rt hj (geometry q) (pairs q) mode z.positive)) t
      ⟨some (jobStart d (arity q) (Fintype.card (OccPair q))),none,_⟩ ⟨none,none,out⟩ at hc
  rw [input_alias_values] at hc
  change Ticks (TM2.step (GridJobScoreJoin.machine rt hj (geometry q) (pairs q) mode z.positive)) t
      ⟨some (jobStart d (arity q) (Fintype.card (OccPair q))),none,a0⟩ ⟨none,none,out⟩ at hc
  obtain ⟨u,hu,hod⟩:=LocalOdometer.actual_iterate_step r hr U i hraw none
  rw [LocalOdometer.iterate_overflow r i hi] at hod
  have hlo:∀j,rearmOut out (.inl (.inr (.inl j)))=low0 j:=by
    intro j;unfold out;rw [rearm_route,input_lo]
    exact (LocalOdometer.iterate_canonical r i j).1.symm
  obtain ⟨e,he,hs⟩:=cycle_run rt hj (geometry q) (pairs q) mode z.positive parity a0 out low0 _ low1 _
    (decide (i+1=LocalOdometer.capacity (LocalOdometer.initialState r))) t u V hc hframe hlo hod
  have hh:low1=(fun j=>RowLookup.tokens (dst j)):=by
    funext j;exact (LocalOdometer.iterate_canonical r (i+1) j).1
  have ho:toggle (setLo (rearmOut out) low1)=inputFrame (J:=arity q) w B RT (step s z) rad data support dst:=by
    rw [hh]
    exact flip_ledger w B RT s z rad data support src dst (slots q) _ _ _ _
  rw [ho] at hs
  simp only [decide_eq_true_eq] at hs
  exact ⟨e,by have hout:out zeroBank=bits w 0:=rfl;rw [hout,bits_length] at he;omega,hs⟩
end SharpSparseBases.Algorithm.Binary.GridJobIteration
