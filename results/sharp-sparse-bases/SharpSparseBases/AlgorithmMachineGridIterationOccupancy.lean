module
public import SharpSparseBases.AlgorithmMachineGridIterationSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open GridDynamicOwners GridJobs GridLocalPlan GridOnline

theorem output_bound {d J M:ℕ} (w B RT:ℕ) (s:State) (q:Atom) (rad:Fin (K d)→ℕ) (data:List Bool)
    (support:Fin d→List ℕ) (src:Fin M→ℕ) (slots:Fin (L d J)→ℕ) (c:Fin (C d J)→ℕ)
    (state:LocalOdometer.State (L d J)) (n den V:ℕ)
    (hw:w≤V) (hdata:data.length≤V) (hs:∀i,(UnaryRecordLookup.wire (support i)).length≤V)
    (hsrc:∀i,src i≤V) (hslot:∀i,slots i≤V) (hc:∀i,c i≤V) (hrad:∀i,rad i≤V)
    (hstate:∀i,(state.1 i).length≤V ∧ (state.2 i).length≤V):
    ∀k,(outputFrame w B RT s q rad data support src slots c state n den (.inl k)).length≤V:=by
  intro k
  by_cases h0:k=GridJobScoreJoin.countBank false
  · rw [h0];simp [outputFrame,GridJobScoreJoin.separate,GridJobScoreJoin.retireCount,GridJobScoreJoin.countBank]
  · by_cases h1:k=GridJobScoreJoin.countBank true
    · rw [h1];simp [outputFrame,GridJobScoreJoin.separate,GridJobScoreJoin.retireCount]
    · have hh:GridJobScoreJoin.retireCount (GridRankRouteJoin.owners (GridDynamicOwners.owners
        (GridOccurrenceBinary.owners (J:=J) state slots c rad data 0 0 w n den) support []) src) k=
        GridRankRouteJoin.owners (GridDynamicOwners.owners
        (GridOccurrenceBinary.owners (J:=J) state slots c rad data 0 0 w n den) support []) src k:=by
        simp [GridJobScoreJoin.retireCount,Function.update_of_ne h0,Function.update_of_ne h1]
      simp only [outputFrame,GridJobScoreJoin.separate,hh]
      clear h0 h1 hh
      cases k with
      | inr j=>cases j with
        | inl i=>simpa [GridRankRouteJoin.owners,RowLookup.tokens] using hsrc i
        | inr i=>cases i;simp [GridRankRouteJoin.owners]
      | inl j=>cases j with
        | inr j=>cases j <;> simp [GridRankRouteJoin.owners,GridDynamicOwners.owners,hs]
        | inl j=>cases j with
          | inr j=>cases j with
            | word b=>cases b <;> simpa [GridRankRouteJoin.owners,GridDynamicOwners.owners,GridOccurrenceBinary.owners,bits_length] using hw
            | work=>simp [GridRankRouteJoin.owners,GridDynamicOwners.owners,GridOccurrenceBinary.owners]
          | inl j=>cases j with
            | inr i=>exact (hstate i).2
            | inl j=>cases j with
              | inr j=>cases j <;> simp [GridRankRouteJoin.owners,GridDynamicOwners.owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,GridOccurrenceStep.owners,GridOccurrenceStep.tok,LocalUnaryAddress.tokens,hslot]
              | inl j=>cases j with
                | inr j=>cases j <;> simp [GridRankRouteJoin.owners,GridDynamicOwners.owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRoutedAtom.tokens,LocalUnaryAddress.tokens,hrad,hdata]
                | inl j=>cases j with
                  | work=>simp [GridRankRouteJoin.owners,GridDynamicOwners.owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners]
                  | dest i=>simp [GridRankRouteJoin.owners,GridDynamicOwners.owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners]
                  | source i=>
                    simp only [GridRankRouteJoin.owners,GridDynamicOwners.owners,GridOccurrenceBinary.owners,
                      GridOccurrenceLoop.owners,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,
                      GridOccurrenceStep.vals,GridOccurrenceStep.tok,LocalUnaryAddress.tokens,List.length_replicate]
                    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
                    · simpa [GridOccurrenceLoop.digits] using (hstate j).1
                    · simpa using hc j


variable {d a R N M:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem source_output_bound (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (q:Job (Fin R) (Fin N) b a) (h:FullOrSingleton S)
    (src:Fin M→ℕ) (w B RT U V:ℕ) (s:State)
    (hU:0<U) (hUV:U≤V) (hw:w≤V) (hsize:∀i,sizes i≤U) (hslot:∀i,b i≤U) (hR:R≤U) (hN:N≤U) (hsrc:∀i,src i≤U)
    (hdata:(LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F)
      (List.ofFn (LocalGridLookup.rad d R N sizes))).length≤V)
    (hs:∀i,(UnaryRecordLookup.wire (GridSupportLookup.supportCodes S alphabet base i)).length≤V):
    let p:=sourceOccPlan S alphabet base q h
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState (occRadix p))
    let out:=outputFrame w B RT s (rawAtom F S base B RT q) rad data support src (slots q)
      (occConstants p (Equiv.refl _) (Equiv.refl _))
      (LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap) (num F S base q) (den S q)
    ∀k,(out (.inl k)).length≤V:=by
  dsimp only
  let p:=sourceOccPlan S alphabet base q h
  let cap:=LocalOdometer.capacity (LocalOdometer.initialState (occRadix p))
  apply output_bound
  · exact hw
  · exact hdata
  · exact hs
  · intro i;exact (hsrc i).trans hUV
  · intro i;unfold slots;exact ((Fin.isLt _).le.trans (hslot _)).trans hUV
  · intro i;exact (GridJobs.job_const_bound S alphabet base q h (Equiv.refl _) (Equiv.refl _) U hsize hR hN i).trans hUV
  · intro i;exact (GridLocalPlan.rad_bound U hR hN hsize i).trans hUV
  · intro i
    have e:=LocalOdometer.iterate_radix (LocalOdometer.initialState (occRadix p)) cap i
    have hp:∀i,0<occRadix p i:=GridJobs.job_radix_pos S alphabet base q h
    rw [LocalOdometer.initial_radix _ hp] at e
    unfold LocalOdometer.radix at e
    have hle:occRadix p i≤V:=(GridJobs.job_radix_bound S alphabet base q h U hU hsize i).trans hUV
    change ((LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap).1 i).length≤V ∧ ((LocalOdometer.iterate (LocalOdometer.initialState (occRadix p)) cap).2 i).length≤V
    constructor <;> omega
end SharpSparseBases.Algorithm.Binary.GridJobIteration
