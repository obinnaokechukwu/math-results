module
public import SharpSparseBases.AlgorithmMachineGridIterationTape
public import SharpSparseBases.AlgorithmMachineGridCycleFitSource
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open Turing ConditionalTM2 CountedStackCompiler GridDynamicOwners GridJobs GridLocalPlan GridOnline LocalOdometer
set_option maxHeartbeats 1000000
private theorem listSum_bound (xs:List ℕ) (U:ℕ) (h:∀x∈xs,x≤U):xs.sum≤xs.length*U:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have h0:=h x (by simp)
    have h1:=ih (fun y hy=>h y (by simp [hy]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    omega
private theorem listProd_bound (xs:List ℕ) (U:ℕ) (h:∀x∈xs,x≤U):xs.prod≤U^xs.length:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun y hy=>h y (by simp [hy])))
theorem addresses_bound (xs:List ℕ) (U:ℕ) (h:∀x∈xs,x≤U):
    (xs.flatMap Recount.addrWire).length≤xs.length*(U+2):=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have hh:=ih (fun y hy=>h y (by simp [hy]))
    simp [Recount.addrWire,Nat.add_mul,List.length_append] at *
    omega
theorem skip_bound (xs:List ℕ) (U:ℕ) (h:∀x∈xs,x≤U):
    UnaryRecordLookup.skipPrice xs≤xs.length*(U+3):=by
  unfold UnaryRecordLookup.skipPrice
  have hh:=listSum_bound (xs.map fun n=>n+3) (U+3) (by intro y hy;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy;exact Nat.add_le_add_right (h x hx) _)
  simpa using hh
def initOneP (U:ℕ):ℕ:=U*(U+3)+(U+3)+(U*(U+2)+(U+2)+1)+U+2+2*U+8
theorem lookup_price_bound (xs:List ℕ) (y U:ℕ) (hxs:xs.length≤U) (h:∀x∈xs,x≤U) (hy:y≤U):
    UnaryRecordLookup.price xs y+2*U+8 ≤ initOneP U:=by
  have ha:=(addresses_bound xs U h).trans (Nat.mul_le_mul_right (U+2) hxs)
  have hs:=(skip_bound xs U h).trans (Nat.mul_le_mul_right (U+3) hxs)
  unfold UnaryRecordLookup.price initOneP
  simp only [Recount.addrWire,List.length_cons,List.length_append,List.length_replicate,List.length_nil]
  omega

variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem support_entry_bound (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (i:Fin d) (U:ℕ) (hsize:∀i,sizes i≤U) (x:ℕ) (hx:x∈GridSupportLookup.supportCodes S alphabet base i):x≤U:=by
  unfold GridSupportLookup.supportCodes at hx
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx
  unfold GridSupportLookup.code
  cases h:GridJobs.fixedFor S base ⟨i,j⟩ with
  | none=>simp
  | some z=>simp;exact (alphabet i z).isLt.trans_le (hsize i)
theorem support_wire_bound (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (i:Fin d) (U:ℕ) (hsize:∀i,sizes i≤U) (hslots:∀i,b i≤U):
    (UnaryRecordLookup.wire (GridSupportLookup.supportCodes S alphabet base i)).length≤U*(U+2)+1:=by
  have hh:=addresses_bound (GridSupportLookup.supportCodes S alphabet base i) U (fun x hx=>support_entry_bound S alphabet base i U hsize x hx)
  have hl:(GridSupportLookup.supportCodes S alphabet base i).length≤U:=by simpa [GridSupportLookup.supportCodes] using hslots i
  unfold UnaryRecordLookup.wire
  simp only [List.length_append,List.length_singleton]
  exact Nat.add_le_add_right (hh.trans (Nat.mul_le_mul_right _ hl)) _
theorem support_one_bound (q:Job (Fin R) (Fin N) b a) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (U:ℕ)
    (hsize:∀i,sizes i≤U) (hslots:∀i,b i≤U) (j:Fin (arity q*d)):
    GridSupportInitLoop.onePrice (occAxis q) sizes (GridSupportLookup.supportCodes S alphabet base) (occIndex q) (source_idx q alphabet base) j ≤ initOneP U:=by
  let ds:=GridSupportLookup.supportCodes S alphabet base (occAxis q j)
  have hlen:ds.length≤U:=by simpa [ds,GridSupportLookup.supportCodes] using hslots (occAxis q j)
  have hpre:(ds.take (occIndex q j)).length≤U:=by rw [List.length_take];omega
  have hy:ds[occIndex q j]'(source_idx q alphabet base j)≤U:=
    support_entry_bound S alphabet base _ U hsize _ (List.getElem_mem _)
  have hh:=lookup_price_bound (ds.take (occIndex q j)) (ds[occIndex q j]'(source_idx q alphabet base j)) U hpre
    (fun x hx=>support_entry_bound S alphabet base _ U hsize x (List.mem_of_mem_take hx)) hy
  unfold GridSupportInitLoop.onePrice
  rw [List.get_eq_getElem]
  exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hsize (occAxis q j))) _) _).trans hh

def frameP (d U w:ℕ):ℕ:=w+U^(d+2)+U*(U+2)+1+U
def cycleP (d a J P M U V w:ℕ):ℕ:=
  J*K d*(2*U+4)+1+(J*d)*initOneP U+2*(J*d)+5+
      U^(J*d)*GridOccurrenceLoop.stepBound (J*d) P J (d+2) U+
      2*U^(2*(a+1)*d)*(2*w+3)+7+40*w^2+58*w+37+GridOnlineStep.price w+2*w+5+
      Fintype.card (RouteBank d J M)*(V+1)+4*w+8+M*(U+2)+2
theorem cycle_price_bound (q:Job (Fin R) (Fin N) b a) (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i))
    (base:SupportAssignment S) (M U V w:ℕ) (hsize:∀i,sizes i≤U) (hslots:∀i,b i≤U):
    cyclePrice q S alphabet base M U V w ≤ cycleP d a (arity q) (Fintype.card (OccPair q)) M U V w:=by
  have hs:=listSum_bound (List.ofFn (GridSupportInitLoop.onePrice (occAxis q) sizes
    (GridSupportLookup.supportCodes S alphabet base) (occIndex q) (source_idx q alphabet base))) (initOneP U) (by
    intro x hx;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx
    exact support_one_bound q S alphabet base U hsize hslots j)
  dsimp [cyclePrice,cycleP]
  simp only [List.length_ofFn] at hs
  omega
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem source_data_bound (F:Finset (GridCell (Fin R) (Fin N) Z)) (alphabet:∀i,Z i≃Fin (sizes i))
    (U:ℕ) (hsize:∀i,sizes i≤U) (hR:R≤U) (hN:N≤U):
    (LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F)
      (List.ofFn (LocalGridLookup.rad d R N sizes))).length≤U^(d+2):=by
  have h:=listProd_bound (List.ofFn (LocalGridLookup.rad d R N sizes)) U (by
    intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact GridLocalPlan.rad_bound U hR hN hsize i)
  simpa [LocalDense.table,LocalDense.keys_length] using h
theorem odometer_capacity_bound {M:ℕ} (r:Fin M→ℕ) (hr:∀i,0<r i) (U:ℕ) (hu:∀i,r i≤U):
    capacity (initialState r)≤U^M:=by
  rw [initial_capacity _ hr]
  have hh:=listProd_bound (List.ofFn r) U (by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hu i)
  simpa using hh
set_option linter.unusedSimpArgs false in
theorem input_frame_bound {d J M:ℕ} (w B RT:ℕ) (s:GridOnline.State) (rad:Fin (K d)→ℕ) (data:List Bool)
    (support:Fin d→List ℕ) (src:Fin M→ℕ) (V:ℕ) (hw:w≤V) (hdata:data.length≤V)
    (hs:∀i,(UnaryRecordLookup.wire (support i)).length≤V) (hsrc:∀i,src i≤V) (hrad:∀i,rad i≤V):
    Bounded (inputFrame (J:=J) w B RT s rad data support src) V:=by
  intro z
  cases z with
  | inr z=>
    change (if z=GridJobScoreJoin.numBank ∨ z=GridJobScoreJoin.denBank then [] else
      GridScaleOnlineJoin.separate (GridAtomScale.initial w 0 0 B RT) (GridOnlineStep.inputWords w s ⟨true,0,1⟩) z).length≤V
    split
    · simp
    · cases z with
      | inl z=>cases z with
        | inl i=>cases i <;> simp [GridScaleOnlineJoin.separate,GridAtomScale.owners,GridAtomScale.initial,bits_length,hw]
        | inr i=>cases i <;> simp [GridScaleOnlineJoin.separate,GridAtomScale.owners]
      | inr z=>cases z with
        | inl i=>cases i <;> simp [GridScaleOnlineJoin.separate,GridOnlineStep.inputWords,bits_length,hw,GridOnlineStep.owners]
        | inr i=>cases i <;> simp [GridScaleOnlineJoin.separate,GridOnlineStep.owners]
  | inl z=>
    simp only [inputFrame,GridJobScoreJoin.separate]
    cases z with
    | inr z=>cases z with
      | inl i=>simpa [GridRankRouteJoin.owners,RowLookup.tokens] using hsrc i
      | inr i=>cases i;simp [GridRankRouteJoin.owners]
    | inl z=>cases z with
      | inr z=>cases z <;> simp [GridRankRouteJoin.owners,GridDynamicOwners.combined,GridDynamicOwners.owners,hs]
      | inl z=>cases z with
        | inr z=>cases z with
          | word b=>cases b <;> simpa [GridRankRouteJoin.owners,GridDynamicOwners.combined,GridDynamicOwners.owners,GridOccurrenceBinary.owners,bits_length] using hw
          | work=>simp [GridRankRouteJoin.owners,GridDynamicOwners.combined,GridDynamicOwners.owners,GridOccurrenceBinary.owners]
        | inl z=>cases z with
          | inr i=>simp [GridRankRouteJoin.owners,GridDynamicOwners.combined,GridDynamicOwners.owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,GridDynamicOwners.stateOf,GridDynamicOwners.tok,RowLookup.tokens]
          | inl z=>cases z with
            | inr z=>cases z <;> simp [GridRankRouteJoin.owners,GridDynamicOwners.combined,GridDynamicOwners.owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,GridOccurrenceStep.owners,GridOccurrenceStep.tok,LocalUnaryAddress.tokens]
            | inl z=>cases z with
              | inr z=>cases z <;> simp [GridRankRouteJoin.owners,GridDynamicOwners.combined,GridDynamicOwners.owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRoutedAtom.tokens,LocalUnaryAddress.tokens,hrad,hdata]
              | inl z=>cases z with
                | work=>simp [GridRankRouteJoin.owners,GridDynamicOwners.combined,GridDynamicOwners.owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners]
                | dest i=>simp [GridRankRouteJoin.owners,GridDynamicOwners.combined,GridDynamicOwners.owners,GridOccurrenceBinary.owners,GridOccurrenceLoop.owners,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners]
                | source i=>
                  simp only [GridRankRouteJoin.owners,GridDynamicOwners.combined,GridDynamicOwners.owners,GridOccurrenceBinary.owners,
                    GridOccurrenceLoop.owners,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,
                    GridOccurrenceStep.vals,GridOccurrenceStep.tok,LocalUnaryAddress.tokens,List.length_replicate]
                  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
                  · simp [GridOccurrenceLoop.digits,GridDynamicOwners.stateOf]
                  · unfold GridDynamicOwners.constants
                    refine Fin.addCases (fun z=>?_) (fun z=>?_) j <;> simp
theorem initial_cycle_bound {d J P M:ℕ} (w B RT:ℕ) (s:GridOnline.State) (rad:Fin (K d)→ℕ) (data:List Bool)
    (support:Fin d→List ℕ) (r:Fin M→ℕ) (i V:ℕ) (hr:∀i,0<r i) (hR:∀i,r i≤V)
    (hw:w≤V) (hdata:data.length≤V) (hs:∀i,(UnaryRecordLookup.wire (support i)).length≤V) (hrad:∀i,rad i≤V):
    Bounded (cfg (some (.job false (jobStart d J P))) none false (cycleOwners (J:=J) w B RT s rad data support r i)
      (iterate (initialState r) i).2).stk V:=by
  have hradix (j:Fin M):((iterate (initialState r) i).1 j).length≤V ∧ ((iterate (initialState r) i).2 j).length≤V:=by
    have e:=iterate_radix (initialState r) i j
    rw [initial_radix _ hr] at e
    unfold LocalOdometer.radix at e
    have h:=hR j
    constructor <;> omega
  have hb:=input_frame_bound (J:=J) w B RT s rad data support (fun j=>((iterate (initialState r) i).1 j).length) V hw hdata hs (fun j=>(hradix j).1) hrad
  intro k
  cases k with
  | inl k=>exact hb (GridLedgerParity.paritySlot false k)
  | inr k=>cases k with
    | inl j=>exact (hradix j).2
    | inr j=>exact Nat.zero_le _
end SharpSparseBases.Algorithm.Binary.GridJobIteration
