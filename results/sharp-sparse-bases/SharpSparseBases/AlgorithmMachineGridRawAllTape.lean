module
public import SharpSparseBases.AlgorithmMachineGridIterationClock
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler GridDynamicOwners GridJobs GridLocalPlan GridOnline LocalOdometer
open CountedTapeShuttle (TapeCfg)
set_option maxHeartbeats 1000000
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem encoded_raw_all_one_tape (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (hr:∀i,0<blockRadix b R N 1 1 i) (q0:RawIndex (Fin R) (Fin N) b)
    (U w B RT:ℕ) (s:State)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U) (hraw:∀j,blockRadix b R N 1 1 j≤U)
    (hw:U^(2*(a+1)*d)<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hfit:∀ i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 1))),
      let q:Job (Fin R) (Fin N) b a:=.inl (rawCursor b R N hr i)
      CycleFits F S base q B RT w (rawState (a:=a) F S base B RT hr s i.val)):
    let r:=blockRadix b R N 1 1
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState r)
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let P:=Fintype.card (OccPair (a:=a) (.inl q0))
    let V:=frameP d U w
    let W:=cycleP d a 1 P (1+1*(d+1)) U V w
    let T:=U^(1+1*(d+1))*W+1
    ∃ z:TapeCfg Alphabet (Phase d 1 P (1+1*(d+1))) Reg,∃ t≤tapeClock V T,
      TrCfg (cfg none none (parityAt cap)
          (cycleOwners (J:=1) w B RT (((rawJobs b R N a hr).map (rawAtom F S base B RT)).foldl step s) rad data support r cap)
          (LocalOdometer.iterate (LocalOdometer.initialState r) cap).2) z ∧
      Ticks (TM1.step (tr (rawMachine (a:=a) q0))) t
        (packedTape V (cfg (some (.job false (jobStart d 1 P))) none false
          (cycleOwners (J:=1) w B RT s rad data support r 0) (LocalOdometer.initialState r).2)) z:=by
  intro r cap rad data support P V W T
  have hUV:U≤V:=by unfold V frameP;omega
  have hwV:w≤V:=by unfold V frameP;omega
  have hdV:data.length≤V:=by
    have hdata:=source_data_bound F alphabet U hsize hR hN
    exact hdata.trans (by unfold V frameP;omega)
  have hsV:∀i,(UnaryRecordLookup.wire (support i)).length≤V:=by
    intro i
    exact (support_wire_bound S alphabet base i U hsize hslots).trans (by unfold V frameP;omega)
  have hradV:∀i,rad i≤V:=fun i=>(GridLocalPlan.rad_bound U hR hN hsize i).trans hUV
  have hcap:0<cap:=Nat.zero_lt_of_lt (rank_lt_capacity (initialState r))
  have hframe:∀ i:Fin cap,
      let q:Job (Fin R) (Fin N) b a:=.inl (rawCursor b R N hr i)
      let src:=fun j=>((iterate (initialState r) i.val).1 j).length
      ∀k,(cycleFrame F S alphabet base q h src w B RT (rawState (a:=a) F S base B RT hr s i.val) (.inl k)).length≤V:=by
    intro i q src
    have hsrc:∀j,src j≤U:=by
      intro j
      have e:=iterate_radix (initialState r) i.val j
      rw [initial_radix _ hr] at e
      unfold LocalOdometer.radix at e
      have hu:=hraw j
      change ((iterate (initialState r) i.val).1 j).length≤U
      omega
    exact source_output_bound F S alphabet base q h src w B RT U V _ hU hUV hwV hsize hslots hR hN hsrc hdV hsV
  have hprice:∀i:Fin cap,cyclePrice (a:=a) (.inl (rawCursor b R N hr i)) S alphabet base (1+1*(d+1)) U V w≤W:=by
    intro i
    exact cycle_price_bound (.inl (rawCursor b R N hr i)) S alphabet base _ U V w hsize hslots
  obtain ⟨n,hn,ht⟩:=encoded_raw_all F S alphabet base h hr q0 U V w B RT W s hU hsize hspos hslots hR hN hraw hw hB hRT h1 hcap hfit hframe hprice
  have hcapU:=odometer_capacity_bound r hr U hraw
  have htN:n≤T:=hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcapU) _)
  have hb:=initial_cycle_bound (J:=1) (P:=P) w B RT s rad data support r 0 V hr (fun i=>(hraw i).trans hUV) hwV hdV hsV hradV
  have hB':Bounded (cfg (some (.job false (jobStart d 1 P))) none false (cycleOwners (J:=1) w B RT s rad data support r 0) (initialState r).2).stk V:=by simpa [iterate] using hb
  exact ordinary_run _ _ _ _ _ _ _ _ n V T ht htN hB'
theorem encoded_raw_zero_one_tape (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (hr:∀i,0<blockRadix b R N 1 1 i) (q0:RawIndex (Fin R) (Fin N) b)
    (U w B RT p c:ℕ)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U) (hraw:∀j,blockRadix b R N 1 1 j≤U)
    (hw:U^(2*(a+1)*d)<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hs:∀j,(S j).card≤U) (hBc:B≤2^c) (hRTc:RT≤2^c) (hp:∀j,(S j).card≤2^p)
    (hwidth:scoreWidth (U^(1+1*(d+1))) (p*(2*(a+1)*d)+c)≤w):
    let r:=blockRadix b R N 1 1
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState r)
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let P:=Fintype.card (OccPair (a:=a) (.inl q0))
    let V:=frameP d U w
    let W:=cycleP d a 1 P (1+1*(d+1)) U V w
    let T:=U^(1+1*(d+1))*W+1
    ∃ z:TapeCfg Alphabet (Phase d 1 P (1+1*(d+1))) Reg,∃ t≤tapeClock V T,
      TrCfg (cfg none none (parityAt cap)
          (cycleOwners (J:=1) w B RT (((rawJobs b R N a hr).map (rawAtom F S base B RT)).foldl step zero) rad data support r cap)
          (LocalOdometer.iterate (LocalOdometer.initialState r) cap).2) z ∧
      Ticks (TM1.step (tr (rawMachine (a:=a) q0))) t
        (packedTape V (cfg (some (.job false (jobStart d 1 P))) none false
          (cycleOwners (J:=1) w B RT zero rad data support r 0) (LocalOdometer.initialState r).2)) z :=by
  have hj:(rawJobs b R N a hr).length≤U^(1+1*(d+1)):=by
    rw [rawJobs_length]
    exact odometer_capacity_bound _ hr U hraw
  have hfit:∀ i:Fin (capacity (initialState (blockRadix b R N 1 1))),
      let q:Job (Fin R) (Fin N) b a:=.inl (rawCursor b R N hr i)
      CycleFits F S base q B RT w (rawState (a:=a) F S base B RT hr zero i.val):=by
    intro i q
    have hi:i.val<(rawJobs b R N a hr).length:=by simp [rawJobs]
    have hq: (rawJobs b R N a hr)[i.val]'hi=q:=by simp [rawJobs,q]
    have hh:=cycleFits_prefix F S base B RT p c U w hU hw hs hBc hRTc hp (rawJobs b R N a hr) _ hj i.val hi hwidth
    rw [hq] at hh
    exact hh
  exact encoded_raw_all_one_tape F S alphabet base h hr q0 U w B RT zero hU hsize hspos hslots hR hN hraw hw hB hRT h1 hfit
end SharpSparseBases.Algorithm.Binary.GridJobIteration
