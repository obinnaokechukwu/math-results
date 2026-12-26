module
public import SharpSparseBases.AlgorithmMachineGridDynamicIterationTape
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler GridDynamicOwners GridJobs GridLocalPlan GridOnline LocalOdometer GridGeometryAlias
open CountedTapeShuttle (TapeCfg)
set_option maxHeartbeats 3000000
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem within_geom_calls (p:GridWithinGeometryJoin.Phase d):stackCalls (GridWithinGeometryJoin.machine p)≤4:=by
  cases p with
  | tuple p=>rw [GridWithinGeometryJoin.machine,StackLinker.relocate_calls];exact (pair_loop_calls _ p).trans (by decide)
  | last eq p=>rw [GridWithinGeometryJoin.machine,StackLinker.relocate_calls];exact (UnaryEqual.stack_calls p).trans (by decide)
  | done=>simp [GridWithinGeometryJoin.machine,stackCalls]
theorem encoded_within_all_one_tape (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (hr:∀i,0<blockRadix b R N 1 2 i) (q0:WithinIndex (Fin R) (Fin N) b)
    (U w B RT:ℕ) (s:State)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U) (hraw:∀j,blockRadix b R N 1 2 j≤U)
    (hw:U^(2*(a+1)*d)<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hfit:∀ i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 2))),
      let q:Job (Fin R) (Fin N) b a:=.inr (.inl (withinCursor b R N hr i))
      CycleFits F S base q B RT w (withinState (a:=a) F S base B RT hr s i.val)):
    let r:=blockRadix b R N 1 2
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState r)
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let P:=Fintype.card (OccPair (a:=a) (.inr (.inl q0)))
    let V:=frameP d U w
    let W:=cycleP d a 2 P (1+2*(d+1)) U V w+d*(8*U+12)+4*U+10
    let T:=U^(1+2*(d+1))*W+1
    ∃ tape:TapeCfg (GridDynamicGeomLoop.Alphabet (d:=d) (J:=2) (M:=(1+2*(d+1))) (G:=GridWithinGeometryJoin.Bank d)) (GridDynamicGeomLoop.Phase d 2 P (1+2*(d+1)) (GridWithinGeometryJoin.Phase d)) Reg,∃ t≤tapeClock V T,
      TrCfg (GridDynamicGeomLoop.cfg none none withinWhich
          (owners (parityAt cap) (cycleOwners (J:=2) w B RT (((withinJobs b R N a hr).map (rawAtom F S base B RT)).foldl step s) rad data support r cap)
           (LocalOdometer.iterate (LocalOdometer.initialState r) cap).2) (fun _=>[])) tape ∧
      Ticks (TM1.step (tr (withinMachine (a:=a) q0))) t (packedTape V (GridDynamicGeomLoop.cfg (P:=P) (some (.geom false (.run (withinStart d)))) none withinWhich
          (owners false (cycleOwners (J:=2) w B RT s rad data support r 0) (LocalOdometer.initialState r).2) (fun _=>[]))) tape:=by
  intro r cap rad data support P V W T
  have hUV:U≤V:=by unfold V frameP;omega
  have hwV:w≤V:=by unfold V frameP;omega
  have hdV:data.length≤V:=by exact (source_data_bound F alphabet U hsize hR hN).trans (by unfold V frameP;omega)
  have hsV:∀i,(UnaryRecordLookup.wire (support i)).length≤V:=by
    intro i;exact (support_wire_bound S alphabet base i U hsize hslots).trans (by unfold V frameP;omega)
  have hradV:∀i,rad i≤V:=fun i=>(GridLocalPlan.rad_bound U hR hN hsize i).trans hUV
  have hcap:0<cap:=Nat.zero_lt_of_lt (rank_lt_capacity (initialState r))
  have hframe:∀ i:Fin cap,
      let q:Job (Fin R) (Fin N) b a:=.inr (.inl (withinCursor b R N hr i))
      let src:=fun j=>((iterate (initialState r) i.val).1 j).length
      ∀k,(cycleFrame F S alphabet base q h src w B RT (withinState (a:=a) F S base B RT hr s i.val) (.inl k)).length≤V:=by
    intro i q src
    have hsrc:∀j,src j≤U:=by
      intro j;have e:=iterate_radix (initialState r) i.val j
      rw [initial_radix _ hr] at e
      unfold LocalOdometer.radix at e
      have hu:=hraw j
      change ((iterate (initialState r) i.val).1 j).length≤U
      omega
    exact source_output_bound F S alphabet base q h src w B RT U V _ hU hUV hwV hsize hslots hR hN hsrc hdV hsV
  have hprice:∀i:Fin cap,
      cyclePrice (a:=a) (.inr (.inl (withinCursor b R N hr i))) S alphabet base (1+2*(d+1)) U V w+d*(8*U+12)+4*U+10≤W:=by
    intro i
    let q:Job (Fin R) (Fin N) b a:=.inr (.inl (withinCursor b R N hr i))
    have hh:=cycle_price_bound q S alphabet base (1+2*(d+1)) U V w hsize hslots
    change cyclePrice q S alphabet base (1+2*(d+1)) U V w≤cycleP d a 2 P (1+2*(d+1)) U V w at hh
    change cyclePrice q S alphabet base (1+2*(d+1)) U V w+d*(8*U+12)+4*U+10≤W
    unfold W
    omega
  obtain ⟨n,hn,ht⟩:=encoded_within_all F S alphabet base h hr q0 U V w B RT W s hU hsize hspos hslots hR hN hraw hw hB hRT h1 hcap hfit hframe hprice
  have hcapU:=odometer_capacity_bound r hr U hraw
  have htN:n≤T:=hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcapU) _)
  have hb:=initial_cycle_bound (J:=2) (P:=P) w B RT s rad data support r 0 V hr (fun i=>(hraw i).trans hUV) hwV hdV hsV hradV
  have hpar:Bounded (owners false (cycleOwners (J:=2) w B RT s rad data support r 0) (initialState r).2) V:=by
    simpa [cfg,iterate] using hb
  have hB':Bounded ((GridDynamicGeomLoop.cfg (P:=P) (some (.geom false (.run (withinStart d)))) none withinWhich
          (owners false (cycleOwners (J:=2) w B RT s rad data support r 0) (LocalOdometer.initialState r).2) (fun _=>[]))).stk V:=by
    intro k
    cases k with
    | inl k=>exact hpar k 
    | inr k=>simp [GridDynamicGeomLoop.cfg,GridGeometryAlias.owners]
  exact GridDynamicGeomLoop.ordinary_run _ _ _ _ within_geom_calls _ _ _ _ _ _ _ n V T ht htN hB'
theorem encoded_cross_all_one_tape (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (hr:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (axis:Fin d) (ha:0<a) (q0:CrossJobIndex (Fin R) (Fin N) b a)
    (U w B RT:ℕ) (s:State)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U) (hraw:∀j,rankedBlockRadix (crossRadix b N) R 2 a j≤U)
    (hw:U^(2*(a+1)*d)<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hfit:∀ i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (rankedBlockRadix (crossRadix b N) R 2 a))),
      let z:=crossCursor b R N a hr i
      let q:Job (Fin R) (Fin N) b a:=.inr (.inr (z.1,z.2.1,axis,z.2.2))
      CycleFits F S base q B RT w (crossState (a:=a) F S base B RT axis hr s i.val)):
    let r:=rankedBlockRadix (crossRadix b N) R 2 a
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState r)
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let P:=Fintype.card (OccPair (a:=a) (.inr (.inr q0)))
    let V:=frameP d U w
    let W:=cycleP d a (a*2) P (2+a*(d+(d+1))) U V w+Fintype.card (allDistinctPair (a*2))*(4*U+5)+4*U+2*w+13
    let T:=U^(2+a*(d+(d+1)))*W+1
    ∃ tape:TapeCfg (GridDynamicCrossLoop.Alphabet (d:=d) (a:=a)) (GridDynamicCrossLoop.Phase d a P) Reg,∃ t≤tapeClock V T,
      TrCfg (GridDynamicCrossLoop.cfg none none axis
          (owners (parityAt cap) (cycleOwners (J:=a*2) w B RT (((crossJobs b R N a axis hr).map (rawAtom F S base B RT)).foldl step s) rad data support r cap)
           (LocalOdometer.iterate (LocalOdometer.initialState r) cap).2) ) tape ∧
      Ticks (TM1.step (tr (crossMachine axis ha q0))) t (packedTape V (GridDynamicCrossLoop.cfg (P:=P) (some (.geom false (.run (GridDynamicCrossLoop.gs a)))) none axis
          (owners false (cycleOwners (J:=a*2) w B RT s rad data support r 0) (LocalOdometer.initialState r).2) )) tape:=by
  intro r cap rad data support P V W T
  have hUV:U≤V:=by unfold V frameP;omega
  have hwV:w≤V:=by unfold V frameP;omega
  have hdV:data.length≤V:=by exact (source_data_bound F alphabet U hsize hR hN).trans (by unfold V frameP;omega)
  have hsV:∀i,(UnaryRecordLookup.wire (support i)).length≤V:=by
    intro i;exact (support_wire_bound S alphabet base i U hsize hslots).trans (by unfold V frameP;omega)
  have hradV:∀i,rad i≤V:=fun i=>(GridLocalPlan.rad_bound U hR hN hsize i).trans hUV
  have hcap:0<cap:=Nat.zero_lt_of_lt (rank_lt_capacity (initialState r))
  have hframe:∀ i:Fin cap,
      let z:=crossCursor b R N a hr i
      let q:Job (Fin R) (Fin N) b a:=.inr (.inr (z.1,z.2.1,axis,z.2.2))
      let src:=fun j=>((iterate (initialState r) i.val).1 j).length
      ∀k,(cycleFrame F S alphabet base q h src w B RT (crossState (a:=a) F S base B RT axis hr s i.val) (.inl k)).length≤V:=by
    intro i z q src
    have hsrc:∀j,src j≤U:=by
      intro j;have e:=iterate_radix (initialState r) i.val j
      rw [initial_radix _ hr] at e
      unfold LocalOdometer.radix at e
      have hu:=hraw j
      change ((iterate (initialState r) i.val).1 j).length≤U
      omega
    exact source_output_bound F S alphabet base q h src w B RT U V _ hU hUV hwV hsize hslots hR hN hsrc hdV hsV
  have hprice:∀i:Fin cap,
      let z:=crossCursor b R N a hr i
      cyclePrice (a:=a) (.inr (.inr (z.1,z.2.1,axis,z.2.2))) S alphabet base (2+a*(d+(d+1))) U V w+Fintype.card (allDistinctPair (a*2))*(4*U+5)+4*U+2*w+13≤W:=by
    intro i z
    unfold W
    let q:Job (Fin R) (Fin N) b a:=.inr (.inr (z.1,z.2.1,axis,z.2.2))
    have hh:=cycle_price_bound q S alphabet base (2+a*(d+(d+1))) U V w hsize hslots
    change cyclePrice q S alphabet base (2+a*(d+(d+1))) U V w≤cycleP d a (a*2) P (2+a*(d+(d+1))) U V w at hh
    change cyclePrice q S alphabet base (2+a*(d+(d+1))) U V w+Fintype.card (allDistinctPair (a*2))*(4*U+5)+4*U+2*w+13≤_
    omega
  obtain ⟨n,hn,ht⟩:=encoded_cross_all F S alphabet base h hr axis ha q0 U V w B RT W s hU hsize hspos hslots hR hN hraw hw hB hRT h1 hcap hfit hframe hprice
  have hcapU:=odometer_capacity_bound r hr U hraw
  have htN:n≤T:=hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcapU) _)
  have hb:=initial_cycle_bound (J:=(a*2)) (P:=P) w B RT s rad data support r 0 V hr (fun i=>(hraw i).trans hUV) hwV hdV hsV hradV
  have hpar:Bounded (owners false (cycleOwners (J:=(a*2)) w B RT s rad data support r 0) (initialState r).2) V:=by
    simpa [cfg,iterate] using hb
  have hB':Bounded ((GridDynamicCrossLoop.cfg (P:=P) (some (.geom false (.run (GridDynamicCrossLoop.gs a)))) none axis
          (owners false (cycleOwners (J:=a*2) w B RT s rad data support r 0) (LocalOdometer.initialState r).2) )).stk V:=by
    intro k
    cases k with
    | inl k=>cases k with
      | inl j=>exact hpar j
      | inr j=>simp [GridDynamicCrossLoop.cfg,GridCrossGuardAlias.owners,GridGeometryAlias.owners] 
    | inr k=>exact Nat.zero_le _
  exact GridDynamicCrossLoop.ordinary_run axis _ _ _ _ n V T ht htN hB'
end SharpSparseBases.Algorithm.Binary.GridJobIteration
