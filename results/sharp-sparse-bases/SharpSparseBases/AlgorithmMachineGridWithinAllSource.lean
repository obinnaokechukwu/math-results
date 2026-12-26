module
public import SharpSparseBases.AlgorithmMachineGridWithinRun
public import SharpSparseBases.AlgorithmMachineGridRawAllSource
public import SharpSparseBases.AlgorithmMachineGridDynamicGeomLoop
public import SharpSparseBases.AlgorithmMachineGridWithinPrefix
public import SharpSparseBases.AlgorithmMachineGridCycleHaltSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open Turing ConditionalTM2 GridDynamicOwners GridJobs GridLocalPlan GridOnline GridGeometryAlias
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
abbrev withinStart (d:ℕ):GridWithinGeometryJoin.Phase d:=.tuple (GridPairLoop.start true)
noncomputable def withinMachine (q:WithinIndex (Fin R) (Fin N) b):
    GridDynamicGeomLoop.Phase d 2 (Fintype.card (OccPair (a:=a) (.inr (.inl q)))) (1+2*(d+1)) (GridWithinGeometryJoin.Phase d)→
      GridDynamicGeomLoop.Stmt d 2 (Fintype.card (OccPair (a:=a) (.inr (.inl q)))) (1+2*(d+1)) (GridWithinGeometryJoin.Bank d) (GridWithinGeometryJoin.Phase d):=
  GridDynamicGeomLoop.machine withinWhich withinWhich_inj GridWithinGeometryJoin.machine (withinStart d)
    (withinRoute d) (by decide) (pairs (a:=a) (.inr (.inl q))) .unit false

theorem encoded_within_all (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (hr:∀i,0<blockRadix b R N 1 2 i) (q0:WithinIndex (Fin R) (Fin N) b)
    (U V w B RT W:ℕ) (s:State)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U) (hraw:∀j,blockRadix b R N 1 2 j≤U)
    (hw:U^(2*(a+1)*d)<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hcap:0<LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 2)))
    (hfit:∀ i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 2))),
      let q:Job (Fin R) (Fin N) b a:=.inr (.inl (withinCursor b R N hr i))
      CycleFits F S base q B RT w (withinState (a:=a) F S base B RT hr s i.val))
    (hframe:∀ i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 2))),
      let q:Job (Fin R) (Fin N) b a:=.inr (.inl (withinCursor b R N hr i))
      let src:=fun j=>((LocalOdometer.iterate (LocalOdometer.initialState (blockRadix b R N 1 2)) i.val).1 j).length
      ∀k,(cycleFrame F S alphabet base q h src w B RT (withinState (a:=a) F S base B RT hr s i.val) (.inl k)).length≤V)
    (hprice:∀ i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (blockRadix b R N 1 2))),
      cyclePrice (a:=a) (.inr (.inl (withinCursor b R N hr i))) S alphabet base (1+2*(d+1)) U V w+d*(8*U+12)+4*U+10≤W):
    let r:=blockRadix b R N 1 2
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState r)
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let _P:=Fintype.card (OccPair (a:=a) (.inr (.inl q0)))
    ∃ t≤cap*W+1,
      Ticks (TM2.step (withinMachine (a:=a) q0)) t
        (GridDynamicGeomLoop.cfg (some (.geom false (.run (withinStart d)))) none withinWhich
          (owners false (cycleOwners (J:=2) w B RT s rad data support r 0) (LocalOdometer.initialState r).2) (fun _=>[]))
        (GridDynamicGeomLoop.cfg none none withinWhich
          (owners (parityAt cap) (cycleOwners (J:=2) w B RT (((withinJobs b R N a hr).map (rawAtom F S base B RT)).foldl step s) rad data support r cap)
           (LocalOdometer.iterate (LocalOdometer.initialState r) cap).2) (fun _=>[])):=by
  dsimp only
  let r:=blockRadix b R N 1 2
  let cap:=LocalOdometer.capacity (LocalOdometer.initialState r)
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  let support:=GridSupportLookup.supportCodes S alphabet base
  let frame:=fun i=>owners (parityAt i) (cycleOwners (J:=2) w B RT (withinState (a:=a) F S base B RT hr s i) rad data support r i)
    (LocalOdometer.iterate (LocalOdometer.initialState r) i).2
  have hCycle (i:ℕ) (hi:i<cap):∃ t≤ W,
      Ticks (TM2.step (withinMachine (a:=a) q0)) t
        (GridDynamicGeomLoop.cfg (some (.geom (parityAt i) (.run (withinStart d)))) none withinWhich (frame i) (fun _=>[]))
        (GridDynamicGeomLoop.cfg (some (if i+1=cap then .done (parityAt (i+1)) else .geom (parityAt (i+1)) (.run (withinStart d)))) none withinWhich (frame (i+1)) (fun _=>[])):=by
    let j:Fin cap:=⟨i,hi⟩
    let q:Job (Fin R) (Fin N) b a:=.inr (.inl (withinCursor b R N hr j))
    let x:=LocalOdometer.digitsAt r hr j
    have fit:=hfit j
    have hpar:∀k,frame i (cursorSlot k)=RowLookup.tokens (x k).val:=by
      intro k
      dsimp [frame,cycleOwners,owners,cursorSlot,LocalOdometer.digitsAt]
      cases parityAt i <;> rfl
    obtain ⟨g,hg,hgRun⟩:=within_prefix (a:=a) x (frame i) hpar U hslots none
    have h₁:=GridDynamicGeomLoop.geom_run withinWhich withinWhich_inj GridWithinGeometryJoin.machine (withinStart d)
      (withinRoute d) (by decide) (pairs (a:=a) (.inr (.inl q0))) .unit false (parityAt i) (geometry q) (frame i) (fun _=>[]) g hgRun
    obtain ⟨t,ht,hc⟩:=encoded_source_halt_cycle F S alphabet base q h (by change 0<2;decide) (withinRoute d) r hr i hi
      (withinCursor_route (a:=a) hr j) U V w B RT (withinState (a:=a) F S base B RT hr s i) (parityAt i)
      hU hsize hspos hslots hR hN hraw hw fit.num fit.den hB hRT h1 fit.oldD fit.oldP fit.oldN fit.scaledNum fit.scaledDen fit.term fit.newD fit.newP fit.newN (hframe j)
    have hs:=withinState_next (a:=a) F S base B RT hr s j
    change step (withinState (a:=a) F S base B RT hr s i) (rawAtom F S base B RT q)=withinState (a:=a) F S base B RT hr s (i+1) at hs
    rw [hs] at hc
    have h₂:=GridDynamicGeomLoop.work_run withinWhich withinWhich_inj GridWithinGeometryJoin.machine (withinStart d)
      (withinRoute d) (by decide) (pairs (a:=a) (.inr (.inl q0))) .unit false (parityAt i) (geometry q)
      (decide (i+1=cap)) (frame i) (frame (i+1)) (fun _=>[]) t hc
    have hprice' :=hprice j
    change cyclePrice q S alphabet base (1+2*(d+1)) U V w+d*(8*U+12)+4*U+10≤W at hprice'
    change t≤cyclePrice q S alphabet base (1+2*(d+1)) U V w at ht
    have hx:((withinRankEquiv b R N x).2.1.2).val≤U:=(Fin.isLt _).le.trans hN
    have hy:((withinRankEquiv b R N x).2.2.2).val≤U:=(Fin.isLt _).le.trans hN
    simp only [decide_eq_true_eq] at h₂
    exact ⟨g+1+(t+1),by omega,ticks_join h₁ h₂⟩
  obtain ⟨t,ht,hc⟩:=GridDynamicGeomLoop.run_all withinWhich withinWhich_inj GridWithinGeometryJoin.machine (withinStart d)
    (withinRoute d) (by decide) (pairs (a:=a) (.inr (.inl q0))) .unit false frame (fun _=>[]) cap W hcap hCycle
  have hf:withinState (a:=a) F S base B RT hr s cap=((withinJobs b R N a hr).map (rawAtom F S base B RT)).foldl step s:=by
    unfold withinState
    rw [List.take_of_length_le (by rw [withinJobs_length])]
  have h0:withinState (a:=a) F S base B RT hr s 0=s:=rfl
  unfold frame at hc
  rw [h0,hf] at hc
  exact ⟨t,ht,hc⟩

end SharpSparseBases.Algorithm.Binary.GridJobIteration
