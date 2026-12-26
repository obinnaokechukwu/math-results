module
public import SharpSparseBases.AlgorithmMachineGridCrossRun
public import SharpSparseBases.AlgorithmMachineGridRawAllSource
public import SharpSparseBases.AlgorithmMachineGridDynamicCrossLoop
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open Turing ConditionalTM2 GridDynamicOwners GridJobs GridLocalPlan GridOnline GridGeometryAlias
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
noncomputable def crossMachine (axis:Fin d) (ha:0<a) (q:CrossJobIndex (Fin R) (Fin N) b a):
    GridDynamicCrossLoop.Phase d a (Fintype.card (OccPair (.inr (.inr q))))→
      GridDynamicCrossLoop.Stmt d a (Fintype.card (OccPair (.inr (.inr q)))):=
  GridDynamicCrossLoop.machine axis (by unfold GridDynamicCrossLoop.J;omega) (pairs (.inr (.inr q)))

theorem encoded_cross_all (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (hr:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (axis:Fin d) (ha:0<a) (q0:CrossJobIndex (Fin R) (Fin N) b a)
    (U V w B RT W:ℕ) (s:State)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U) (hraw:∀j,rankedBlockRadix (crossRadix b N) R 2 a j≤U)
    (hw:U^(2*(a+1)*d)<2^w) (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w)
    (hcap:0<LocalOdometer.capacity (LocalOdometer.initialState (rankedBlockRadix (crossRadix b N) R 2 a)))
    (hfit:∀ i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (rankedBlockRadix (crossRadix b N) R 2 a))),
      let z:=crossCursor b R N a hr i
      let q:Job (Fin R) (Fin N) b a:=.inr (.inr (z.1,z.2.1,axis,z.2.2))
      CycleFits F S base q B RT w (crossState (a:=a) F S base B RT axis hr s i.val))
    (hframe:∀ i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (rankedBlockRadix (crossRadix b N) R 2 a))),
      let z:=crossCursor b R N a hr i
      let q:Job (Fin R) (Fin N) b a:=.inr (.inr (z.1,z.2.1,axis,z.2.2))
      let src:=fun j=>((LocalOdometer.iterate (LocalOdometer.initialState (rankedBlockRadix (crossRadix b N) R 2 a)) i.val).1 j).length
      ∀k,(cycleFrame F S alphabet base q h src w B RT (crossState (a:=a) F S base B RT axis hr s i.val) (.inl k)).length≤V)
    (hprice:∀ i:Fin (LocalOdometer.capacity (LocalOdometer.initialState (rankedBlockRadix (crossRadix b N) R 2 a))),
      let z:=crossCursor b R N a hr i
      cyclePrice (a:=a) (.inr (.inr (z.1,z.2.1,axis,z.2.2))) S alphabet base (2+a*(d+(d+1))) U V w+Fintype.card (allDistinctPair (a*2))*(4*U+5)+4*U+2*w+13≤W):
    let r:=rankedBlockRadix (crossRadix b N) R 2 a
    let cap:=LocalOdometer.capacity (LocalOdometer.initialState r)
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let _P:=Fintype.card (OccPair (a:=a) (.inr (.inr q0)))
    ∃ t≤cap*W+1,
      Ticks (TM2.step (crossMachine axis ha q0)) t
        (GridDynamicCrossLoop.cfg (some (.geom false (.run (GridDynamicCrossLoop.gs a)))) none axis
          (owners false (cycleOwners (J:=a*2) w B RT s rad data support r 0) (LocalOdometer.initialState r).2) )
        (GridDynamicCrossLoop.cfg none none axis
          (owners (parityAt cap) (cycleOwners (J:=a*2) w B RT (((crossJobs b R N a axis hr).map (rawAtom F S base B RT)).foldl step s) rad data support r cap)
           (LocalOdometer.iterate (LocalOdometer.initialState r) cap).2) ):=by
  dsimp only
  let r:=rankedBlockRadix (crossRadix b N) R 2 a
  let cap:=LocalOdometer.capacity (LocalOdometer.initialState r)
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  let support:=GridSupportLookup.supportCodes S alphabet base
  let frame:=fun i=>owners (parityAt i) (cycleOwners (J:=a*2) w B RT (crossState (a:=a) F S base B RT axis hr s i) rad data support r i)
    (LocalOdometer.iterate (LocalOdometer.initialState r) i).2
  have hCycle (i:ℕ) (hi:i<cap):∃ t≤W,
      Ticks (TM2.step (crossMachine axis ha q0)) t
        (GridDynamicCrossLoop.cfg (some (.geom (parityAt i) (.run (GridDynamicCrossLoop.gs a)))) none axis (frame i))
        (GridDynamicCrossLoop.cfg (some (if i+1=cap then .done (parityAt (i+1)) else .geom (parityAt (i+1)) (.run (GridDynamicCrossLoop.gs a)))) none axis (frame (i+1))):=by
    let j:Fin cap:=⟨i,hi⟩
    let z:=crossCursor b R N a hr j
    let q:Job (Fin R) (Fin N) b a:=.inr (.inr (z.1,z.2.1,axis,z.2.2))
    let x:=LocalOdometer.digitsAt r hr j
    have fit:=hfit j
    have hpar:∀k,frame i (cursorSlot k)=RowLookup.tokens (x k).val:=by
      intro k
      dsimp [frame,cycleOwners,owners,cursorSlot,LocalOdometer.digitsAt]
      cases parityAt i <;> rfl
    obtain ⟨g,hg,hgRun⟩:=cross_prefix axis x (frame i) hpar U (hslots axis) none
    have h₁:=GridDynamicCrossLoop.geom_run axis (by unfold GridDynamicCrossLoop.J;omega) (pairs (.inr (.inr q0))) (parityAt i) (geometry q) (frame i) g hgRun
    let vanish:=decide (z.1=z.2.1 ∨ B=0)
    obtain ⟨v,hv,hgGuard⟩:=GridCrossMode.encoded_source (z.1,z.2.1,axis,z.2.2) w B hB (some (geometry q))
    have hwB:frame i (.inl (.inr (.inl (.inl .B))))=bits w B:=by
      dsimp [frame,cycleOwners,inputFrame,owners,GridJobScoreJoin.separate,GridScaleOnlineJoin.separate,GridAtomScale.initial]
      cases parityAt i <;> rfl
    have h₂:=GridDynamicCrossLoop.guard_run axis (by unfold GridDynamicCrossLoop.J;omega) (pairs (.inr (.inr q0)))
      (parityAt i) (geometry q) vanish (frame i) v w B z.1.val z.2.1.val
      ((hpar _).trans (congrArg RowLookup.tokens (GridCrossGuardAlias.row_rank_source x).1))
      ((hpar _).trans (congrArg RowLookup.tokens (GridCrossGuardAlias.row_rank_source x).2)) hwB hgGuard
    obtain ⟨t,ht,hc⟩:=encoded_source_halt_cycle F S alphabet base q h (by change 0<a*2;omega) (crossRoute d a) r hr i hi
      (crossCursor_route hr j axis) U V w B RT (crossState (a:=a) F S base B RT axis hr s i) (parityAt i)
      hU hsize hspos hslots hR hN hraw hw fit.num fit.den hB hRT h1 fit.oldD fit.oldP fit.oldN fit.scaledNum fit.scaledDen fit.term fit.newD fit.newP fit.newN (hframe j)
    have hs:=crossState_next (a:=a) F S base B RT axis hr s j
    change step (crossState (a:=a) F S base B RT axis hr s i) (rawAtom F S base B RT q)=crossState (a:=a) F S base B RT axis hr s (i+1) at hs
    rw [hs] at hc
    have hm:GridAtomScale.sourceMode B q=GridDynamicCrossLoop.mode vanish:=by
      unfold q vanish GridAtomScale.sourceMode GridDynamicCrossLoop.mode
      by_cases he:z.1=z.2.1 ∨ B=0 <;> simp [he]
    have hsign:(rawAtom F S base B RT q).positive=vanish:=by
      unfold q vanish rawAtom rawCoefficient
      by_cases he:z.1=z.2.1 ∨ B=0 <;> simp [he]
    rw [hm,hsign] at hc
    have h₃:=GridDynamicCrossLoop.work_run axis (by unfold GridDynamicCrossLoop.J;omega) (pairs (.inr (.inr q0)))
      (parityAt i) (geometry q) vanish (decide (i+1=cap)) (frame i) (frame (i+1)) t hc
    have hprice':=hprice j
    change cyclePrice q S alphabet base (2+a*(d+(d+1))) U V w+Fintype.card (allDistinctPair (a*2))*(4*U+5)+4*U+2*w+13≤W at hprice'
    change v≤2*(z.1.val+z.2.1.val)+2*w+9 at hv
    change t≤cyclePrice q S alphabet base (2+a*(d+(d+1))) U V w at ht
    have hx:z.1.val≤U:=(Fin.isLt _).le.trans hR
    have hy:z.2.1.val≤U:=(Fin.isLt _).le.trans hR
    simp only [decide_eq_true_eq] at h₃
    exact ⟨g+(v+1)+(t+1),by omega,ticks_join (ticks_join h₁ h₂) h₃⟩
  obtain ⟨t,ht,hc⟩:=GridDynamicCrossLoop.run_all axis (by unfold GridDynamicCrossLoop.J;omega) (pairs (.inr (.inr q0))) frame cap W hcap hCycle
  have hf:crossState (a:=a) F S base B RT axis hr s cap=((crossJobs b R N a axis hr).map (rawAtom F S base B RT)).foldl step s:=by
    unfold crossState
    rw [List.take_of_length_le (by rw [crossJobs_length axis])]
  have h0:crossState (a:=a) F S base B RT axis hr s 0=s:=rfl
  unfold frame at hc
  rw [h0,hf] at hc
  exact ⟨t,ht,hc⟩

end SharpSparseBases.Algorithm.Binary.GridJobIteration
