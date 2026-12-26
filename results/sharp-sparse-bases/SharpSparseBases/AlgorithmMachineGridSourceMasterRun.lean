module
public import SharpSparseBases.AlgorithmMachineGridSourceStageTrace
public import SharpSparseBases.AlgorithmMachineGridScoreOnlineRaw
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSourceMaster
open Turing ConditionalTM2 GridJobs GridOnline GridDynamicOwners GridJobIteration GridLocalPlan GridSharedScore
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem select_none_iff {d J M:ℕ} (p q:Bool) (k:GridJobIteration.Bank d J M):
    GridSharedScore.select p k=none↔GridSharedScore.select q k=none:=by
  have h (p q:Bool) (e:GridSharedScore.select p k=none):GridSharedScore.select q k=none:=by
    cases he:GridSharedScore.select q k with
    | none=>rfl
    | some j=>
      have hj:= (select_spec q k j).mp he
      have e':home p (parityShared p (parityShared q j))=k:=by
        unfold home
        rw [Function.comp_apply,parityShared_involutive]
        exact hj
      rw [←e',select_home] at e
      contradiction
  exact ⟨h p q,h q p⟩
theorem selectors_none {d a:ℕ} (i:Fin (d+2)) (p q:Bool) (k:Banks d a i):
    selectors i p k=none↔selectors i q k=none:=by
  induction i using Fin.cases with
  | zero=>exact select_none_iff p q k
  | succ i=>induction i using Fin.cases with
    | zero=>cases k with
      | inl k=>exact select_none_iff p q k
      | inr k=>rfl
    | succ i=>cases k with
      | inr k=>rfl
      | inl k=>cases k with
        | inr k=>rfl
        | inl k=>exact select_none_iff p q k
noncomputable def localInitial {d:ℕ} (b:Fin d→ℕ) (R N a:ℕ) (w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (support:Fin d→List ℕ) (i:Fin (d+2)) (k:Banks d a i):List Bool:=
  if selectors i false k=none then stageFrame b R N a i w B RT zero rad data support 0 false k else []
noncomputable def initialWords {d:ℕ} (b:Fin d→ℕ) (R N a:ℕ) (w B RT:ℕ) (rad:Fin (K d)→ℕ)
    (data:List Bool) (support:Fin d→List ℕ):Bank d a→List Bool:=
  GridSharedMaster.initial (sharedWords w B RT zero rad data support false)
    (localInitial b R N a w B RT rad data support)
set_option maxHeartbeats 1200000 in
theorem encoded_all_score (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i)
    (ha:0<a) (U V w B RT W C:ℕ)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U)
    (hrad:∀i j,stageRadix b R N a i j≤U) (hwidth:U^(2*(a+1)*d)<2^w)
    (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w) (hcap:∀i,0<cap b R N a i)
    (hC:∀i,cap b R N a i*W≤C)
    (hfit:∀i (j:Fin (cap b R N a i)),CycleFits F S base (stageJob hr hw hc i j) B RT w
      (stagePartial F S base B RT hr hw hc i (prefixState F S base B RT hr hw hc i.val) j.val))
    (hframe:∀i (j:Fin (cap b R N a i)) k,
      (cycleFrame F S alphabet base (stageJob hr hw hc i j) h
        (fun l=>((LocalOdometer.iterate (LocalOdometer.initialState (stageRadix b R N a i)) j.val).1 l).length)
        w B RT (stagePartial F S base B RT hr hw hc i (prefixState F S base B RT hr hw hc i.val) j.val) (.inl k)).length≤V)
    (hprice:∀i (j:Fin (cap b R N a i)),
      cyclePrice (stageJob hr hw hc i j) S alphabet base (stageM d a i) U V w+geometryCost d a U w i≤W):
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let p:=prefixParity (cap b R N a) (d+2)
    let t:=prefixState F S base B RT hr hw hc (d+2)
    ∃ k≤(d+2)*(C+1),∃ z,
      (∀j,z (.inl j)=sharedWords w B RT t rad data support p j) ∧
      Ticks (TM2.step (machine d a ha)) k
        (GridSharedMaster.cfg (.run ⟨0,by omega⟩ false (starts d a 0)) none (initialWords b R N a w B RT rad data support))
        (GridSharedMaster.cfg (.done p) none z):=by
  dsimp only
  let rad:=LocalGridLookup.rad d R N sizes
  let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
  let support:=GridSupportLookup.supportCodes S alphabet base
  let s:=prefixState F S base B RT hr hw hc
  let p:=prefixParity (cap b R N a)
  let u:=fun i:Fin (d+2)=>stageFrame b R N a i w B RT (s i.val) rad data support 0 false
  let v:=fun i:Fin (d+2)=>stageFrame b R N a i w B RT (s (i.val+1)) rad data support (cap b R N a i) (parityAt (cap b R N a i))
  let shared:=fun i=>sharedWords w B RT (s i) rad data support (p i)
  let locals:=localInitial b R N a w B RT rad data support
  have hen (i:Fin (d+2)) k j (hj:selectors i (p i.val) k=some j):u i k=shared i.val j:=by
    dsimp [u,shared]
    rw [shared_frame b R N a i w B RT (s i.val) rad data support 0 (p i.val) false k j hj]
    simp
  have hel (i:Fin (d+2)) k (hj:selectors i (p i.val) k=none):u i k=locals i k:=by
    have hh:selectors i false k=none:=(selectors_none i (p i.val) false k).mp hj
    unfold locals localInitial
    rw [ite_eq_left hh]
    exact local_frame b R N a i w B RT (s i.val) zero rad data support 0 (p i.val) false k hj
  have heo (i:Fin (d+2)) k j (hj:selectors i (p i.val) k=some j):v i k=shared (i.val+1) j:=by
    dsimp [v,shared]
    rw [shared_frame b R N a i w B RT (s (i.val+1)) rad data support _ (p i.val) _ k j hj]
    rw [←prefixParity_next]
  have het (i:Fin (d+2)):∃t≤C,∃q r,ends d a i q=some (parityAt (cap b R N a i)) ∧
      Ticks (TM2.step (children d a ha i)) t ⟨some (starts d a i),none,u i⟩ ⟨some q,r,v i⟩:=by
    obtain ⟨k,hk,q,hq,hh⟩:=encoded_stage F S alphabet base h hr hw hc ha i U V w B RT W (s i.val) hU hsize hspos hslots hR hN
      (hrad i) hwidth hB hRT h1 (hcap i) (hfit i) (hframe i) (hprice i)
    have hs:=prefixState_next F S base B RT hr hw hc i
    change s (i.val+1)=((stageJobs hr hw hc i).map (rawAtom F S base B RT)).foldl step (s i.val) at hs
    rw [←hs] at hh
    exact ⟨k,hk.trans (hC i),q,none,hq,hh⟩
  obtain ⟨k,hk,z,hz,run⟩:=GridSharedMaster.all_stages selectors selectors_inj (starts d a) (ends d a)
    (children d a ha) (child_halt d a ha) u v shared locals p
    (fun i=>parityAt (cap b R N a i)) (prefixParity_next (cap b R N a)) C
    (fun i=>selectors_cover i (p i.val)) hen hel heo het (by omega)
  exact ⟨k,hk,z,hz.1,run⟩
end SharpSparseBases.Algorithm.Binary.GridSourceMaster
