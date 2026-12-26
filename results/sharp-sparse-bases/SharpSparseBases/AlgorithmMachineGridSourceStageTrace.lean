module
public import SharpSparseBases.AlgorithmMachineGridSourceStageJobs
public import SharpSparseBases.AlgorithmMachineGridSharedLocalFrame
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSourceMaster
open Turing ConditionalTM2 GridJobs GridOnline GridDynamicOwners GridJobIteration GridLocalPlan GridSharedScore
variable {d a R N:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
noncomputable def stageJob (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (i:Fin (d+2)):Fin (cap b R N a i)→Job (Fin R) (Fin N) b a:=
  Fin.cases (motive:=fun i=>Fin (cap b R N a i)→Job (Fin R) (Fin N) b a)
    (fun j=>.inl (rawCursor b R N hr j))
    (Fin.cases (motive:=fun i=>Fin (cap b R N a i.succ)→Job (Fin R) (Fin N) b a)
      (fun j=>.inr (.inl (withinCursor b R N hw j)))
      (fun i j=>let z:=crossCursor b R N a hc j; .inr (.inr (z.1,z.2.1,i,z.2.2)))) i
def geometryCost (d a U w:ℕ) (i:Fin (d+2)):ℕ:=
  Fin.cases 0 (Fin.cases (d*(8*U+12)+4*U+10)
    (fun _=>Fintype.card (allDistinctPair (a*2))*(4*U+5)+4*U+2*w+13)) i
noncomputable def stagePartial (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (base:SupportAssignment S) (B RT:ℕ) (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (i:Fin (d+2)) (s:State) (j:ℕ):State:=
  (((stageJobs hr hw hc i).take j).map (rawAtom F S base B RT)).foldl step s
theorem stageJob_raw (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (j:Fin (cap b R N a 0)):
    stageJob hr hw hc 0 j=.inl (rawCursor b R N hr j):=rfl
theorem stageJob_within (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (j:Fin (cap b R N a (0:Fin (d+1)).succ)):
    stageJob hr hw hc (0:Fin (d+1)).succ j=.inr (.inl (withinCursor b R N hw j)):=rfl
theorem stageJob_cross (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (i:Fin d) (j:Fin (cap b R N a i.succ.succ)):
    stageJob hr hw hc i.succ.succ j=(let z:=crossCursor b R N a hc j; .inr (.inr (z.1,z.2.1,i,z.2.2))):=rfl
set_option maxHeartbeats 1800000 in
theorem encoded_stage (F:Finset (GridCell (Fin R) (Fin N) Z)) (S:GridSupports Z b)
    (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (h:FullOrSingleton S)
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i)
    (ha:0<a) (i:Fin (d+2)) (U V w B RT W:ℕ) (s:State)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hspos:∀i,0<sizes i)
    (hslots:∀i,b i≤U) (hR:R≤U) (hN:N≤U)
    (hrad:∀j,stageRadix b R N a i j≤U) (hwidth:U^(2*(a+1)*d)<2^w)
    (hB:B<2^w) (hRT:RT<2^w) (h1:1<2^w) (hcap:0<cap b R N a i)
    (hfit:∀j:Fin (cap b R N a i),CycleFits F S base (stageJob hr hw hc i j) B RT w
      (stagePartial F S base B RT hr hw hc i s j.val))
    (hframe:∀j:Fin (cap b R N a i),∀k,
      (cycleFrame F S alphabet base (stageJob hr hw hc i j) h
        (fun l=>((LocalOdometer.iterate (LocalOdometer.initialState (stageRadix b R N a i)) j.val).1 l).length)
        w B RT (stagePartial F S base B RT hr hw hc i s j.val) (.inl k)).length≤V)
    (hprice:∀j:Fin (cap b R N a i),
      cyclePrice (stageJob hr hw hc i j) S alphabet base (stageM d a i) U V w+geometryCost d a U w i≤W):
    let rad:=LocalGridLookup.rad d R N sizes
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl _) alphabet (Equiv.refl _) F) (List.ofFn rad)
    let support:=GridSupportLookup.supportCodes S alphabet base
    let n:=cap b R N a i
    let t:=((stageJobs hr hw hc i).map (rawAtom F S base B RT)).foldl step s
    ∃ k≤n*W,∃q:Phases d a i, ends d a i q=some (parityAt n) ∧
      Ticks (TM2.step (children d a ha i)) k
        ⟨some (starts d a i),none,stageFrame b R N a i w B RT s rad data support 0 false⟩
        ⟨some q,none,stageFrame b R N a i w B RT t rad data support n (parityAt n)⟩:=by
  dsimp only
  induction i using Fin.cases with
  | zero=>
    let q0:=rawCursor b R N hr ⟨0,hcap⟩
    have hf (j:Fin (cap b R N a 0)):=hfit j
    have hg (j:Fin (cap b R N a 0)):=hframe j
    have hp (j:Fin (cap b R N a 0)):=hprice j
    obtain ⟨k,hk,hn⟩:=encoded_raw_active F S alphabet base h hr q0 U V w B RT W s hU hsize hspos hslots hR hN hrad hwidth hB hRT h1 hcap hf hg (fun j=>(Nat.le_add_right _ _).trans (hp j))
    exact ⟨k,hk,.done _,rfl,hn⟩
  | succ i=>induction i using Fin.cases with
    | zero=>
      let q0:=withinCursor b R N hw ⟨0,hcap⟩
      have hf (j:Fin (cap b R N a (0:Fin (d+1)).succ)):=hfit j
      have hg (j:Fin (cap b R N a (0:Fin (d+1)).succ)):=hframe j
      have hp (j:Fin (cap b R N a (0:Fin (d+1)).succ)):=hprice j
      have hp' (j:Fin (cap b R N a (0:Fin (d+1)).succ)):
          cyclePrice (a:=a) (.inr (.inl (withinCursor b R N hw j))) S alphabet base (1+2*(d+1)) U V w+d*(8*U+12)+4*U+10≤W:=by
        have e:=hp j
        change cyclePrice (a:=a) (.inr (.inl (withinCursor b R N hw j))) S alphabet base (1+2*(d+1)) U V w+(d*(8*U+12)+4*U+10)≤W at e
        omega
      obtain ⟨k,hk,hn⟩:=encoded_within_active F S alphabet base h hw q0 U V w B RT W s hU hsize hspos hslots hR hN hrad hwidth hB hRT h1 hcap hf hg hp'
      exact ⟨k,hk,.done _,rfl,hn⟩
    | succ i=>
      let z0:=crossCursor b R N a hc ⟨0,hcap⟩
      let q0:CrossJobIndex (Fin R) (Fin N) b a:=(z0.1,z0.2.1,i,z0.2.2)
      have hf (j:Fin (cap b R N a i.succ.succ)):=hfit j
      have hg (j:Fin (cap b R N a i.succ.succ)):=hframe j
      have hp (j:Fin (cap b R N a i.succ.succ)):=hprice j
      have hp' (j:Fin (cap b R N a i.succ.succ)):
          let z:=crossCursor b R N a hc j
          cyclePrice (a:=a) (.inr (.inr (z.1,z.2.1,i,z.2.2))) S alphabet base (2+a*(d+(d+1))) U V w+Fintype.card (allDistinctPair (a*2))*(4*U+5)+4*U+2*w+13≤W:=by
        dsimp only
        have e:=hp j
        change cyclePrice (stageJob hr hw hc i.succ.succ j) S alphabet base (2+a*(d+(d+1))) U V w+(Fintype.card (allDistinctPair (a*2))*(4*U+5)+4*U+2*w+13)≤W at e
        rw [stageJob_cross] at e
        dsimp only at e
        omega
      obtain ⟨k,hk,hn⟩:=encoded_cross_active F S alphabet base h hc i ha q0 U V w B RT W s hU hsize hspos hslots hR hN hrad hwidth hB hRT h1 hcap hf hg hp'
      exact ⟨k,hk,.done _,rfl,hn⟩
end SharpSparseBases.Algorithm.Binary.GridSourceMaster
