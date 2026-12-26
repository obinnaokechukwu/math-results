module
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionReady
public import SharpSparseBases.AlgorithmMachineWeightedGroupProvisionRearm
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join)
noncomputable section
theorem price_from_bound {d:ℕ} (src:Source d→List Bool) (L:ℕ)
    (h:∀j,(src j).length≤L) (i:Fin (D d)):
    LocalRouteCopy.priceFrom (route d) i (srcWords src)≤(D d-i.val)*(2*L+4)+1:=by
  rw [LocalRouteCopy.priceFrom]
  have hi:=h (srcIndex d (route d i))
  change (srcWords src (route d i)).length≤L at hi
  split
  · rename_i hh
    have he:=price_from_bound src L h ⟨i.val+1,hh⟩
    change LocalRouteCopy.priceFrom (route d) ⟨i.val+1,hh⟩ (srcWords src)≤(D d-(i.val+1))*(2*L+4)+1 at he
    have hx:D d-i.val=(D d-(i.val+1))+1:=by have :=i.isLt;omega
    rw [hx,Nat.add_mul];omega
  · have hx:D d-i.val=1:=by have :=i.isLt;omega
    rw [hx];simp;omega
termination_by D d-i.val
decreasing_by omega
theorem copy_price_bound {d:ℕ} (src:Source d→List Bool) (L:ℕ) (h:∀j,(src j).length≤L):
    copiedPrice src≤D d*(2*L+4)+1:=by
  exact price_from_bound src L h ⟨0,dest_pos d⟩
def priceP (d a L T:ℕ):ℕ:=D d*(2*L+4)+2+clearClock d a L T
theorem source_surj {d:ℕ}:Function.Surjective (@sourceOf d):=by
  intro j
  cases j <;> first
  | exact ⟨.axis _,rfl⟩
  | exact ⟨.count _,rfl⟩
  | exact ⟨.B,rfl⟩ | exact ⟨.RT,rfl⟩ | exact ⟨.zero,rfl⟩ | exact ⟨.one,rfl⟩
  | exact ⟨.dense,rfl⟩ | exact ⟨.incidence,rfl⟩ | exact ⟨.C,rfl⟩ | exact ⟨.quota,rfl⟩
  | exact ⟨.residual,rfl⟩ | exact ⟨.mult,rfl⟩

open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource
variable {d a R N C:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,Fintype (Z i)] in
theorem source_length_bound (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (T r mult W:ℕ) (out:List Bool)
    (hC:C≤W) (hT:T≤W) (hr:r≤W) (hm:mult≤W) (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W):
    ∀j,(rawSource Lims rz F incidence T r mult j).length≤WeightedGroup.inputP d Lims.U Lims.w W out.length:=by
  have hL:=WeightedGroup.raw_input_bound Lims rz F incidence T W r mult out hC hT hr hm hw
  intro j
  obtain ⟨k,rfl⟩:=source_surj j
  have h:=hL (destSlot k)
  change (rawChild Lims rz F incidence T r mult out (destSlot k)).length≤_ at h
  rwa [actual_dest,List.length_map] at h

set_option maxHeartbeats 1000000 in
theorem encoded_source (Lims:GridCandidateMaster.Limits b z R N a) (rz:∀i,Z i≃Fin (z i)) (seed:GridDraw Z b)
    (hR:0<R) (hN:0<N) (hC:0<C) (hb:∀i,0<b i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀m p,p∈incidence m↔p∈E m) (F:Finset (GridCell (Fin R) (Fin N) Z)) (T W:ℕ)
    (hR':R≤W) (hN':N≤W) (hC':C≤W) (hT:T≤W) (hT0:0<T)
    (hs:∀i,sizes rz (R:=R) (N:=N) i≤W)
    (hU:∀i,LocalGridLookup.rad d R N b i≤W)
    (hw:(Recount.recountWire (rawRequests rz incidence)).length≤W)
    (r mult:ℕ) (hmult:0<mult) (hmr:mult≤r) (hr:r≤W)
    (costMid:Fin d→ℚ) (costLast:ℚ) (acc:List (List Bool)):
    let order:=fun i=>List.ofFn (rz i).symm
    let g:=WeightedGroup.draw Lims rz F seed
    let S:=retainedOrdered (siteOrder b N) (siteOrder_complete b N) (List.ofFn id) F g
    let G:=trimGrid S (siteOrder b N) T
    let masks:=(WeightedAttemptCycle.allChecked E G hN r mult costMid costLast).map
      (fun a=>Recount.sourceRow (GreedyBox.canonicalOrder order) a.box)
    let src:=rawSource Lims rz F incidence T r mult
    let q:=TrialList.queueWire acc
    let L:=WeightedGroup.inputP d Lims.U Lims.w W q.length
    let P:=WeightedGroup.clockP d a Lims.U Lims.w W (d*W)
    ∃ n≤priceP d a L P,Ticks (TM2.step (machine d a Lims.ha)) n (input src q)
      ⟨none,none,owners src (parked (TrialList.queueWire (if (goodRows S T).Nonempty then masks.reverse++acc else acc)))⟩:=by
  intro order g S G masks src q L P
  obtain ⟨n,hn,s,h,hout⟩:=WeightedGroup.encoded_compact Lims rz seed hR hN hC hb E incidence hinc F T W
    hR' hN' hC' hT hT0 hs hU hw r mult hmult hmr hr costMid costLast acc
  have hB:=WeightedGroup.raw_input_bound Lims rz F incidence T W r mult q hC' hT hr (hmr.trans hr) hw
  have hSrc:=source_length_bound Lims rz F incidence T r mult W q hC' hT hr (hmr.trans hr) hw
  have hCopy:=copy_run Lims.ha src q
  obtain ⟨hL,hK,hT',hp,hc⟩:=seed_empty (a:=a) src q
  have hSeed:=seed_run Lims.ha src (copied src (parked q)) hL hK hT' hp hc
  rw [source_ready Lims rz F incidence T r mult q] at hSeed
  obtain ⟨t,ht,hRun⟩:=run_clear Lims.ha src (start d a) _ s none none n L h hB
  change s queue=_ at hout
  rw [hout] at hRun
  have hCp:=copy_price_bound src L hSrc
  have hCl:=clearClock_mono (d:=d) (a:=a) (L:=L) (L':=L) le_rfl hn
  change t≤clearClock d a L n at ht
  change n≤P at hn
  change clearClock d a L n≤clearClock d a L P at hCl
  refine ⟨copiedPrice src+1+t,?_,ticks_join (ticks_join hCopy hSeed) hRun⟩
  unfold priceP;omega

end
end SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
