module
public import SharpSparseBases.AlgorithmMachineAuxiliaryCompactMain
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
noncomputable section
open Turing StackLinker CountedStackCompiler ConditionalTM2
open AdaptiveFamilyCompose AdaptiveRationalHost CompactWidthHorner
noncomputable def postPrice (d S0 S ell w n:ℕ):ℕ:=
  2*(d+1)*(2*ell+3)+2+((FinalL d)+UnaryHornerCircuit.priceFrom gates 0
    (CompactWidthHorner.seed (CompactIngress.widthPoly (d+2)) (FinalL d) S)+1)
    +CompactPad.sourceClock w S0+n+1
theorem width_size_ne (L:ℕ):(.source (widthKey L):CompactWidthSeed.B L)≠.source (sizeKey L):=by
 intro e
 have h:=congrArg Fin.val (FiniteFanout.Bank.source.inj e)
 change L+1=0 at h
 omega
set_option maxHeartbeats 1000000 in
theorem post_boot {d:ℕ} (N C:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (ell w S:ℕ)
    (z:BootBank d→List Bool)
    (hRaw:z .raw=sourceWire N C sizes qs)
    (hSize:z (sizeOwner d)=List.replicate (sourceWire N C sizes qs).length false)
    (hLog:z (logOwner d)=List.replicate ell false)
    (hS:S=(sourceWire N C sizes qs).length+2*(d+1)*ell+6*(d+2))
    (hw:w=(CompactIngress.widthPoly (d+2)).eval S)
    (hHH:∀i,(RawPadding.compactWord (RawPadding.rawValues N C sizes i)).length≤w)
    (hHQ:∀r∈qs,∀c∈r,∀x∈c,(RawPadding.compactWord x).length≤w)
    (n:ℕ) (flag:Option Bool) (hostOut:HostBank d→List Bool)
    (hHost:Ticks (TM2.step (actualAuxiliaryMachine d)) n
      (AuxiliaryIngress.input w N C sizes (SparseRepresentatives.inputWire (SparseExpand.encodeBinary w qs)))
      ⟨none,flag,hostOut⟩):
    ∃t≤postPrice d (sourceWire N C sizes qs).length S ell w n,∃out,
      Ticks (TM2.step (mainMachine d)) t (afterBoot z) ⟨none,flag,out⟩ ∧
      project (mainHostLayout d) out=hostOut:=by
  let raw:=sourceWire N C sizes qs
  let S0:=raw.length
  let L:=FinalL d
  let p:=CompactIngress.widthPoly (d+2)
  have hSizeProj:project (mainSizeLayout d) (afterBoot z).stk=(sizeCfg (d:=d) (some .seed) S0 ell).stk:=by
    funext k
    change List.map id _=_;rw [List.map_id]
    cases k <;> first | exact hSize | exact hLog | rfl
  have hRun:=encoded_size d S0 ell
  rw [←hS] at hRun
  obtain ⟨a,ha,hAP,hAF⟩:=halt_to_next (mainSizeLayout d) MainPhase.size
    (fun _=>.calc (CompactWidthSeed.phaseAt L 0)) (sizeMachine d) (mainMachine d) (fun _=>rfl)
    hRun (b:=afterBoot z) ⟨rfl,rfl,hSizeProj⟩
  have haSize:a (.boot (sizeOwner d))=List.replicate S false:=by
    have H:=congrFun hAP .size
    change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have haRaw:a (.boot .raw)=raw:=(hAF _ (by intro j e;cases j <;> cases e)).trans hRaw
  have haCalc (j:CompactWidthSeed.B L):a (.calc j)=[]:=hAF _ (by intro k e;cases k <;> cases e)
  have haPad (j:CompactPad.Bank):a (.pad j)=[]:=hAF _ (by intro k e;cases k <;> cases e)
  have haHost (j:HostBank d):a (.host j)=[]:=hAF _ (by intro k e;cases k <;> cases e)
  obtain ⟨m,hm,hCalc,hCW⟩:=CompactWidthSeed.encoded p S
  have hCalcReady:project (mainCalcLayout d) a=(CompactWidthSeed.cfg (some (CompactWidthSeed.phaseAt L 0))
    (fun j=>if j=sizeKey L then S else 0)).stk:=by
    funext j;change List.map id _=_;rw [List.map_id]
    change a (mainCalcSlot j)=_
    by_cases hj:j=.source (sizeKey (FinalL d))
    · subst j
      rw [mainCalcSlot,ite_eq_left rfl]
      exact haSize
    · rw [mainCalcSlot,ite_eq_right hj,haCalc]
      cases j with
      | source i=>
        have hi:i≠sizeKey (FinalL d):=fun e=>hj (by rw [e])
        change []=List.replicate (if i=sizeKey (FinalL d) then S else 0) false
        rw [ite_eq_right hi];rfl
      | child _ | work=>rfl
  obtain ⟨b,hb,hBP,hBF⟩:=halt_to_next (mainCalcLayout d) MainPhase.calc (fun _=>.pad (CompactPad.headerAt (d+4) 0))
    (CompactWidthSeed.machine p) (mainMachine d) (fun _=>rfl)
    hCalc (b:=⟨some (.calc (CompactWidthSeed.phaseAt L 0)),none,a⟩) ⟨rfl,rfl,hCalcReady⟩
  have hbW:b (.calc (.source (widthKey L)))=List.replicate w false:=by
    have H:=congrFun hBP (.source (widthKey L))
    change List.map id _=_ at H;rw [List.map_id] at H
    change b (mainCalcSlot (.source (widthKey (FinalL d))))=_ at H
    rw [mainCalcSlot,ite_eq_right (width_size_ne _)] at H
    exact H.trans (by rw [hCW,hw])
  have hbRaw:b (.boot .raw)=raw:=(hBF _ (by intro j e;change _=mainCalcSlot j at e;unfold mainCalcSlot at e;split at e <;> cases e)).trans haRaw
  have hbPad (j:CompactPad.Bank):b (.pad j)=[]:=(hBF _ (by intro k e;change _=mainCalcSlot k at e;unfold mainCalcSlot at e;split at e <;> cases e)).trans (haPad j)
  have hbHost (j:HostBank d):b (.host j)=[]:=(hBF _ (by intro k e;change _=mainCalcSlot k at e;unfold mainCalcSlot at e;split at e <;> cases e)).trans (haHost j)
  obtain ⟨k,hk,hPad⟩:=CompactPad.encoded_source w (RawPadding.rawValues N C sizes) qs hHH hHQ
  have hPadReady:project (mainPadLayout d) b=(CompactPad.input (d+4) w raw).stk:=by
    funext j;change List.map id _=_;rw [List.map_id]
    cases j with
    | width=>exact hbW
    | stream=>exact hbRaw
    | out=>exact hbHost _
    | _=>exact hbPad _
  obtain ⟨c,hc,hCP,hCF⟩:=halt_to_next (mainPadLayout d) MainPhase.pad (fun _=>.host (hostStart d))
    CompactPad.machine (mainMachine d) (fun _=>rfl)
    hPad (b:=⟨some (.pad (CompactPad.headerAt (d+4) 0)),none,b⟩) ⟨rfl,rfl,hPadReady⟩
  have hcOut:c (.host (auxStream d))=CompactPad.paddedInput w (RawPadding.rawValues N C sizes) qs:=by
    have H:=congrFun hCP .out;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have hcOther (j:HostBank d) (hj:j≠auxStream d):c (.host j)=[]:=
    (hCF _ (by intro k e;change MainBank.host j=mainPadSlot k at e;cases k with
      | out=>exact hj (MainBank.host.inj e)
      | _=>cases e)).trans (hbHost _)
  have hHostReady:project (mainHostLayout d) c=(AuxiliaryIngress.input
      (X:=ActualFrame d) (G:=HostG d) w N C sizes (SparseRepresentatives.inputWire (SparseExpand.encodeBinary w qs))).stk:=by
    funext j;change List.map id _=_;rw [List.map_id]
    change c (.host j)=_
    by_cases hj:j=auxStream d
    · subst j
      change c (.host (auxStream d))=RawHeader.wireFrom (RawSmallPrep.headerFields w N C sizes) 0++SparseRepresentatives.inputWire (SparseExpand.encodeBinary w qs)
      rw [hcOut,RawPadding.paddedHeader_eq]
      rfl
    · rw [hcOther j hj]
      cases j with
      | inr _=>rfl
      | inl j=>cases j with
        | header j=>cases j <;> first | rfl | exact False.elim (hj rfl)
        | _=>rfl
  obtain ⟨out,hO,hOP,_⟩:=halt_to_next (mainHostLayout d) MainPhase.host (fun _=>.done)
    (actualAuxiliaryMachine d) (mainMachine d) (fun _=>rfl)
    hHost (b:=⟨some (.host (hostStart d)),none,c⟩) ⟨rfl,rfl,hHostReady⟩
  have hDone:Ticks (TM2.step (mainMachine d)) 1 ⟨some .done,flag,out⟩ ⟨none,flag,out⟩:=ticks_one rfl
  refine ⟨_,?_,out,ticks_join (ticks_join (ticks_join (ticks_join ha hb) hc) hO) hDone,hOP⟩
  unfold postPrice
  change m≤(FinalL d)+UnaryHornerCircuit.priceFrom gates 0 (CompactWidthHorner.seed (CompactIngress.widthPoly (d+2)) (FinalL d) S)+1 at hm
  change k≤CompactPad.sourceClock w (sourceWire N C sizes qs).length at hk
  omega
end
end SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
