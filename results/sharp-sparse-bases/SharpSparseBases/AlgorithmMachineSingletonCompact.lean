module
public import SharpSparseBases.AlgorithmMachineSingletonClock
public import SharpSparseBases.AlgorithmMachineAdaptiveCompactClock
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker
open SharpSparseBases.Algorithm RawSmallSource RawAuxiliarySource RawArithmeticBudget
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
def singletonAmbient (d S:ℕ):ℕ:=2*upperWidth d S+1+ambientBound d S+
  paddedBound d S*((d+2)*ambientBound d S+2)
def singletonBound (d S:ℕ):ℕ:=RawSingleton.clockP (d+2) (singletonAmbient d S)

theorem singleton_compact_bound (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hCN:C≤N) (hsmall:N≤C^(2*(d+2)))
    (hpos:∀i,0<axisSizes R N order i)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction) (remaining:Finset (Fin C)):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let req:=reqs order (ThinScan.sourceRetained inc)
    let r:=ClassRawHandoff.reversed sizes
    RawSingleton.clock r (singletonAmbient d S) (2*u+1) req (Bitmap.mask remaining)≤singletonBound d S:=by
  intro sizes qs S u req r
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hZ':∀i,(order i).length≤N:=fun i=>(order_length_card order ho hnd i).trans_le (hZ i)
  have hBounds:=AxisCompactWidth.small_guard_bound N sizes qs fr (by simpa [hLen] using hsmall)
    (axisSizes_le order hR hZ') (by simpa [hLen] using hCN)
  change N≤(AxisCompactWidth.augmentedSize N qs.length sizes qs fr)^(2*(d+2)) ∧ _ at hBounds
  rw [hLen] at hBounds
  obtain ⟨hN,_,_⟩:=hBounds
  change N≤S^(2*(d+2)) at hN
  have hA:N≤ambientBound d S:=hN.trans (Nat.pow_le_pow_left (by omega) _)
  have hwEq:u=RawPadding.chooseWidth (fun _=>P_common (d+2) S) N C sizes qs:=by simp [u,RawArithmeticBudget.weightedWidth,S,hLen]
  have hU:=RawPadding.chooseWidth_bound (fun _=>P_common (d+2) S) N C sizes qs
  rw [←hwEq] at hU
  have hS:RawPadding.compactSize N C sizes qs≤S:=by unfold S AxisCompactWidth.augmentedSize;omega
  have hu:u≤upperWidth d S:=by
    unfold upperWidth
    exact hU.trans (by have H:=Nat.mul_le_mul_left (2*(d+2)+4) hS;omega)
  have hFit:=RawPadding.chooseWidth_fit (fun _=>P_common (d+2) S) N C sizes qs (by omega)
  rw [←hwEq] at hFit
  have hRank:=sourceRanks order ho hR hZ' inc
  let w:=2*u+1
  let raw:=SparseExpand.encodeBinary w qs
  have he:(2:ℕ)^u≤2^w:=Nat.pow_le_pow_right (by decide) (by unfold w;omega)
  have hRankFit:(d+2)*N<2^w:=hFit.2.2.2.2.2.2.2.trans_le he
  have hfit:∀a∈qs,∀b∈a,∀j∈b,j<2^w:=fun a ha b hb j hj=>(hRank a ha b hb j hj).trans hRankFit
  have hd:SparseExpand.decodeRequests raw=qs:=SparseExpand.decodeBinary w qs hfit
  have hRankRaw:∀r∈raw,∀c∈r,∀b∈c,value b≤(d+2)*N:=by
    intro r hr c hc b hb
    obtain ⟨r',hr',rfl⟩:=List.mem_map.mp hr
    obtain ⟨c',hc',rfl⟩:=List.mem_map.mp hc
    obtain ⟨b',hb',rfl⟩:=List.mem_map.mp hb
    rw [value_bits (hfit r' hr' c' hc' b' hb')]
    exact (hRank r' hr' c' hc' b' hb').le
  have hWire:(SparseRepresentatives.inputWire raw).length≤paddedBound d S:=by
    have h:=RawPadding.wire_bound w qs
    have hs:(SparseRepresentatives.inputWire (RawPadding.compactRequests qs)).length≤S:=by unfold S AxisCompactWidth.augmentedSize RawPadding.compactSize;omega
    have hf:RawPadding.factor w≤4*upperWidth d S+5:=by unfold RawPadding.factor w;omega
    exact h.trans (Nat.mul_le_mul hf hs)
  have hRet:ThinScan.outputWire qs=Recount.recountWire req:=ThinScan.outputWire_source _ (canonical_complete order ho) inc
  have hI:(Recount.recountWire req).length≤paddedBound d S*((d+2)*ambientBound d S+2):=by
    have h:=SparseExpand.outputSize_bound raw ((d+2)*N) hRankRaw
    rw [hd] at h
    have hthin:=ThinScan.outputWire_length qs
    rw [hRet] at hthin
    exact (hthin.trans h).trans (Nat.mul_le_mul hWire (by gcongr))

  have hr:∀i,0<r i:=fun i=>hpos i.rev
  have hU:∀i,r i≤singletonAmbient d S:=by
    intro i;have h: r i≤ambientBound d S:=((axisSizes_le order hR hZ') i.rev).trans hA
    unfold singletonAmbient;omega
  have hw:2*u+1≤singletonAmbient d S:=by unfold singletonAmbient;omega
  have hC:C≤singletonAmbient d S:=by
    have H:=hCN.trans hA
    unfold singletonAmbient;omega
  have hreq:req.length=C:=by simp [req,reqs,Recount.sourceRequests]
  exact RawSingleton.clock_bound r hr _ _ hU hw req (Bitmap.mask remaining)
    (by rwa [hreq]) (by unfold singletonAmbient;omega) (by simpa [Bitmap.mask] using hC)
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
