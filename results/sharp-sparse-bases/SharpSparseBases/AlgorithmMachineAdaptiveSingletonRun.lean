module
public import SharpSparseBases.AlgorithmMachineSingletonCompact
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker ConditionalTM2
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource
variable {d:ℕ} {X P:Type} [DecidableEq X] {R N C:ℕ} {Z:Fin d→Type}
variable [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem singleton_dynamic_run (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (hd:∀a b,e a≠g b) (save:X) (side:Bool)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (u U:ℕ) (current:Box (R:=R) (N:=N) (Z:=Z)) (r:Finset (Fin C)) (s:Bank d X→List Bool)
    (hpos:∀i,0<axisSizes R N order i) (hU:∀i,axisSizes R N order i≤U) (hc:C<2^(2*u+1))
    (hs:ready save (literalInvariant (X:=X) order inc fr (2*u+1)) (GreedyBox.canonicalOrder (R:=R) (N:=N) order) u
      (common fr) (RawRationalCosts.values (axisSizes R N order) fr) (reqs order (ThinScan.sourceRetained inc)) side current r s)
    (hScratch:∀k,ClassRawHandoff.ratSlot (d:=d) k=.inr k→s (.inr (.inr (e k)))=[])
    (hGen:∀k,s (.inr (.inr (g k)))=[])
    (tag:RawSingleton.Phase (d+2)→P) (finish:Register→P) (M:P→TM2.Stmt (Alphabet d X) P Register)
    (hcode:∀p,M (tag p)=relocate (singletonLayout d e g hd side) tag finish (RawSingleton.machine p)):
    let rad:=ClassRawHandoff.reversed (axisSizes R N order)
    let req:=reqs order (ThinScan.sourceRetained inc)
    let E:=orderedThin inc
    let mid:=fun i:Fin d=>(fr i.castSucc.succ).value
    let last:=(fr (Fin.last (d+1))).value
    let ts:=allSingleTrials order E r mid last
    let out:=TrialList.queueWire (TrialList.sourceBoxes (GreedyBox.canonicalOrder order) (ts.map (recountTrial E r mid last)))
    ∃n≤RawSingleton.clock rad U (2*u+1) req (Bitmap.mask r),∃z zRaw,
      Ticks (TM2.step M) n ⟨some (tag (.prep (.prep (.copy (.read true))))),none,s⟩
        ⟨some (finish (some false)),some false,z⟩ ∧
      z (singletonSlot e g side (RawSingleton.queueKey (d+2)))=out ∧
      (∀j,(∀k,j≠singletonSlot e g side k)→z j=s j) ∧
      project (singletonLayout d e g hd side) z=zRaw ∧
      Ticks (TM2.step RawSingleton.machine) n (RawSingleton.input rad (2*u+1) req (Bitmap.mask r)) ⟨none,some false,zRaw⟩ ∧
      (∀i,zRaw (.raw (.axis i))=List.replicate (rad i) true) ∧
      (∀i,zRaw (.raw (.radix i))=List.replicate (rad i-1) false) ∧
      zRaw (.raw .unit)=bits (2*u+1) 1 ∧
      (∀f,zRaw (.raw (.static f))=TrialEvaluate.staticWords (2*u+1) 1
          (CellClassify.zeroWeights (List.ofFn rad).sum) req (Bitmap.mask r) f):=by
  intro rad req E mid last ts out
  obtain ⟨n,hn,z,hRun,hout,hax,hrad,hunit,hstat,_,_⟩:=RawSingleton.encoded_order order ho hnd hpos U (2*u+1) hU E
    (ThinScan.sourceRetained inc) (RoundFeedbackKernel.retained_incidence_exact inc) r mid last (by omega) hc
  have hProj:=singleton_dynamic_project e g hd save side order inc fr u current r s hs hScratch hGen
  obtain ⟨t,ht,hend,hframe⟩:=halt_to_next (singletonLayout d e g hd side) tag finish RawSingleton.machine M hcode hRun
    (b:=⟨some (tag (.prep (.prep (.copy (.read true))))),none,s⟩)
    ⟨rfl,rfl,hProj⟩
  have hout':t (singletonSlot e g side (RawSingleton.queueKey (d+2)))=out:=by
    have H:=congrFun hend (RawSingleton.queueKey (d+2))
    change List.map id _=_ at H;rw [List.map_id] at H
    exact H.trans hout
  exact ⟨n,hn,t,z,ht,hout',hframe,hend,hRun,hax,hrad,hunit,hstat⟩
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
