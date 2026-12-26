module
public import SharpSparseBases.AlgorithmMachineSingletonRearm
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker ConditionalTM2 CountedStackCompiler
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource
variable {d:ℕ} {X P:Type} [DecidableEq X] {R N C:ℕ} {Z:Fin d→Type}
variable [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
noncomputable def singletonDrainSlots (d:ℕ):Fin (Fintype.card (FiniteDrain.Scratch (RawSingleton.keep (h:=d+2))))→RawSingleton.Bank (d+2):=
  FiniteDrain.scratchSlots (RawSingleton.keep (h:=d+2))
abbrev SingletonDrainPhase (d:ℕ):Type:=FiniteDrain.Phase (Fintype.card (FiniteDrain.Scratch (RawSingleton.keep (h:=d+2))))
noncomputable def singletonDrainStart (d:ℕ):SingletonDrainPhase d:=FiniteDrain.start _
def singletonParkPrice (d L T:ℕ):ℕ:=T+Fintype.card (RawSingleton.Bank (d+2))*(L+4*T+1)+1

theorem singleton_dynamic_parked (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (hd:∀a b,e a≠g b) (save:X) (side:Bool)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (u U:ℕ) (current:Box (R:=R) (N:=N) (Z:=Z)) (r:Finset (Fin C)) (s:Bank d X→List Bool)
    (hpos:∀i,0<axisSizes R N order i) (hU:∀i,axisSizes R N order i≤U) (hc:C<2^(2*u+1))
    (hs:ready save (literalInvariant (X:=X) order inc fr (2*u+1)) (GreedyBox.canonicalOrder (R:=R) (N:=N) order) u
      (common fr) (RawRationalCosts.values (axisSizes R N order) fr) (reqs order (ThinScan.sourceRetained inc)) side current r s)
    (hScratch:∀k,ClassRawHandoff.ratSlot (d:=d) k=.inr k→s (.inr (.inr (e k)))=[])
    (hGen:∀k,s (.inr (.inr (g k)))=[])
    (tag:RawSingleton.Phase (d+2)→P) (drain:SingletonDrainPhase d→P) (finish:Register→P)
    (M:P→TM2.Stmt (Alphabet d X) P Register)
    (hcode:∀p,M (tag p)=relocate (singletonLayout d e g hd side) tag (fun _=>drain (singletonDrainStart d)) (RawSingleton.machine p))
    (hDrain:∀p,M (drain p)=relocate (singletonLayout d e g hd side) drain finish
      (FiniteDrain.machine (singletonDrainSlots d) p)):
    let rad:=ClassRawHandoff.reversed (axisSizes R N order)
    let req:=reqs order (ThinScan.sourceRetained inc)
    let E:=orderedThin inc
    let mid:=fun i:Fin d=>(fr i.castSucc.succ).value
    let last:=(fr (Fin.last (d+1))).value
    let ts:=allSingleTrials order E r mid last
    let out:=TrialList.queueWire (TrialList.sourceBoxes (GreedyBox.canonicalOrder order) (ts.map (recountTrial E r mid last)))
    let key:=singletonSlot e g side (RawSingleton.queueKey (d+2))
    ∃n≤singletonParkPrice d (RawSingleton.inputSize U (2*u+1) req (Bitmap.mask r))
        (RawSingleton.clock rad U (2*u+1) req (Bitmap.mask r)),
      Ticks (TM2.step M) n ⟨some (tag (.prep (.prep (.copy (.read true))))),none,s⟩
        ⟨some (finish none),none,Function.update s key out⟩:=by
  intro rad req E mid last ts out key
  obtain ⟨n,hn,z,zRaw,hRun,hout,hframe,hproj,hRaw,hax,hrad,hu,hstat⟩:=
    singleton_dynamic_run e g hd save side order ho hnd inc fr u U current r s hpos hU hc hs hScratch hGen
      tag (fun _=>drain (singletonDrainStart d)) M hcode
  have hrawOut:zRaw (RawSingleton.queueKey (d+2))=out:=by
    have H:=congrFun hproj (RawSingleton.queueKey (d+2))
    change List.map id _=_ at H;rw [List.map_id] at H
    exact H.symm.trans hout
  have hb:=RawSingleton.input_bound rad U (2*u+1) (fun i=>hU i.rev) req (Bitmap.mask r)
  obtain ⟨m,hm,hDrainRaw⟩:=RawSingleton.actual_rearm rad (2*u+1) req (Bitmap.mask r) out zRaw n _ hRaw hb hrawOut hax hrad hu hstat
  obtain ⟨t,ht,htProj,htFrame⟩:=halt_to_next (singletonLayout d e g hd side) drain finish
    (FiniteDrain.machine (singletonDrainSlots d)) M hDrain hDrainRaw
    (b:=⟨some (drain (singletonDrainStart d)),some false,z⟩) ⟨rfl,rfl,hproj⟩
  have hOriginal:=singleton_dynamic_project e g hd save side order inc fr u current r s hs hScratch hGen
  have he:t=Function.update s key out:=by
    funext j
    by_cases hin:∃k,j=singletonSlot e g side k
    · obtain ⟨k,rfl⟩:=hin
      have H:=congrFun htProj k
      change List.map id _=_ at H;rw [List.map_id] at H
      change t (singletonSlot e g side k)=RawSingleton.parked rad (2*u+1) req (Bitmap.mask r) out k at H
      rw [H,RawSingleton.parked]
      by_cases hk:k=RawSingleton.queueKey (d+2)
      · subst k
        rw [Function.update_self,Function.update_self]
      · rw [Function.update_of_ne hk,Function.update_of_ne (fun h=>(hk (singletonSlot_inj e g hd side h)))]
        have H:=congrFun hOriginal k
        change List.map id _=_ at H;rw [List.map_id] at H
        exact H.symm
    · rw [Function.update_of_ne (fun h=>hin ⟨RawSingleton.queueKey (d+2),h⟩)]
      exact (htFrame j (fun k h=>hin ⟨k,h⟩)).trans (hframe j (fun k h=>hin ⟨k,h⟩))
  rw [he] at ht
  refine ⟨n+m,?_,ticks_join hRun ht⟩
  unfold singletonParkPrice
  change n≤RawSingleton.clock rad U (2*u+1) req (Bitmap.mask r) at hn
  change m≤Fintype.card (RawSingleton.Bank (d+2))*(RawSingleton.inputSize U (2*u+1) req (Bitmap.mask r)+n*4+1)+1 at hm
  have H:=Nat.mul_le_mul_left (Fintype.card (RawSingleton.Bank (d+2))) (show RawSingleton.inputSize U (2*u+1) req (Bitmap.mask r)+n*4+1≤
    RawSingleton.inputSize U (2*u+1) req (Bitmap.mask r)+4*RawSingleton.clock rad U (2*u+1) req (Bitmap.mask r)+1 by omega)
  omega
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
