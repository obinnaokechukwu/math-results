module
public import SharpSparseBases.AlgorithmMachineSampleClassPark
public import SharpSparseBases.AlgorithmMachineGridClassAlias
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
variable {d:ℕ} {X:Type}
def sampleClassSlot (e:ClassRawQuery.Bank (d+2)↪X) (saved flag:X) (side:Bool):SampleClassPark.Bank d→Bank d X
 | .guard (.cls k)=>classSlot e side k
 | .guard .saved=>.inr (.inr saved)
 | .flag=>.inr (.inr flag)
theorem sampleClassSlot_inj (e:ClassRawQuery.Bank (d+2)↪X) (saved flag:X)
    (hs:∀k,e k≠saved) (hf:∀k,e k≠flag) (hd:saved≠flag) (side:Bool):
    Function.Injective (sampleClassSlot e saved flag side):=by
  intro i j h
  cases i with
  | guard i=>cases i with
    | cls i=>cases j with
      | guard j=>cases j with
        | cls j=>exact congrArg (fun k=>SampleClassPark.Bank.guard (.cls k)) (classSlot_inj e side h)
        | saved=>exact False.elim (class_saved_disjoint e saved hs side i h)
      | flag=>exact False.elim (class_saved_disjoint e flag hf side i h)
    | saved=>cases j with
      | guard j=>cases j with
        | cls j=>exact False.elim (class_saved_disjoint e saved hs side j h.symm)
        | saved=>rfl
      | flag=>exact False.elim (hd (Sum.inr.inj (Sum.inr.inj h)))
  | flag=>cases j with
    | guard j=>cases j with
      | cls j=>exact False.elim (class_saved_disjoint e flag hf side j h.symm)
      | saved=>exact False.elim (hd ((Sum.inr.inj (Sum.inr.inj h)).symm))
    | flag=>rfl
def sampleClassLayout (d:ℕ) (e:ClassRawQuery.Bank (d+2)↪X) (saved flag:X)
    (hs:∀k,e k≠saved) (hf:∀k,e k≠flag) (hd:saved≠flag) (side:Bool):
    Layout (SampleClassPark.Alphabet (d:=d)) (Alphabet d X):=
  ⟨⟨sampleClassSlot e saved flag side,sampleClassSlot_inj e saved flag hs hf hd side⟩,fun _=>Equiv.refl Bool⟩
theorem sampleClass_project (e:ClassRawQuery.Bank (d+2)↪X) (saved flag:X)
    (hs:∀k,e k≠saved) (hf:∀k,e k≠flag) (hd:saved≠flag) (side:Bool) (s:Bank d X→List Bool)
    (r:Fin (d+2)→ℕ) (w v:ℕ) (req:List Recount.Request) (res:List Bool)
    (h:project (classLayout d e side) s=(ClassRawQuery.input r w v req res).stk)
    (hSaved:s (.inr (.inr saved))=[]) (hFlag:s (.inr (.inr flag))=[]):
    project (sampleClassLayout d e saved flag hs hf hd side) s=(SampleClassPark.input r w v req res).stk:=by
  funext k
  cases k with
  | guard k=>cases k with
    | cls k=>
      have H:=congrFun h k
      change (s (classSlot e side k)).map id=_ at H
      change (s (classSlot e side k)).map id=_
      exact H
    | saved=>change (s (.inr (.inr saved))).map id=[];simp [hSaved]
  | flag=>change (s (.inr (.inr flag))).map id=[];simp [hFlag]
open SharpSparseBases.Algorithm AxisClearedWeights RawSmallSource RawAuxiliarySource
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem sampleClass_dynamic_project (e:ClassRawQuery.Bank (d+2)↪X) (saved flag:X)
    (hSaved:∀k,e k≠saved) (hFlag:∀k,e k≠flag) (hd:saved≠flag)
    (save:X) (side:Bool)
    (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (u target:ℕ) (current:Box (R:=R) (N:=N) (Z:=Z)) (r:Finset (Fin C)) (s:Bank d X→List Bool)
    (hs:ready save (literalInvariant (X:=X) order inc fr (2*u+1)) (GreedyBox.canonicalOrder (R:=R) (N:=N) order) u
      (common fr) (RawRationalCosts.values (axisSizes R N order) fr) (reqs order (ThinScan.sourceRetained inc)) side current r s)
    (hScratch:∀k,ClassRawHandoff.ratSlot (d:=d) k=.inr k→s (.inr (.inr (e k)))=ClassRawHandoff.freshTarget target k)
    (hS:s (.inr (.inr saved))=[]) (hF:s (.inr (.inr flag))=[]):
    project (sampleClassLayout d e saved flag hSaved hFlag hd side) s=(SampleClassPark.input
      (ClassRawHandoff.reversed (axisSizes R N order)) (2*u+1) target
      (reqs order (ThinScan.sourceRetained inc)) (Bitmap.mask r)).stk:=by
  exact sampleClass_project e saved flag hSaved hFlag hd side s _ _ _ _ _
    (class_dynamic_project e save side order inc fr u target current r s hs hScratch) hS hF
theorem sampleClass_host_run {P:Type} [DecidableEq X] (e:ClassRawQuery.Bank (d+2)↪X) (saved flag:X)
    (hs:∀k,e k≠saved) (hf:∀k,e k≠flag) (hd:saved≠flag) (side:Bool)
    (tag:SampleClassPark.Phase d→P) (next:Option Bool→P) (M:P→TM2.Stmt (Alphabet d X) P (Option Bool))
    (hcode:∀p,M (tag p)=relocate (sampleClassLayout d e saved flag hs hf hd side) tag next (SampleClassPark.machine d p))
    (s:Bank d X→List Bool) (rad:Fin (d+2)→ℕ) (hr:∀i,0<rad i) (U w v:ℕ) (hU:∀i,rad i≤U)
    (req:List Recount.Request) (res:List Bool) (ha:∀q∈req,∀c∈q,∀i ∈ c,i < (List.ofFn rad).sum)
    (hres:req.length=res.length) (hw:0<w) (hc:res.length<2^w)
    (hview:project (sampleClassLayout d e saved flag hs hf hd side) s=(SampleClassPark.input rad w v req res).stk):
    let F:=ClassDense.denseTable rad res req v
    ∃ n≤SampleClassPark.price rad U w v req res,∃ z,
      Ticks (TM2.step M) n ⟨some (tag (.guard (.cls (.prep (.copy (.read true)))))),none,s⟩
        ⟨some (next none),none,z⟩ ∧
      project (sampleClassLayout d e saved flag hs hf hd side) z=(SampleClassPark.output rad w v req res F).stk ∧
      ∀ j,(∀k,j≠(sampleClassLayout d e saved flag hs hf hd side).slot k)→z j=s j:=by
  intro F
  obtain ⟨n,hn,h⟩:=SampleClassPark.encoded rad hr U w v hU req res ha hres hw hc
  obtain ⟨z,hz,hp,hframe⟩:=halt_to_next (sampleClassLayout d e saved flag hs hf hd side) tag next
    (SampleClassPark.machine d) M hcode h
    (b:=⟨some (tag (.guard (.cls (.prep (.copy (.read true)))))),none,s⟩)
    ⟨rfl,rfl,hview⟩
  exact ⟨n,hn,z,hz,hp,hframe⟩
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
