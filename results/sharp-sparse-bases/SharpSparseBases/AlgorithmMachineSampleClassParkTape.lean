module
public import SharpSparseBases.AlgorithmMachineSampleClassParkSource
public import SharpSparseBases.AlgorithmMachineGridRawClassProvisionEndpoint
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
namespace SampleClassGuard
namespace Phase
deriving instance Fintype for SampleClassGuard.Phase
end Phase
end SampleClassGuard
namespace SampleClassPark
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker LocalOdometer
open CountedTapeShuttle (TapeCfg)
namespace Phase
deriving instance Fintype for SampleClassPark.Phase
end Phase
instance {d:ℕ}:Inhabited (Phase d):=⟨.done⟩
private theorem stmt_support {d:ℕ} (q:Stmt d):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (machine d)) S:=by
  have h:TM2.Supports (machine d) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+4*(2*(L+4*T)+3))
theorem ordinary_run {d:ℕ} (x y:Cfg d) (n L T:ℕ)
    (h:Ticks (TM2.step (machine d)) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet (Phase d) Reg,∃ t≤tapeClock L T,TrCfg y z ∧
      Ticks (TM1.step (tr (machine d))) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run (machine d) h (packedTape_related _ _ hL) _ 4 hL (stack_calls d)
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold tapeClock
  exact Nat.mul_le_mul hn (by omega)
def guardP (d W:ℕ):ℕ:=GridRawClassProvisionLink.rawClassPrepP (d+2) W+GridClassProvisionLink.classP (d+2) W+2*W^(d+2)+4
def priceP (d W:ℕ):ℕ:=guardP d W+Fintype.card (SampleClassGuard.Bank d)*(5*W+4*guardP d W+1)+3
theorem guard_bound {d:ℕ} (r:Fin (d+2)→ℕ) (hr:∀i,0<r i) (W w v:ℕ)
    (hU:∀i,r i≤W) (hw:w≤W) (hv:v≤W)
    (req:List Recount.Request) (res:List Bool)
    (hreq:req.length≤W) (hWire:(Recount.recountWire req).length≤W) (hres:res.length≤W):
    guardClock r W w v req res≤guardP d W:=by
  have hprep:=GridRawClassProvisionLink.rawClassPrep_bound r W w hU hw
  have hlr:∀x∈List.ofFn r,x≤W:=by intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;exact hU i
  have hwidth: (List.ofFn r).sum≤(d+2)*W:=by simpa using GridSiteClock.sum_bound (List.ofFn r) W hlr
  have hcap:capacity (initialState r)≤W^(d+2):=by
    rw [initial_capacity _ hr]
    simpa using GridSiteClock.prod_bound (List.ofFn r) W hlr
  have hclass:=GridClassProvisionLink.class_clock_bound (d+2) W w (List.ofFn r).sum v (capacity (initialState r)) req res hw hwidth hv hcap hreq hWire hres
  have hdata:(ClassDense.denseTable r res req v).length≤W^(d+2):=by simpa [ClassDense.denseTable,SingleMaskEnum.allMasks] using hcap
  unfold guardClock guardP ClassRawQuery.price
  omega
theorem price_bound {d:ℕ} (r:Fin (d+2)→ℕ) (hr:∀i,0<r i) (W w v:ℕ) (hU:∀i,r i≤W) (hw:w≤W) (hv:v≤W)
    (req:List Recount.Request) (res:List Bool)
    (hreq:req.length≤W) (hWire:(Recount.recountWire req).length≤W) (hres:res.length≤W):
    price r W w v req res≤priceP d W:=by
  have hguard:=guard_bound r hr W w v hU hw hv req res hreq hWire hres
  have hI:ClassRawQuery.inputSize W w v req res≤5*W:=by unfold ClassRawQuery.inputSize;omega
  dsimp [price,priceP]
  gcongr
theorem encoded_one_tape {d:ℕ} (r:Fin (d+2)→ℕ) (hr:∀i,0<r i) (W w v:ℕ) (hU:∀i,r i≤W)
    (hw:0<w) (hwW:w≤W) (hv:v≤W) (req:List Recount.Request) (res:List Bool)
    (ha:∀q∈req,∀c∈q,∀i ∈ c,i < (List.ofFn r).sum)
    (hres:req.length=res.length) (hc:res.length<2^w)
    (hWire:(Recount.recountWire req).length≤W) (hRes:res.length≤W):
    ∃ z:TapeCfg Alphabet (Phase d) Reg,∃ t≤tapeClock (5*W) (priceP d W),
      TrCfg (output r w v req res (ClassDense.denseTable r res req v)) z ∧
      Ticks (TM1.step (tr (machine d))) t (packedTape (5*W) (input r w v req res)) z:=by
  obtain ⟨n,hn,h⟩:=encoded r hr W w v hU req res ha hres hw hc
  have hN:=hn.trans (price_bound r hr W w v hU hwW hv req res (hres ▸ hRes) hWire hRes)
  have hI:ClassRawQuery.inputSize W w v req res≤5*W:=by unfold ClassRawQuery.inputSize;omega
  have hB:=input_bound r W w v hU req res
  have hL:Bounded (input r w v req res).stk (5*W):=by
    intro k;cases k with
    | guard k=>exact (hB k).trans hI
    | flag=>simp [input,owners]
  exact ordinary_run _ _ n _ _ h hN hL
end SampleClassPark
end
end SharpSparseBases.Algorithm.Binary
