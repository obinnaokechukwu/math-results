module
public import SharpSparseBases.AlgorithmMachineGridChosenProjectionSource
public import SharpSparseBases.AlgorithmMachineGridProvisionEndpoint
public import SharpSparseBases.AlgorithmMachineGridChooseFinite
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridChosenProvision
open Turing ConditionalTM2 StackLinker CountedStackCompiler
def iOwner (d a:ℕ):Bank d a:=.inr (.grid (.grid (.projection .outI)))
def yOwner (d a:ℕ):Bank d a:=.inr (.grid (.grid (.projection .outM)))
def mOwner (d a:ℕ):Bank d a:=.inr (.grid (.perm .out))
theorem finalOwners_exact {d a:ℕ} (s:Bank d a→List Bool) (g:GridFinalProjection.GridBank (d+2)→List Bool)
    (p:GridGlobalTranspose.Bank→List Bool)
    (h:project (GridProvisionJoin.gridLayout d) (project (layout d a) s)=GridFinalProjection.owners g p):
    s (iOwner d a)=g (.projection .outI) ∧ s (yOwner d a)=g (.projection .outM) ∧ s (mOwner d a)=p .out:=by
  have h1:=congrFun h (.grid (.projection .outI))
  have h2:=congrFun h (.grid (.projection .outM))
  have h3:=congrFun h (.perm .out)
  change ((s (iOwner d a)).map id).map id=g (.projection .outI) at h1
  change ((s (yOwner d a)).map id).map id=g (.projection .outM) at h2
  change ((s (mOwner d a)).map id).map id=p .out at h3
  simpa only [List.map_id] using And.intro h1 (And.intro h2 h3)
theorem finalRank_exact {d a:ℕ} (s:Bank d a→List Bool) (g:GridFinalProjection.GridBank (d+2)→List Bool)
    (p:GridGlobalTranspose.Bank→List Bool)
    (h:project (GridProvisionJoin.gridLayout d) (project (layout d a) s)=GridFinalProjection.owners g p)
    (j:Fin d):
    s (.inl (rank j))=g (.site (.core (.site (.select (.axis (middleIndex j)))))):=by
  have h1:=congrFun h (.grid (.site (.core (.site (.select (.axis (middleIndex j)))))))
  change ((s (slot (.prep (.axis (.axis (middleIndex j)))))).map id).map id=_ at h1
  simpa only [List.map_id,slot,middle_middleIndex,GridFinalProjection.owners] using h1
theorem sourceRank_exact {d a:ℕ} (s:Bank d a→List Bool) (hH:0<d+2)
    (state:LocalOdometer.State (d+2)) (ss:Fin (d+2)→ℕ) (axes:Fin (d+2)→List ℕ)
    (E:List Recount.Request) (P:List ℕ→Bool) (revM revF raw marks:List Bool)
    (q:GridProjectedLoop.Bank→List Bool) (p:GridGlobalTranspose.Bank→List Bool)
    (h:project (GridProvisionJoin.gridLayout d) (project (layout d a) s)=
      GridFinalProjection.owners (GridSiteProjectionJoin.result (GridSiteLoop.owners hH state ss axes E P revM revF raw marks) q) p)
    (j:Fin d):s (.inl (rank j))=UnaryRecordLookup.wire (axes (middleIndex j)):=by
  rw [finalRank_exact _ _ _ h]
  rfl
theorem finalSize_exact {d a:ℕ} (s:Bank d a→List Bool) (g:GridFinalProjection.GridBank (d+2)→List Bool)
    (p:GridGlobalTranspose.Bank→List Bool)
    (h:project (GridProvisionJoin.gridLayout d) (project (layout d a) s)=GridFinalProjection.owners g p)
    (i:Fin (d+2)):
    s (.inl (radial i))=g (.site (.core (.site (.marks (.addr (.size i)))))):=by
  have h1:=congrFun h (.grid (.site (.core (.site (.marks (.addr (.size i)))))))
  change ((s (.inl (radial i))).map id).map id=_ at h1
  simpa only [List.map_id,GridFinalProjection.owners] using h1
theorem sourceSize_exact {d a:ℕ} (s:Bank d a→List Bool) (hH:0<d+2)
    (state:LocalOdometer.State (d+2)) (ss:Fin (d+2)→ℕ) (axes:Fin (d+2)→List ℕ)
    (E:List Recount.Request) (P:List ℕ→Bool) (revM revF raw marks:List Bool)
    (q:GridProjectedLoop.Bank→List Bool) (p:GridGlobalTranspose.Bank→List Bool)
    (h:project (GridProvisionJoin.gridLayout d) (project (layout d a) s)=
      GridFinalProjection.owners (GridSiteProjectionJoin.result (GridSiteLoop.owners hH state ss axes E P revM revF raw marks) q) p)
    (i:Fin (d+2)):s (.inl (radial i))=List.replicate (ss i) false:=by
  rw [finalSize_exact _ _ _ h]
  rfl
theorem stack_calls (d a:ℕ) (ha:0<a) (p:Phase d a):stackCalls (machine d a ha p)≤5:=by
  cases p with
  | choose p=>rw [machine,relocate_calls];exact (GridPrep.stack_calls ha p).trans (by decide)
  | proj p=>rw [machine,relocate_calls];exact GridProvisionJoin.stack_calls d p
  | done=>simp [machine,stackCalls]
end SharpSparseBases.Algorithm.Binary.GridChosenProvision
