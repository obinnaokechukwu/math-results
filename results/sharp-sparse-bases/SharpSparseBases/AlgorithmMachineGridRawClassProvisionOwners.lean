module
public import SharpSparseBases.AlgorithmMachineGridRawClassProvisionEndpoint
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRawClassProvisionLink
open StackLinker GridChosenSource
open SharpSparseBases.Algorithm WeightedGreedy

def sizeOwner {d:ℕ} (i:Fin (d+2)):Bank d:=.provision (.prep (.axis (.size i)))
def chosenOwner {d:ℕ} (i:Fin d):Bank d:=.provision (.prep (.axis (.axis i.castSucc.succ)))
def targetCountOwner (d:ℕ):Bank d:=.provision (.prep .targets)
def quotaOwner (d:ℕ):Bank d:=.provision (.prep .quota)
def markIncidenceOwner (d:ℕ):Bank d:=.classData incidenceOwner
def classDenseOwner (d:ℕ):Bank d:=.classData denseOwner
def finalIOwner (d:ℕ):Bank d:=.provision (.grid (.grid (.projection .outI)))
def finalMarkOwner (d:ℕ):Bank d:=.provision (.grid (.grid (.projection .outM)))
def finalMarkedDenseOwner (d:ℕ):Bank d:=.provision (.grid (.perm .out))

theorem sizeOwner_exact {d:ℕ} (s:ClassRawQuery.Bank (d+2)→List Bool) (ss:Fin (d+2)→ℕ) (middle:Fin (d+2)→List ℕ) (C T:ℕ) (inc dense:List Bool) (j:Fin (d+2)):
    owners s (GridProvisionJoin.owners (GridProvision.inputOwners ss middle C T inc dense)) (sizeOwner j)=GridAxisPrepare.tokens (ss j):=rfl
theorem chosenOwner_exact {d:ℕ} (s:ClassRawQuery.Bank (d+2)→List Bool) (ss:Fin (d+2)→ℕ) (middle:Fin (d+2)→List ℕ) (C T:ℕ) (inc dense:List Bool) (j:Fin d):
    owners s (GridProvisionJoin.owners (GridProvision.inputOwners ss middle C T inc dense)) (chosenOwner j)=UnaryRecordLookup.wire (middle j.castSucc.succ):=by
  change GridAxisPrepare.inWires middle j.castSucc.succ=_
  have h:GridAxisPrepare.edge j.castSucc.succ=false:=by
    unfold GridAxisPrepare.edge
    apply decide_eq_false
    simp only [Fin.val_succ,Fin.val_castSucc]
    omega
  simp [GridAxisPrepare.inWires,h]
theorem targetQuotaOwners_exact {d:ℕ} (s:ClassRawQuery.Bank (d+2)→List Bool) (ss:Fin (d+2)→ℕ) (middle:Fin (d+2)→List ℕ) (C T:ℕ) (inc dense:List Bool):
    owners s (GridProvisionJoin.owners (GridProvision.inputOwners ss middle C T inc dense)) (targetCountOwner d)=GridProvision.tokens C ∧
    owners s (GridProvisionJoin.owners (GridProvision.inputOwners ss middle C T inc dense)) (quotaOwner d)=GridProvision.tokens T:=⟨rfl,rfl⟩
theorem classOwners_exact {d:ℕ} (s:ClassRawQuery.Bank (d+2)→List Bool) (g:GridProvisionJoin.Bank d→List Bool):
    owners s g (markIncidenceOwner d)=s incidenceOwner ∧ owners s g (classDenseOwner d)=s denseOwner:=⟨rfl,rfl⟩

theorem finalOwners_exact {d:ℕ} (s:Bank d→List Bool) (g:GridFinalProjection.GridBank (d+2)→List Bool) (p:GridGlobalTranspose.Bank→List Bool)
    (h:project (GridProvisionJoin.gridLayout d) (project (provisionLayout d) s)=GridFinalProjection.owners g p):
    s (finalIOwner d)=g (.projection .outI) ∧
    s (finalMarkOwner d)=g (.projection .outM) ∧
    s (finalMarkedDenseOwner d)=p .out:=by
  have h1:=congrFun h (.grid (.projection .outI))
  have h2:=congrFun h (.grid (.projection .outM))
  have h3:=congrFun h (.perm .out)
  change ((s (finalIOwner d)).map id).map id=g (.projection .outI) at h1
  change ((s (finalMarkOwner d)).map id).map id=g (.projection .outM) at h2
  change ((s (finalMarkedDenseOwner d)).map id).map id=p .out at h3
  simpa only [List.map_id] using And.intro h1 (And.intro h2 h3)

/-- The raw class axis is reversed and true-unary, unlike its separate
projection counterpart which is false-unary. They are distinct physical owners. -/
def classRawAxis {d:ℕ} (i:Fin (d+2)):Bank d:=.classData (.axis i.rev)
def classRawRadix {d:ℕ} (i:Fin (d+2)):Bank d:=.classData (.radix i.rev)
def classRawResidual (d:ℕ):Bank d:=.classData (.static .residual)
def classRawTarget (d:ℕ):Bank d:=.classData .target
theorem rawClassOwners_exact {d:ℕ} (r:Fin (d+2)→ℕ) (w target:ℕ) (req:List Recount.Request) (res:List Bool) (g:GridProvisionJoin.Bank d→List Bool) (i:Fin (d+2)):
    let s:=owners (ClassRawQuery.input r w target req res).stk g
    s (classRawAxis i)=List.replicate (r i.rev) true ∧
    s (classRawRadix i)=List.replicate (r i.rev-1) false ∧
    s (markIncidenceOwner d)=Recount.recountWire req ∧
    s (classRawResidual d)=res ∧ s (classRawTarget d)=LevelMatch.tok target:=⟨rfl,rfl,rfl,rfl,rfl⟩
variable {d R N:ℕ} {Z:Fin d→Type} {b z:Fin d→ℕ}
theorem chosen_word_exact (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b) (j:Fin d):
    UnaryRecordLookup.wire (chosen rz g (R:=R) (N:=N) j.castSucc.succ)=
      UnaryRecordLookup.wire (List.ofFn (fun a:Fin (b j)=>(rz j (g j a)).val)):=by
  simp [chosen]

end SharpSparseBases.Algorithm.Binary.GridRawClassProvisionLink
