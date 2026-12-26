module
public import WindowTexOriginalHierarchySelectedOrdinaryAttainedPrefixFamilyMaterial
public import WindowTexActualSelectedCompleteFixedDyadicBoundaryFromPositiveLocalMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder TwoTapes.Schedule

/-- The hierarchy's precise ordinary prefix family is supplied
by the genuine selected dyadic boundary induction, instantiated
with the ordinary source's actual blank/input encoding, actual
finite reference command list, total legal extension, false coin
table and the two origins 0. The only remaining physical premise
is the exact already named positive-local strong-induction clause
at the actual epochs of these same executions. -/
theorem texHierarchySelectedOrdinaryPrefixesFromPositiveLocalMaterial (D : TexHierarchyOrdinaryDeciderMaterial)
    (K startupConstant : Nat) (room : 8≤K)
    (positive :
      let X:=texHierarchySelectedOrdinaryReferenceAlphabetMaterial D
      let hk : 0<D.p+1:=Nat.zero_lt_succ D.p
      ∀ bits : List Bool,∀ n epoch : Nat,0<n→0<epoch→
        let initial:=texHierarchyOrdinaryPaddedNumericColdMaterial D bits
        let commands:=texHierarchyOrdinaryFiniteCommandsMaterial (texHierarchyOrdinaryPaddedNumericTableMaterial D) initial n
        let extended:=texActualFiniteCommandExtensionMaterial commands (texActualFiniteParallelPaddingMaterial X.blank)
        TexActualSelectedCompleteFixedPositiveLocalEpochMaterial X hk K startupConstant epoch 0 extended (fun _ _=>false)):
    TexHierarchySelectedOrdinaryAttainedPrefixFamilyMaterial D K startupConstant :=by
  unfold TexHierarchySelectedOrdinaryAttainedPrefixFamilyMaterial
  intro k g X hk W q a A B T pos close extra P DO mode inputA V price arena bits n npos ordinary c start initial logical commands extended
  have totalSource : ∀ i,∃ cmd,extended i=some cmd:=
    (texActualFiniteCommandExtensionAgreementMaterial commands (texActualFiniteParallelPaddingMaterial X.blank)).2
  obtain ⟨packet⟩:=texActualSelectedCompleteFixedDyadicBoundaryFromPositiveLocalMaterial X hk K startupConstant room
    ordinary 0 extended totalSource (fun _ _=>false) (fun epoch epos=>positive bits n epoch npos epos)
    ((n+1).log2)
  let finish:=texActualNonrootPhysicalWrap (u:=10*B^5+1) packet.finish packet.virt packet.ordinal packet.coin packet.cursor packet.latch
  refine ⟨packet.paid,finish,packet.rows,packet.logical,packet.reports,packet.trees,?_⟩
  have originEq : (fun i : Fin 2=>if i=0 then (0:Int) else 0)=(fun _=>0):=by
    funext i
    simp
  have attained : TexActualOuterMeasuredPrefixMaterial P extended (fun _ _=>false) price arena ((n+1).log2+1) packet.paid
      (fun i=>if i=0 then (0:Int) else 0) start finish packet.rows logical packet.logical packet.reports packet.trees:=
    packet.measured
  have changeShape : (((n+1).log2+1),(fun i : Fin 2=>if i=0 then (0:Int) else 0))=
      ((1+(n+1).log2),(fun _ : Fin 2=>0)):=Prod.ext (Nat.add_comm _ _) originEq
  exact Eq.mp (congrArg (fun shape : Nat×(Fin 2→Int)=>
    TexActualOuterMeasuredPrefixMaterial P extended (fun _ _=>false) price arena shape.1 packet.paid
      shape.2 start finish packet.rows logical packet.logical packet.reports packet.trees) changeShape) attained

end TwoTapes.Physical.Preparation
