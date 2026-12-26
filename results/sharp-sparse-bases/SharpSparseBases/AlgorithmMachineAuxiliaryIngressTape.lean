module
public import SharpSparseBases.AlgorithmMachineAuxiliaryClockMono
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
namespace AuxiliaryIngressFiniteInstances
noncomputable section
deriving instance Fintype for AuxiliaryHeader.Phase
deriving instance Fintype for AuxiliaryIngress.Phase
end
end AuxiliaryIngressFiniteInstances
namespace AuxiliaryIngress
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
open SharpSparseBases.Algorithm AdaptiveRationalHost
variable {d:ℕ} {X G:Type} [DecidableEq X]
omit [DecidableEq X] in
private theorem stmt_support [Fintype G] (q:Stmt (d:=d) (X:=X) (G:=G)):
    TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support [Fintype X] [Fintype G] (save:X)
    (gen:Bool→G→TM2.Stmt (AdaptiveRationalHost.Alphabet d X) G Reg) (start:Bool→G):
    ∃S,TM1.Supports (tr (machine save gen start)) S:=by
  have H:TM2.Supports (machine save gen start) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ H⟩
def auxInputBound (d S:ℕ):ℕ:=(2*AuxiliaryHeader.widthBudget d S+3)*S
def auxRawClock (d S Tp Ts:ℕ):ℕ:=
  ingressPrice d (auxInputBound d S) (AuxiliaryHeader.widthBudget d S)+
    AdaptiveFamilyCompose.allInputRawClock d (AuxiliaryHeader.augmentedBudget (d+2) S) Tp Ts+1
def auxTapeClock (d S Tp Ts calls:ℕ):ℕ:=
  let t:=auxRawClock d S Tp Ts
  let B:=AdaptiveRationalHost.callBound d calls+1
  t*(1+B*(2*(auxInputBound d S+t*B)+3))
theorem input_compact (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request):
    let m:=qs.length
    let S:=RawPadding.compactSize N m sizes qs
    let fr:=AuxiliaryHeader.fractions (d+2) N m
    let w:=2*RawArithmeticBudget.weightedWidth N sizes qs fr+1
    inputSize w N m sizes (SparseRepresentatives.inputWire (SparseExpand.encodeBinary w qs))≤auxInputBound d S:=by
  intro m S fr w
  have hw:=AuxiliaryHeader.actual_width_bound N sizes qs
  change w≤_ at hw
  have H:=RawPadding.padded_size_bound w N m sizes qs
  change inputSize w N m sizes _≤_ at H
  refine H.trans ?_
  unfold RawPadding.factor auxInputBound
  gcongr
end AuxiliaryIngress
end SharpSparseBases.Algorithm.Binary
