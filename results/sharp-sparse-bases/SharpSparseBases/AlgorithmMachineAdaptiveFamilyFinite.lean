module
public import SharpSparseBases.AlgorithmMachineAdaptiveFamilyOriginal
public import SharpSparseBases.AlgorithmMachineFramedPark
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
open Turing Turing.TM2to1 AdaptiveRationalHost
variable {d:ℕ} {X P Q:Type} [DecidableEq X] [Fintype X] [Fintype P] [Fintype Q]
theorem original_finite_support (e:ClassRawQuery.Bank (d+2)↪X) (g:SingletonGenerator.Bank (d+2)↪X)
    (he:∀a b,e a≠g b) (p v:X) (hp:g (.scan .out)≠p) (hv:g (.scan .out)≠v) (hpv:p≠v)
    (save:X) (pivotM:Bool→Child (d:=d) (X:=X) P) (sampleM:Bool→Child (d:=d) (X:=X) Q)
    (pivotStart:Bool→P) (sampleStart:Bool→Q):
    ∃S,TM1.Supports (tr (AdaptiveRationalHost.machine save
      (fun side=>machine e g he p v hp hv hpv side (pivotM side) (sampleM side) (pivotStart side) (sampleStart side))
      (fun _=>start))) S:=
  AdaptiveRationalHost.finite_support _ _ _
end SharpSparseBases.Algorithm.Binary.AdaptiveFamilyCompose
