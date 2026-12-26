module
public import SharpSparseBases.AlgorithmMachineTwoDegreePred
public import SharpSparseBases.AlgorithmMachineTwoPrefixStep

/-! Exact source frame sensitivity to the future-draw count. For each
of the two branches only three literal static words change: unary ell,
unary first cap, binary first query degree. The retained selected
prefix is a distinct owner already committed by PrefixSelect. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTemplateLower
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoCandidateCycle TwoCandidateStatic TwoCountJobs
abbrev S:=TwoCandidateRearm.Scratch

def ellBank (b:Bool):S:=⟨.gen (b,.template ⟨.job (.inr (.core .ell)),by decide⟩),by cases b <;> decide⟩
def capBank (b:Bool):S:=⟨.gen (b,.template ⟨.job (.inr (.writer (some 0))),by decide⟩),by cases b <;> decide⟩
def queryBank (b:Bool):S:=⟨.gen (b,.template ⟨.job (.inr (.writer (some 6))),by decide⟩),by cases b <;> decide⟩
def tailCaps (b:Bool) (k:ℕ):Degree:=if b then [k-1,k-1] else [k-1]

variable {N R r p:ℕ} {Z:Fin 0→Type}
theorem ell_exact (b:Bool) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    template T k B l pre hR hr (ellBank b)=List.replicate l true:=by cases b <;> rfl
theorem cap_exact (b:Bool) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    template T k B l pre hR hr (capBank b)=OdometerInit.capsWire (l::tailCaps b k):=by cases b <;> rfl
theorem query_exact (b:Bool) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):
    template T k B l pre hR hr (queryBank b)=AddressPair.degreeSingle (width N B) (l::tailCaps b k):=by cases b <;> rfl

end SharpSparseBases.Algorithm.Binary.TwoTemplateLower
