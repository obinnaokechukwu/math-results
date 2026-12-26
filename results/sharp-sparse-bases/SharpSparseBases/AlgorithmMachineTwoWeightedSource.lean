module
public import SharpSparseBases.AlgorithmMachineTwoWeightInject
public import SharpSparseBases.AlgorithmMachineTwoGeneratedScale

/-! The candidate source descriptor stream omits the numerator field.
Actual retained initial 2K and J words physically populate it. The
result is precisely the reverse descriptor stream consumed by the real
factor/job producer, without any supplied per-job weight. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoWeightedSource
open TwoCountJobs TwoScoreSource TwoJobSourceStream
open Turing ConditionalTM2
variable {N R r : ℕ} {Z : Fin 0→Type}

def weights (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B : ℕ) (a : Bool) : List Bool :=
  bits (scaleWidth N B R r) (if a then 2*initialTwoKCount T k B else initialTwoJCount T k B)
def blankSpecs (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f : Fin N→ℕ) : List TwoJobStream.Spec :=
  firstSpecs B (scaleWidth N B R r) l k 0 f (actualTwoRows T)++
  pairSpecs B (scaleWidth N B R r) l k 0 false f (actualTwoPairs T)
def packet (w : ℕ) (s : TwoJobStream.Spec) : TwoWeightInject.Packet :=
  (s.sign,TwoJobStream.rawFields w s)
def candidatePackets (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f : Fin N→ℕ) : List TwoWeightInject.Packet :=
  (blankSpecs T k B l f).map (packet (width N B))

theorem inject_fields (B V l k U D : ℕ) (f : Fin N→ℕ) (x : Kind N) (a : Bool) (hV : width N B≤V) :
    TwoWeightInject.injected (fun a=>bits V (if a then U else D)) a
       (TwoJobStream.rawFields (width N B) (spec B V l k 0 a f x))=
    TwoJobStream.rawFields (width N B) (spec B V l k (if a then U else D) a f x) := by
  have hv : width N B+(V-width N B)=V:=by omega
  funext j
  fin_cases j <;> simp [TwoWeightInject.injected,TwoJobStream.rawFields,spec,rawFields,Function.update,hv]
theorem inject_one (B V l k U D : ℕ) (f : Fin N→ℕ) (x : Kind N) (a : Bool) (hV : width N B≤V) :
    TwoWeightInject.actualPacket (fun a=>bits V (if a then U else D))
      (packet (width N B) (spec B V l k 0 a f x)).1
      (packet (width N B) (spec B V l k 0 a f x)).2=
    TwoJobStream.rawWire (width N B) (spec B V l k (if a then U else D) a f x) := by
  unfold TwoWeightInject.actualPacket packet TwoJobStream.rawWire
  rw [show (spec B V l k 0 a f x).sign=a by rfl,inject_fields B V l k U D f x a hV]
  rfl
theorem injected_stream (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f : Fin N→ℕ) :
    TwoWeightInject.actualStream (weights T k B) (candidatePackets T k B l f).reverse=
      TwoJobStream.sourceStream (width N B) (candidateSpecs T k B l f).reverse := by
  let U:=2*initialTwoKCount T k B
  let D:=initialTwoJCount T k B
  let V:=scaleWidth N B R r
  have hV:=scaleWidth_le N B R r
  simp only [TwoWeightInject.actualStream,TwoJobStream.sourceStream,candidatePackets,blankSpecs,candidateSpecs,
    List.reverse_append,List.map_append,List.flatMap_append]
  congr 1
  congr 1
  · simp only [pairSpecs,←List.map_reverse,List.flatMap_map]
    apply List.flatMap_congr
    intro x _
    exact inject_one B V l k U D f (.pair x.1 x.2) false hV
  · simp only [firstSpecs,←List.map_reverse,List.flatMap_map]
    apply List.flatMap_congr
    intro x _
    exact inject_one B V l k U D f (.first x) true hV

theorem inject_candidate (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f : Fin N→ℕ) :
    let w:=width N B
    let ws:=weights T k B
    let ps:=candidatePackets T k B l f
    Ticks (TM2.step TwoWeightInject.machine) (TwoWeightInject.streamPrice ws ps)
      (TwoWeightInject.input ws (TwoWeightInject.rawStream ps) [false])
      (TwoWeightInject.output ws [] (TwoJobStream.sourceStream w (candidateSpecs T k B l f).reverse)) := by
  dsimp
  have h:=TwoWeightInject.encoded_stream (weights T k B) (candidatePackets T k B l f)
  rw [injected_stream T k B l f] at h
  exact h

end SharpSparseBases.Algorithm.Binary.TwoWeightedSource
