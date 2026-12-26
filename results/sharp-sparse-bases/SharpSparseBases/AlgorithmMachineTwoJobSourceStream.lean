module
public import SharpSparseBases.AlgorithmMachineTwoJobStream
public import SharpSparseBases.AlgorithmMachineTwoScoreSource

/-! Exact source descriptor lists for the repeated physical h2 job
producer. In particular the input stream carries raw column rows instead
of already generated compact factors. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoJobSourceStream
open TwoCountJobs TwoScoreSource
open Turing ConditionalTM2
variable {N R r : ℕ} {Z : Fin 0→Type}

def spec (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (x : Kind N) : TwoJobStream.Spec :=
  ⟨sign,raw l f x,rawFields B V l k weight x⟩
def firstSpecs (B V l k weight : ℕ) (f : Fin N→ℕ) (rows : List (Fin N→ColumnKind)) : List TwoJobStream.Spec :=
  rows.map fun x=>spec B V l k weight true f (.first x)
def pairSpecs (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) : List TwoJobStream.Spec :=
  pairs.map fun x=>spec B V l k weight sign f (.pair x.1 x.2)
theorem spec_wire (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (x : Kind N) :
    TwoJobStream.jobWire (width N B) l (spec B V l k weight sign f x)=(job B V l k weight sign f x).wire := by
  unfold TwoJobStream.jobWire spec RawScoreLoop.Job.wire
  rw [fields_exact B V l k weight sign f x]
  rfl
theorem spec_fits (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (x : Kind N)
    (hf : ∀ j,f j+l≤B) : ∀ a∈(spec B V l k weight sign f x).rows,a.2+l≤B := by
  intro a ha
  change a∈raw l f x at ha
  cases x <;> simp [raw,TwoFactorRowsBounds.firstInputs,TwoFactorRowsBounds.pairInputs,List.mem_ofFn] at ha <;>
    obtain ⟨j,rfl⟩:=ha <;> exact hf j
theorem first_specs_wire (B V l k weight : ℕ) (f : Fin N→ℕ) (rows : List (Fin N→ColumnKind)) :
    (firstSpecs B V l k weight f rows).flatMap (TwoJobStream.jobWire (width N B) l)=
      (firstJobs B V l k weight f rows).flatMap RawScoreLoop.Job.wire := by
  simp only [firstSpecs,firstJobs,List.flatMap_map]
  apply List.flatMap_congr
  intro x _
  exact spec_wire B V l k weight true f (.first x)
theorem pair_specs_wire (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind))) :
    (pairSpecs B V l k weight sign f pairs).flatMap (TwoJobStream.jobWire (width N B) l)=
      (pairJobs B V l k weight sign f pairs).flatMap RawScoreLoop.Job.wire := by
  simp only [pairSpecs,pairJobs,List.flatMap_map]
  apply List.flatMap_congr
  intro x _
  exact spec_wire B V l k weight sign f (.pair x.1 x.2)
theorem first_specs_fit (B V l k weight : ℕ) (f : Fin N→ℕ) (rows : List (Fin N→ColumnKind))
    (hf : ∀ j,f j+l≤B) : ∀ s∈firstSpecs B V l k weight f rows,∀ a∈s.rows,a.2+l≤B := by
  intro s hs;rw [firstSpecs,List.mem_map] at hs;obtain ⟨x,_,rfl⟩:=hs
  exact spec_fits B V l k weight true f (.first x) hf
theorem pair_specs_fit (B V l k weight : ℕ) (sign : Bool) (f : Fin N→ℕ) (pairs : List ((Fin N→ColumnKind)×(Fin N→ColumnKind)))
    (hf : ∀ j,f j+l≤B) : ∀ s∈pairSpecs B V l k weight sign f pairs,∀ a∈s.rows,a.2+l≤B := by
  intro s hs;rw [pairSpecs,List.mem_map] at hs;obtain ⟨x,_,rfl⟩:=hs
  exact spec_fits B V l k weight sign f (.pair x.1 x.2) hf

def initialJSpecs (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B : ℕ) : List TwoJobStream.Spec :=
  firstSpecs B (scaleWidth N B R r) B k 1 (fun _=>0) (actualTwoRows T)
def initialKSpecs (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B : ℕ) : List TwoJobStream.Spec :=
  pairSpecs B (scaleWidth N B R r) B k 1 true (fun _=>0) (actualTwoPairs T)

theorem initialJ_stream (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B : ℕ) (hN : 0<N) :
    let w:=width N B
    let ss:=initialJSpecs T k B
    ∃ t ≤ TwoJobStream.streamPrice w B ss.reverse,
      Ticks (TM2.step TwoJobStream.machine) t
        (TwoJobStream.input w B (TwoJobStream.sourceStream w ss.reverse) [false])
        (TwoJobStream.output w B [] ((initialJJobs T k B).flatMap RawScoreLoop.Job.wire++[false])) := by
  dsimp
  obtain ⟨t,ht,h⟩:=TwoJobStream.encoded_packets (width N B) B B (initialJSpecs T k B)
    (width_fit N B hN) (first_specs_fit B (scaleWidth N B R r) B k 1 (fun _=>0) (actualTwoRows T) (by simp))
  have hh : TwoJobStream.packedStream (width N B) B (initialJSpecs T k B)=
      (initialJJobs T k B).flatMap RawScoreLoop.Job.wire++[false] := by
    rw [TwoJobStream.packedStream,initialJSpecs,first_specs_wire];rfl
  rw [hh] at h
  exact ⟨t,ht,h⟩
theorem initialK_stream (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B : ℕ) (hN : 0<N) :
    let w:=width N B
    let ss:=initialKSpecs T k B
    ∃ t ≤ TwoJobStream.streamPrice w B ss.reverse,
      Ticks (TM2.step TwoJobStream.machine) t
        (TwoJobStream.input w B (TwoJobStream.sourceStream w ss.reverse) [false])
        (TwoJobStream.output w B [] ((initialKJobs T k B).flatMap RawScoreLoop.Job.wire++[false])) := by
  dsimp
  obtain ⟨t,ht,h⟩:=TwoJobStream.encoded_packets (width N B) B B (initialKSpecs T k B)
    (width_fit N B hN) (pair_specs_fit B (scaleWidth N B R r) B k 1 true (fun _=>0) (actualTwoPairs T) (by simp))
  have hh : TwoJobStream.packedStream (width N B) B (initialKSpecs T k B)=
      (initialKJobs T k B).flatMap RawScoreLoop.Job.wire++[false] := by
    rw [TwoJobStream.packedStream,initialKSpecs,pair_specs_wire];rfl
  rw [hh] at h
  exact ⟨t,ht,h⟩

def candidateSpecs (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f : Fin N→ℕ) : List TwoJobStream.Spec :=
  firstSpecs B (scaleWidth N B R r) l k (2*initialTwoKCount T k B) f (actualTwoRows T)++
  pairSpecs B (scaleWidth N B R r) l k (initialTwoJCount T k B) false f (actualTwoPairs T)
theorem candidate_stream (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f : Fin N→ℕ)
    (hN : 0<N) (hf : ∀ j,f j+l≤B) :
    let w:=width N B
    let ss:=candidateSpecs T k B l f
    ∃ t ≤ TwoJobStream.streamPrice w l ss.reverse,
      Ticks (TM2.step TwoJobStream.machine) t
        (TwoJobStream.input w l (TwoJobStream.sourceStream w ss.reverse) [false])
        (TwoJobStream.output w l [] ((candidateJobs T k B l f).flatMap RawScoreLoop.Job.wire++[false])) := by
  dsimp
  have hfit : ∀ s∈candidateSpecs T k B l f,∀ a∈s.rows,a.2+l≤B := by
    intro s hs;rw [candidateSpecs,List.mem_append] at hs
    rcases hs with h|h
    · exact first_specs_fit B (scaleWidth N B R r) l k (2*initialTwoKCount T k B) f (actualTwoRows T) hf s h
    · exact pair_specs_fit B (scaleWidth N B R r) l k (initialTwoJCount T k B) false f (actualTwoPairs T) hf s h
  obtain ⟨t,ht,h⟩:=TwoJobStream.encoded_packets (width N B) l B (candidateSpecs T k B l f)
    (width_fit N B hN) hfit
  have hh : TwoJobStream.packedStream (width N B) l (candidateSpecs T k B l f)=
      (candidateJobs T k B l f).flatMap RawScoreLoop.Job.wire++[false] := by
    rw [TwoJobStream.packedStream,candidateSpecs,List.flatMap_append,first_specs_wire,pair_specs_wire]
    simp [candidateJobs,scoreJobs,List.flatMap_append]
  rw [hh] at h
  exact ⟨t,ht,h⟩

end SharpSparseBases.Algorithm.Binary.TwoJobSourceStream
