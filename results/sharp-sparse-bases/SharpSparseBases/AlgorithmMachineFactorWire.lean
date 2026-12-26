module
public import SharpSparseBases.AlgorithmMachineFactorSpecs

/-! # Literal raw degree-based wire for all source DP factors.
This stream contains no unknown future coefficient value; it can be
prepared from caps/degree keys and factors. Its exact equality to the
numerically specified physical execution stream is proved here. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FactorLoop

def rawRowWire (w : ℕ) (keys : List Degree) (f : Factor) (queries : List Degree) : List Bool :=
  queries.flatMap (fun q=>true::CoeffLoop.rawEntryStream w keys q f)++[false]

theorem rawRowWire_exact (w : ℕ) (prev : CoeffTable) (f : Factor) (queries : List Degree) :
    RowLoop.encodedRowStream w (queries.map fun q=>CoeffLoop.makeSpecs w prev q f)=
      rawRowWire w (prev.map Prod.fst) f queries := by
  induction queries with
  | nil=>rfl
  | cons q qs ih=>
    simp only [List.map_cons,RowLoop.encodedRowStream,rawRowWire,List.flatMap_cons,List.cons_append]
    rw [CoeffLoop.makeSpecs_wire,ih]
    simp [rawRowWire,List.append_assoc]

theorem rowWire_exact (w : ℕ) (caps : Degree) (f : Factor) (prev : CoeffTable) :
    RowLoop.encodedRowStream w (RowLoop.makeRowSpecs w caps f prev)=
      rawRowWire w (prev.map Prod.fst) f (degrees caps) :=
  rawRowWire_exact w prev f (degrees caps)

def factorPrefix (w : ℕ) (es : List Entries) : List Bool :=
  es.flatMap fun e=>true::RowLoop.encodedRowStream w e

theorem encodedFactorStream_prefix (w : ℕ) (es : List Entries) :
    encodedFactorStream w es=factorPrefix w es++[false] := by
  induction es with
  | nil=>rfl
  | cons e es ih=>simp [encodedFactorStream,factorPrefix,List.append_assoc,ih]

def rawDPWire (w : ℕ) (caps : Degree) (fs : List Factor) : List Bool :=
  fs.reverse.flatMap (fun f=>true::rawRowWire w (degrees caps) f (degrees caps))++[false]

theorem preparedFactors_wire (w : ℕ) (caps : Degree) (fs : List Factor) :
    encodedFactorStream w (preparedFactors w caps fs)=rawDPWire w caps fs := by
  induction fs with
  | nil=>rfl
  | cons f fs ih=>
    rw [encodedFactorStream_prefix] at ih ⊢
    simp only [preparedFactors,factorPrefix,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [rowWire_exact,coefficientDP_keys]
    unfold rawDPWire at *
    rw [List.reverse_cons]
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    have hprefix : (preparedFactors w caps fs).flatMap (fun e=>true::RowLoop.encodedRowStream w e)=
        fs.reverse.flatMap (fun f=>true::rawRowWire w (degrees caps) f (degrees caps)) := by
      exact (List.append_left_inj [false]).mp (by simpa [factorPrefix] using ih)
    rw [hprefix]

end SharpSparseBases.Algorithm.Binary.FactorLoop
