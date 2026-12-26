module
public import SharpSparseBases.AlgorithmMachineCoeffSpecs

/-! # Prepared coefficient stream depends only on degree keys and factor.
The prior numerical coefficient values never enter the wire; only
the exact first degree position and the literal monomial weight do.
Thus raw address construction can run before any coefficient calculation. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CoeffLoop

def degreeOffset (q : Degree) : List Degree→Option ℕ
  | []=>none
  | d::ds=>if d=q then some 0 else (degreeOffset q ds).map (·+1)

theorem splitTable_degreeOffset (q : Degree) (prev : CoeffTable) :
    (splitTable q prev).map (fun s=>s.pre.length)=degreeOffset q (prev.map Prod.fst) := by
  induction prev with
  | nil=>rfl
  | cons x xs ih=>
    obtain ⟨d,v⟩:=x
    simp only [splitTable,List.map_cons,degreeOffset]
    by_cases h : d=q
    · simp [h]
    · simp only [h,ite_false]
      cases he : splitTable q xs with
      | none=>simpa [he] using ih.symm
      | some t=>
        have hi : degreeOffset q (xs.map Prod.fst)=some t.pre.length := by simpa [he] using ih.symm
        simp [hi]

def degreePacket (w : ℕ) (keys : List Degree) (q : Degree) (m : Monomial) : List Bool :=
  match subtractDegree q m.1 with
  | none=>[]
  | some z=>match degreeOffset z keys with
    | none=>[]
    | some off=>CoeffLoad.packet (off*w) w (bits w m.2)

def rawEntryStream (w : ℕ) (keys : List Degree) (q : Degree) : Factor→List Bool
  | []=>[false]
  | m::ms=>degreePacket w keys q m++rawEntryStream w keys q ms

theorem makeSpecs_wire (w : ℕ) (prev : CoeffTable) (q : Degree) (f : Factor) :
    encodedStream w (makeSpecs w prev q f)=rawEntryStream w (prev.map Prod.fst) q f := by
  induction f with
  | nil=>rfl
  | cons m ms ih=>
    change encodedStream w ((m::ms).filterMap (makeSpec w prev q))=_
    simp only [List.filterMap_cons,rawEntryStream]
    cases hz : subtractDegree q m.1 with
    | none=>
      have h : makeSpec w prev q m=none := by simp [makeSpec,hz]
      rw [h]
      simpa [makeSpecs,degreePacket,hz] using ih
    | some z=>
      cases hs : splitTable z prev with
      | none=>
        have he : degreeOffset z (prev.map Prod.fst)=none := by
          simpa [hs] using (splitTable_degreeOffset z prev).symm
        have hh : makeSpec w prev q m=none := by simp [makeSpec,hz,hs]
        rw [hh]
        simpa [makeSpecs,degreePacket,hz,he] using ih
      | some s=>
        have he : degreeOffset z (prev.map Prod.fst)=some s.pre.length := by
          simpa [hs] using (splitTable_degreeOffset z prev).symm
        have hh : makeSpec w prev q m=some
            ⟨encodeRow w s.pre,encodeRow w s.post,m.2,s.value⟩ := by simp [makeSpec,hz,hs]
        rw [hh]
        change CoeffLoad.packet (encodeRow w s.pre).length w (bits w m.2)++
            encodedStream w (makeSpecs w prev q ms)=_
        rw [encodeRow_length,ih]
        simp [degreePacket,hz,he]

end SharpSparseBases.Algorithm.Binary.CoeffLoop
