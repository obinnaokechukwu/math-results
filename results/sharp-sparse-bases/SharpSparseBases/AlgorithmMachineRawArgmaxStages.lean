module
public import SharpSparseBases.AlgorithmMachineRawArgmaxOwners

/-! Actual paid loading, initialization and raw score execution for one
candidate. Exact stream tails and all retained old owners are preserved. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawArgmax
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option synthInstance.maxSize 1000

theorem token_stage (side hasOld:Bool) (z den stream np nn op on word ot:List Bool) (r:Register):
    Ticks (TM2.step machine) (2*word.length+2)
      (active (.token side hasOld .marker) r (paired side z den (CoeffLoad.bitField word.reverse++stream) np nn op on [] ot))
      (active (.copy side hasOld true (.read false)) (some false) (paired side z den stream np nn op on word ot)) := by
  let s:=paired side z den (CoeffLoad.bitField word.reverse++stream) np nn op on [] ot
  have hrel:Related (tokenLayout side) (Phase.token side hasOld)
      (fun _=>.copy side hasOld true (.read false))
      (ScoreToken.cfg (some .marker) r (CoeffLoad.bitField word.reverse++stream) [])
      (active (.token side hasOld .marker) r s):=
    ⟨rfl,rfl,paired_token _ _ _ _ _ _ _ _ _ _⟩
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (tokenLayout side) (Phase.token side hasOld)
    (fun _=>.copy side hasOld true (.read false)) ScoreToken.machine machine (fun _=>rfl)
    (ScoreToken.encoded word stream r) hrel
  rw [paired_token_frame _ _ _ _ _ _ _ _ _ _ _ _ _ hp hf] at hu
  exact hu

def copyNext (side hasOld sign:Bool) (_:Register):Phase :=
  if sign then .copy side hasOld false (.read false) else .scoreReset side hasOld
theorem copy_stage (side hasOld sign:Bool) (z den stream np nn op on nt ot:List Bool)
    (r:Register) (hb:(if sign then np else nn)=[]) :
    Ticks (TM2.step machine) (3*z.length+4)
      (active (.copy side hasOld sign (.read false)) r (paired side z den stream np nn op on nt ot))
      (active (copyNext side hasOld sign none) none
        (paired side z den stream (if sign then z else np) (if sign then nn else z) op on nt ot)) := by
  let s:=paired side z den stream np nn op on nt ot
  have hrel:Related (copyLayout side sign) (Phase.copy side hasOld sign) (copyNext side hasOld sign)
      (CopyWord.cfg (some (.read false)) r z [] [] [])
      (active (.copy side hasOld sign (.read false)) r s):=by
    refine ⟨rfl,rfl,?_⟩
    change project (copyLayout side sign) (paired side z den stream np nn op on nt ot)=CopyWord.owners z [] [] []
    rw [paired_copy,hb]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (copyLayout side sign) (Phase.copy side hasOld sign)
    (copyNext side hasOld sign) CopyWord.machine machine (fun _=>rfl)
    (CopyWord.encoded_forward_copy z r) hrel
  rw [paired_copy_frame _ _ _ _ _ _ _ _ _ _ _ _ _ hp hf] at hu
  exact hu

def scoreNext (side hasOld:Bool) (_:Register):Phase :=
  if hasOld then .compareReset side else .next (!side) true
theorem score_stage (side hasOld:Bool) (w:ℕ) (ds:List ℕ) (js:List RawScoreLoop.Job)
    (stream op on nt ot:List Bool)
    (hj:∀ j∈js,j.Valid ds ∧ j.accWidth=w)
    (hp:RawScoreLoop.sumPos ds js<2^w) (hn:RawScoreLoop.sumNeg ds js<2^w) :
    ∃ n≤RawScoreLoop.price ds js+1,Ticks (TM2.step machine) n
      (active (.scoreReset side hasOld) none
        (paired side (bits w 0) (MultiplierProduct.wire w ds) (js.flatMap RawScoreLoop.Job.wire++false::stream)
          (bits w 0) (bits w 0) op on nt ot))
      (active (scoreNext side hasOld (some false)) (some false)
        (paired side (bits w 0) (MultiplierProduct.wire w ds) stream
          (bits w (RawScoreLoop.sumPos ds js)) (bits w (RawScoreLoop.sumNeg ds js)) op on nt ot)) := by
  let z:=bits w 0
  let den:=MultiplierProduct.wire w ds
  let tail:=js.flatMap RawScoreLoop.Job.wire++false::stream
  let s:=paired side z den tail z z op on nt ot
  have hreset:TM2.step machine (active (.scoreReset side hasOld) none s)=
    some (active (.score side hasOld .next) none s):=rfl
  obtain ⟨n,hn',ht⟩:=RawScoreLoop.encoded_prefix w 0 0 ds js stream hj (by simpa using hp) (by simpa using hn)
  simp only [Nat.zero_add] at ht
  have hrel:Related (rawLayout side) (Phase.score side hasOld) (scoreNext side hasOld)
      (RawScoreLoop.cfg (some .next) none z z den tail)
      (active (.score side hasOld .next) none s):=
    ⟨rfl,rfl,paired_raw _ _ _ _ _ _ _ _ _ _⟩
  obtain ⟨u,hu,hv,hf⟩:=halt_to_next (rawLayout side) (Phase.score side hasOld) (scoreNext side hasOld)
    RawScoreLoop.machine machine (fun _=>rfl) ht hrel
  have he:=paired_raw_frame side z den tail z z op on nt ot stream
    (bits w (RawScoreLoop.sumPos ds js)) (bits w (RawScoreLoop.sumNeg ds js)) u hv hf
  rw [he] at hu
  exact ⟨1+n,by omega,ticks_join (ticks_one hreset) hu⟩

end SharpSparseBases.Algorithm.Binary.RawArgmax
