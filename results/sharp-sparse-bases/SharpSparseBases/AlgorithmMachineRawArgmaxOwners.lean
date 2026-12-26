module
public import SharpSparseBases.AlgorithmMachineRawArgmaxLayout

/-! Exact physical owner projections for the alternating score slots. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawArgmax
open Turing StackLinker
set_option synthInstance.maxSize 1000

def paired (side:Bool) (z den stream np nn op on nt ot:List Bool):∀ k:Bank,List (Alphabet k) :=
  if side then owners z den stream op on np nn ot nt
  else owners z den stream np nn op on nt ot

theorem paired_raw (side:Bool) (z den stream np nn op on nt ot:List Bool) :
    project (rawLayout side) (paired side z den stream np nn op on nt ot)=
      RawScoreLoop.owners np nn den stream := by
  funext k
  change ((paired side z den stream np nn op on nt ot) (rawSlot side k)).map id=_
  simp only [List.map_id_fun,id_eq]
  cases side <;> cases k with
  | inl k=>rfl
  | inr k=>cases k <;> rename_i j <;> cases j <;> rfl

theorem paired_cmp (side:Bool) (z den stream np nn op on nt ot:List Bool) :
    project (cmpLayout side) (paired side z den stream np nn op on nt ot)=scoreOwners np nn op on := by
  funext k
  change ((paired side z den stream np nn op on nt ot) (cmpSlot side k)).map id=_
  simp only [List.map_id_fun,id_eq]
  cases side <;> cases k with
  | arg o=>cases o <;> rfl
  | _=>rfl

theorem paired_token (side:Bool) (z den stream np nn op on nt ot:List Bool) :
    project (tokenLayout side) (paired side z den stream np nn op on nt ot)=ScoreToken.owners stream nt := by
  funext k
  change ((paired side z den stream np nn op on nt ot) (tokenSlot side k)).map id=_
  simp only [List.map_id_fun,id_eq]
  cases side <;> cases k <;> rfl

theorem paired_copy (side sign:Bool) (z den stream np nn op on nt ot:List Bool) :
    project (copyLayout side sign) (paired side z den stream np nn op on nt ot)=
      CopyWord.owners z [] [] (if sign then np else nn) := by
  funext k
  change ((paired side z den stream np nn op on nt ot) (copySlot side sign k)).map id=_
  simp only [List.map_id_fun,id_eq]
  cases side <;> cases sign <;> cases k <;> rfl

theorem paired_raw_frame (side:Bool) (z den stream np nn op on nt ot stream' np' nn':List Bool)
    (s:∀ k:Bank,List (Alphabet k))
    (hp:project (rawLayout side) s=RawScoreLoop.owners np' nn' den stream')
    (hf:∀ j,(∀ k,j≠(rawLayout side).slot k)→s j=paired side z den stream np nn op on nt ot j) :
    s=paired side z den stream' np' nn' op on nt ot := by
  funext j
  by_cases hj:∃ k, j=rawSlot side k
  · obtain ⟨k,rfl⟩:=hj
    have h:=congrFun hp k
    change (s (rawSlot side k)).map id=RawScoreLoop.owners np' nn' den stream' k at h
    simp only [List.map_id_fun,id_eq] at h
    exact h.trans ((congrFun (paired_raw side z den stream' np' nn' op on nt ot) k).symm.trans (by
      change ((paired side z den stream' np' nn' op on nt ot) (rawSlot side k)).map id=_
      simp only [List.map_id_fun,id_eq]))
  · rw [hf j (fun k hk=>hj ⟨k,hk⟩)]
    cases side <;> cases j with
    | raw k=>
      cases k with
      | inl k=>exact False.elim (hj ⟨.inl k,rfl⟩)
      | inr k=>cases k with
        | inl k=>cases k <;> rfl
        | inr k=>exact False.elim (hj ⟨.inr (.inr k),rfl⟩)
    | cmp k=>cases k with
      | arg o=>cases o <;> first | rfl | exact False.elim (hj ⟨RawScoreLoop.accBank true,rfl⟩) | exact False.elim (hj ⟨RawScoreLoop.accBank false,rfl⟩)
      | _=>rfl
    | token b=>cases b <;> rfl
    | _=>rfl

theorem paired_token_frame (side:Bool) (z den stream np nn op on nt ot stream' nt':List Bool)
    (s:∀ k:Bank,List (Alphabet k))
    (hp:project (tokenLayout side) s=ScoreToken.owners stream' nt')
    (hf:∀ j,(∀ k,j≠(tokenLayout side).slot k)→s j=paired side z den stream np nn op on nt ot j) :
    s=paired side z den stream' np nn op on nt' ot := by
  funext j
  by_cases hj:∃ k,j=tokenSlot side k
  · obtain ⟨k,rfl⟩:=hj
    have h:=congrFun hp k
    change (s (tokenSlot side k)).map id=ScoreToken.owners stream' nt' k at h
    simp only [List.map_id_fun,id_eq] at h
    exact h.trans ((congrFun (paired_token side z den stream' np nn op on nt' ot) k).symm.trans (by
      change ((paired side z den stream' np nn op on nt' ot) (tokenSlot side k)).map id=_
      simp only [List.map_id_fun,id_eq]))
  · rw [hf j (fun k hk=>hj ⟨k,hk⟩)]
    cases side <;> cases j with
    | raw k=>cases k with
      | inl k=>rfl
      | inr k=>cases k with
        | inl k=>cases k <;> rfl
        | inr k=>cases k <;> first | rfl | exact False.elim (hj ⟨.stream,rfl⟩)
    | token k=>cases k <;> first | rfl | exact False.elim (hj ⟨.token,rfl⟩)
    | _=>rfl

theorem paired_copy_frame (side sign:Bool) (z den stream np nn op on nt ot x:List Bool)
    (s:∀ k:Bank,List (Alphabet k))
    (hp:project (copyLayout side sign) s=CopyWord.owners z [] [] x)
    (hf:∀ j,(∀ k,j≠(copyLayout side sign).slot k)→s j=paired side z den stream np nn op on nt ot j) :
    s=paired side z den stream (if sign then x else np) (if sign then nn else x) op on nt ot := by
  funext j
  by_cases hj:∃ k,j=copySlot side sign k
  · obtain ⟨k,rfl⟩:=hj
    have h:=congrFun hp k
    change (s (copySlot side sign k)).map id=CopyWord.owners z [] [] x k at h
    simp only [List.map_id_fun,id_eq] at h
    rw [h]
    cases sign <;> cases k <;> cases side <;> rfl
  · rw [hf j (fun k hk=>hj ⟨k,hk⟩)]
    cases side <;> cases sign <;> cases j with
    | cmp k=>cases k with
      | arg o=>cases o <;> first | rfl | exact False.elim (hj ⟨.forwardCopy,rfl⟩)
      | _=>rfl
    | token b=>cases b <;> rfl
    | _=>rfl

theorem paired_cmp_frame (side:Bool) (z den stream np nn op on nt ot np' nn' op' on':List Bool)
    (s:∀ k:Bank,List (Alphabet k))
    (hp:project (cmpLayout side) s=scoreOwners np' nn' op' on')
    (hf:∀ j,(∀ k,j≠(cmpLayout side).slot k)→s j=paired side z den stream np nn op on nt ot j) :
    s=paired side z den stream np' nn' op' on' nt ot := by
  funext j
  by_cases hj:∃ k,j=cmpSlot side k
  · obtain ⟨k,rfl⟩:=hj
    have h:=congrFun hp k
    change (s (cmpSlot side k)).map id=scoreOwners np' nn' op' on' k at h
    simp only [List.map_id_fun,id_eq] at h
    exact h.trans ((congrFun (paired_cmp side z den stream np' nn' op' on' nt ot) k).symm.trans (by
      change ((paired side z den stream np' nn' op' on' nt ot) (cmpSlot side k)).map id=_
      simp only [List.map_id_fun,id_eq]))
  · rw [hf j (fun k hk=>hj ⟨k,hk⟩)]
    cases side <;> cases j with
    | cmp k=>cases k with
      | arg o=>cases o <;> first | exact False.elim (hj ⟨.arg .a,rfl⟩) | exact False.elim (hj ⟨.arg .b,rfl⟩) | exact False.elim (hj ⟨.arg .c,rfl⟩) | exact False.elim (hj ⟨.arg .d,rfl⟩)
      | ratio b=>exact False.elim (hj ⟨.ratio b,rfl⟩)
      | saved=>exact False.elim (hj ⟨.saved,rfl⟩)
      | scratch=>exact False.elim (hj ⟨.scratch,rfl⟩)
    | token b=>cases b <;> rfl
    | _=>rfl

theorem paired_flip (side:Bool) (z den stream np nn op on nt ot:List Bool) :
    paired side z den stream np nn op on nt ot=paired (!side) z den stream op on np nn ot nt := by
  cases side <;> rfl

end SharpSparseBases.Algorithm.Binary.RawArgmax
