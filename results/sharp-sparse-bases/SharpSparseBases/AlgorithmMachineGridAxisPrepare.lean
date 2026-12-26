module
public import SharpSparseBases.AlgorithmMachineGridRankRange
public import SharpSparseBases.AlgorithmMachineGridRankCount
public import SharpSparseBases.AlgorithmMachineCompactCopy
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridAxisPrepare
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank (H:ℕ) | size (i:Fin H) | axis (i:Fin H) | len (i:Fin H) | rem | work | rev
deriving DecidableEq,Fintype
inductive Phase (H:ℕ)
 | select (i:Fin H) | copy (i:Fin H) (p:CompactCopy.Phase)
 | range (i:Fin H) (p:GridRankRange.Phase)
 | count (i:Fin H) (p:GridRankCount.Phase)
 | boundary (i:Fin H) | done
deriving DecidableEq,Fintype
abbrev Alphabet {H:ℕ} (_:Bank H):=Bool
abbrev Reg:=Option Bool
abbrev Stmt H:=TM2.Stmt (Alphabet (H:=H)) (Phase H) Reg
abbrev Cfg H:=TM2.Cfg (Alphabet (H:=H)) (Phase H) Reg
def edge {H:ℕ} (i:Fin H):Bool:=decide (i.val=0 ∨ i.val+1=H)
def next {H:ℕ} (i:Fin H):Phase H:=if h:i.val+1<H then .select ⟨i.val+1,h⟩ else .done
def copySlot {H:ℕ} (i:Fin H):CompactCopy.Bank→Bank H
 | .source=>.size i | .work=>.work | .out=>.rem
def copyLayout {H:ℕ} (i:Fin H):Layout CompactCopy.Alphabet (Alphabet (H:=H)):=⟨⟨copySlot i,by intro k l h;cases k <;> cases l <;> simp_all [copySlot]⟩,fun _=>Equiv.refl Bool⟩
def rangeSlot {H:ℕ} (i:Fin H):GridRankRange.Bank→Bank H
 | .remaining=>.rem | .current=>.len i | .work=>.work | .rev=>.rev | .out=>.axis i
def rangeLayout {H:ℕ} (i:Fin H):Layout GridRankRange.Alphabet (Alphabet (H:=H)):=⟨⟨rangeSlot i,by intro k l h;cases k <;> cases l <;> simp_all [rangeSlot]⟩,fun _=>Equiv.refl Bool⟩
def countSlot {H:ℕ} (i:Fin H):GridRankCount.Bank→Bank H
 | .source=>.axis i | .saved=>.work | .count=>.len i
def countLayout {H:ℕ} (i:Fin H):Layout GridRankCount.Alphabet (Alphabet (H:=H)):=⟨⟨countSlot i,by intro k l h;cases k <;> cases l <;> simp_all [countSlot]⟩,fun _=>Equiv.refl Bool⟩
def machine {H:ℕ}:Phase H→Stmt H
 | .select i=>.goto fun _=>if edge i then .copy i .take else .count i .marker
 | .copy i p=>relocate (copyLayout i) (.copy i) (fun _=>.range i .next) (CompactCopy.machine p)
 | .range i p=>relocate (rangeLayout i) (.range i) (fun _=>.boundary i) (GridRankRange.machine p)
 | .count i p=>relocate (countLayout i) (.count i) (fun _=>.boundary i) (GridRankCount.machine p)
 | .boundary i=>.goto fun _=>next i
 | .done=>.halt
def tokens (n:ℕ):List Bool:=List.replicate n false
def owners {H:ℕ} (sizes:Fin H→ℕ) (axes lens:Fin H→List Bool):Bank H→List Bool
 | .size i=>tokens (sizes i) | .axis i=>axes i | .len i=>lens i | _=>[]
def cfg {H:ℕ} (p:Option (Phase H)) (v:Reg) (sizes:Fin H→ℕ) (axes lens:Fin H→List Bool):Cfg H:=⟨p,v,owners sizes axes lens⟩
theorem stack_calls {H:ℕ} (p:Phase H):stackCalls (machine p)≤3:=by
  cases p with
  | copy i p=>rw [machine,relocate_calls];exact CompactCopy.stack_calls p
  | range i p=>rw [machine,relocate_calls];exact GridRankRange.stack_calls p
  | count i p=>rw [machine,relocate_calls];exact GridRankCount.stack_calls p
  | select | boundary | done=>simp [machine,stackCalls]
def outAxes {H:ℕ} (sizes:Fin H→ℕ) (middle:Fin H→List ℕ) (i:Fin H):List ℕ:=
  if edge i then List.range (sizes i) else middle i
def inWires {H:ℕ} (middle:Fin H→List ℕ) (i:Fin H):List Bool:=
  if edge i then [] else UnaryRecordLookup.wire (middle i)
def priceAt {H:ℕ} (sizes:Fin H→ℕ) (middle:Fin H→List ℕ) (i:Fin H):ℕ:=
  if edge i then 2*sizes i+3+(GridRankRange.price 0 (sizes i)+(UnaryRecordLookup.wire (List.range (sizes i))).length+3)+2
  else 2*(UnaryRecordLookup.wire (middle i)).length+2+2
set_option linter.unusedSimpArgs false in
theorem axis_step {H:ℕ} (sizes:Fin H→ℕ) (middle:Fin H→List ℕ) (i:Fin H) (axes lens:Fin H→List Bool)
    (ha:axes i=inWires middle i) (hl:lens i=[]) (v:Reg):
    Ticks (TM2.step machine) (priceAt sizes middle i) (cfg (some (.select i)) v sizes axes lens)
      (cfg (some (next i)) none sizes (Function.update axes i (UnaryRecordLookup.wire (outAxes sizes middle i)))
        (Function.update lens i (tokens (outAxes sizes middle i).length))) :=by
  by_cases he:edge i=true
  · let s:=owners sizes axes lens
    have h0:TM2.step machine (cfg (some (.select i)) v sizes axes lens)=some ⟨some (.copy i .take),v,s⟩:=by simp [machine,TM2.step,TM2.stepAux,cfg,s,he]
    have hc:=CompactCopy.encoded_copy (tokens (sizes i)) [] v
    have hr:Related (copyLayout i) (Phase.copy i) (fun _=>.range i .next) (CompactCopy.cfg .take v (tokens (sizes i)) [] []) ⟨some (.copy i .take),v,s⟩:=by
      refine ⟨rfl,rfl,?_⟩;funext k;change (s (copySlot i k)).map id=_;rw [List.map_id];cases k <;> rfl
    obtain ⟨s0,h1,hp,hf⟩:=halt_to_next (copyLayout i) (Phase.copy i) (fun _=>.range i .next) CompactCopy.machine machine (fun _=>rfl) hc hr
    have hget (k:CompactCopy.Bank):s0 (copySlot i k)=CompactCopy.owners (tokens (sizes i)) [] (tokens (sizes i)) k:=by
      have h:=congrFun hp k;change (s0 (copySlot i k)).map id=_ at h;simpa using h
    have hframe:∀ k,(∀j,k≠copySlot i j)→s0 k=s k:=hf
    have h2:=GridRankRange.encoded_range (sizes i) none
    have hr1:Related (rangeLayout i) (Phase.range i) (fun _=>.boundary i) (GridRankRange.cfg (some .next) none (tokens (sizes i)) [] [] [] []) ⟨some (.range i .next),none,s0⟩:=by
      refine ⟨rfl,rfl,?_⟩;funext k;change (s0 (rangeSlot i k)).map id=_;rw [List.map_id]
      cases k with
      | remaining=>exact hget .out
      | work=>exact hget .work
      | current=>rw [hframe _ (by intro j;cases j <;> simp [rangeSlot,copySlot])];exact hl
      | rev=>rw [hframe _ (by intro j;cases j <;> simp [rangeSlot,copySlot])];rfl
      | out=>rw [hframe _ (by intro j;cases j <;> simp [rangeSlot,copySlot])];change axes i=[];simpa [inWires,he] using ha
    obtain ⟨s1,h3,hp1,hf1⟩:=halt_to_next (rangeLayout i) (Phase.range i) (fun _=>.boundary i) GridRankRange.machine machine (fun _=>rfl) h2 hr1
    have hget1 (k:GridRankRange.Bank):s1 (rangeSlot i k)=GridRankRange.owners [] (tokens (sizes i)) [] [] (UnaryRecordLookup.wire (List.range (sizes i))) k:=by
      have h:=congrFun hp1 k;change (s1 (rangeSlot i k)).map id=_ at h;rw [List.map_id] at h;exact h
    have hframe1:∀ k,(∀j,k≠rangeSlot i j)→s1 k=s0 k:=hf1
    let final:=owners sizes (Function.update axes i (UnaryRecordLookup.wire (List.range (sizes i)))) (Function.update lens i (tokens (sizes i)))
    have he1:s1=final:=by
      funext k
      by_cases hk:∃j,k=rangeSlot i j
      · obtain ⟨j,rfl⟩:=hk;rw [hget1];cases j <;> simp [GridRankRange.owners,rangeSlot,final,owners,Function.update]
      · rw [hframe1 _ (by intro j h;exact hk ⟨j,h⟩)]
        by_cases hk':∃j,k=copySlot i j
        · obtain ⟨j,rfl⟩:=hk';rw [hget];cases j with
          | source=>rfl
          | work=>exact False.elim (hk ⟨.work,rfl⟩)
          | out=>exact False.elim (hk ⟨.remaining,rfl⟩)
        · rw [hframe _ (by intro j h;exact hk' ⟨j,h⟩)]
          cases k with
          | size j=>rfl
          | axis j=>
            have hn:j≠i:=by intro h;subst j;exact hk ⟨.out,rfl⟩
            simp [final,s,owners,Function.update,hn]
          | len j=>
            have hn:j≠i:=by intro h;subst j;exact hk ⟨.current,rfl⟩
            simp [final,s,owners,Function.update,hn]
          | rem | work | rev=>rfl
    subst s1
    have h4:TM2.step machine ⟨some (.boundary i),none,final⟩=some ⟨some (next i),none,final⟩:=rfl
    have ht:=ticks_join (ticks_join (ticks_join (ticks_one h0) h1) h3) (ticks_one h4)
    convert ht using 1 <;> simp [priceAt,outAxes,he,final,cfg,owners,s,tokens,List.length_replicate,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] ; omega
  · have he':edge i=false:=Bool.eq_false_iff.mpr he
    let s:=owners sizes axes lens
    have h0:TM2.step machine (cfg (some (.select i)) v sizes axes lens)=some ⟨some (.count i .marker),v,s⟩:=by simp [machine,TM2.step,TM2.stepAux,cfg,s,he']
    have hc:=GridRankCount.encoded_count (middle i) v
    have hr:Related (countLayout i) (Phase.count i) (fun _=>.boundary i) (GridRankCount.cfg (some .marker) v (UnaryRecordLookup.wire (middle i)) [] []) ⟨some (.count i .marker),v,s⟩:=by
      refine ⟨rfl,rfl,?_⟩;funext k;change (s (countSlot i k)).map id=_;rw [List.map_id]
      cases k with
      | source=>change axes i=UnaryRecordLookup.wire (middle i);simpa [inWires,he'] using ha
      | saved=>rfl
      | count=>exact hl
    obtain ⟨s0,h1,hp,hf⟩:=halt_to_next (countLayout i) (Phase.count i) (fun _=>.boundary i) GridRankCount.machine machine (fun _=>rfl) hc hr
    have hget (k:GridRankCount.Bank):s0 (countSlot i k)=GridRankCount.owners (UnaryRecordLookup.wire (middle i)) [] (tokens (middle i).length) k:=by
      have h:=congrFun hp k;change (s0 (countSlot i k)).map id=_ at h;rw [List.map_id] at h;exact h
    have hframe:∀ k,(∀j,k≠countSlot i j)→s0 k=s k:=hf
    let final:=owners sizes (Function.update axes i (UnaryRecordLookup.wire (middle i))) (Function.update lens i (tokens (middle i).length))
    have he1:s0=final:=by
      funext k
      by_cases hk:∃j,k=countSlot i j
      · obtain ⟨j,rfl⟩:=hk;rw [hget];cases j <;> simp [GridRankCount.owners,countSlot,final,owners,Function.update]
      · rw [hframe _ (by intro j h;exact hk ⟨j,h⟩)]
        cases k with
        | size j=>rfl
        | axis j=>
          have hn:j≠i:=by intro h;subst j;exact hk ⟨.source,rfl⟩
          simp [final,s,owners,Function.update,hn]
        | len j=>
          have hn:j≠i:=by intro h;subst j;exact hk ⟨.count,rfl⟩
          simp [final,s,owners,Function.update,hn]
        | rem | work | rev=>rfl
    subst s0
    have h2:TM2.step machine ⟨some (.boundary i),none,final⟩=some ⟨some (next i),none,final⟩:=rfl
    have ht:=ticks_join (ticks_join (ticks_one h0) h1) (ticks_one h2)
    convert ht using 1 <;> simp [priceAt,outAxes,he',final,cfg,owners,s,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] ; omega
def priceFrom {H:ℕ} (sizes:Fin H→ℕ) (middle:Fin H→List ℕ) (i:Fin H):ℕ:=
  priceAt sizes middle i+(if h:i.val+1<H then priceFrom sizes middle ⟨i.val+1,h⟩ else 1)
termination_by H-i.val
decreasing_by omega
set_option linter.unusedSimpArgs false in
theorem encoded_from {H:ℕ} (sizes:Fin H→ℕ) (middle:Fin H→List ℕ) (i:Fin H)
    (axes lens:Fin H→List Bool)
    (ha:∀j,i.val≤j.val→axes j=inWires middle j) (hl:∀j,i.val≤j.val→lens j=[]) (v:Reg):
    Ticks (TM2.step machine) (priceFrom sizes middle i) (cfg (some (.select i)) v sizes axes lens)
      (cfg none none sizes (fun j=>if i.val≤j.val then UnaryRecordLookup.wire (outAxes sizes middle j) else axes j)
        (fun j=>if i.val≤j.val then tokens (outAxes sizes middle j).length else lens j)) :=by
  let a':=Function.update axes i (UnaryRecordLookup.wire (outAxes sizes middle i))
  let l':=Function.update lens i (tokens (outAxes sizes middle i).length)
  have h0:=axis_step sizes middle i axes lens (ha i (Nat.le_refl _)) (hl i (Nat.le_refl _)) v
  rw [priceFrom]
  by_cases hi:i.val+1<H
  · rw [dite_eq_left hi]
    rw [next,dite_eq_left hi] at h0
    have ha':∀j:Fin H,i.val+1≤j.val→a' j=inWires middle j:=by
      intro j hj
      have hn:j≠i:=by intro h;subst j;omega
      simp [a',Function.update,hn,ha j (by omega)]
    have hl':∀j:Fin H,i.val+1≤j.val→l' j=[]:=by
      intro j hj
      have hn:j≠i:=by intro h;subst j;omega
      simp [l',Function.update,hn,hl j (by omega)]
    have h1:=encoded_from sizes middle ⟨i.val+1,hi⟩ a' l' ha' hl' none
    have hA:(fun (j:Fin H)=>if i.val+1≤j.val then UnaryRecordLookup.wire (outAxes sizes middle j) else a' j)=
      (fun j=>if i.val≤j.val then UnaryRecordLookup.wire (outAxes sizes middle j) else axes j):=by
      funext j
      by_cases h:j=i
      · subst j;simp [a',Function.update]
      · have hiff:i.val+1≤j.val↔i.val≤j.val:=by
          have hn:j.val≠i.val:=fun he=>h (Fin.ext he)
          omega
        simp [a',hiff,h,Function.update]
    have hL:(fun (j:Fin H)=>if i.val+1≤j.val then tokens (outAxes sizes middle j).length else l' j)=
      (fun j=>if i.val≤j.val then tokens (outAxes sizes middle j).length else lens j):=by
      funext j
      by_cases h:j=i
      · subst j;simp [l',Function.update]
      · have hiff:i.val+1≤j.val↔i.val≤j.val:=by
          have hn:j.val≠i.val:=fun he=>h (Fin.ext he)
          omega
        simp [l',hiff,h,Function.update]
    simp only [Fin.val_mk] at h1
    rw [hA,hL] at h1
    exact ticks_join h0 h1
  · rw [next,dite_eq_right hi] at h0
    rw [dite_eq_right hi]
    have hA:a'=(fun j=>if i.val≤j.val then UnaryRecordLookup.wire (outAxes sizes middle j) else axes j):=by
      funext j
      by_cases h:j=i
      · subst j;simp [a',Function.update]
      · have hn:¬i.val≤j.val:=by have hne:j.val≠i.val:=fun he=>h (Fin.ext he);omega
        simp [a',h,hn,Function.update]
    have hL:l'=(fun j=>if i.val≤j.val then tokens (outAxes sizes middle j).length else lens j):=by
      funext j
      by_cases h:j=i
      · subst j;simp [l',Function.update]
      · have hn:¬i.val≤j.val:=by have hne:j.val≠i.val:=fun he=>h (Fin.ext he);omega
        simp [l',h,hn,Function.update]
    have h1:TM2.step machine (cfg (some .done) none sizes a' l')=some (cfg none none sizes a' l'):=rfl
    have hh:=ticks_join h0 (ticks_one h1)
    rwa [hA,hL] at hh
termination_by H-i.val
decreasing_by omega
theorem encoded {H:ℕ} (hH:0<H) (sizes:Fin H→ℕ) (middle:Fin H→List ℕ) (v:Reg):
    Ticks (TM2.step machine) (priceFrom sizes middle ⟨0,hH⟩)
      (cfg (some (.select ⟨0,hH⟩)) v sizes (inWires middle) (fun _=>[]))
      (cfg none none sizes (fun j=>UnaryRecordLookup.wire (outAxes sizes middle j))
        (fun j=>tokens (outAxes sizes middle j).length)):=by
  have h:=encoded_from sizes middle ⟨0,hH⟩ (inWires middle) (fun _=>[]) (fun _ _=>rfl) (fun _ _=>rfl) v
  simpa using h
end SharpSparseBases.Algorithm.Binary.GridAxisPrepare
