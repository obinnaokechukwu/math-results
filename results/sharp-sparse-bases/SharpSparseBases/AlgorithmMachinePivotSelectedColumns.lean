module
public import SharpSparseBases.AlgorithmMachinePivotFilterSource
public import SharpSparseBases.AlgorithmMachineReverseMove
public import SharpSparseBases.AlgorithmMachinePivotLoopBudget
import Mathlib.Tactic

/-! Turn the actual reversed stream of selected occupied-column bits
back into the full last-coordinate mask. Every occupied position
consumes exactly one actual choice, and empty positions emit false. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotSelectedColumns
open SharpSparseBases.Algorithm
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
def fill : List Bool→List Bool→List Bool
  | [],_=>[]
  | false::xs,bs=>false::fill xs bs
  | true::xs,b::bs=>b::fill xs bs
  | true::xs,[]=>false::fill xs []
def trueCount (xs:List Bool):ℕ:=(xs.filter id).length
theorem fill_length (xs bs:List Bool):(fill xs bs).length=xs.length:=by
  induction xs generalizing bs with
  | nil=>rfl
  | cons x xs ih=>cases x <;> cases bs <;> simp [fill,ih]
theorem fill_source {N:ℕ} (xs:List (Fin N)) (S:Finset (Fin N)) (bs:List Bool) (h:xs.Nodup):
    fill (xs.map fun x=>decide (x∈S)) bs=
      xs.map (fun x=>decide (x∈chosenColumns (xs.filter fun x=>decide (x∈S)) bs)):=by
  induction xs generalizing bs with
  | nil=>rfl
  | cons x xs ih=>
    have hn:xs.Nodup:=(List.nodup_cons.mp h).2
    have hnot:x∉xs:=(List.nodup_cons.mp h).1
    have hno (cs:List Bool):x∉chosenColumns (xs.filter fun x=>decide (x∈S)) cs:=by
      intro hx;apply hnot
      exact (List.mem_filter.mp (List.mem_toFinset.mp (chosenColumns_subset _ _ hx))).1
    by_cases hx:x∈S
    · cases bs with
      | nil=>simp [fill,hx,chosenColumns,ih _ hn]
      | cons b bs=>
        cases b
        · simp [fill,hx,chosenColumns,hno,ih _ hn]
        · simp [hx,fill,chosenColumns]
          rw [ih _ hn]
          apply List.map_congr_left
          intro y hy
          have hyx:y≠x:=fun h=>hnot (h ▸ hy)
          simp [hyx]
    · simp [hx,fill,hno,ih _ hn]
theorem full_mask {N:ℕ} (S:Finset (Fin N)) (bs:List Bool):
    fill (Bitmap.mask S) bs=Bitmap.mask (chosenColumns (S.sort (·≤·)) bs):=by
  let xs:=List.ofFn fun y:Fin N=>y
  have hn:xs.Nodup:=List.nodup_ofFn.mpr Function.injective_id
  have h:=fill_source xs S bs hn
  rw [show xs.filter (fun y=>decide (y∈S))=S.sort (·≤·) from PivotFilterMarks.sortedFilter S] at h
  simpa [xs,Bitmap.mask,List.map_ofFn,Function.comp_def] using h
theorem count_mask {N:ℕ} (S:Finset (Fin N)):
    trueCount (Bitmap.mask S)=S.card:=by
  let xs:=List.ofFn fun y:Fin N=>y
  have h:=PivotFilterMarks.sortedFilter S
  have hh:=congrArg List.length h
  have hm:Bitmap.mask S=xs.map (fun y=>decide (y∈S)):=by simp [xs,Bitmap.mask,List.map_ofFn,Function.comp_def]
  rw [hm,trueCount,List.filter_map,List.length_map]
  simpa [xs,Function.comp_def] using hh
inductive Bank | reversed | choices | occupancy | acc | out
deriving DecidableEq,Repr,Fintype
inductive Phase | reverse (p:ReverseMove.Phase) | next | take | emit (p:ReverseMove.Phase) | done | error
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def revSlot (last:Bool):ReverseMove.Bank→Bank
  | .word=>if last then .acc else .reversed | .out=>if last then .out else .choices
def revLayout (last:Bool):Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨revSlot last,by cases last <;> decide⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .reverse p=>relocate (revLayout false) Phase.reverse (fun _=>.next) (ReverseMove.machine p)
  | .next=>.pop .occupancy (fun _ b=>b) (.branch (·=some false)
      (.push .acc (fun _=>false) (.goto fun _=>.next))
      (.goto fun | none=>.emit .move | _=>.take))
  | .take=>.pop .choices (fun _ b=>b) (.branch Option.isSome
      (.push .acc (fun b=>b.getD false) (.goto fun _=>.next)) (.goto fun _=>.error))
  | .emit p=>relocate (revLayout true) Phase.emit (fun _=>.done) (ReverseMove.machine p)
  | .done|.error=>.halt
abbrev controller:=machine
def owners (rev choices occ acc out:List Bool):Bank→List Bool
  | .reversed=>rev | .choices=>choices | .occupancy=>occ | .acc=>acc | .out=>out
def cfg (p:Option Phase) (r:Register) (rev choices occ acc out:List Bool):Cfg:=⟨p,r,owners rev choices occ acc out⟩
theorem stack_calls (p:Phase):stackCalls (controller p)≤2:=by
  cases p with
  | reverse p=>rw [controller,machine,relocate_calls];exact ReverseMove.stack_calls p
  | emit p=>rw [controller,machine,relocate_calls];exact ReverseMove.stack_calls p
  | _=>decide
theorem run_fill (xs bs acc:List Bool) (h:trueCount xs=bs.length) (r:Register):
    ∃t≤2*xs.length+1,Ticks (TM2.step controller) t (cfg (some .next) r [] bs xs acc [])
      (cfg (some (.emit .move)) none [] [] [] ((fill xs bs).reverse++acc) []):=by
  induction xs generalizing bs acc r with
  | nil=>
    have hb:bs=[]:=List.length_eq_zero_iff.mp (by simpa [trueCount] using h.symm)
    subst bs
    have he:TM2.step controller (cfg (some .next) r [] [] [] acc [])=
      some (cfg (some (.emit .move)) none [] [] [] acc []):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    exact ⟨1,by simp,by simpa [fill] using ticks_one he⟩
  | cons x xs ih=>
    cases x
    · have hcount:trueCount xs=bs.length:=by simpa [trueCount] using h
      have h0:TM2.step controller (cfg (some .next) r [] bs (false::xs) acc [])=
        some (cfg (some .next) (some false) [] bs xs (false::acc) []):=by
        simp [TM2.step,TM2.stepAux,machine,cfg,owners]
        funext k;cases k <;> rfl
      obtain ⟨t,ht,hr⟩:=ih bs (false::acc) hcount (some false)
      exact ⟨1+t,by simp;omega,by simpa [fill,List.reverse_cons,List.append_assoc] using ticks_join (ticks_one h0) hr⟩
    · cases bs with
      | nil=>simp [trueCount] at h
      | cons b bs=>
        have hcount:trueCount xs=bs.length:=by simpa [trueCount] using h
        have h0:TM2.step controller (cfg (some .next) r [] (b::bs) (true::xs) acc [])=
          some (cfg (some .take) (some true) [] (b::bs) xs acc []):=by
          simp [TM2.step,TM2.stepAux,machine,cfg,owners]
          funext k;cases k <;> rfl
        have h1:TM2.step controller (cfg (some .take) (some true) [] (b::bs) xs acc [])=
          some (cfg (some .next) (some b) [] bs xs (b::acc) []):=by
          simp [TM2.step,TM2.stepAux,machine,cfg,owners]
          funext k;cases k <;> rfl
        obtain ⟨t,ht,hr⟩:=ih bs (b::acc) hcount (some b)
        exact ⟨1+1+t,by simp;omega,by simpa [fill,List.reverse_cons,List.append_assoc] using ticks_join (ticks_join (ticks_one h0) (ticks_one h1)) hr⟩
theorem reverseRun (bs occ:List Bool):
    Ticks (TM2.step controller) (bs.length+2)
      (cfg (some (.reverse .move)) none bs.reverse [] occ [] [])
      (cfg (some .next) none [] bs occ [] []):=by
  have h:=ReverseMove.encoded bs.reverse [] none
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at h
  have ha:Related (revLayout false) Phase.reverse (fun _=>.next)
      (ReverseMove.cfg (some .move) none bs.reverse []) (cfg (some (.reverse .move)) none bs.reverse [] occ [] []):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (revLayout false) Phase.reverse (fun _=>.next) ReverseMove.machine controller (fun _=>rfl) h ha
  have he:t=owners [] bs occ [] []:=by
    funext k
    have H (j:ReverseMove.Bank):t (revSlot false j)=ReverseMove.owners [] bs j:=by
      have hh:=congrFun hp j;change List.map id _=_ at hh;rw [List.map_id] at hh;exact hh
    cases k with
    | reversed=>exact H .word
    | choices=>exact H .out
    | _=>exact hf _ (by intro j;cases j <;> simp [revLayout,revSlot])
  rw [he] at ht;exact ht
theorem emitRun (xs:List Bool):
    Ticks (TM2.step controller) (xs.length+2)
      (cfg (some (.emit .move)) none [] [] [] xs.reverse [])
      (cfg (some .done) none [] [] [] [] xs):=by
  have h:=ReverseMove.encoded xs.reverse [] none
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at h
  have ha:Related (revLayout true) Phase.emit (fun _=>.done)
      (ReverseMove.cfg (some .move) none xs.reverse []) (cfg (some (.emit .move)) none [] [] [] xs.reverse []):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next (revLayout true) Phase.emit (fun _=>.done) ReverseMove.machine controller (fun _=>rfl) h ha
  have he:t=owners [] [] [] [] xs:=by
    funext k
    have H (j:ReverseMove.Bank):t (revSlot true j)=ReverseMove.owners [] xs j:=by
      have hh:=congrFun hp j;change List.map id _=_ at hh;rw [List.map_id] at hh;exact hh
    cases k with
    | acc=>exact H .word
    | out=>exact H .out
    | _=>exact hf _ (by intro j;cases j <;> simp [revLayout,revSlot])
  rw [he] at ht;exact ht
theorem encoded_selected {N:ℕ} (S:Finset (Fin N)) (bs:List Bool) (h:bs.length=S.card):
    ∃t≤4*N+6,Ticks (TM2.step controller) t
      (cfg (some (.reverse .move)) none bs.reverse [] (Bitmap.mask S) [] [])
      (cfg none none [] [] [] [] (Bitmap.mask (chosenColumns (S.sort (·≤·)) bs))):=by
  have h0:=reverseRun bs (Bitmap.mask S)
  obtain ⟨t,ht,h1⟩:=run_fill (Bitmap.mask S) bs [] (by rw [count_mask,h]) none
  simp only [List.append_nil,Bitmap.mask_length] at h1 ht
  rw [full_mask] at h1
  have h2:=emitRun (Bitmap.mask (chosenColumns (S.sort (·≤·)) bs))
  simp only [Bitmap.mask_length] at h2
  have h3:TM2.step controller (cfg (some .done) none [] [] [] [] (Bitmap.mask (chosenColumns (S.sort (·≤·)) bs)))=
    some (cfg none none [] [] [] [] (Bitmap.mask (chosenColumns (S.sort (·≤·)) bs))):=rfl
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join h0 h1) h2) (ticks_one h3)⟩
  have hc:S.card≤N:=by simpa using Finset.card_le_univ S
  omega
end SharpSparseBases.Algorithm.Binary.PivotSelectedColumns
