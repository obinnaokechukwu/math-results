module
public import SharpSparseBases.AlgorithmMachineFieldPacket

/-! Physical inverse serializer for the twelve-field raw score parser.
Each ready owner is consumed from field 11 down to field 0 and its
marked reversed word is prepended on the shared serial output. A
literal sign bit and job marker are finally prepended; no field copy
or whole-packet rendering is an atomic action. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FieldPacketWriter
open Turing ConditionalTM2 CountedStackCompiler
abbrev Bank:=FieldPacket.Bank
abbrev Alphabet:=FieldPacket.Alphabet
abbrev Reg:=Option Bool
inductive Phase | start (sign : Bool) (i : Fin 12) | word (sign : Bool) (i : Fin 12)
 | head (sign : Bool) | done
deriving DecidableEq, Repr, Fintype
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def prev (a : Bool) (i : Fin 12) : Phase:=
  if h:i.val=0 then .head a else .start a ⟨i.val-1,by omega⟩
def machine : Phase→Stmt
 | .start a i=>.push none (fun _=>false) (.goto fun _=>.word a i)
 | .word a i=>.pop (some i) (fun _ x=>x) (.branch Option.isSome
      (.push none (fun r=>r.getD false) (.push none (fun _=>true) (.goto fun _=>.word a i)))
      (.goto fun _=>prev a i))
 | .head a=>.push none (fun _=>a) (.push none (fun _=>true) (.goto fun _=>.done))
 | .done=>.halt
def cfg (p : Phase) (r : Reg) (fields : Fin 12→List Bool) (out : List Bool) : Cfg:=
  ⟨some p,r,FieldPacket.owners fields out⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
theorem word_step (a : Bool) (i : Fin 12) (fields : Fin 12→List Bool)
    (x : Bool) (xs out : List Bool) (r : Reg) (h : fields i=x::xs) :
    TM2.step machine (cfg (.word a i) r fields out)=
      some (cfg (.word a i) (some x) (Function.update fields i xs) (true::x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,FieldPacket.owners,h,Function.update]
  funext k
  cases k with
  | none=>rfl
  | some k=>by_cases hk:k=i <;> simp [FieldPacket.owners,hk,Function.update]

def pairs (xs : List Bool) : List Bool:=xs.flatMap fun x=>[true,x]
theorem field_eq (xs : List Bool) : CoeffLoad.bitField xs=pairs xs++[false] := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [CoeffLoad.bitField,pairs,ih]
theorem word_run (a : Bool) (i : Fin 12) (fields : Fin 12→List Bool) (xs out : List Bool) (r : Reg)
    (h : fields i=xs) :
    ∃ z,Ticks (TM2.step machine) xs.length (cfg (.word a i) r fields out)
      (cfg (.word a i) z (Function.update fields i []) (pairs xs.reverse++out)) := by
  induction xs generalizing fields out r with
  | nil=>
    rw [show Function.update fields i []=fields by rw [←h];simp]
    exact ⟨r,by simp [pairs];exact .nil _⟩
  | cons x xs ih=>
    have h₁:=word_step a i fields x xs out r h
    obtain ⟨z,h₂⟩:=ih (Function.update fields i xs) (true::x::out) (some x) (by simp)
    refine ⟨z,?_⟩
    simpa [Function.update_idem,pairs,List.reverse_cons,List.flatMap_append,List.append_assoc] using Ticks.cons h₁ h₂

set_option linter.unusedSimpArgs false in
theorem field_run (a : Bool) (i : Fin 12) (fields : Fin 12→List Bool) (out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) ((fields i).length+2)
      (cfg (.start a i) r fields out)
      (cfg (prev a i) none (Function.update fields i []) (CoeffLoad.bitField (fields i).reverse++out)) := by
  have h0 : TM2.step machine (cfg (.start a i) r fields out)=some (cfg (.word a i) r fields (false::out)) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,FieldPacket.owners,Function.update]
    funext k;cases k <;> rfl
  obtain ⟨z,h1⟩:=word_run a i fields (fields i) (false::out) r rfl
  have h2 : TM2.step machine (cfg (.word a i) z (Function.update fields i []) (pairs (fields i).reverse++false::out))=
      some (cfg (prev a i) none (Function.update fields i []) (pairs (fields i).reverse++false::out)) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,FieldPacket.owners,Function.update]
  have hfin:=ticks_join (ticks_one h0) (ticks_join h1 (ticks_one h2))
  simpa [field_eq,List.append_assoc,Nat.add_comm,Nat.add_left_comm] using hfin

def atIdx (i : ℕ) : Fin 12:=Fin.ofNat 12 i
def packetPrefix (fields : Fin 12→List Bool) (n : ℕ) : List Bool :=
  (List.range n).flatMap fun i=>CoeffLoad.bitField (fields (atIdx i)).reverse
def size (fields : Fin 12→List Bool) (n : ℕ) : ℕ :=
  ((List.range n).map fun i=>(fields (atIdx i)).length+2).sum
theorem atIdx_val (i : ℕ) (h : i<12) : (atIdx i).val=i := Nat.mod_eq_of_lt h
theorem idx_ne {i j : ℕ} (hi : i<12) (hj : j<12) (hne : i≠j) : atIdx i≠atIdx j := by
  intro h;apply hne;have hh:=congrArg Fin.val h;simpa [atIdx_val _ hi,atIdx_val _ hj] using hh
theorem prefix_succ (fields : Fin 12→List Bool) (n : ℕ) :
    packetPrefix fields (n+1)=packetPrefix fields n++CoeffLoad.bitField (fields (atIdx n)).reverse := by
  simp [packetPrefix,List.range_succ,List.flatMap_append]
theorem size_succ (fields : Fin 12→List Bool) (n : ℕ) :
    size fields (n+1)=size fields n+(fields (atIdx n)).length+2 := by
  simp [size,List.range_succ,List.map_append,List.sum_append];omega
theorem prefix_update (fields : Fin 12→List Bool) (n : ℕ) (h : n<12) :
    packetPrefix (Function.update fields (atIdx n) []) n=packetPrefix fields n := by
  unfold packetPrefix
  apply List.flatMap_congr
  intro i hi
  have hh : i<n:=List.mem_range.mp hi
  rw [Function.update_of_ne (idx_ne (by omega) h (by omega))]
theorem size_update (fields : Fin 12→List Bool) (n : ℕ) (h : n<12) :
    size (Function.update fields (atIdx n) []) n=size fields n := by
  unfold size
  congr 1
  apply List.map_congr_left
  intro i hi;have hh : i<n:=List.mem_range.mp hi
  rw [Function.update_of_ne (idx_ne (by omega) h (by omega))]

def cleared (fields : Fin 12→List Bool) (n : ℕ) : Fin 12→List Bool :=
  fun i=>if i.val<n then [] else fields i
theorem cleared_step (fields : Fin 12→List Bool) (n : ℕ) (h : n<12) :
    cleared (Function.update fields (atIdx n) []) n=cleared fields (n+1) := by
  funext i
  by_cases hi:i.val<n
  · simp [cleared,hi,show i.val<n+1 by omega]
  · by_cases he:i.val=n
    · have he' : i=atIdx n:=Fin.ext (by rwa [atIdx_val _ h])
      simp [cleared,he',atIdx_val _ h]
    · have hne:i≠atIdx n:=by intro eq;apply he;rw [eq,atIdx_val _ h]
      simp [cleared,hi,show ¬i.val<n+1 by omega,Function.update_of_ne hne]

theorem emit_prefix (a : Bool) (n : ℕ) (hn : n<12) (fields : Fin 12→List Bool) (out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (size fields (n+1))
      (cfg (.start a (atIdx n)) r fields out)
      (cfg (.head a) none (cleared fields (n+1)) (packetPrefix fields (n+1)++out)) := by
  induction n generalizing fields out r with
  | zero=>
    have h:=field_run a (atIdx 0) fields out r
    have hc:=cleared_step fields 0 (by decide)
    have h0 : cleared (Function.update fields (atIdx 0) []) 0=Function.update fields (atIdx 0) [] := by funext i; simp [cleared]
    have hc' : Function.update fields (atIdx 0) []=cleared fields 1 := h0.symm.trans hc
    rw [hc'] at h
    have hp : prev a (atIdx 0)=.head a:=rfl
    rw [hp] at h
    simpa [size,packetPrefix] using h
  | succ n ih=>
    have h:=field_run a (atIdx (n+1)) fields out r
    have hn':n<12:=by omega
    have hp:prev a (atIdx (n+1))=.start a (atIdx n):=by
      unfold prev
      have hneq : (atIdx (n+1)).val≠0:=by rw [atIdx_val _ hn];omega
      simp only [hneq,dite_false]
      congr 1
      apply Fin.ext
      simp [atIdx_val _ hn,atIdx_val _ hn']
    rw [hp] at h
    have h2:=ih hn' (Function.update fields (atIdx (n+1)) []) (CoeffLoad.bitField (fields (atIdx (n+1))).reverse++out) none
    rw [prefix_update _ _ hn,size_update _ _ hn,cleared_step _ _ hn] at h2
    rw [prefix_succ fields (n+1),size_succ fields (n+1)]
    simpa [List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ticks_join h h2

def input (a : Bool) (fields : Fin 12→List Bool) (out : List Bool) : Cfg:=cfg (.start a 11) none fields out
def output (a : Bool) (fields : Fin 12→List Bool) (out : List Bool) : Cfg:=
  ⟨none,none,FieldPacket.owners (fun _=>[]) (true::a::(FieldPacket.wire fields++out))⟩
theorem prefix_all (fields : Fin 12→List Bool) : packetPrefix fields 12=FieldPacket.wire fields := by
  unfold packetPrefix FieldPacket.wire
  rw [List.flatMap_def]
  congr 1


set_option linter.unusedSimpArgs false in
theorem encoded_job (a : Bool) (fields : Fin 12→List Bool) (out : List Bool) :
    Ticks (TM2.step machine) (size fields 12+2) (input a fields out) (output a fields out) := by
  have h:=emit_prefix a 11 (by decide) fields out none
  have hc:cleared fields 12=fun _=>[]:=by funext i;simp [cleared,i.isLt]
  rw [hc,prefix_all] at h
  have h1 : TM2.step machine (cfg (.head a) none (fun _=>[]) (FieldPacket.wire fields++out))=
     some (cfg .done none (fun _=>[]) (true::a::(FieldPacket.wire fields++out))) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,FieldPacket.owners,Function.update]
    funext k;cases k <;> rfl
  have h2 : TM2.step machine (cfg .done none (fun _=>[]) (true::a::(FieldPacket.wire fields++out)))=
     some (output a fields out):=rfl
  have hfin:=ticks_join (ticks_join h (ticks_one h1)) (ticks_one h2)
  exact hfin

end SharpSparseBases.Algorithm.Binary.FieldPacketWriter
