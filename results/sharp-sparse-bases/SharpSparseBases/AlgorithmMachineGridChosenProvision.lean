module
public import SharpSparseBases.AlgorithmMachineGridPrepChoose
public import SharpSparseBases.AlgorithmMachineGridProvisionJoin
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridChosenProvision
open Turing ConditionalTM2 StackLinker GridSlotsLoop GridDynamicOwners GridSharedScore
abbrev Bank (d a:ℕ):=GridPrep.Bank d a ⊕ GridProvisionJoin.Bank d
abbrev Alphabet {d a:ℕ} (_:Bank d a):=Bool
def radial {d a:ℕ} (i:Fin (d+2)):GridPrep.Bank d a:=
  .inl (.inl (.inl (.inl (.inl (.radix i)))))
def dense {d a:ℕ}:GridPrep.Bank d a:=
  .inl (.inl (.inl (.inl (.inl .data))))
def rank {d a:ℕ} (i:Fin d):GridPrep.Bank d a:=.inl (.inr (.result i))
def middle {d:ℕ} (i:Fin (d+2)) : Option (Fin d):=
  if h:0 < i.val ∧ i.val < d+1 then some ⟨i.val-1,by omega⟩ else none
def middleIndex {d:ℕ} (i:Fin d):Fin (d+2):=⟨i.val+1,by omega⟩
theorem middle_middleIndex {d:ℕ} (i:Fin d):middle (middleIndex i)=some i:=by
  simp [middle,middleIndex]
theorem middle_eq {d:ℕ} {i:Fin (d+2)} {j:Fin d} (h:middle i=some j):middleIndex j=i:=by
  unfold middle at h
  split at h
  · have e:=Option.some.inj h; apply Fin.ext
    have he:=congrArg Fin.val e; simp [middleIndex] at *;omega
  · contradiction
def slot {d a:ℕ}:GridProvisionJoin.Bank d→Bank d a
  | .prep (.axis (.size i))=>.inl (radial i)
  | .prep (.axis (.axis i))=>match middle i with
      | some j=>.inl (rank j)
      | none=>.inr (.prep (.axis (.axis i)))
  | .prep .dense=>.inl dense
  | k=>.inr k
def unslot {d a:ℕ}:Bank d a→GridProvisionJoin.Bank d
  | .inl (.inl (.inl (.inl (.inl (.inl (.radix i))))))=>.prep (.axis (.size i))
  | .inl (.inl (.inr (.result i)))=>.prep (.axis (.axis (middleIndex i)))
  | .inl (.inl (.inl (.inl (.inl (.inl .data)))))=>.prep .dense
  | .inr k=>k
  | _=>.prep .targets
theorem left_inverse {d a:ℕ}:Function.LeftInverse (unslot (d:=d) (a:=a)) slot:=by
  intro k
  cases k with
  | grid k=>rfl
  | prep k=>cases k with
    | axis k=>cases k with
      | axis i=>simp only [slot];split
                · rename_i j hj;exact congrArg (fun j=>GridProvisionJoin.Bank.prep (.axis (.axis j))) (middle_eq hj)
                · rfl
      | _=>rfl
    | _=>rfl
def layout (d a:ℕ):Layout (GridProvisionJoin.Alphabet (d:=d)) (Alphabet (d:=d) (a:=a)):=⟨⟨slot,left_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def extWords {d:ℕ} (C T:ℕ) (inc:List Bool):GridProvisionJoin.Bank d→List Bool
 | .prep .targets=>GridProvision.tokens C
 | .prep .quota=>GridProvision.tokens T
 | .prep .incidence=>inc
 | _=>[]
def owners {d a:ℕ} (s:GridPrep.Bank d a→List Bool) (C T:ℕ) (inc:List Bool):Bank d a→List Bool
 | .inl k=>s k
 | .inr k=>extWords C T inc k
theorem middle_none_edge {d:ℕ} (i:Fin (d+2)):middle i=none ↔ GridAxisPrepare.edge i=true:=by
  unfold middle GridAxisPrepare.edge
  rw [decide_eq_true_eq]
  by_cases h : 0 < i.val ∧ i.val < d+1
  · rw [dite_eq_left h];constructor
    · intro ha;contradiction
    · intro ha;omega
  · rw [dite_eq_right h];constructor
    · intro _;omega
    · intro _;rfl
theorem middle_some_edge {d:ℕ} {i:Fin (d+2)} {j:Fin d} (h:middle i=some j):GridAxisPrepare.edge i=false:=by
  cases he:GridAxisPrepare.edge i
  · rfl
  · rw [←middle_none_edge] at he;rw [he] at h;contradiction
theorem project_ready {d a:ℕ} (s:GridPrep.Bank d a→List Bool) (ss:Fin (d+2)→ℕ)
    (axes:Fin (d+2)→List ℕ) (C T:ℕ) (inc data:List Bool)
    (hs:∀i,s (radial i)=GridAxisPrepare.tokens (ss i))
    (ha:∀j,s (rank j)=UnaryRecordLookup.wire (axes (middleIndex j)))
    (hd:s dense=data):
    project (layout d a) (owners s C T inc)=GridProvisionJoin.owners (GridProvision.inputOwners ss axes C T inc data):=by
  funext k
  change ((owners s C T inc) (slot k)).map id=_
  rw [List.map_id]
  cases k with
  | grid k=>rfl
  | prep k=>cases k with
    | axis k=>cases k with
      | size i=>exact hs i
      | axis i=>
        change (owners s C T inc (slot (.prep (.axis (.axis i)))))=GridAxisPrepare.inWires axes i
        simp only [slot]
        split
        · rename_i j hj
          rw [GridAxisPrepare.inWires,middle_some_edge hj]
          simp only [Bool.false_eq_true,ite_false,owners]
          rw [ha,middle_eq hj]
        · rename_i hm
          rw [GridAxisPrepare.inWires,(middle_none_edge i).mp hm];rfl
      | _=>rfl
    | dense=>exact hd
    | _=>rfl
inductive Phase (d a:ℕ)
 | choose (p:GridPrep.Phase d a)
 | proj (p:GridProvisionJoin.Phase d)
 | done
def chooseLayout (d a:ℕ):Layout (GridPrep.Alphabet (d:=d) (a:=a)) (Alphabet (d:=d) (a:=a)):=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def start (d:ℕ):GridProvisionJoin.Phase d:=.prep (.axis (.select ⟨0,by omega⟩))
noncomputable def machine (d a:ℕ) (ha:0<a):Phase d a→TM2.Stmt (Alphabet (d:=d) (a:=a)) (Phase d a) (Option Bool)
 | .choose p=>relocate (chooseLayout d a) .choose (fun _=>.proj (start d)) (GridPrep.machine d a ha p)
 | .proj p=>relocate (layout d a) .proj (fun _=>.done) (GridProvisionJoin.machine d p)
 | .done=>.halt
theorem choose_then_project {d a:ℕ} (ha:0<a) (p:GridPrep.Phase d a) (s z:GridPrep.Bank d a→List Bool)
    (C T:ℕ) (inc:List Bool) (n m:ℕ)
    (hc:Ticks (TM2.step (GridPrep.machine d a ha)) n ⟨some p,none,s⟩ ⟨none,none,z⟩)
    (q:GridProvisionJoin.Bank d→List Bool)
    (hview:project (layout d a) (owners z C T inc)=q)
    (out:GridProvisionJoin.Cfg d)
    (hp:Ticks (TM2.step (GridProvisionJoin.machine d)) m ⟨some (start d),none,q⟩ out)
    (hl:out.l=none) (hr:out.var=none):
    ∃ result, Ticks (TM2.step (machine d a ha)) (n+m+1)
      ⟨some (.choose p),none,owners s C T inc⟩ ⟨none,none,result⟩ ∧
      project (layout d a) result=out.stk ∧
      ∀ k,(∀ j,k≠(layout d a).slot j)→ result k=owners z C T inc k:=by
  have hrel:Related (chooseLayout d a) Phase.choose (fun _=>.proj (start d))
      (⟨some p,none,s⟩:TM2.Cfg (GridPrep.Alphabet (d:=d) (a:=a)) (GridPrep.Phase d a) (Option Bool))
      ⟨some (.choose p),none,owners s C T inc⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (s k).map id=_;simp
  obtain ⟨z',ht,hget,hframe⟩:=halt_to_next (chooseLayout d a) Phase.choose
    (fun _=>.proj (start d)) (GridPrep.machine d a ha) (machine d a ha) (fun _=>rfl) hc hrel
  have hz:z'=owners z C T inc:=by
    funext k
    cases k with
    | inl k=>have h:=congrFun hget k;change (z' (.inl k)).map id=z k at h;simpa [owners] using h
    | inr k=>exact hframe _ (by intro j; simp [chooseLayout])
  subst z'
  have hrel':Related (layout d a) (Phase.proj (a:=a)) (fun _=>.done)
      (⟨some (start d),none,q⟩:GridProvisionJoin.Cfg d) ⟨some (.proj (start d)),none,owners z C T inc⟩:=⟨rfl,rfl,hview⟩
  have he:out=⟨none,none,out.stk⟩:=by cases out;simp_all
  rw [he] at hp
  obtain ⟨r,ht',hget',hf'⟩:=halt_to_next (layout d a) Phase.proj (fun _=>.done)
    (GridProvisionJoin.machine d) (machine d a ha) (fun _=>rfl) hp hrel'
  have hend:TM2.step (machine d a ha) ⟨some .done,none,r⟩=some ⟨none,none,r⟩:=rfl
  exact ⟨r,ticks_join (ticks_join ht ht') (ticks_one hend),hget',hf'⟩
open SharpSparseBases.Algorithm WeightedGreedy GridChosenSource GridJobs GridPrep GridSlotsLoop GridCandidateMaster GridOnline GridSupportLookup
variable {d a R N C:ℕ} {b z:Fin d→ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem size_rad (rz:∀i,Z i≃Fin (z i)):
    sizes rz (R:=R) (N:=N)=LocalGridLookup.rad d R N z:=by
  apply List.ofFn_injective
  rw [LocalGridLookup.rad_list]
  change List.ofFn (List.length ∘ labels rz (R:=R) (N:=N))=_
  rw [←List.map_ofFn,labels,List.ofFn_cons,GridChosenSource.ofFn_snoc]
  simp [LocalGridMembership.dims,List.map_ofFn,Function.comp_def]
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem chosen_middle (rz:∀i,Z i≃Fin (z i)) (g:GridDraw Z b) (i:Fin d):
    chosen rz g (R:=R) (N:=N) (middleIndex i)=List.ofFn (fun j:Fin (b i)=>(rz i (g i j)).val):=by
  have h:middleIndex i=Fin.succ (Fin.castSucc i):=rfl
  rw [h]
  simp [chosen]
theorem decoded_ready (L:Limits b z R N a) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (rz:∀i,Z i≃Fin (z i)) (s:Packed Z b) (g:GridDraw Z b) (T:ℕ) (inc:List Bool):
    let ranks:=fun i=>UnaryRecordLookup.wire (List.ofFn fun j:Fin (b i)=>(rz i (g i j)).val)
    let S:=GridInitCommand.owners (decodedFrame (stateWords L F rz s 0) b ranks d)
    project (layout d a) (owners S C T inc)=GridProvisionJoin.owners
      (GridProvision.inputOwners (sizes rz (R:=R) (N:=N)) (chosen rz g (R:=R) (N:=N)) C T inc
        (LocalDense.table (classPredicate rz F) (List.ofFn (sizes rz (R:=R) (N:=N))))) :=by
  intro ranks S
  apply project_ready
  · intro i; rw [size_rad]
    rfl
  · intro j
    rw [chosen_middle]
    change (if j.val < d then ranks j else [])=_
    simp only [j.isLt,ite_true];rfl
  · rw [size_rad]
    rfl
end SharpSparseBases.Algorithm.Binary.GridChosenProvision
