module
public import SharpSparseBases.AlgorithmMachineAddressTerm

/-! Fixed physical post-term scratch inventory. Table, queue and already
emitted output are not in the inventory. Every retired stack symbol is
popped; each empty stack costs an explicit transition. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressQueueDrain
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

abbrev Bank := Option AddressTerm.Bank
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
inductive Phase | clear (i : Fin 10) | done deriving DecidableEq, Repr, Fintype
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def slot (i : Fin 10) : Bank :=
  some (![.raw,.difference,.scan .query,.scan .stride,.scan .saved,.scan .qwork,
    .scan .swork,.scan .offset,.multiplier,.packetRev] i)

def next (i : Fin 10) : Phase :=
  if h : i.val+1<10 then .clear ⟨i.val+1,h⟩ else .done

def machine : Phase→Stmt
  | .clear i=>.pop (slot i) (fun _ x=>x) (.goto fun r=>if r.isSome then .clear i else next i)
  | .done=>.halt

def active (p : Phase) (r : Reg) (s : Bank→List Bool) : Cfg := ⟨some p,r,s⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤1 := by cases p <;> decide +revert

private theorem popStep (i : Fin 10) (s : Bank→List Bool) (x : Bool) (xs : List Bool) (r : Reg)
    (h : s (slot i)=x::xs) :
    TM2.step machine (active (.clear i) r s)=
      some (active (.clear i) (some x) (Function.update s (slot i) xs)) := by
  simp [TM2.step,TM2.stepAux,machine,active,h]

private theorem popEnd (i : Fin 10) (s : Bank→List Bool) (r : Reg) (h : s (slot i)=[]) :
    TM2.step machine (active (.clear i) r s)=some (active (next i) none s) := by
  simp [TM2.step,TM2.stepAux,machine,active,h]

theorem clear_one (i : Fin 10) (s : Bank→List Bool) (r : Reg) :
    Ticks (TM2.step machine) ((s (slot i)).length+1) (active (.clear i) r s)
      (active (next i) none (Function.update s (slot i) [])) := by
  generalize hL : s (slot i)=L
  induction L generalizing s r with
  | nil=>
    have hs : Function.update s (slot i) []=s := by
      funext k;by_cases hk:k=slot i
      · subst k;simp [hL]
      · simp [Function.update_of_ne hk]
    rw [hs]
    exact ticks_one (popEnd i s r hL)
  | cons x xs ih=>
    have h₁:=popStep i s x xs r hL
    have h₂:=ih (Function.update s (slot i) xs) (some x) (by simp)
    simpa [Function.update_idem] using Ticks.cons h₁ h₂

def cleared (s : Bank→List Bool) (n : ℕ) : Bank→List Bool :=
  fun k=>if ∃ i : Fin 10, i.val<n ∧ slot i=k then [] else s k

theorem cleared_zero (s : Bank→List Bool) : cleared s 0=s := by
  funext k; simp [cleared]

theorem clear_next (s : Bank→List Bool) (i : Fin 10) :
    Function.update (cleared s i.val) (slot i) []=cleared s (i.val+1) := by
  funext k
  by_cases hk:k=slot i
  · subst k
    rw [Function.update_self]
    unfold cleared
    rw [ite_eq_left ⟨i,by omega,rfl⟩]
  · rw [Function.update_of_ne hk]
    unfold cleared
    congr 1
    apply propext
    constructor
    · rintro ⟨j,hj,he⟩;exact ⟨j,by omega,he⟩
    · rintro ⟨j,hj,he⟩
      refine ⟨j,?_ ,he⟩
      have hne : j.val≠i.val := by
        intro hv
        have hie : j=i:=Fin.ext hv
        exact hk (he.symm.trans (congrArg slot hie))
      omega

theorem clear_all (s : Bank→List Bool) (r : Reg) (N : ℕ) (hs : Bounded s N) :
    ∃ n≤10*(N+1)+1,Ticks (TM2.step machine) n (active (.clear 0) r s)
      ⟨none,none,cleared s 10⟩ := by
  have hstep : ∀ i : Fin 10, ∀ r : Reg,
      ∃ n≤(10-i.val)*(N+1),Ticks (TM2.step machine) n
        (active (.clear i) r (cleared s i.val)) (active .done none (cleared s 10)) := by
    have hlen : ∀ (i : Fin 10) k,(cleared s i.val k).length≤N := by
      intro i k; unfold cleared; split
      · simp
      · exact hs k
    intro i
    induction i using Fin.reverseInduction with
    | last =>
      intro r
      have h:=clear_one (Fin.last 9) (cleared s (Fin.last 9).val) r
      rw [clear_next] at h
      refine ⟨(cleared s 9 (slot (Fin.last 9))).length+1,?_,?_⟩
      · have hb:=hlen (Fin.last 9) (slot (Fin.last 9))
        change (cleared s 9 (slot (Fin.last 9))).length≤N at hb
        change _≤1*(N+1);omega
      · simpa [next] using h
    | cast i ih =>
      intro r
      have h:=clear_one i.castSucc (cleared s i.castSucc.val) r
      rw [clear_next] at h
      have hn : next i.castSucc=.clear i.succ := by
        have hi : i.val+1<10 := by omega
        simp [next,Fin.succ,Fin.castSucc,hi]
      rw [hn] at h
      obtain ⟨m,hm,ht⟩:=ih none
      have hh:=ticks_join h ht
      refine ⟨_,?_ ,hh⟩
      have hb := hlen i.castSucc (slot i.castSucc)
      simp only [Fin.val_castSucc,Fin.val_succ] at hb hm ⊢
      have he : 10-i.val=(10-(i.val+1))+1 := by omega
      rw [he,Nat.add_mul,Nat.one_mul]
      omega
  obtain ⟨n,hn,ht⟩:=hstep 0 r
  have hh : TM2.step machine (active .done none (cleared s 10))=some ⟨none,none,cleared s 10⟩:=rfl
  change Ticks (TM2.step machine) n (active (.clear 0) r (cleared s 0)) (active .done none (cleared s 10)) at ht
  rw [cleared_zero] at ht
  exact ⟨n+1,by simpa using Nat.add_le_add_right hn 1,ticks_join ht (ticks_one hh)⟩

theorem cleared_table (s : Bank→List Bool) : cleared s 10 (some (.scan .table))=s (some (.scan .table)) := by
  unfold cleared
  rw [ite_eq_right]
  intro ⟨i,_,hi⟩;fin_cases i <;> contradiction

theorem cleared_stream (s : Bank→List Bool) : cleared s 10 (some .stream)=s (some .stream) := by
  unfold cleared
  rw [ite_eq_right]
  intro ⟨i,_,hi⟩;fin_cases i <;> contradiction

theorem cleared_queue (s : Bank→List Bool) : cleared s 10 none=s none := by simp [cleared,slot]


theorem cleared_owners (s : Bank→List Bool) :
    cleared s 10 = fun k=>match k with
      | none=>s none
      | some (.scan .table)=>s (some (.scan .table))
      | some .stream=>s (some .stream)
      | _=>[] := by
  funext k
  cases k with
  | none=>exact cleared_queue s
  | some k=>cases k with
    | scan j =>
      cases j
      · exact cleared_table s
      all_goals
        unfold cleared
        rw [ite_eq_left (by decide)]
    | stream=>exact cleared_stream s
    | raw | difference | multiplier | packetRev =>
      unfold cleared
      rw [ite_eq_left (by decide)]

end SharpSparseBases.Algorithm.Binary.AddressQueueDrain
