module
public import SharpSparseBases.AlgorithmMachineLocalRoutedAtom
public import SharpSparseBases.AlgorithmMachineLocalUnaryInvariant
public import SharpSparseBases.AlgorithmMachineLocalAtomPrice
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalAtomLoop
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open LocalOdometer (State iterate initialState overflow capacity Canonical)

inductive Extra (L:ℕ) | hi (j:Fin L) | num | den deriving DecidableEq, Fintype, Repr
abbrev Bank (L C J K:ℕ):=LocalRoutedAtom.Bank (L+C) J K ⊕ Extra L
inductive Phase (L J K:ℕ)
  | atom (q:LocalRoutedAtom.Phase J K) | count (bit:Bool)
  | advance (q:LocalOdometer.Phase L) | after (wrap:Bool) | done
deriving DecidableEq, Fintype, Repr
abbrev Alphabet {L C J K:ℕ} (_:Bank L C J K):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt (L C J K:ℕ):=TM2.Stmt (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) (Phase L J K) Reg
abbrev Cfg (L C J K:ℕ):=TM2.Cfg (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) (Phase L J K) Reg
abbrev tokens:=LocalUnaryAddress.tokens

def atomLayout (L C J K:ℕ):Layout (LocalRoutedAtom.Alphabet (S:=L+C) (J:=J) (K:=K))
    (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) where
  slot:=⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩
  symbols:=fun _=>Equiv.refl Bool

def odSlot {L C J K:ℕ}:LocalOdometer.Bank L→Bank L C J K
  | .lo j=>.inl (.inl (.source (Fin.castAdd C j)))
  | .hi j=>.inr (.hi j)

def odLayout (L C J K:ℕ):Layout (LocalOdometer.Alphabet (K:=L))
    (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) where
  slot:=⟨odSlot,by intro x y h;cases x <;> cases y <;> simp_all [odSlot]⟩
  symbols:=fun _=>Equiv.refl Bool

def startAtom (J K:ℕ):LocalRoutedAtom.Phase J K:=.route (LocalRouteCopy.firstPhase (J*K))

def machine {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool):Phase L J K→Stmt L C J K
  | .atom q=>relocate (atomLayout L C J K) .atom (fun r=>.count (r.getD false)) (LocalRoutedAtom.machine hj hk route flag q)
  | .count true=>.push (.inr .den) (fun _=>false) (.push (.inr .num) (fun _=>false)
      (.load (fun _=>none) (.goto fun _=>.advance (LocalOdometer.firstPhase L))))
  | .count false=>.push (.inr .den) (fun _=>false)
      (.load (fun _=>none) (.goto fun _=>.advance (LocalOdometer.firstPhase L)))
  | .advance q=>relocate (odLayout L C J K) .advance (fun r=>.after (r.getD true)) (LocalOdometer.machine q)
  | .after true=>.load (fun _=>none) (.goto fun _=>.done)
  | .after false=>.load (fun _=>none) (.goto fun _=>.atom (startAtom J K))
  | .done=>.halt

def values {L C:ℕ} (s:State L) (constants:Fin C→ℕ):Fin (L+C)→ℕ :=
  Fin.addCases (fun i=>(s.1 i).length) constants

def owners {L C J K:ℕ} (s:State L) (constants:Fin C→ℕ) (rad:Fin K→ℕ)
    (data:List Bool) (num den:ℕ):Bank L C J K→List Bool
  | .inl k=>LocalRoutedAtom.owners (fun j=>tokens (values s constants j)) (fun _=>[]) rad data k
  | .inr (.hi j)=>s.2 j
  | .inr .num=>tokens num
  | .inr .den=>tokens den

def cfg {L C J K:ℕ} (q:Option (Phase L J K)) (v:Reg) (s:State L) (constants:Fin C→ℕ)
    (rad:Fin K→ℕ) (data:List Bool) (num den:ℕ):Cfg L C J K:=
  ⟨q,v,owners (J:=J) s constants rad data num den⟩

theorem stack_calls {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (q:Phase L J K):stackCalls (machine hj hk route flag q)≤4:=by
  cases q with
  | atom q=>simp only [machine,relocate_calls];exact LocalRoutedAtom.stack_calls hj hk route flag q
  | count b=>cases b <;> simp [machine,stackCalls]
  | advance q=>simp only [machine,relocate_calls];exact (LocalOdometer.stack_calls q).trans (by decide)
  | after b=>cases b <;> simp [machine,stackCalls]
  | done=>simp [machine,stackCalls]

def bitAt {L C J K:ℕ} (hj:0<J) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (s:State L) (constants:Fin C→ℕ) (P:List ℕ→Bool):Bool:=
  LocalConjunction.andFrom ⟨0,hj⟩ flag (fun j=>P (List.ofFn (LocalRoutedAtom.routed route (values s constants) j)))

theorem atom_run {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (s:State L) (constants:Fin C→ℕ) (rad:Fin K→ℕ) (P:List ℕ→Bool) (num den:ℕ)
    (h:∀j,LocalDense.Valid (List.ofFn rad) (List.ofFn (LocalRoutedAtom.routed route (values s constants) j))):
    let data:=LocalDense.table P (List.ofFn rad)
    let bit:=bitAt hj route flag s constants P
    Ticks (TM2.step (machine hj hk route flag)) (LocalRoutedAtom.clock hj hk route (values s constants) rad)
      (cfg (some (.atom (startAtom J K))) none s constants rad data num den)
      (cfg (some (.count bit)) (some bit) s constants rad data num den) := by
  dsimp only
  let data:=LocalDense.table P (List.ofFn rad)
  let bit:=bitAt hj route flag s constants P
  let src:=fun j=>tokens (values s constants j)
  have hc:=LocalRoutedAtom.encoded_atom hj hk route flag (values s constants) rad P h
  dsimp only at hc
  have hb:Related (atomLayout L C J K) .atom (fun r=>.count (r.getD false))
      (LocalRoutedAtom.cfg (some (startAtom J K)) none src (fun _=>[]) rad data)
      (cfg (some (.atom (startAtom J K))) none s constants rad data num den):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (LocalRoutedAtom.owners src (fun _=>[]) rad data k).map id=LocalRoutedAtom.owners src (fun _=>[]) rad data k
    simp
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (atomLayout L C J K) .atom (fun r=>.count (r.getD false))
      (LocalRoutedAtom.machine hj hk route flag) (machine hj hk route flag) (fun _=>rfl) hc hb
  have he:z=cfg (some (.count bit)) (some bit) s constants rad data num den:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.count bit) at hq
    change r=some bit at hr
    subst q;subst r
    congr 1
    funext k
    cases k with
    | inl k=>
      have hh:=congrFun hproj k
      simp [project,atomLayout,LocalRoutedAtom.cfg] at hh
      exact hh
    | inr k=>exact hf (.inr k) (fun _=>by simp [atomLayout])
  exact he ▸ hz

def bitNat (b:Bool):ℕ:=if b then 1 else 0

theorem count_step {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag bit:Bool)
    (s:State L) (constants:Fin C→ℕ) (rad:Fin K→ℕ) (data:List Bool) (num den:ℕ):
    TM2.step (machine hj hk route flag) (cfg (some (.count bit)) (some bit) s constants rad data num den)=
      some (cfg (some (.advance (LocalOdometer.firstPhase L))) none s constants rad data (num+bitNat bit) (den+1)) := by
  cases bit <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,bitNat,tokens,LocalUnaryAddress.tokens,Function.update]
  all_goals funext k;cases k with
  | inl k=>rfl
  | inr k=>cases k <;> rfl

theorem advance_run {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (r:Fin L→ℕ) (hr:∀i,0<r i) (U n:ℕ) (hU:∀i,r i≤U)
    (constants:Fin C→ℕ) (rad:Fin K→ℕ) (data:List Bool) (num den:ℕ):
    let s:=iterate (initialState r) n
    let z:=iterate (initialState r) (n+1)
    ∃ t≤L*(U+2)+1,Ticks (TM2.step (machine hj hk route flag)) t
      (cfg (some (.advance (LocalOdometer.firstPhase L))) none s constants rad data num den)
      (cfg (some (.after (overflow s))) (some (overflow s)) z constants rad data num den) := by
  dsimp only
  let s:=iterate (initialState r) n
  let z:=iterate (initialState r) (n+1)
  obtain ⟨t,ht,hc⟩:=LocalOdometer.actual_iterate_step r hr U n hU none
  have hs:=LocalOdometer.iterate_canonical r n
  have hz:=LocalOdometer.iterate_canonical r (n+1)
  have hb:Related (odLayout L C J K) .advance (fun r=>.after (r.getD true))
      (LocalOdometer.cfg (LocalOdometer.firstPhase L) none s.1 s.2)
      (cfg (some (.advance (LocalOdometer.firstPhase L))) none s constants rad data num den):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | lo j=>
      have hh:tokens (s.1 j).length=s.1 j:=(hs j).1.symm
      simpa [project,odLayout,odSlot,cfg,owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,values,LocalOdometer.cfg,LocalOdometer.owners] using hh
    | hi j=>simp [project,odLayout,odSlot,cfg,owners,LocalOdometer.cfg,LocalOdometer.owners]
  obtain ⟨o,ho,hor,hf⟩:=relocate_run (odLayout L C J K) .advance (fun r=>.after (r.getD true))
      LocalOdometer.machine (machine hj hk route flag) (fun _=>rfl) hc hb
  have he:o=cfg (some (.after (overflow s))) (some (overflow s)) z constants rad data num den:=by
    rcases o with ⟨q,v,st⟩
    obtain ⟨hq,hv,hproj⟩:=hor
    change q=some (.after (overflow s)) at hq
    change v=some (overflow s) at hv
    subst q;subst v
    congr 1
    funext k
    have hslots (c:LocalOdometer.Bank L):st (odSlot (C:=C) (J:=J) (K:=K) c)=LocalOdometer.owners z.1 z.2 c:=by
      have hh:=congrFun hproj c
      simp [project,odLayout,LocalOdometer.haltCfg] at hh
      exact hh
    cases k with
    | inr k=>
      cases k with
      | hi j=>exact hslots (.hi j)
      | num=>exact hf (.inr .num) (by intro c;cases c <;> simp [odLayout,odSlot])
      | den=>exact hf (.inr .den) (by intro c;cases c <;> simp [odLayout,odSlot])
    | inl k=>
      cases k with
      | inr k=>
        have hh:=hf (.inl (.inr k)) (by intro c;cases c <;> simp [odLayout,odSlot])
        cases k <;> exact hh
      | inl k=>
        cases k with
        | dest k=>exact hf (.inl (.inl (.dest k))) (by intro c;cases c <;> simp [odLayout,odSlot])
        | work=>exact hf (.inl (.inl .work)) (by intro c;cases c <;> simp [odLayout,odSlot])
        | source j=>
          refine Fin.addCases (m:=L) (n:=C) ?_ ?_ j
          · intro i
            have hh:=hslots (.lo i)
            rw [LocalOdometer.owners] at hh
            simpa [odSlot,owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,values,tokens,LocalUnaryAddress.tokens,z] using hh.trans (hz i).1
          · intro i
            have hh:=hf (.inl (.inl (.source (Fin.natAdd L i)))) (by
              intro c
              cases c with
              | lo j=>simp [odLayout,odSlot];intro he;have hval:=congrArg Fin.val he; simp at hval; omega
              | hi j=>simp [odLayout,odSlot])
            simpa [cfg,owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,values] using hh
  exact ⟨t,ht,he ▸ ho⟩

def stepBound (L J K U:ℕ):ℕ:=LocalRoutedAtom.clockBound J K U+L*(U+2)+3

theorem after_step {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag wrap:Bool)
    (s:State L) (constants:Fin C→ℕ) (rad:Fin K→ℕ) (data:List Bool) (num den:ℕ):
    TM2.step (machine hj hk route flag) (cfg (some (.after wrap)) (some wrap) s constants rad data num den)=
      some (cfg (some (if wrap then .done else .atom (startAtom J K))) none s constants rad data num den):=by
  cases wrap <;> rfl

theorem encoded_stage {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (r:Fin L→ℕ) (hr:∀i,0<r i) (U n:ℕ) (hU:∀i,r i≤U)
    (constants:Fin C→ℕ) (rad:Fin K→ℕ) (P:List ℕ→Bool) (num den:ℕ)
    (hC:∀i,constants i≤U) (hR:∀i,rad i≤U)
    (hvalid:∀j,LocalDense.Valid (List.ofFn rad)
      (List.ofFn (LocalRoutedAtom.routed route (values (iterate (initialState r) n) constants) j))):
    let s:=iterate (initialState r) n
    let z:=iterate (initialState r) (n+1)
    let bit:=bitAt hj route flag s constants P
    let data:=LocalDense.table P (List.ofFn rad)
    ∃ t≤stepBound L J K U,Ticks (TM2.step (machine hj hk route flag)) t
      (cfg (some (.atom (startAtom J K))) none s constants rad data num den)
      (cfg (some (if overflow s then .done else .atom (startAtom J K))) none z constants rad data (num+bitNat bit) (den+1)) := by
  dsimp only
  let s:=iterate (initialState r) n
  let z:=iterate (initialState r) (n+1)
  let bit:=bitAt hj route flag s constants P
  let data:=LocalDense.table P (List.ofFn rad)
  have h₁:=atom_run hj hk route flag s constants rad P num den hvalid
  have h₂:=ticks_one (count_step hj hk route flag bit s constants rad data num den)
  obtain ⟨t,ht,h₃⟩:=advance_run hj hk route flag r hr U n hU constants rad data (num+bitNat bit) (den+1)
  have h₄:=ticks_one (after_step hj hk route flag (overflow s) z constants rad data (num+bitNat bit) (den+1))
  have hval:∀i,values s constants i≤U:=by
    intro i
    refine Fin.addCases (m:=L) (n:=C) ?_ ?_ i
    · intro j
      simp only [values,Fin.addCases_left]
      have he:=LocalOdometer.iterate_radix (initialState r) n j
      rw [LocalOdometer.initial_radix r hr] at he
      unfold LocalOdometer.radix at he
      have:=hU j
      dsimp [s]
      omega
    · intro j;simpa [values] using hC j
  have hprice:=LocalRoutedAtom.clock_bound hj hk route (values s constants) rad U hval hR hvalid
  refine ⟨LocalRoutedAtom.clock hj hk route (values s constants) rad+1+t+1,?_,?_⟩
  · unfold stepBound
    omega
  · exact ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄

def countN (f:ℕ→Bool) (n:ℕ):ℕ→ℕ
  | 0=>0
  | k+1=>bitNat (f n)+countN f (n+1) k

theorem encoded_until_end {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (r:Fin L→ℕ) (hr:∀i,0<r i) (U n:ℕ) (hU:∀i,r i≤U)
    (constants:Fin C→ℕ) (rad:Fin K→ℕ) (P:List ℕ→Bool) (num den:ℕ)
    (hC:∀i,constants i≤U) (hR:∀i,rad i≤U)
    (hn:n<capacity (initialState r))
    (hvalid:∀m<capacity (initialState r),∀j,LocalDense.Valid (List.ofFn rad)
      (List.ofFn (LocalRoutedAtom.routed route (values (iterate (initialState r) m) constants) j))):
    let Cn:=capacity (initialState r)
    let data:=LocalDense.table P (List.ofFn rad)
    let f:=fun m=>bitAt hj route flag (iterate (initialState r) m) constants P
    ∃ t≤(Cn-n)*stepBound L J K U,Ticks (TM2.step (machine hj hk route flag)) t
      (cfg (some (.atom (startAtom J K))) none (iterate (initialState r) n) constants rad data num den)
      (cfg (some .done) none (iterate (initialState r) Cn) constants rad data (num+countN f n (Cn-n)) (den+Cn-n)) := by
  dsimp only
  let Cn:=capacity (initialState r)
  let data:=LocalDense.table P (List.ofFn rad)
  let f:=fun m=>bitAt hj route flag (iterate (initialState r) m) constants P
  obtain ⟨t,ht,hs⟩:=encoded_stage hj hk route flag r hr U n hU constants rad P num den hC hR (hvalid n hn)
  have ho:=LocalOdometer.iterate_overflow r n hn
  by_cases he:n+1=Cn
  · simp [ho,show n+1=capacity (initialState r) from he] at hs
    have hcap:Cn-n=1:=by omega
    refine ⟨t,?_,?_⟩
    · change t≤(Cn-n)*stepBound L J K U
      rwa [hcap,Nat.one_mul]
    · change Ticks _ t _ (cfg (some .done) none (iterate (initialState r) Cn) constants rad data
          (num+countN f n (Cn-n)) (den+Cn-n))
      rw [hcap,countN,Nat.add_zero,show den+Cn-n=den+1 by omega]
      exact hs
  · have hn':n+1<capacity (initialState r):=by change n+1<Cn;omega
    simp [ho,show n+1≠capacity (initialState r) from he] at hs
    obtain ⟨u,hu,htail⟩:=encoded_until_end hj hk route flag r hr U (n+1) hU constants rad P
        (num+bitNat (f n)) (den+1) hC hR hn' hvalid
    refine ⟨t+u,?_,?_⟩
    · change t+u≤(Cn-n)*stepBound L J K U
      have hcap:Cn-n=(Cn-(n+1))+1:=by omega
      rw [hcap,Nat.add_mul,Nat.one_mul]
      dsimp [Cn]
      omega
    · have hticks:=ticks_join hs htail
      change Ticks _ _ _ (cfg (some .done) none (iterate (initialState r) Cn) constants rad data
          (num+countN f n (Cn-n)) (den+Cn-n))
      have hcap:Cn-n=(Cn-(n+1))+1:=by omega
      rw [hcap,countN,←Nat.add_assoc,show den+Cn-n=den+1+Cn-(n+1) by omega]
      exact hticks
termination_by capacity (initialState r)-n
decreasing_by omega

end SharpSparseBases.Algorithm.Binary.LocalAtomLoop
