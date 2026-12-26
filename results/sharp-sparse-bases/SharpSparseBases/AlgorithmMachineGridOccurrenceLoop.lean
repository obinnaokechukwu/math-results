module
public import SharpSparseBases.AlgorithmMachineGridOccurrenceStep
public import SharpSparseBases.AlgorithmMachineLocalAtomCountMeaning
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridOccurrenceLoop
open Turing CountedStackCompiler StackLinker ConditionalTM2
open scoped BigOperators
open LocalOdometer (State iterate initialState overflow capacity Canonical)
abbrev Bank (L C J K:ℕ):=GridOccurrenceStep.Bank L C J K⊕Fin L
inductive Phase (L P J K:ℕ)
  | entry (q:GridOccurrenceStep.Phase P J K)
  | advance (q:LocalOdometer.Phase L) | after (wrap:Bool) | done
deriving DecidableEq,Fintype,Repr
abbrev Alphabet {L C J K:ℕ} (_:Bank L C J K):=Bool
abbrev Reg:=Option Bool
abbrev Stmt (L C P J K:ℕ):=TM2.Stmt (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) (Phase L P J K) Reg
abbrev Cfg (L C P J K:ℕ):=TM2.Cfg (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) (Phase L P J K) Reg
abbrev tokens:=LocalUnaryAddress.tokens
def entryLayout (L C J K:ℕ):Layout (GridOccurrenceStep.Alphabet (L:=L) (C:=C) (J:=J) (K:=K))
    (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def odSlot {L C J K:ℕ}:LocalOdometer.Bank L→Bank L C J K
  | .lo j=>.inl (.inl (.inl (.source (Fin.castAdd C j))))
  | .hi j=>.inr j
def odLayout (L C J K:ℕ):Layout (LocalOdometer.Alphabet (K:=L)) (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)):=
  ⟨⟨odSlot,by intro i j h;cases i <;> cases j <;> simp_all [odSlot]⟩,fun _=>Equiv.refl Bool⟩
def first (P J K:ℕ):GridOccurrenceStep.Phase P J K:=.atom (.route (LocalRouteCopy.firstPhase (J*K)))
def machine {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L):Phase L P J K→Stmt L C P J K
  | .entry q=>relocate (entryLayout L C J K) .entry (fun _=>.advance (LocalOdometer.firstPhase L))
      (GridOccurrenceStep.machine hj hk route flag pairs q)
  | .advance q=>relocate (odLayout L C J K) .advance (fun r=>.after (r.getD true)) (LocalOdometer.machine q)
  | .after true=>.load (fun _=>none) (.goto fun _=>.done)
  | .after false=>.load (fun _=>none) (.goto fun _=>.entry (first P J K))
  | .done=>.halt
def digits {L:ℕ} (s:State L):Fin L→ℕ:=fun j=>(s.1 j).length
def owners {L C J K:ℕ} (s:State L) (slot:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ) (data:List Bool)
    (num den:ℕ):Bank L C J K→List Bool
  | .inl k=>GridOccurrenceStep.owners slot (digits s) c rad data num den k
  | .inr j=>s.2 j
def cfg {L C P J K:ℕ} (q:Option (Phase L P J K)) (r:Reg) (s:State L) (slot:Fin L→ℕ) (c:Fin C→ℕ)
    (rad:Fin K→ℕ) (data:List Bool) (num den:ℕ):Cfg L C P J K:=⟨q,r,owners s slot c rad data num den⟩
abbrev bitNat:=GridOccurrenceStep.bitNat

theorem entry_run {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (s:State L) (slot:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ)
    (F:List ℕ→Bool) (num den U:ℕ) (hs:∀i,slot i≤U) (hx:∀i,digits s i≤U)
    (h:∀j,LocalDense.Valid (List.ofFn rad) (List.ofFn (LocalRoutedAtom.routed route (GridOccurrenceStep.vals (digits s) c) j))):
    let data:=LocalDense.table F (List.ofFn rad)
    let good:=GridOccurrenceStep.goodBit hj route flag (digits s) c F
    let ok:=GridPairLoop.all pairs slot (digits s)
    ∃ t≤LocalRoutedAtom.clock hj hk route (GridOccurrenceStep.vals (digits s) c) rad+P*(8*U+12)+3,
      Ticks (TM2.step (machine hj hk route flag pairs)) t
        (cfg (some (.entry (first P J K))) none s slot c rad data num den)
        (cfg (some (.advance (LocalOdometer.firstPhase L))) none s slot c rad data (num+bitNat (good&&ok)) (den+bitNat ok)):=by
  dsimp only
  let data:=LocalDense.table F (List.ofFn rad)
  let good:=GridOccurrenceStep.goodBit hj route flag (digits s) c F
  let ok:=GridPairLoop.all pairs slot (digits s)
  obtain ⟨t,ht,hc⟩:=GridOccurrenceStep.encoded_step hj hk route flag pairs slot (digits s) c rad F num den U hs hx h
  have hb:Related (entryLayout L C J K) .entry (fun _=>.advance (LocalOdometer.firstPhase L))
      (GridOccurrenceStep.cfg (some (first P J K)) none slot (digits s) c rad data num den)
      (cfg (some (.entry (first P J K))) none s slot c rad data num den):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (GridOccurrenceStep.owners slot (digits s) c rad data num den k).map id=_
    simp [GridOccurrenceStep.cfg]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (entryLayout L C J K) .entry (fun _=>.advance (LocalOdometer.firstPhase L))
    (GridOccurrenceStep.machine hj hk route flag pairs) (machine hj hk route flag pairs) (fun _=>rfl) hc hb
  have he:z=cfg (P:=P) (some (.advance (LocalOdometer.firstPhase L))) none s slot c rad data (num+bitNat (good&&ok)) (den+bitNat ok):=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.advance (LocalOdometer.firstPhase L)) at hq
    change r=none at hr
    subst q;subst r;congr 1;funext k
    cases k with
    | inl k=>have hh:=congrFun hproj k;simp [project,entryLayout,GridOccurrenceStep.cfg] at hh;exact hh
    | inr k=>exact hf _ (by intro j;simp [entryLayout])
  exact ⟨t,ht,he ▸ hz⟩

theorem advance_run {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (r:Fin L→ℕ) (hr:∀i,0<r i) (U n:ℕ) (hU:∀i,r i≤U)
    (slot:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ) (data:List Bool) (num den:ℕ):
    let s:=iterate (initialState r) n
    let z:=iterate (initialState r) (n+1)
    ∃ t≤L*(U+2)+1,Ticks (TM2.step (machine hj hk route flag pairs)) t
      (cfg (some (.advance (LocalOdometer.firstPhase L))) none s slot c rad data num den)
      (cfg (some (.after (overflow s))) (some (overflow s)) z slot c rad data num den) := by
  dsimp only
  let s:=iterate (initialState r) n
  let z:=iterate (initialState r) (n+1)
  obtain ⟨t,ht,hc⟩:=LocalOdometer.actual_iterate_step r hr U n hU none
  have hs:=LocalOdometer.iterate_canonical r n
  have hz:=LocalOdometer.iterate_canonical r (n+1)
  have hb:Related (odLayout L C J K) .advance (fun r=>.after (r.getD true))
      (LocalOdometer.cfg (LocalOdometer.firstPhase L) none s.1 s.2)
      (cfg (P:=P) (some (.advance (LocalOdometer.firstPhase L))) none s slot c rad data num den):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | lo j=>
      have hh:tokens (s.1 j).length=s.1 j:=(hs j).1.symm
      simpa [project,odLayout,odSlot,cfg,owners,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,GridOccurrenceStep.vals,digits,LocalOdometer.cfg,LocalOdometer.owners] using hh
    | hi j=>simp [project,odLayout,odSlot,cfg,owners,LocalOdometer.cfg,LocalOdometer.owners]
  obtain ⟨o,ho,hor,hf⟩:=relocate_run (odLayout L C J K) .advance (fun r=>.after (r.getD true))
      LocalOdometer.machine (machine hj hk route flag pairs) (fun _=>rfl) hc hb
  have he:o=cfg (P:=P) (some (.after (overflow s))) (some (overflow s)) z slot c rad data num den:=by
    rcases o with ⟨q,v,st⟩
    obtain ⟨hq,hv,hproj⟩:=hor
    change q=some (.after (overflow s)) at hq
    change v=some (overflow s) at hv
    subst q;subst v
    congr 1;funext k
    have hslots (c:LocalOdometer.Bank L):st (odSlot (C:=C) (J:=J) (K:=K) c)=LocalOdometer.owners z.1 z.2 c:=by
      have hh:=congrFun hproj c
      simp [project,odLayout,LocalOdometer.haltCfg] at hh
      exact hh
    cases k with
    | inr j=>exact hslots (.hi j)
    | inl k=>
      cases k with
      | inr k=>have hh:=hf (.inl (.inr k)) (by intro c;cases c <;> simp [odLayout,odSlot]);cases k <;> exact hh
      | inl k=>
        cases k with
        | inr k=>have hh:=hf (.inl (.inl (.inr k))) (by intro c;cases c <;> simp [odLayout,odSlot]);cases k <;> exact hh
        | inl k=>
          cases k with
          | dest k=>exact hf (.inl (.inl (.inl (.dest k)))) (by intro c;cases c <;> simp [odLayout,odSlot])
          | work=>exact hf (.inl (.inl (.inl .work))) (by intro c;cases c <;> simp [odLayout,odSlot])
          | source j=>
            refine Fin.addCases (m:=L) (n:=C) ?_ ?_ j
            · intro i
              have hh:=hslots (.lo i)
              rw [LocalOdometer.owners] at hh
              simpa [odSlot,owners,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,GridOccurrenceStep.vals,digits,tokens,LocalUnaryAddress.tokens,z] using hh.trans (hz i).1
            · intro i
              have hh:=hf (.inl (.inl (.inl (.source (Fin.natAdd L i))))) (by
                intro c
                cases c with
                | lo j=>simp [odLayout,odSlot];intro he;have hval:=congrArg Fin.val he; simp at hval; omega
                | hi j=>simp [odLayout,odSlot])
              simpa [cfg,owners,GridOccurrenceStep.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,GridOccurrenceStep.vals] using hh
  exact ⟨t,ht,he ▸ ho⟩

def stepBound (L P J K U:ℕ):ℕ:=LocalRoutedAtom.clockBound J K U+P*(8*U+12)+L*(U+2)+5

theorem after_step {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag wrap:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (s:State L) (slot:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ)
    (data:List Bool) (num den:ℕ):
    TM2.step (machine hj hk route flag pairs) (cfg (some (.after wrap)) (some wrap) s slot c rad data num den)=
      some (cfg (some (if wrap then .done else .entry (first P J K))) none s slot c rad data num den):=by
  cases wrap <;> rfl

theorem encoded_stage {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (r:Fin L→ℕ) (hr:∀i,0<r i) (U n:ℕ) (hU:∀i,r i≤U)
    (slot:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ) (F:List ℕ→Bool) (num den:ℕ)
    (hs:∀i,slot i≤U) (hC:∀i,c i≤U) (hR:∀i,rad i≤U)
    (hvalid:∀j,LocalDense.Valid (List.ofFn rad)
      (List.ofFn (LocalRoutedAtom.routed route (GridOccurrenceStep.vals (digits (iterate (initialState r) n)) c) j))):
    let s:=iterate (initialState r) n
    let z:=iterate (initialState r) (n+1)
    let good:=GridOccurrenceStep.goodBit hj route flag (digits s) c F
    let ok:=GridPairLoop.all pairs slot (digits s)
    let data:=LocalDense.table F (List.ofFn rad)
    ∃ t≤stepBound L P J K U,Ticks (TM2.step (machine hj hk route flag pairs)) t
      (cfg (some (.entry (first P J K))) none s slot c rad data num den)
      (cfg (some (if overflow s then .done else .entry (first P J K))) none z slot c rad data
        (num+bitNat (good&&ok)) (den+bitNat ok)) := by
  dsimp only
  let s:=iterate (initialState r) n
  let z:=iterate (initialState r) (n+1)
  let good:=GridOccurrenceStep.goodBit hj route flag (digits s) c F
  let ok:=GridPairLoop.all pairs slot (digits s)
  let data:=LocalDense.table F (List.ofFn rad)
  have hx (j:Fin L):digits s j≤U:=by
    have he:=LocalOdometer.iterate_radix (initialState r) n j
    rw [LocalOdometer.initial_radix r hr] at he
    unfold LocalOdometer.radix at he
    have:=hU j
    dsimp [s,digits]
    omega
  obtain ⟨v,hv,h₁⟩:=entry_run hj hk route flag pairs s slot c rad F num den U hs hx hvalid
  obtain ⟨t,ht,h₂⟩:=advance_run hj hk route flag pairs r hr U n hU slot c rad data (num+bitNat (good&&ok)) (den+bitNat ok)
  have h₃:=ticks_one (after_step hj hk route flag (overflow s) pairs z slot c rad data (num+bitNat (good&&ok)) (den+bitNat ok))
  have hval:∀i,GridOccurrenceStep.vals (digits s) c i≤U:=by
    intro i
    refine Fin.addCases (m:=L) (n:=C) ?_ ?_ i
    · intro j;simpa [GridOccurrenceStep.vals] using hx j
    · intro j;simpa [GridOccurrenceStep.vals] using hC j
  have hprice:=LocalRoutedAtom.clock_bound hj hk route (GridOccurrenceStep.vals (digits s) c) rad U hval hR hvalid
  exact ⟨v+t+1,by unfold stepBound;omega,ticks_join (ticks_join h₁ h₂) h₃⟩

abbrev countN:=LocalAtomLoop.countN

theorem encoded_until_end {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (r:Fin L→ℕ) (hr:∀i,0<r i) (U n:ℕ) (hU:∀i,r i≤U)
    (slot:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ) (F:List ℕ→Bool) (num den:ℕ)
    (hs:∀i,slot i≤U) (hC:∀i,c i≤U) (hR:∀i,rad i≤U)
    (hn:n<capacity (initialState r))
    (hvalid:∀m<capacity (initialState r),∀j,LocalDense.Valid (List.ofFn rad)
      (List.ofFn (LocalRoutedAtom.routed route (GridOccurrenceStep.vals (digits (iterate (initialState r) m)) c) j))):
    let N:=capacity (initialState r)
    let data:=LocalDense.table F (List.ofFn rad)
    let f:=fun m=>GridOccurrenceStep.goodBit hj route flag (digits (iterate (initialState r) m)) c F
    let g:=fun m=>GridPairLoop.all pairs slot (digits (iterate (initialState r) m))
    ∃ t≤(N-n)*stepBound L P J K U,Ticks (TM2.step (machine hj hk route flag pairs)) t
      (cfg (some (.entry (first P J K))) none (iterate (initialState r) n) slot c rad data num den)
      (cfg (some .done) none (iterate (initialState r) N) slot c rad data
        (num+countN (fun m=>f m&&g m) n (N-n)) (den+countN g n (N-n))) := by
  dsimp only
  let N:=capacity (initialState r)
  let data:=LocalDense.table F (List.ofFn rad)
  let f:=fun m=>GridOccurrenceStep.goodBit hj route flag (digits (iterate (initialState r) m)) c F
  let g:=fun m=>GridPairLoop.all pairs slot (digits (iterate (initialState r) m))
  obtain ⟨t,ht,hstage⟩:=encoded_stage hj hk route flag pairs r hr U n hU slot c rad F num den hs hC hR (hvalid n hn)
  have ho:=LocalOdometer.iterate_overflow r n hn
  by_cases he:n+1=N
  · simp [ho,show n+1=capacity (initialState r) from he] at hstage
    have hcap:N-n=1:=by omega
    refine ⟨t,?_,?_⟩
    · change t≤(N-n)*stepBound L P J K U
      rwa [hcap,Nat.one_mul]
    · change Ticks _ t _ (cfg (P:=P) (some .done) none (iterate (initialState r) N) slot c rad data
          (num+countN (fun m=>f m&&g m) n (N-n)) (den+countN g n (N-n)))
      rw [hcap]
      simp only [countN,LocalAtomLoop.countN,Nat.add_zero,LocalAtomLoop.bitNat]
      exact hstage
  · have hn':n+1<capacity (initialState r):=by change n+1<N;omega
    simp [ho,show n+1≠capacity (initialState r) from he] at hstage
    obtain ⟨u,hu,htail⟩:=encoded_until_end hj hk route flag pairs r hr U (n+1) hU slot c rad F
        (num+bitNat (f n&&g n)) (den+bitNat (g n)) hs hC hR hn' hvalid
    refine ⟨t+u,?_,?_⟩
    · change t+u≤(N-n)*stepBound L P J K U
      have hcap:N-n=(N-(n+1))+1:=by omega
      rw [hcap,Nat.add_mul,Nat.one_mul]
      dsimp [N]
      omega
    · have hticks:=ticks_join hstage htail
      change Ticks _ _ _ (cfg (P:=P) (some .done) none (iterate (initialState r) N) slot c rad data
          (num+countN (fun m=>f m&&g m) n (N-n)) (den+countN g n (N-n)))
      have hcap:N-n=(N-(n+1))+1:=by omega
      rw [hcap]
      simp only [countN,LocalAtomLoop.countN,LocalAtomLoop.bitNat]
      simpa only [GridOccurrenceStep.bitNat,Nat.add_assoc] using hticks
termination_by capacity (initialState r)-n
decreasing_by omega

theorem countN_digits {L:ℕ} (r:Fin L→ℕ) (hr:∀i,0<r i) (B:(∀j,Fin (r j))→Bool):
    countN (fun m=>B (LocalAtomLoop.digitAt r hr m)) 0 (capacity (initialState r))=
      ∑ x:(∀j,Fin (r j)),LocalAtomLoop.bitNat (B x):=by
  unfold countN
  rw [LocalAtomLoop.countN_sum]
  simp only [Nat.zero_add]
  rw [←Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (LocalAtomLoop.digitEquiv r hr) _ _ (fun _=>rfl)

theorem encoded_occurrence_count {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (r:Fin L→ℕ) (hr:∀i,0<r i) (U:ℕ) (hU:∀i,r i≤U)
    (slot:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ) (F:List ℕ→Bool)
    (hs:∀i,slot i≤U) (hC:∀i,c i≤U) (hR:∀i,rad i≤U)
    (hvalid:∀x:(∀j,Fin (r j)),∀j,LocalDense.Valid (List.ofFn rad)
        (List.ofFn (LocalRoutedAtom.routed route (GridOccurrenceStep.vals (fun i=>(x i).val) c) j))):
    let N:=capacity (initialState r)
    let data:=LocalDense.table F (List.ofFn rad)
    let good:=fun x:(∀j,Fin (r j))=>GridOccurrenceStep.goodBit hj route flag (fun i=>(x i).val) c F
    let ok:=fun x:(∀j,Fin (r j))=>GridPairLoop.all pairs slot (fun i=>(x i).val)
    ∃ t≤N*stepBound L P J K U+1,Ticks (TM2.step (machine hj hk route flag pairs)) t
      (cfg (some (.entry (first P J K))) none (initialState r) slot c rad data 0 0)
      (cfg none none (iterate (initialState r) N) slot c rad data
        (∑ x:(∀j,Fin (r j)),bitNat (good x&&ok x)) (∑ x:(∀j,Fin (r j)),bitNat (ok x))) := by
  dsimp only
  let N:=capacity (initialState r)
  let data:=LocalDense.table F (List.ofFn rad)
  let good:=fun x:(∀j,Fin (r j))=>GridOccurrenceStep.goodBit hj route flag (fun i=>(x i).val) c F
  let ok:=fun x:(∀j,Fin (r j))=>GridPairLoop.all pairs slot (fun i=>(x i).val)
  have hpos:0<N:=(LocalOdometer.initial_rank r) ▸ LocalOdometer.rank_lt_capacity (initialState r)
  have hvalid' (m:ℕ) (_:m<N) (j:Fin J):LocalDense.Valid (List.ofFn rad)
      (List.ofFn (LocalRoutedAtom.routed route (GridOccurrenceStep.vals (digits (iterate (initialState r) m)) c) j)):=
    hvalid (LocalAtomLoop.digitAt r hr m) j
  obtain ⟨t,ht,hticks⟩:=encoded_until_end hj hk route flag pairs r hr U 0 hU slot c rad F 0 0 hs hC hR hpos hvalid'
  simp only [Nat.sub_zero,Nat.zero_add,iterate] at hticks
  have hnum:=countN_digits r hr (fun x=>good x&&ok x)
  have hden:=countN_digits r hr ok
  change Ticks _ t _ (cfg (P:=P) (some .done) none (iterate (initialState r) N) slot c rad data
    (countN (fun m=>good (LocalAtomLoop.digitAt r hr m)&&ok (LocalAtomLoop.digitAt r hr m)) 0 N)
    (countN (fun m=>ok (LocalAtomLoop.digitAt r hr m)) 0 N)) at hticks
  rw [hnum,hden] at hticks
  have hh:TM2.step (machine hj hk route flag pairs)
      (cfg (some .done) none (iterate (initialState r) N) slot c rad data
        (∑ x:(∀j,Fin (r j)),bitNat (good x&&ok x)) (∑ x:(∀j,Fin (r j)),bitNat (ok x)))=
      some (cfg none none (iterate (initialState r) N) slot c rad data
        (∑ x:(∀j,Fin (r j)),bitNat (good x&&ok x)) (∑ x:(∀j,Fin (r j)),bitNat (ok x))):=rfl
  exact ⟨t+1,by simpa using Nat.add_le_add_right ht 1,ticks_join hticks (ticks_one hh)⟩

end SharpSparseBases.Algorithm.Binary.GridOccurrenceLoop
