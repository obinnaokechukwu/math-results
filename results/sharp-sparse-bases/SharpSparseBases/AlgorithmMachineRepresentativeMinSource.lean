module
public import SharpSparseBases.AlgorithmMachineRepresentativeMin
public import SharpSparseBases.AlgorithmMachineThinSource
public import SharpSparseBases.AlgorithmOrderedThinning
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RepresentativeMin
open SharpSparseBases.Algorithm WeightedGreedy
theorem greedyPackList_nodup {h:ℕ} {T:Type} [DecidableEq T] {P:Fin h→Type}
    [∀i,DecidableEq (P i)] (π:∀i,T→P i) (xs kept:List T)
    (hn:(xs++kept).Nodup):
    (greedyPackList π xs kept).Nodup:=by
  induction xs generalizing kept with
  | nil=>simpa [greedyPackList] using hn
  | cons x xs ih=>
    rw [greedyPackList]
    split
    · apply ih
      exact List.perm_middle.nodup_iff.mpr hn
    · apply ih
      exact hn.of_cons

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem retained_card_eq_length (input:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hnd:∀c,(input c).Nodup) (c:Fin C):
    (orderedThin input c).card=(ThinScan.sourceRetained input c).length := by
  rw [←ThinScan.sourceRetained_finset input c,List.toFinset_card_of_nodup]
  exact greedyPackList_nodup _ _ [] (by simpa using hnd c)

theorem foldl_min_bound (qs:List Recount.Request) (b:ℕ):
    let m:=qs.foldl (fun n q=>min n q.length) b
    m≤b ∧ (∀q∈qs,m≤q.length) ∧ (m=b ∨ ∃q∈qs,m=q.length) := by
  induction qs generalizing b with
  | nil=>simp
  | cons q qs ih=>
    simp only [List.foldl_cons]
    obtain ⟨h1,h2,h3⟩:=ih (min b q.length)
    refine ⟨h1.trans (Nat.min_le_left _ _),?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h1.trans (Nat.min_le_right _ _)
      · exact h2 x hx
    · rcases h3 with h3|⟨x,hx,h3⟩
      · rw [h3]; by_cases h:b≤q.length
        · simp [min_eq_left h]
        · right;exact ⟨q,by simp,min_eq_right (by omega)⟩
      · exact Or.inr ⟨x,by simp [hx],h3⟩

theorem foldMin_nonempty (qs:List Recount.Request) (hq:qs≠[]):
    (∀q∈qs,foldMin false 0 qs≤q.length) ∧ (∃q∈qs,foldMin false 0 qs=q.length) := by
  cases qs with
  | nil=>contradiction
  | cons q qs=>
    obtain ⟨h1,h2,h3⟩:=foldl_min_bound qs q.length
    simp only [foldMin]
    refine ⟨?_,?_⟩
    · intro x hx;rcases List.mem_cons.mp hx with rfl|hx
      · exact h1
      · exact h2 x hx
    · rcases h3 with h3|⟨x,hx,h3⟩
      · exact ⟨q,by simp,h3⟩
      · exact ⟨x,by simp [hx],h3⟩

theorem actual_minimum (order:List (Recount.Label R N Z))
    (input:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hnd:∀c,(input c).Nodup):
    foldMin false 0 (Recount.sourceRequests order (ThinScan.sourceRetained input))=
      representativeMin (orderedThin input) := by
  let qs:=Recount.sourceRequests order (ThinScan.sourceRetained input)
  have hlen:qs.length=C:=by simp [qs,Recount.sourceRequests]
  by_cases hC:0<C
  · have hq:qs≠[]:=by intro h;rw [h] at hlen;simp at hlen;omega
    obtain ⟨h1,⟨q,hq',h2⟩⟩:=foldMin_nonempty qs hq
    have hspec:=representativeMin_spec (orderedThin input) hC
    have hcard (c:Fin C):((ThinScan.sourceRetained input c).map (Recount.sourceCell order)).length=
        (orderedThin input c).card:=by simp [retained_card_eq_length input hnd]
    have hin (c:Fin C):(ThinScan.sourceRetained input c).map (Recount.sourceCell order)∈qs:=
      List.mem_ofFn.mpr ⟨c,rfl⟩
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp hq'
    obtain ⟨j,hj⟩:=hspec.1
    change foldMin false 0 qs=_
    apply Nat.le_antisymm
    · rw [←hj,←hcard j];exact h1 _ (hin j)
    · rw [h2,←hi,hcard i];exact hspec.2 i
  · have hzero:C=0:=by omega
    have hz:qs=[]:=List.length_eq_zero_iff.mp (hlen.trans hzero)
    change foldMin false 0 qs=_
    rw [hz]
    have huniv:(Finset.univ:Finset (Fin C))=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi;have H:=i.isLt;omega
    simp [foldMin,representativeMin,huniv]


open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)

theorem minimum_input_bound (qs:List Recount.Request):
    Bounded (cfg (some (.next false)) none (Recount.recountWire qs) [] 0 0).stk (Recount.recountWire qs).length:=by
  intro k;cases k <;> simp [cfg,owners,UnaryMin.tokens]

def ordinaryClock (qs:List Recount.Request) (B:ℕ):ℕ:=
  let n:=clock qs B
  n*(1+3*(2*((Recount.recountWire qs).length+3*n)+3))

theorem encoded_minimum_one_tape (qs:List Recount.Request) (B:ℕ) (hQ:∀q∈qs,q.length≤B):
    ∃z:TapeCfg Alphabet Phase Register,∃t≤ordinaryClock qs B,
      TrCfg (cfg none none (Recount.recountWire qs) [] 0 (foldMin false 0 qs)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (Recount.recountWire qs).length
        (cfg (some (.next false)) none (Recount.recountWire qs) [] 0 0)) z:=by
  obtain ⟨n,hn,h⟩:=encoded_minimum qs B hQ
  have hb:=minimum_input_bound qs
  obtain ⟨z,t,ht,hrel,hrun⟩:=translate_run machine h (packedTape_related _ _ hb) _ 3 hb stack_calls
  refine ⟨z,t,ht.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  exact Nat.mul_le_mul hn (by omega)

theorem encoded_source_minimum (order:List (Recount.Label R N Z))
    (input:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hnd:∀c,(input c).Nodup) (B:ℕ)
    (hB:∀c,(orderedThin input c).card≤B):
    let qs:=Recount.sourceRequests order (ThinScan.sourceRetained input)
    ∃n≤clock qs B,Ticks (TM2.step machine) n
      (cfg (some (.next false)) none (Recount.recountWire qs) [] 0 0)
      (cfg none none (Recount.recountWire qs) [] 0 (representativeMin (orderedThin input))) := by
  intro qs
  have hQ:∀q∈qs,q.length≤B:=by
    intro q hq
    obtain ⟨c,rfl⟩:=List.mem_ofFn.mp hq
    simpa [List.length_map,←retained_card_eq_length input hnd] using hB c
  obtain ⟨n,hn,h⟩:=encoded_minimum qs B hQ
  rw [actual_minimum order input hnd] at h
  exact ⟨n,hn,h⟩

end SharpSparseBases.Algorithm.Binary.RepresentativeMin
