module
public import SharpSparseBases.AlgorithmMachineGreedyRowsStages

/-! Actual complete greedy row selection from original dense I/mark
table owners and selected membership mask. Both indices are physically
advanced, target counters physically reset, row decisions and current
coverage exact. The selected-row bitmap is restored in forward order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GreedyRows
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option synthInstance.maxSize 1000

def rowMask (selected row:List Bool) (marks:List (List Bool)):List Bool:=
  marks.map (RowCoverIntersect.hit selected row)
def selectedNow (t:ℕ) (row covered:List Bool):Bool:=decide (t≤GreedyMaskScan.added row covered)
def selectedCovered (t:ℕ) (row covered:List Bool):List Bool:=
  if selectedNow t row covered then GreedyMaskScan.merged row covered else covered
def headPrice (x q N C t:ℕ):ℕ:=RowCoverRow.scanPrice x q N C+9*C+3*t+25
set_option linter.unusedSimpArgs false in
theorem emit_step (x q N C R t:ℕ) (I marks selected covered selRev:List Bool) (ok:Bool):
    TM2.step machine (cfg (some .emit) (some ok) (rawRow x q N I marks selected [] []) (rawGreedy covered t)
      (List.replicate R false) (List.replicate C false) selRev [])=
      some (ready (x+1) q N C R t I marks selected covered (ok::selRev) (some ok)) := by
  simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,Function.update,ready,rowIndex]
  funext k
  cases k with
  | row b=>cases b with
    | site k=>cases k with
      | read side k=>cases side <;> cases k <;> rfl
      | _=>rfl
    | _=>rfl
  | _=>rfl
theorem head (x q N C R t:ℕ) (a row b c d selected covered selRev:List Bool) (marks:List (List Bool)) (r:Register)
    (ha:a.length=x*N) (hc:c.length=q*N) (hr:row.length=N) (hm:∀ m∈marks,m.length=N)
    (hs:selected.length=N) (hC:marks.length=C) (hcov:covered.length=C):
    let m:=rowMask selected row marks
    let ok:=selectedNow t m covered
    ∃ n≤headPrice x q N C t,Ticks (TM2.step machine) n
      (ready x q N C (R+1) t (a++row++b) (c++marks.flatten++d) selected covered selRev r)
      (ready (x+1) (q+C) N C R t (a++row++b) (c++marks.flatten++d) selected
        (selectedCovered t m covered) (ok::selRev) (some ok)) := by
  intro m ok
  let I:=a++row++b
  let M:=c++marks.flatten++d
  have h₁:=header x q N C R t I M selected covered selRev r
  have h₂:=copy_stage x q N C R t I M selected covered selRev (some false)
  have h₃:=row_stage x q N C R t a row b c d selected covered selRev marks ha hc hr hm hs hC
  have hl:m.length=C:=by simpa [m,rowMask] using hC
  obtain ⟨n,hn,h₄⟩:=greedy_stage x (q+C) N C R t I M selected m covered selRev hl hcov
  have h₅:=emit_step x (q+C) N C R t I M selected (selectedCovered t m covered) selRev ok
  have hh:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_one h₁) h₂) h₃) h₄) (ticks_one h₅)
  exact ⟨_,by unfold headPrice;omega,hh⟩

abbrev Block := List Bool×List (List Bool)
def flatI (bs:List Block):List Bool:=(bs.map Prod.fst).flatten
def flatM (bs:List Block):List Bool:=((bs.map Prod.snd).flatten).flatten
def scan (selected:List Bool) (t:ℕ) (covered:List Bool):List Block→List Bool×List Bool
  | []=>(covered,[])
  | b::bs=>
    let m:=rowMask selected b.1 b.2
    let h:=selectedNow t m covered
    let p:=scan selected t (selectedCovered t m covered) bs
    (p.1,h::p.2)
def scanPrice (x q N C t:ℕ):ℕ→ℕ
  | 0=>0
  | R+1=>headPrice x q N C t+scanPrice (x+1) (q+C) N C t R

theorem covered_length (t:ℕ) (row covered:List Bool) (h:row.length=covered.length):
    (selectedCovered t row covered).length=covered.length:=by
  unfold selectedCovered
  split
  · simp [GreedyMaskScan.merged,List.length_zipWith,h]
  · rfl
theorem scan_run (x q N C t:ℕ) (preI tailI preM tailM selected covered selRev:List Bool) (bs:List Block) (r:Register)
    (ha:preI.length=x*N) (hc:preM.length=q*N) (hs:selected.length=N) (hcov:covered.length=C)
    (hb:∀ b∈bs,b.1.length=N ∧ b.2.length=C ∧ ∀ m∈b.2,m.length=N):
    let I:=preI++flatI bs++tailI
    let M:=preM++flatM bs++tailM
    let p:=scan selected t covered bs
    ∃ n≤scanPrice x q N C t bs.length,∃ v,Ticks (TM2.step machine) n
      (ready x q N C bs.length t I M selected covered selRev r)
      (ready (x+bs.length) (q+bs.length*C) N C 0 t I M selected p.1 (p.2.reverse++selRev) v) := by
  induction bs generalizing x q preI preM covered selRev r with
  | nil=>
    intro I M p
    refine ⟨0,by simp [scanPrice],r,?_⟩
    simp;exact .nil _
  | cons B bs ih=>
    intro I M p
    have hB:=hb B (by simp)
    let m:=rowMask selected B.1 B.2
    let ok:=selectedNow t m covered
    have hl:m.length=C:=by simpa [m,rowMask] using hB.2.1
    have hI:I=preI++B.1++(flatI bs++tailI):=by simp [I,flatI,List.append_assoc]
    have hM:M=preM++B.2.flatten++(flatM bs++tailM):=by simp [M,flatM,List.flatten_append,List.append_assoc]
    obtain ⟨n,hn,ht⟩:=head x q N C bs.length t preI B.1 (flatI bs++tailI) preM (flatM bs++tailM)
      selected covered selRev B.2 r ha hc hB.1 hB.2.2 hs hB.2.1 hcov
    have hIa:(preI++B.1).length=(x+1)*N:=by simp [ha,hB.1,Nat.add_mul]
    have hBa:B.2.flatten.length=C*N:=by
      have he:B.2.map List.length=List.replicate B.2.length N:=List.map_eq_replicate_iff.mpr hB.2.2
      rw [List.length_flatten,he,List.sum_replicate,hB.2.1]
      simp
    have hMa:(preM++B.2.flatten).length=(q+C)*N:=by simp [hc,hBa,Nat.add_mul]
    have hcv:(selectedCovered t m covered).length=C:=(covered_length t m covered (hl.trans hcov.symm)).trans hcov
    obtain ⟨k,hk,v,h⟩:=ih (x+1) (q+C) (preI++B.1) (preM++B.2.flatten)
      (selectedCovered t m covered) (ok::selRev) (some ok) hIa hMa hcv (fun b hb'=>hb b (by simp [hb']))
    simp only [List.append_assoc] at ht h
    have hh:=ticks_join ht h
    refine ⟨n+k,?_,v,?_⟩
    · simp only [List.length_cons,scanPrice];omega
    · simpa [p,scan,m,ok,hI,hM,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_mul] using hh

theorem scan_length (selected:List Bool) (t:ℕ) (covered:List Bool) (bs:List Block):
    (scan selected t covered bs).2.length=bs.length := by
  induction bs generalizing covered with
  | nil=>rfl
  | cons b bs ih=>simp [scan,ih]
set_option linter.unusedSimpArgs false in
theorem finish (x q N C t:ℕ) (I marks selected covered selRev:List Bool) (r:Register):
    Ticks (TM2.step machine) (selRev.length+4)
      (ready x q N C 0 t I marks selected covered selRev r)
      (output x q N C t I marks selected covered selRev.reverse) := by
  let a:=rawRow x q N I marks selected [] []
  let g:=rawGreedy covered t
  let target:=List.replicate C false
  have h₁:TM2.step machine (ready x q N C 0 t I marks selected covered selRev r)=
    some (cfg (some (.reverse .move)) none a g [] target selRev []):=by
      simp [machine,ready,cfg,owners,go,TM2.step,TM2.stepAux,a,g,target]
  have hrel:Related revLayout Phase.reverse (fun _=>.done)
      (ReverseMove.cfg (some .move) none selRev []) (cfg (some (.reverse .move)) none a g [] target selRev []):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change List.map id _=ReverseMove.owners selRev [] k
    simp only [List.map_id_fun,id_eq];cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next revLayout Phase.reverse (fun _=>.done)
    ReverseMove.machine machine (fun _=>rfl) (ReverseMove.encoded selRev [] none) hrel
  have he:u=owners a g [] target [] selRev.reverse:=by
    funext k
    cases k with
    | selectedRev=>
      have h:=congrFun hp ReverseMove.Bank.word
      change (u .selectedRev).map id=[] at h
      simpa only [List.map_id_fun,id_eq,owners] using h
    | selected=>
      have h:=congrFun hp ReverseMove.Bank.out
      change (u .selected).map id=selRev.reverse++[] at h
      simpa only [List.map_id_fun,id_eq,List.append_nil,owners] using h
    | _=>exact hf _ (by intro b e;cases b <;> cases e)
  rw [he] at hu
  have h₂:TM2.step machine (cfg (some .done) none a g [] target [] selRev.reverse)=
    some (output x q N C t I marks selected covered selRev.reverse):=rfl
  exact (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_join (ticks_one h₁) hu) (ticks_one h₂))
theorem encoded (N C t:ℕ) (bs:List Block) (selected:List Bool) (hs:selected.length=N)
    (hb:∀ b∈bs,b.1.length=N ∧ b.2.length=C ∧ ∀ m∈b.2,m.length=N):
    let p:=scan selected t (List.replicate C false) bs
    ∃ n≤scanPrice 0 0 N C t bs.length+bs.length+4,
      Ticks (TM2.step machine) n (input bs.length C N t (flatI bs) (flatM bs) selected)
      (output bs.length (bs.length*C) N C t (flatI bs) (flatM bs) selected p.1 p.2) := by
  intro p
  obtain ⟨n,hn,v,ht⟩:=scan_run 0 0 N C t [] [] [] [] selected (List.replicate C false) [] bs none
    (by simp) (by simp) hs (by simp) hb
  simp only [List.nil_append,List.append_nil,Nat.zero_add] at ht
  have hf:=finish bs.length (bs.length*C) N C t (flatI bs) (flatM bs) selected p.1 p.2.reverse v
  simp only [List.reverse_reverse,List.length_reverse] at hf
  have hl:p.2.length=bs.length:=scan_length selected t (List.replicate C false) bs
  rw [hl] at hf
  exact ⟨_,by omega,ticks_join ht hf⟩

end SharpSparseBases.Algorithm.Binary.GreedyRows
