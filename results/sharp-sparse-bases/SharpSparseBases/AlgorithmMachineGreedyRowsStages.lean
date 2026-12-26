module
public import SharpSparseBases.AlgorithmMachineGreedyRowsLayout

/-! Actual row head stages in the shared greedy source controller. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GreedyRows
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option synthInstance.maxSize 1000

set_option linter.unusedSimpArgs false in
theorem header (x q N C R t:ℕ) (I marks selected covered selRev:List Bool) (r:Register):
    TM2.step machine (ready x q N C (R+1) t I marks selected covered selRev r)=
      some (cfg (some (.copy (.read false))) (some false)
        (rawRow x q N I marks selected [] []) (rawGreedy covered t)
        (List.replicate R false) (List.replicate C false) selRev []) := by
  simp [machine,ready,cfg,owners,go,TM2.step,TM2.stepAux,Function.update,List.replicate_succ]
  funext k;cases k <;> rfl

theorem copy_stage (x q N C R t:ℕ) (I marks selected covered selRev:List Bool) (r:Register):
    Ticks (TM2.step machine) (3*C+4)
      (cfg (some (.copy (.read false))) r (rawRow x q N I marks selected [] []) (rawGreedy covered t)
        (List.replicate R false) (List.replicate C false) selRev [])
      (cfg (some (.row .next)) none (rawRow x q N I marks selected (List.replicate C false) []) (rawGreedy covered t)
        (List.replicate R false) (List.replicate C false) selRev []) := by
  let a:=rawRow x q N I marks selected [] []
  let b:=rawGreedy covered t
  let rows:=List.replicate R false
  let targets:=List.replicate C false
  have hr:Related copyLayout Phase.copy (fun _=>.row .next)
      (CopyWord.cfg (some (.read false)) r targets [] [] [])
      (cfg (some (.copy (.read false))) r a b rows targets selRev []) := by
    refine ⟨rfl,rfl,?_⟩;funext k
    change List.map id _=CopyWord.owners targets [] [] [] k
    simp only [List.map_id_fun,id_eq]
    cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.row .next)
    CopyWord.machine machine (fun _=>rfl) (CopyWord.encoded_forward_copy targets r) hr
  have he:u=owners (rawRow x q N I marks selected targets []) b rows targets selRev []:=by
    funext k
    by_cases hk:∃ j,k=copySlot j
    · obtain ⟨j,rfl⟩:=hk
      have h:=congrFun hp j
      change (u (copySlot j)).map id=CopyWord.owners targets [] [] targets j at h
      simp only [List.map_id_fun,id_eq] at h
      cases j <;> exact h
    · rw [hf _ (fun j e=>hk ⟨j,e⟩)]
      cases k with
      | row b=>cases b <;> first | rfl | exact False.elim (hk ⟨.forwardCopy,rfl⟩)
      | _=>rfl
  rw [he] at hu
  simpa [targets,a,b,rows,cfg] using hu

theorem row_stage (x q N C R t:ℕ) (a row b c d selected covered selRev:List Bool) (marks:List (List Bool))
    (ha:a.length=x*N) (hc:c.length=q*N) (hr:row.length=N) (hm:∀ m∈marks,m.length=N)
    (hs:selected.length=N) (hC:marks.length=C):
    Ticks (TM2.step machine) (RowCoverRow.scanPrice x q N C+C+4)
      (cfg (some (.row .next)) none (rawRow x q N (a++row++b) (c++marks.flatten++d) selected (List.replicate C false) [])
        (rawGreedy covered t) (List.replicate R false) (List.replicate C false) selRev [])
      (cfg (some (.greedy (.scan .row))) none (rawRow x (q+C) N (a++row++b) (c++marks.flatten++d) selected []
        (marks.map (RowCoverIntersect.hit selected row))) (rawGreedy covered t) (List.replicate R false) (List.replicate C false) selRev []) := by
  let I:=a++row++b
  let M:=c++marks.flatten++d
  let rr:=rawRow x q N I M selected (List.replicate C false) []
  let g:=rawGreedy covered t
  let rows:=List.replicate R false
  let targets:=List.replicate C false
  have hrun:=RowCoverRow.encoded x q N a row b c d selected marks none ha hc hr hm hs
  rw [hC] at hrun
  have hrel:Related rowLayout Phase.row (fun _=>.greedy (.scan .row))
      (RowCoverRow.ready x q N I M selected C [] none)
      (cfg (some (.row .next)) none rr g rows targets selRev []) := by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (rr k).map id=_
    simp only [List.map_id_fun,id_eq];rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next rowLayout Phase.row (fun _=>.greedy (.scan .row))
    RowCoverRow.machine machine (fun _=>rfl) hrun hrel
  have he:u=owners (rawRow x (q+C) N I M selected [] (marks.map (RowCoverIntersect.hit selected row))) g rows targets selRev []:=by
    funext k
    cases k with
    | row b=>
      have h:=congrFun hp b
      change (u (.row b)).map id=rawRow x (q+C) N I M selected [] (marks.map (RowCoverIntersect.hit selected row)) b at h
      simpa only [List.map_id_fun,id_eq,owners] using h
    | _=>exact hf _ (by intro b e;cases e)
  rw [he] at hu
  exact hu

theorem greedy_stage (x q N C R t:ℕ) (I marks selected row covered selRev:List Bool)
    (hlen:row.length=C) (hc:covered.length=C):
    let ok:=decide (t≤GreedyMaskScan.added row covered)
    ∃ n≤5*C+3*t+14,Ticks (TM2.step machine) n
      (cfg (some (.greedy (.scan .row))) none (rawRow x q N I marks selected [] row) (rawGreedy covered t)
        (List.replicate R false) (List.replicate C false) selRev [])
      (cfg (some .emit) (some ok) (rawRow x q N I marks selected [] [])
        (rawGreedy (if ok then GreedyMaskScan.merged row covered else covered) t) (List.replicate R false) (List.replicate C false) selRev []) := by
  intro ok
  let a:=rawRow x q N I marks selected [] row
  let g:=rawGreedy covered t
  let rows:=List.replicate R false
  let targets:=List.replicate C false
  have hrel:Related greedyLayout Phase.greedy (fun _=>.emit)
      (GreedyMaskStep.input row covered t none) (cfg (some (.greedy (.scan .row))) none a g rows targets selRev []) := by
    refine ⟨rfl,rfl,?_⟩;funext k
    change List.map id (owners a g rows targets selRev [] (greedySlot k))=_
    simp only [List.map_id_fun,id_eq]
    cases k with
    | scan b=>cases b <;> rfl
    | _=>rfl
  obtain ⟨n,hn,ht⟩:=GreedyMaskStep.encoded row covered t none (hlen.trans hc.symm)
  rw [hlen] at hn
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next greedyLayout Phase.greedy (fun _=>.emit)
    GreedyMaskStep.machine machine (fun _=>rfl) ht hrel
  have he:u=owners (rawRow x q N I marks selected [] []) (rawGreedy (if ok then GreedyMaskScan.merged row covered else covered) t) rows targets selRev []:=by
    funext k
    by_cases hk:∃ b,k=greedySlot b
    · obtain ⟨b,rfl⟩:=hk
      have h:=congrFun hp b
      change (u (greedySlot b)).map id=(rawGreedy (if ok then GreedyMaskScan.merged row covered else covered) t) b at h
      simp only [List.map_id_fun,id_eq] at h
      cases b with
      | scan b=>cases b <;> exact h
      | _=>exact h
    · rw [hf _ (fun b e=>hk ⟨b,e⟩)]
      cases k with
      | row b=>cases b <;> first | rfl | exact False.elim (hk ⟨.scan .row,rfl⟩)
      | greedy b=>cases b with
        | scan b=>cases b <;> first | rfl | exact False.elim (hk ⟨.scan .covered,rfl⟩)
        | _=>rfl
      | _=>rfl
  rw [he] at hu
  exact ⟨n,hn,hu⟩

end SharpSparseBases.Algorithm.Binary.GreedyRows
