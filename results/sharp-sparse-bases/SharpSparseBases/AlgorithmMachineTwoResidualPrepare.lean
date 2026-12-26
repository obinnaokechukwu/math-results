module
public import SharpSparseBases.AlgorithmMachineTwoResidualSource
public import SharpSparseBases.AlgorithmMachineResidualUnary
public import SharpSparseBases.AlgorithmMachineTwoTemplateBits
public import SharpSparseBases.AlgorithmMachineTwoDirectSingletonLoop
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoResidualPrepare
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank | matrix (k:TwoResidualMatrix.Bank) | originalM | dim | work
  | count (k:ResidualUnary.Bank) | zerosWork | size | resultM | resultI
deriving DecidableEq,Fintype
inductive Copy | rows | width | table deriving DecidableEq,Fintype
inductive Phase | copy (s:Copy) (q:CompactCopy.Phase) | matrix (q:TwoResidualMatrix.Phase)
  | reverse (isM:Bool) (q:ReverseMove.Phase) | count (q:ResidualUnary.Phase)
  | zeros (q:TwoTemplateBits.Phase) | done
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def childSource:Bank:=.matrix (.child (.child .source))
def childM:Bank:=.matrix (.child (.child .output))
def childI:Bank:=.matrix .revI
def residual:Bank:=.matrix .maskOrig
def copySrc : Copy→Bank | .rows | .width=>.dim | .table=>.originalM
def copyDst : Copy→Bank | .rows=>.matrix .rows | .width=>.matrix TwoResidualMatrix.widthOwner | .table=>childSource
def copySlot (s:Copy):CompactCopy.Bank→Bank
 | .source=>copySrc s | .work=>.work | .out=>copyDst s
def copyLayout (s:Copy):Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot s,by cases s <;> intro i j h <;> cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def matrixLayout:Layout TwoResidualMatrix.Alphabet Alphabet:=⟨⟨Bank.matrix,fun _ _ h=>Bank.matrix.inj h⟩,fun _=>Equiv.refl Bool⟩
def reverseSlot (isM:Bool):ReverseMove.Bank→Bank
 | .word=>if isM then childM else childI
 | .out=>if isM then .resultM else .resultI
def reverseLayout (isM:Bool):Layout ReverseMove.Alphabet Alphabet:=⟨⟨reverseSlot isM,by cases isM <;> intro i j h <;> cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def countSlot : ResidualUnary.Bank→Bank
 | .mask=>residual | k=>.count k
def countLayout:Layout ResidualUnary.Alphabet Alphabet:=⟨⟨countSlot,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def zeroSlot : TwoTemplateBits.Bank→Bank
 | .source=>.count .count | .saved=>.zerosWork | .out=>.size
def zeroLayout:Layout TwoTemplateBits.Alphabet Alphabet:=⟨⟨zeroSlot,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def afterCopy :Copy→Phase
 | .rows=>.copy .width .take | .width=>.copy .table .take | .table=>.matrix .head
def afterReverse (isM:Bool):Phase:=if isM then .reverse false .move else .count (.read false)
def machine:Phase→Stmt
 | .copy s q=>relocate (copyLayout s) (.copy s) (fun _=>afterCopy s) (CompactCopy.machine q)
 | .matrix q=>relocate matrixLayout .matrix (fun _=>.reverse true .move) (TwoResidualMatrix.machine q)
 | .reverse b q=>relocate (reverseLayout b) (.reverse b) (fun _=>afterReverse b) (ReverseMove.machine q)
 | .count q=>relocate countLayout .count (fun _=>.zeros .init) (ResidualUnary.machine q)
 | .zeros q=>relocate zeroLayout .zeros (fun _=>.done) (TwoTemplateBits.machine .zeros q)
 | .done=>.halt
def owners (orig dim rows mask src width union out revI count size resultM resultI:List Bool):Bank→List Bool
 | .matrix k=>TwoResidualMatrix.owners rows mask [] src width union out revI k
 | .originalM=>orig | .dim=>dim | .count .count=>count | .size=>size | .resultM=>resultM | .resultI=>resultI
 | _=>[]
def cfg (p:Option Phase) (orig dim rows mask src width union out revI count size resultM resultI:List Bool):Cfg:=
  ⟨p,none,owners orig dim rows mask src width union out revI count size resultM resultI⟩
def input (N:ℕ) (orig mask:List Bool):Cfg:=
  cfg (some (.copy .rows .take)) orig (List.replicate N false) [] mask [] [] [] [] [] [] [] [] []
def output (N C:ℕ) (orig mask M I:List Bool):Cfg:=
  cfg none orig (List.replicate N false) [] mask [] (List.replicate N false) [] [] [] (List.replicate C true) (List.replicate C false) M I
theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | copy s q=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls q).trans (by decide)
  | matrix q=>rw [machine,relocate_calls];exact TwoResidualMatrix.calls q
  | reverse b q=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls q).trans (by decide)
  | count q=>rw [machine,relocate_calls];exact (ResidualUnary.stack_calls q).trans (by decide)
  | zeros q=>rw [machine,relocate_calls];exact (TwoTemplateBits.stack_calls .zeros q).trans (by decide)
  | done=>simp [machine,stackCalls]
theorem stage {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Reg)
    (hcode:∀ q,machine (tag q)=relocate L tag (fun _=>next) (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Reg} {s:K→List Bool}
    {b:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,none,s⟩)
    (hb:Related L tag (fun _=>next) a b)
    (ho:project L o=s)
    (hf:∀ j,(∀ k,j≠L.slot k) → o j=b.stk j):
    Ticks (TM2.step machine) n b ⟨some next,none,o⟩:=by
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next L tag (fun _=>next) child machine hcode h hb
  have he:u=o:=by
    funext j;by_cases hj:∃ k,j=L.slot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun ho k
      rw [←h2] at h1
      have hh:=congrArg (List.map (L.symbols k)) h1
      simpa [project,List.map_map,Function.comp_def] using hh
    · rw [huf j (fun k e=>hj ⟨k,e⟩),hf j (fun k e=>hj ⟨k,e⟩)]
  subst u;exact hu
set_option linter.unusedSimpArgs false in
theorem copy_rows (orig dim mask:List Bool):
    Ticks (TM2.step machine) (2*dim.length+3)
      (cfg (some (.copy .rows .take)) orig dim [] mask [] [] [] [] [] [] [] [] [])
      (cfg (some (.copy .width .take)) orig dim dim mask [] [] [] [] [] [] [] [] []):=by
  apply stage (copyLayout .rows) (Phase.copy .rows) (.copy .width .take) CompactCopy.machine (fun _=>rfl)
      (CompactCopy.encoded_copy dim [] none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,copySrc,copyDst,matrixLayout,reverseLayout,reverseSlot,countLayout,countSlot,zeroLayout,zeroSlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,TwoResidualMatrix.cfg,TwoResidualMatrix.owners,TwoResidualMatrix.widthOwner,TwoResidualRow.owners,TwoResidualBlock.owners,ReverseMove.cfg,ReverseMove.owners,ResidualUnary.cfg,MaskCount.cfg,MaskCount.owners,TwoTemplateBits.cfg,TwoTemplateBits.owners,childSource,childM,childI,residual]
  · funext k;cases k <;> simp [project,copyLayout,copySlot,copySrc,copyDst,owners,CompactCopy.owners,TwoResidualMatrix.owners]
  · intro j hj
    cases j with
    | matrix k=>cases k with
      | rows=>exact False.elim (hj .out rfl)
      | _=>rfl
    | count k=>cases k <;> rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem copy_width (orig dim mask:List Bool):
    Ticks (TM2.step machine) (2*dim.length+3)
      (cfg (some (.copy .width .take)) orig dim dim mask [] [] [] [] [] [] [] [] [])
      (cfg (some (.copy .table .take)) orig dim dim mask [] dim [] [] [] [] [] [] []):=by
  apply stage (copyLayout .width) (Phase.copy .width) (.copy .table .take) CompactCopy.machine (fun _=>rfl)
      (CompactCopy.encoded_copy dim [] none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,copySrc,copyDst,matrixLayout,reverseLayout,reverseSlot,countLayout,countSlot,zeroLayout,zeroSlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,TwoResidualMatrix.cfg,TwoResidualMatrix.owners,TwoResidualMatrix.widthOwner,TwoResidualRow.owners,TwoResidualBlock.owners,ReverseMove.cfg,ReverseMove.owners,ResidualUnary.cfg,MaskCount.cfg,MaskCount.owners,TwoTemplateBits.cfg,TwoTemplateBits.owners,childSource,childM,childI,residual]
  · funext k;cases k <;> simp [project,copyLayout,copySlot,copySrc,copyDst,owners,CompactCopy.owners,TwoResidualMatrix.owners,TwoResidualMatrix.widthOwner,TwoResidualRow.owners,TwoResidualBlock.owners]
  · intro j hj
    cases j with
    | matrix k=>cases k with
      | child k=>cases k with
        | child k=>cases k with
          | width=>exact False.elim (hj .out rfl)
          | _=>rfl
        | _=>rfl
      | _=>rfl
    | count k=>cases k <;> rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem copy_table (orig dim mask:List Bool):
    Ticks (TM2.step machine) (2*orig.length+3)
      (cfg (some (.copy .table .take)) orig dim dim mask [] dim [] [] [] [] [] [] [])
      (cfg (some (.matrix .head)) orig dim dim mask orig dim [] [] [] [] [] [] []):=by
  apply stage (copyLayout .table) (Phase.copy .table) (.matrix .head) CompactCopy.machine (fun _=>rfl)
      (CompactCopy.encoded_copy orig [] none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,copySrc,copyDst,matrixLayout,reverseLayout,reverseSlot,countLayout,countSlot,zeroLayout,zeroSlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,TwoResidualMatrix.cfg,TwoResidualMatrix.owners,TwoResidualMatrix.widthOwner,TwoResidualRow.owners,TwoResidualBlock.owners,ReverseMove.cfg,ReverseMove.owners,ResidualUnary.cfg,MaskCount.cfg,MaskCount.owners,TwoTemplateBits.cfg,TwoTemplateBits.owners,childSource,childM,childI,residual]
  · funext k;cases k <;> simp [project,copyLayout,copySlot,copySrc,copyDst,owners,CompactCopy.owners,TwoResidualMatrix.owners,childSource,TwoResidualRow.owners,TwoResidualBlock.owners]
  · intro j hj
    cases j with
    | matrix k=>cases k with
      | child k=>cases k with
        | child k=>cases k with
          | source=>exact False.elim (hj .out rfl)
          | _=>rfl
        | _=>rfl
      | _=>rfl
    | count k=>cases k <;> rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem matrix_run (orig dim mask M I:List Bool) (n:ℕ)
    (h:Ticks (TM2.step TwoResidualMatrix.machine) n
      (TwoResidualMatrix.cfg (some .head) dim mask [] orig dim [] [] [])
      (TwoResidualMatrix.cfg none [] mask [] [] dim [] M I)):
    Ticks (TM2.step machine) n
      (cfg (some (.matrix .head)) orig dim dim mask orig dim [] [] [] [] [] [] [])
      (cfg (some (.reverse true .move)) orig dim [] mask [] dim [] M I [] [] [] []):=by
  apply stage matrixLayout Phase.matrix (.reverse true .move) TwoResidualMatrix.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;simp [project,matrixLayout,cfg,owners,TwoResidualMatrix.cfg];rfl
  · funext k;simp [project,matrixLayout,cfg,owners,TwoResidualMatrix.cfg];rfl
  · intro j hj;cases j with
    | matrix k=>exact False.elim (hj k rfl)
    | count k=>cases k <;> rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem reverse_M (orig dim mask M I:List Bool):
    Ticks (TM2.step machine) (M.length+2)
      (cfg (some (.reverse true .move)) orig dim [] mask [] dim [] M I [] [] [] [])
      (cfg (some (.reverse false .move)) orig dim [] mask [] dim [] [] I [] [] M.reverse []):=by
  apply stage (reverseLayout true) (Phase.reverse true) (.reverse false .move) ReverseMove.machine (fun _=>rfl)
    (ReverseMove.encoded M [] none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,copySrc,copyDst,matrixLayout,reverseLayout,reverseSlot,countLayout,countSlot,zeroLayout,zeroSlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,TwoResidualMatrix.cfg,TwoResidualMatrix.owners,TwoResidualMatrix.widthOwner,TwoResidualRow.owners,TwoResidualBlock.owners,ReverseMove.cfg,ReverseMove.owners,ResidualUnary.cfg,MaskCount.cfg,MaskCount.owners,TwoTemplateBits.cfg,TwoTemplateBits.owners,childSource,childM,childI,residual]
  · funext k;cases k <;> simp [project,reverseLayout,reverseSlot,owners,ReverseMove.owners,childM,TwoResidualMatrix.owners,TwoResidualRow.owners,TwoResidualBlock.owners]
  · intro j hj
    cases j with
    | matrix k=>cases k with
      | child k=>cases k with
        | child k=>cases k with
          | output=>exact False.elim (hj .word rfl)
          | _=>rfl
        | _=>rfl
      | _=>rfl
    | resultM=>exact False.elim (hj .out rfl)
    | count k=>cases k <;> rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem reverse_I (orig dim mask M I:List Bool):
    Ticks (TM2.step machine) (I.length+2)
      (cfg (some (.reverse false .move)) orig dim [] mask [] dim [] [] I [] [] M [])
      (cfg (some (.count (.read false))) orig dim [] mask [] dim [] [] [] [] [] M I.reverse):=by
  apply stage (reverseLayout false) (Phase.reverse false) (.count (.read false)) ReverseMove.machine (fun _=>rfl)
    (ReverseMove.encoded I [] none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,copySrc,copyDst,matrixLayout,reverseLayout,reverseSlot,countLayout,countSlot,zeroLayout,zeroSlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,TwoResidualMatrix.cfg,TwoResidualMatrix.owners,TwoResidualMatrix.widthOwner,TwoResidualRow.owners,TwoResidualBlock.owners,ReverseMove.cfg,ReverseMove.owners,ResidualUnary.cfg,MaskCount.cfg,MaskCount.owners,TwoTemplateBits.cfg,TwoTemplateBits.owners,childSource,childM,childI,residual]
  · funext k;cases k <;> simp [project,reverseLayout,reverseSlot,owners,ReverseMove.owners,childI,TwoResidualMatrix.owners]
  · intro j hj
    cases j with
    | matrix k=>cases k with
      | revI=>exact False.elim (hj .word rfl)
      | _=>rfl
    | resultI=>exact False.elim (hj .out rfl)
    | count k=>cases k <;> rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem count_run (orig dim mask M I:List Bool):
    Ticks (TM2.step machine) (2*mask.length+3)
      (cfg (some (.count (.read false))) orig dim [] mask [] dim [] [] [] [] [] M I)
      (cfg (some (.zeros .init)) orig dim [] mask [] dim [] [] [] (List.replicate (ResidualUnary.ones mask) true) [] M I):=by
  apply stage countLayout Phase.count (.zeros .init) ResidualUnary.machine (fun _=>rfl) (ResidualUnary.encoded_count mask)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,copySrc,copyDst,matrixLayout,reverseLayout,reverseSlot,countLayout,countSlot,zeroLayout,zeroSlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,TwoResidualMatrix.cfg,TwoResidualMatrix.owners,TwoResidualMatrix.widthOwner,TwoResidualRow.owners,TwoResidualBlock.owners,ReverseMove.cfg,ReverseMove.owners,ResidualUnary.cfg,MaskCount.cfg,MaskCount.owners,TwoTemplateBits.cfg,TwoTemplateBits.owners,childSource,childM,childI,residual]
  · funext k;cases k <;> simp [project,copyLayout,copySlot,copySrc,copyDst,matrixLayout,reverseLayout,reverseSlot,countLayout,countSlot,zeroLayout,zeroSlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,TwoResidualMatrix.cfg,TwoResidualMatrix.owners,TwoResidualMatrix.widthOwner,TwoResidualRow.owners,TwoResidualBlock.owners,ReverseMove.cfg,ReverseMove.owners,ResidualUnary.cfg,MaskCount.cfg,MaskCount.owners,TwoTemplateBits.cfg,TwoTemplateBits.owners,childSource,childM,childI,residual]
  · intro j hj
    cases j with
    | count k=>cases k with
      | count=>exact False.elim (hj .count rfl)
      | _=>rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem zero_run (orig dim mask M I:List Bool) (C:ℕ):
    Ticks (TM2.step machine) (2*C+5)
      (cfg (some (.zeros .init)) orig dim [] mask [] dim [] [] [] (List.replicate C true) [] M I)
      (cfg (some .done) orig dim [] mask [] dim [] [] [] (List.replicate C true) (List.replicate C false) M I):=by
  have h:=TwoTemplateBits.repeat_run .zeros (Or.inl rfl) (List.replicate C true) [] none
  simp only [List.length_replicate,List.append_nil,show decide (TwoTemplateBits.Mode.zeros=.ones)=false from rfl] at h
  apply stage zeroLayout Phase.zeros .done (TwoTemplateBits.machine .zeros) (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,copySrc,copyDst,matrixLayout,reverseLayout,reverseSlot,countLayout,countSlot,zeroLayout,zeroSlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,TwoResidualMatrix.cfg,TwoResidualMatrix.owners,TwoResidualMatrix.widthOwner,TwoResidualRow.owners,TwoResidualBlock.owners,ReverseMove.cfg,ReverseMove.owners,ResidualUnary.cfg,MaskCount.cfg,MaskCount.owners,TwoTemplateBits.cfg,TwoTemplateBits.owners,childSource,childM,childI,residual]
  · funext k;cases k <;> simp [project,copyLayout,copySlot,copySrc,copyDst,matrixLayout,reverseLayout,reverseSlot,countLayout,countSlot,zeroLayout,zeroSlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,TwoResidualMatrix.cfg,TwoResidualMatrix.owners,TwoResidualMatrix.widthOwner,TwoResidualRow.owners,TwoResidualBlock.owners,ReverseMove.cfg,ReverseMove.owners,ResidualUnary.cfg,MaskCount.cfg,MaskCount.owners,TwoTemplateBits.cfg,TwoTemplateBits.owners,childSource,childM,childI,residual]
  · intro j hj
    cases j with
    | size=>exact False.elim (hj .out rfl)
    | count k=>cases k <;> rfl
    | _=>rfl
def price (N C:ℕ):ℕ:=4*N+6+(2*(N*C*N)+3)+(N*TwoResidualMatrix.rowPrice N C+2)+N*C*N+2+N*N+2+2*C+3+2*C+5+1
open TwoSampleRowSource SharpSparseBases.Algorithm
theorem encoded_source {N C:ℕ} (T:TwoTable N C N) (S:Finset (Fin C)):
    let orig:=DenseRowRead.markedDense (available T) (marks T)
    let mask:=Bitmap.mask S
    let M:=DenseRowRead.markedDense (available (relabelTwo T S)) (marks (relabelTwo T S))
    let I:=DenseRowRead.dense (available (relabelTwo T S))
    ∃ t≤price N C,Ticks (TM2.step machine) t (input N orig mask) (output N S.card orig mask M I):=by
  intro orig mask M I
  let dim:=List.replicate N false
  obtain ⟨n,hn,hmat⟩:=TwoResidualMatrix.encoded_source T S
  have h1:=copy_rows orig dim mask
  have h2:=copy_width orig dim mask
  have h3:=copy_table orig dim mask
  have h4:=matrix_run orig dim mask M.reverse I.reverse n hmat
  have h5:=reverse_M orig dim mask M.reverse I.reverse
  rw [List.reverse_reverse] at h5
  have h6:=reverse_I orig dim mask M I.reverse
  rw [List.reverse_reverse] at h6
  have h7:=count_run orig dim mask M I
  have hc:ResidualUnary.ones mask=S.card:=MaskCount.ones_mask S
  rw [hc] at h7
  have h8:=zero_run orig dim mask M I S.card
  have h9:TM2.step machine (cfg (some .done) orig dim [] mask [] dim [] [] [] (List.replicate S.card true) (List.replicate S.card false) M I)=some (output N S.card orig mask M I):=rfl
  refine ⟨_,?_,ticks_join h1 (ticks_join h2 (ticks_join h3 (ticks_join h4 (ticks_join h5 (ticks_join h6 (ticks_join h7 (ticks_join h8 (ticks_one h9))))))))⟩
  have hM:M.length≤N*C*N:=by
    have hS:S.card≤C:=Finset.card_le_univ S |>.trans (by simp)
    have hm:M.length=N*S.card*N:=by simp [M,DenseRowRead.markedDense,DenseRowRead.dense,DenseRowRead.rowBits,List.map_ofFn,Function.comp_def]
    rw [hm];gcongr
  have hO:orig.length=N*C*N:=by simp [orig,DenseRowRead.markedDense,DenseRowRead.dense,DenseRowRead.rowBits,List.map_ofFn,Function.comp_def]
  have hI:I.length=N*N:=by simp [I,DenseRowRead.dense,DenseRowRead.rowBits,List.map_ofFn,Function.comp_def]
  have hS:S.card≤C:=Finset.card_le_univ S |>.trans (by simp)
  have hm:mask.length=C:=Bitmap.mask_length S
  simp only [dim,List.length_replicate,List.length_reverse,hm,hO,hI,price]
  omega
end SharpSparseBases.Algorithm.Binary.TwoResidualPrepare
