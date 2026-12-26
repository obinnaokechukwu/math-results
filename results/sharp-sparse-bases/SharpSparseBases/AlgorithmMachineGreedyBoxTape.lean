module
public import SharpSparseBases.AlgorithmMachineGreedyBoxSource

/-! Ordinary finite-alphabet source trial-box computation from the
actual selected prefix and dense source incidence, plus literal
middle support bitmap. Uniform polynomial physical price in original
explicit dimensions and sample length. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GreedyBox
open Turing Turing.TM2to1 CountedStackCompiler
open ConditionalTM2 (Ticks)
open CountedTapeShuttle (TapeCfg)
open WeightedGreedy
set_option synthInstance.maxSize 1000
def phaseCode : Phase→PrefixMask.Phase ⊕ GreedyRows.Phase ⊕ BoxConcat.Phase ⊕ Bool
  | .mask p=>.inl p | .greedy p=>.inr (.inl p) | .concat p=>.inr (.inr (.inl p))
  | .reset=>.inr (.inr (.inr false)) | .done=>.inr (.inr (.inr true))
theorem phaseCode_inj:Function.Injective phaseCode:=by intro a b h;cases a <;> cases b <;> simp_all [phaseCode]
instance : Finite Phase:=Finite.of_injective phaseCode phaseCode_inj
noncomputable instance : Fintype Phase:=Fintype.ofFinite Phase
instance : Inhabited Phase:=⟨.done⟩
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩
def inputLength (R C N t:ℕ) (I marks:List Bool) (pre:List ℕ) (mid:List Bool):ℕ:=
  GreedyRows.inputLength R C N t I marks (List.replicate N false)+(PrefixRankAppend.wire pre).length+mid.length
theorem input_bound (R C N t:ℕ) (I marks:List Bool) (pre:List ℕ) (mid:List Bool):
    Bounded (input R C N t I marks pre mid).stk (inputLength R C N t I marks pre mid):=by
  intro k
  cases k with
  | greedy b=>
    exact (GreedyRows.input_bound R C N t I marks (List.replicate N false) b).trans (by unfold inputLength;omega)
  | pre=>change (PrefixRankAppend.wire pre).length≤_;unfold inputLength;omega
  | middle=>change mid.length≤_;unfold inputLength;omega
  | _=>exact Nat.zero_le _
def uniformPrice (R C N t l M:ℕ):ℕ:=l*(4*N+6)+3+GreedyRows.polynomial R C N t+2*(R+M+N)+14
theorem price_bound (R C N t:ℕ) (pre:List ℕ) (M:ℕ) (h:∀ j∈pre,j<N):
    price R C N t pre M≤uniformPrice R C N t pre.length M:=by
  have hb:(pre.map (fun j=>4*j+6)).sum≤pre.length*(4*N+6):=by
    induction pre with
    | nil=>simp
    | cons j pre ih=>
      have h₁:=h j (by simp)
      have h₂:=ih (fun k hk=>h k (by simp [hk]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  unfold price uniformPrice
  omega
def clock (R C N t:ℕ) (I marks:List Bool) (pre:List ℕ) (mid:List Bool):ℕ:=
  let p:=uniformPrice R C N t pre.length mid.length
  p*(1+4*(2*(inputLength R C N t I marks pre mid+4*p)+3))
theorem encoded_one_tape (N C t:ℕ) (bs:List GreedyRows.Block) (pre:List ℕ) (mid:List Bool)
    (hpre:∀ j∈pre,j<N) (hb:∀ b∈bs,b.1.length=N ∧ b.2.length=C ∧ ∀ m∈b.2,m.length=N):
    let R:=bs.length
    let I:=GreedyRows.flatI bs
    let M:=GreedyRows.flatM bs
    let sel:=PrefixMask.writeRanks (List.replicate N false) pre
    let p:=GreedyRows.scan sel t (List.replicate C false) bs
    ∃ z:TapeCfg Alphabet Phase Register,∃ n≤clock R C N t I M pre mid,
      TrCfg (output R C N t I M p.1 p.2 mid sel) z ∧
      Ticks (TM1.step (tr machine)) n (packedTape (inputLength R C N t I M pre mid) (input R C N t I M pre mid)) z := by
  intro R I M sel p
  obtain ⟨n,hn,ht⟩:=encoded N C t bs pre mid hpre hb
  obtain ⟨z,m,hm,hr,hs⟩:=translate_run machine ht
    (packedTape_related _ _ (input_bound R C N t I M pre mid)) _ 4 (input_bound R C N t I M pre mid) stack_calls
  have hn':n≤uniformPrice R C N t pre.length mid.length:=hn.trans (price_bound R C N t pre mid.length hpre)
  refine ⟨z,m,hm.trans ?_,hr,hs⟩
  unfold clock
  exact Nat.mul_le_mul hn' (by omega)

variable {d R C N l:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,Fintype (Z i)] in
theorem encoded_source_one_tape (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (Y:WeightedMarked.Sample N l) (t:ℕ) (order:∀i,List (Z i)) (mid:∀i,Finset (Z i)):
    let cover:=fun x=>rowCover (I x) (marks x) Y
    let U:=selectRows cover (t:ℚ)
    let box:GridBox R N Z:=⟨U,mid,Finset.univ.image Y⟩
    let m:=middleMask order mid
    let pre:=sampleRanks Y
    let Idata:=DenseRowRead.dense I
    let Mdata:=DenseRowRead.markedDense I marks
    ∃ out:Cfg,∃ z:TapeCfg Alphabet Phase Register,∃ n≤clock R C N t Idata Mdata pre m,
      out.l=none ∧ out.stk .out=Recount.sourceRow (canonicalOrder (R:=R) (N:=N) order) box ∧
      TrCfg out z ∧
      Ticks (TM1.step (tr machine)) n (packedTape (inputLength R C N t Idata Mdata pre m)
        (input R C N t Idata Mdata pre m)) z := by
  intro cover U box m pre Idata Mdata
  obtain ⟨n,hn,out,ht,hl,ho⟩:=encoded_source I marks Y t order mid
  obtain ⟨z,k,hk,hr,hs⟩:=translate_run machine ht
    (packedTape_related _ _ (input_bound R C N t Idata Mdata pre m)) _ 4
    (input_bound R C N t Idata Mdata pre m) stack_calls
  have hn':n≤uniformPrice R C N t pre.length m.length:=hn.trans (price_bound R C N t pre m.length (sampleRanks_valid Y))
  refine ⟨out,z,k,hk.trans ?_,hl,ho,hr,hs⟩
  unfold clock
  exact Nat.mul_le_mul hn' (by omega)

end SharpSparseBases.Algorithm.Binary.GreedyBox
