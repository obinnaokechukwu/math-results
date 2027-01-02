module
public import Erdos1189.ControlReassignment

@[expose] public section
namespace Erdos1189
open scoped Classical BigOperators

/-- Exact allowed choice rule of the manuscript: a code roster is a
singleton unrestricted word if one exists, otherwise its surviving
words correspond bijectively to the actual prime roster. The optional
selected prime records precisely the restriction relation. -/
theorem allowed_code_roster {U Q:Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (restricted:U → Q → Prop)
    (hcase:(∃ z,∀ q,¬restricted z q) ∨ ∃ e:U≃Q,∀ z q,restricted z q↔e z=q) :
    ∃ (T:Finset U) (selected:↥T → Option Q),
      T.Nonempty ∧
      (∀ z q,restricted z.val q↔selected z=some q) ∧
      ((T.card=1 ∧ ∀ z,selected z=none) ∨
        ∃ e:↥T≃Q,∀ z,selected z=some (e z)) := by
  by_cases h:∃ z,∀ q,¬restricted z q
  · obtain ⟨z,hz⟩:=h
    refine ⟨{z},fun _=>none,⟨z,by simp⟩,?_,Or.inl ⟨by simp,fun _=>rfl⟩⟩
    intro v q
    have hv:v.val=z:=Finset.mem_singleton.mp v.property
    simp [hv,hz q]
  · rcases hcase with hfree|⟨e,he⟩
    · exact False.elim (h hfree)
    · have hu:Nonempty U:=inferInstance
      let T:Finset U:=Finset.univ
      let e':↥T≃Q:=(Equiv.subtypeUnivEquiv (fun _=>Finset.mem_univ _)).trans e
      refine ⟨T,(fun z=>some (e' z)),?_,?_,Or.inr ⟨e',fun _=>rfl⟩⟩
      · obtain ⟨z⟩:=hu
        exact ⟨z,Finset.mem_univ _⟩
      · intro z q
        simpa [e'] using he z.val q

/-- Every actual bin has the allowed roster from its own physical
unary-survivor and code-prime counts. -/
theorem actual_bin_allowed_code_roster {I:Type*} [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (A:I) (hs:∀ v,l A≤s A v) (hl:0<l A)
    (hQ:Fintype.card (Q A)=(l A)^h)
    (hc:∀ q:Q A,(∑ v,c A q v)≤p A q)
    (hbig:∀ q:Q A,∀ v,2*p A q<4*h*c A q v) :
    let Code:=ActualBinCodeword p R a A
    ∃ (T:Finset Code) (selected:↥T → Option (Q A)),
      T.Nonempty ∧
      (∀ z q,4*h*(actualCodeSurvivors p R a A q z.val).card<p A q↔selected z=some q) ∧
      ((T.card=1 ∧ ∀ z,selected z=none) ∨
        ∃ e:↥T≃Q A,∀ z,selected z=some (e z)) := by
  let Code:=ActualBinCodeword p R a A
  let U:=codeUnaryBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W) A
  have hcount:(l A)^h≤Fintype.card Code :=
    survivingCodeword_card_ge R U (fun r v=>a r (.code A v)) (l A) hs
      (fun v=>le_of_eq (codeUnaryBlock_card A v))
  let _:Nonempty Code:=Fintype.card_pos_iff.mp ((Nat.pow_pos hl).trans_le hcount)
  exact allowed_code_roster _ (actual_bin_bijection p R a A hs hQ hc hbig)

end Erdos1189
