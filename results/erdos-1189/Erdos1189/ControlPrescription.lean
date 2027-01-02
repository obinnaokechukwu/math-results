module
public import Erdos1189.ConstructionExclusions
public import Erdos1189.PatternFirstHit
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators

/-- Enter a genuine digit, with zero outside the support. The modulus
operation only makes the function total on every coordinate; bounds
below show that all prescribed support symbols are entered unchanged. -/
def constructionRawWord {C:Type*} (p:C → ℕ) (hp:∀ c,0<p c)
    (raw:C → ℕ) : Word p := fun c=>⟨raw c%p c,Nat.mod_lt _ (hp c)⟩

theorem constructionRawWord_val {C:Type*} (p:C → ℕ) (hp:∀ c,0<p c)
    (raw:C → ℕ) (c:C) (h:raw c<p c) :
    (constructionRawWord p hp raw c).val=raw c := Nat.mod_eq_of_lt h

/-- Literal code and test control prescription before embedding into
the dependent alphabet. Each row has exactly the two or one values
listed in the manuscript. -/
noncomputable def controlRawPrescription {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (d:I → ℕ) (hQ:∀ a,Fintype.card (Q a)=(l a)^h)
    (hc:∀ a q,∑ v,c a q v=p a q-d a)
    (r:ConstructionControl large root s t l D c W) :
    ConstructionCoordinate I Q h b → ℕ :=
  match r with
  | .inl k=>fun z=>if z=.root then b+k.val else 0
  | .inr (.inl ⟨a,v,k⟩)=>fun z=>if z=.code a v then l a+k.val else 0
  | .inr (.inr (.inl ⟨i,k⟩))=>fun z=>if z=.root then i.val else
      if z=.switch i then k.val+1 else 0
  | .inr (.inr (.inr (.inl ⟨a,q,v,k⟩)))=>fun z=>
      if z=.code a v then ((constructionCodeEquiv h (l a) (hQ a)).symm q v).val else
      if z=.prime a q then d a+(constructionBlockEquiv (c a q) (hc a q) ⟨v,k⟩).val else 0
  | .inr (.inr (.inr (.inr ⟨_i,j,q,k⟩)))=>fun z=>
      if z=.prime (large j.val) q then constructionSwitchExcluded k else 0

noncomputable def controlPrescription {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (d:I → ℕ) (hQ:∀ a,Fintype.card (Q a)=(l a)^h)
    (hc:∀ a q,∑ v,c a q v=p a q-d a)
    (hp:∀ z,0<constructionAlphabet root s t p z)
    (r:ConstructionControl large root s t l D c W) :
    Word (constructionAlphabet root s t p) :=
  constructionRawWord _ hp (controlRawPrescription p d hQ hc r)

/-- A useful exact readback: every raw row value is legal whenever
the genuine physical table parameter bounds hold. -/
theorem controlRawPrescription_bound {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (d:I → ℕ) (hQ:∀ a,Fintype.card (Q a)=(l a)^h)
    (hc:∀ a q,∑ v,c a q v=p a q-d a)
    (hp:∀ z,0<constructionAlphabet root s t p z)
    (hb:b≤root) (hs:∀ a v,l a≤s a v) (ht:∀ i,0<t i)
    (hd:∀ a q,d a≤p a q) (hD:∀ j q,D≤p (large j) q)
    (hW:∀ j,W j+1<D)
    (r:ConstructionControl large root s t l D c W)
    (z:ConstructionCoordinate I Q h b) :
    controlRawPrescription p d hQ hc r z<constructionAlphabet root s t p z := by
  rcases r with k|r
  · simp only [controlRawPrescription]
    split
    · rename_i he
      subst z
      change b+k.val<root
      have hk:=k.isLt
      omega
    · exact hp z
  · rcases r with r|r
    · obtain ⟨a,v,k⟩:=r
      simp only [controlRawPrescription]
      split
      · rename_i he
        subst z
        change l a+k.val<s a v
        have hk:=k.isLt
        have hs':=hs a v
        omega
      · exact hp z
    · rcases r with r|r
      · obtain ⟨i,k⟩:=r
        simp only [controlRawPrescription]
        split
        · rename_i he
          subst z
          change i.val<root
          exact i.isLt.trans_le hb
        · split
          · rename_i he
            subst z
            change k.val+1<t i
            have hk:=k.isLt
            have ht':=ht i
            omega
          · exact hp z
      · rcases r with r|r
        · obtain ⟨a,q,v,k⟩:=r
          simp only [controlRawPrescription]
          split
          · rename_i he
            subst z
            exact (((constructionCodeEquiv h (l a) (hQ a)).symm q v).isLt).trans_le (hs a v)
          · split
            · rename_i he
              subst z
              change d a+(constructionBlockEquiv (c a q) (hc a q) ⟨v,k⟩).val<p a q
              have hk:=(constructionBlockEquiv (c a q) (hc a q) ⟨v,k⟩).isLt
              have hd':=hd a q
              omega
            · exact hp z
        · obtain ⟨i,j,q,k⟩:=r
          simp only [controlRawPrescription]
          split
          · rename_i he
            subst z
            exact (constructionSwitchExcluded_lt (hW j.val) k).trans_le (hD j.val q)
          · exact hp z

end Erdos1189
